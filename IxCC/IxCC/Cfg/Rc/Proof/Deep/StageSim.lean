import IxCC.Cfg.Rc.Proof.Deep.Transport
import IxCC.Cfg.Rc.Proof.Physical.PublicEval

/-! # Stage & Pass Simulation for Deep Static-Free Lowering

Connects `deepStage P sites (rawSource ...) main` through:
1. `source_raw_pruned_deep` (`rawSource` → `prunedSource` via `FuncSim.rewriteFunc`)
2. `source_pruned_split_deep` (`prunedSource` → `rawDeepPublicProgram`)
3. `inlinedDeepPublicProgram_eq_inline` (commuting `dropWrapper` append through all 6 passes)
4. `sim_rawDeep_to_inlinedDeep` (4-pass clock simulation + 2 dead-code pruning equalities,
   indexed by `Inline.inlineClock splitProg` where `splitProg = (inlinedDeepPublicProgram ...).splitCriticalEdges`). -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

/-! ## Section 1: `StaticFree.rewriteFunc` preserves `Lir.FuncSim` -/

private theorem edgeSim_rewriteFunc {l : Native.Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop} {lbl lbl' : Lir.Label} {e e' : Lir.Edge}
    (h : Lir.EdgeSim F G L lbl lbl' e e') :
    Lir.EdgeSim (StaticFree.rewriteFunc l fs F) (StaticFree.rewriteFunc l fs G) L lbl lbl' e e' := by
  intro TB' hTB'
  simp only [StaticFree.rewriteFunc, List.getElem?_toArray, List.getElem?_map,
    Array.getElem?_toList] at hTB'
  cases hTB : F.blocks[e.target]? with
  | none => simp [hTB] at hTB'
  | some TB =>
    rcases h hTB with hdirect | ⟨hargs, hlt, e'', c, hG, he'', hL, hchg⟩
    · exact .inl hdirect
    · refine .inr ⟨hargs, hlt, e'', c, ?_, he'', hL, hchg⟩
      simp [StaticFree.rewriteFunc, StaticFree.rewriteBlock, hG]

private theorem termSim_rewriteFunc {l : Native.Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop} {lbl lbl' : Lir.Label} {t t' : Lir.Term}
    (h : Lir.TermSim F G L lbl lbl' t t') :
    Lir.TermSim (StaticFree.rewriteFunc l fs F) (StaticFree.rewriteFunc l fs G) L lbl lbl' t t' := by
  cases t with
  | jump e =>
    obtain ⟨e', rfl, he⟩ := h
    exact ⟨e', rfl, edgeSim_rewriteFunc he⟩
  | br c w a b t1 f1 =>
    obtain ⟨t2, f2, rfl, ht, hf⟩ := h
    exact ⟨t2, f2, rfl, edgeSim_rewriteFunc ht, edgeSim_rewriteFunc hf⟩
  | brOvf o x a b ok ovf =>
    obtain ⟨ok2, ovf2, rfl, hok, hovf⟩ := h
    exact ⟨ok2, ovf2, rfl, edgeSim_rewriteFunc hok, edgeSim_rewriteFunc hovf⟩
  | ret _ | tail _ _ | fail _ | trap => exact h

theorem funcSim_rewriteFunc {l : Native.Layout} {fs : DropDeep.FunSites}
    {F G : Lir.Func} {L : Lir.Label → Lir.Label → Prop}
    (h : Lir.FuncSim F G L) :
    Lir.FuncSim (StaticFree.rewriteFunc l fs F) (StaticFree.rewriteFunc l fs G) L where
  params := h.params
  entry := h.entry
  block := by
    intro lbl lbl' B' hL hB'
    simp only [StaticFree.rewriteFunc, List.getElem?_toArray, List.getElem?_map,
      Array.getElem?_toList] at hB'
    cases hB : F.blocks[lbl]? with
    | none => simp [hB] at hB'
    | some B =>
      simp only [hB, Option.map_some, Option.some.injEq] at hB'
      subst B'
      obtain ⟨t', c, hG, hterm⟩ := h.block hL hB
      refine ⟨t', c, ?_, termSim_rewriteFunc hterm⟩
      simp [StaticFree.rewriteFunc, StaticFree.rewriteBlock, hG]

private theorem rawDeepPublic_get_dropWrapper (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    (rawDeepPublicProgram l sites funcs main).funcs[l.staticFreeBase + 3 + l.ctors.length]? =
      some (dropWrapper l.decProc) := by
  have hsz := rawDeepProgram_length l sites hlen main
  unfold rawDeepPublicProgram
  rw [← hsz, Array.getElem?_push_size]

private theorem rawDeepPublic_get_ge_source (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs1 funcs2 : List Lir.Func}
    (hlen1 : funcs1.length = l.sourceCount) (hlen2 : funcs2.length = l.sourceCount)
    (main : Nat) {f : Nat} (hge : l.sourceCount ≤ f) :
    (rawDeepPublicProgram l sites funcs1 main).funcs[f]? =
      (rawDeepPublicProgram l sites funcs2 main).funcs[f]? := by
  by_cases h1 : f < l.staticFreeBase
  · rw [rawDeepPublic_get_runtime l sites hlen1 main hge h1,
      rawDeepPublic_get_runtime l sites hlen2 main hge h1]
    have hlt1 : f < (rawProgram l funcs1 main).funcs.size := by
      simp only [rawProgram, List.size_toArray, List.length_append, List.length_cons,
        List.length_nil, hlen1, wrappers_length, procedures_length, reuseProcs, resetWrappers,
        resetUWrappers, reuseWrappers, reuseUWrappers, List.length_map, List.length_zipIdx]
      simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at h1; omega
    have hlt2 : f < (rawProgram l funcs2 main).funcs.size := by
      simp only [rawProgram, List.size_toArray, List.length_append, List.length_cons,
        List.length_nil, hlen2, wrappers_length, procedures_length, reuseProcs, resetWrappers,
        resetUWrappers, reuseWrappers, reuseUWrappers, List.length_map, List.length_zipIdx]
      simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at h1; omega
    unfold rawPublicProgram
    rw [Array.getElem?_push_lt hlt1, ← Array.getElem?_eq_getElem hlt1,
      Array.getElem?_push_lt hlt2, ← Array.getElem?_eq_getElem hlt2]
    simp only [rawProgram, ← Array.getElem?_toList, List.append_assoc]
    rw [List.getElem?_append_right (by omega), hlen1]
    symm
    rw [List.getElem?_append_right (by omega), hlen2]
  · by_cases h2 : f < l.staticFreeBase + 3 + l.ctors.length
    · have hoff : f - l.staticFreeBase < 3 + l.ctors.length := by omega
      have hfeq : f = l.staticFreeBase + (f - l.staticFreeBase) := by omega
      rw [hfeq, rawDeepPublic_get_staticFree l sites hlen1 main hoff,
        rawDeepPublic_get_staticFree l sites hlen2 main hoff]
    · by_cases h3 : f = l.staticFreeBase + 3 + l.ctors.length
      · subst h3
        rw [rawDeepPublic_get_dropWrapper l sites hlen1 main,
          rawDeepPublic_get_dropWrapper l sites hlen2 main]
      · have hsz1 : (rawDeepPublicProgram l sites funcs1 main).funcs.size =
            l.staticFreeBase + 3 + l.ctors.length + 1 := by
          simp [rawDeepPublicProgram, rawDeepProgram_length l sites hlen1 main]
        have hsz2 : (rawDeepPublicProgram l sites funcs2 main).funcs.size =
            l.staticFreeBase + 3 + l.ctors.length + 1 := by
          simp [rawDeepPublicProgram, rawDeepProgram_length l sites hlen2 main]
        rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by omega)]

theorem source_raw_pruned_deep {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    (lowered : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) :
    Lir.ProgSim (deepStage P sites (rawSource config P pairs) main)
      (deepStage P sites (prunedSource config P pairs) main) (sourcePruneLabels P pairs) where
  main := rfl
  funcs := by
    intro f F hF
    by_cases hf : f < P.base.size
    · rw [deepStage_get_lt P sites (rawSource config P pairs) main hf, Option.some.injEq] at hF
      subst F
      have horig := (source_raw_pruned lowered main).funcs (g := f) (F := rawSource config P pairs f)
        (by rw [sourceStage_get]; simp [hf])
      obtain ⟨G, hG, hsim⟩ := horig
      rw [sourceStage_get] at hG
      simp only [hf, ↓reduceIte, Option.some.injEq] at hG
      subst G
      exact ⟨StaticFree.rewriteFunc (layoutOf P) (sites.getD f {}) (prunedSource config P pairs f),
        deepStage_get_lt P sites (prunedSource config P pairs) main hf,
        funcSim_rewriteFunc hsim⟩
    · have hge : (layoutOf P).sourceCount ≤ f := Nat.le_of_not_lt hf
      have hlen1 : ((List.range P.base.size).map (rawSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      have hlen2 : ((List.range P.base.size).map (prunedSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      refine ⟨F, ?_, ?_⟩
      · rw [deepStage, ← rawDeepPublic_get_ge_source (layoutOf P) sites hlen1 hlen2 main hge]
        exact hF
      · simpa [sourcePruneLabels, hf] using Lir.funcSim_refl F

theorem source_pruned_split_deep {config : Rt.Config} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {funcs : List Lir.Func} {sites : DropDeep.ProgramSites}
    (lowered : Rt.Lower.functions (tablesOf P pairs) (consumed P pairs) (rootsOf config P)
      (List.range P.base.size) = .ok funcs) (main : Nat) :
    Lir.ProgSim (deepStage P sites (prunedSource config P pairs) main)
      (rawDeepPublicProgram (layoutOf P) sites funcs main) (sourceSplitLabels config P pairs) where
  main := rfl
  funcs := by
    have hlenF : funcs.length = (layoutOf P).sourceCount := by
      simpa [layoutOf] using (Rt.Proof.functions_spec lowered).1
    intro f F hF
    by_cases hf : f < P.base.size
    · rw [deepStage_get_lt P sites (prunedSource config P pairs) main hf, Option.some.injEq] at hF
      subst F
      have horig := (source_pruned_split lowered main).funcs (g := f) (F := prunedSource config P pairs f)
        (by rw [sourceStage_get]; simp [hf])
      obtain ⟨G, hG, hsim⟩ := horig
      have hG' : funcs[f]? = some G := by
        rw [public_get] at hG
        have hltF : f < funcs.length := by rw [hlenF]; exact hf
        simpa [hltF] using hG
      refine ⟨StaticFree.rewriteFunc (layoutOf P) (sites.getD f {}) G, ?_, funcSim_rewriteFunc hsim⟩
      rw [rawDeepPublic_get_lt (layoutOf P) sites hlenF main hf, hG']; rfl
    · have hge : (layoutOf P).sourceCount ≤ f := Nat.le_of_not_lt hf
      have hlen1 : ((List.range P.base.size).map (prunedSource config P pairs)).length =
          (layoutOf P).sourceCount := by simp [layoutOf]
      refine ⟨F, ?_, ?_⟩
      · rw [← rawDeepPublic_get_ge_source (layoutOf P) sites hlen1 hlenF main hge]
        exact hF
      · simpa [sourceSplitLabels, hf] using Lir.funcSim_refl F

/-! ## Section 2: Intermediate Deep Public Programs & Pass Commutation -/

def postDecDeepPublicProgram (l : Native.Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  FastDec.install l (InlineWrappers.inlineProgram l
    (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main))))

def postSfDeepPublicProgram (l : Native.Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  StaticFree.inlineProgram l (postDecDeepPublicProgram l sites funcs main)

theorem inlinedDeepPublicProgram_eq_inline (l : Native.Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main : Nat) (hlen : funcs.length = l.sourceCount) :
    inlinedDeepPublicProgram l sites funcs main =
      StaticFree.pruneDeadStaticFree l (Prune.pruneDeadRuntime l
        (postSfDeepPublicProgram l sites funcs main)) := by
  have hrawLen := rawDeepProgram_length l sites hlen main
  have hge : ¬ (rawDeepProgram l sites funcs main).funcs.size < l.sourceCount := by
    rw [hrawLen]; simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega
  have hsrc : l.sourceCount ≤ (Inline.inlineProgram l (rawDeepProgram l sites funcs main)).funcs.size := by
    simp only [Inline.inlineProgram, Array.size_mapIdx, hrawLen,
      Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega
  have hsize : l.init + 4 + 4 * l.ctors.length ≤
      (Inline.inlineProgram l (rawDeepProgram l sites funcs main)).funcs.size := by
    simp only [Inline.inlineProgram, Array.size_mapIdx, hrawLen, Native.Layout.staticFreeBase]; omega
  have hsizePruned : l.init + 4 + 4 * l.ctors.length ≤
      (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepProgram l sites funcs main))).funcs.size := by
    simpa [Prune.pruneUnusedReuse] using hsize
  have hdecLt : l.decProc <
      (InlineWrappers.inlineProgram l
        (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepProgram l sites funcs main)))).funcs.size := by
    rw [InlineWrappers.inlineProgram_funcs_size]
    simp only [Native.Layout.decProc, Native.Layout.init] at hsizePruned ⊢; omega
  have hsrc3 : l.sourceCount ≤
      (FastDec.install l (InlineWrappers.inlineProgram l
        (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepProgram l sites funcs main))))).funcs.size := by
    rw [FastDec.install_funcs_size, InlineWrappers.inlineProgram_funcs_size]
    simp only [Prune.pruneUnusedReuse, Array.size_mapIdx]; exact hsrc
  have hsizeSf : l.init + 4 + 4 * l.ctors.length ≤
      (StaticFree.inlineProgram l (FastDec.install l (InlineWrappers.inlineProgram l
        (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepProgram l sites funcs main)))))).funcs.size := by
    rw [StaticFree.inlineProgram_funcs_size, FastDec.install_funcs_size,
      InlineWrappers.inlineProgram_funcs_size]
    exact hsizePruned
  have hsizeSfFull : l.staticFreeBase + 3 + l.ctors.length ≤
      (Prune.pruneDeadRuntime l (StaticFree.inlineProgram l (FastDec.install l (InlineWrappers.inlineProgram l
        (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepProgram l sites funcs main))))))).funcs.size := by
    simp only [Prune.pruneDeadRuntime, StaticFree.inlineProgram, FastDec.install,
      InlineWrappers.inlineProgram, Prune.pruneUnusedReuse, Inline.inlineProgram,
      Array.size_mapIdx, hrawLen]
    omega
  have hinlPush : Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main) =
      { Inline.inlineProgram l (rawDeepProgram l sites funcs main) with
        funcs := (Inline.inlineProgram l (rawDeepProgram l sites funcs main)).funcs.push (dropWrapper l.decProc) } := by
    simp only [rawDeepPublicProgram, Inline.inlineProgram, Array.mapIdx_push, hge, ↓reduceIte]
  unfold postSfDeepPublicProgram postDecDeepPublicProgram
  rw [hinlPush, Prune.pruneUnusedReuse_push hsrc hsize,
    InlineWrappers.inlineProgram_push hsizePruned, FastDec.install_push _ _ _ hdecLt,
    StaticFree.inlineProgram_push l _ _ hsrc3,
    Prune.pruneDeadRuntime_push hsizeSf,
    StaticFree.pruneDeadStaticFree_push hsizeSfFull]
  rfl

/-! ## Section 3: Runtime & Structural Invariants Across All 6 Passes -/

theorem rawDeepPublicProgram_runtimeFuncs {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    Inline.RuntimeFuncs l (rawDeepPublicProgram l sites funcs main) := by
  have hr := rawPublicProgram_runtimeFuncs hlen main
  have hge := fun {f : Nat} (h1 : l.sourceCount ≤ f) (h2 : f < l.staticFreeBase) =>
    rawDeepPublic_get_runtime l sites hlen main h1 h2
  refine {
    incWrap := by
      rw [hge (by simp [Native.Layout.incWrapper])
        (by simp [Native.Layout.incWrapper, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.incWrap
    decWrap := by
      rw [hge (by simp [Native.Layout.decWrapper])
        (by simp [Native.Layout.decWrapper, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.decWrap
    incProc := by
      rw [hge (by simp [Native.Layout.incProc]; omega)
        (by simp [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.incProc
    decProc := by
      rw [hge (by simp [Native.Layout.decProc, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.decProc
    allocWrap := fun i c hc => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.allocWrapper]; omega)
        (by simp [Native.Layout.allocWrapper, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.allocWrap i c hc
    allocProc := fun i c hc => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.allocProc, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.allocProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)]
      exact hr.allocProc i c hc
    isUniqueProc := by
      rw [hge (by simp [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.isUniqueProc, Native.Layout.staticFreeBase]; omega)]
      exact hr.isUniqueProc
    resetWrap := fun i c cls hc hcls => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.resetWrapper, Native.Layout.init, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.resetWrapper, Native.Layout.staticFreeBase]; omega)]
      exact hr.resetWrap i c cls hc hcls
    resetUWrap := fun i c cls hc hcls => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.resetUWrapper, Native.Layout.init, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.resetUWrapper, Native.Layout.staticFreeBase]; omega)]
      exact hr.resetUWrap i c cls hc hcls
    reuseWrap := fun i c cls hc hcls => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.reuseWrapper, Native.Layout.init, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.reuseWrapper, Native.Layout.staticFreeBase]; omega)]
      exact hr.reuseWrap i c cls hc hcls
    reuseUWrap := fun i c cls hc hcls => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      rw [hge (by simp [Native.Layout.reuseUWrapper, Native.Layout.init, Native.Layout.incProc]; omega)
        (by simp [Native.Layout.reuseUWrapper, Native.Layout.staticFreeBase]; omega)]
      exact hr.reuseUWrap i c cls hc hcls
    sourceBound := by
      simp only [rawDeepPublicProgram, Array.size_push, rawDeepProgram_length l sites hlen main,
        Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega }

private theorem isPrunableReuse_freeDeepProc (l : Native.Layout) :
    Prune.isPrunableReuse l l.freeDeepProc = false := by
  unfold Prune.isPrunableReuse
  rw [decide_eq_false_iff_not]
  simp only [Native.Layout.freeDeepProc, Native.Layout.staticFreeBase,
    Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]
  omega

private theorem noPrunableCalls_freeDeepWrap (l : Native.Layout) :
    Prune.NoPrunableCallsInFunc l (Native.freeDeepWrapperFunc l.freeDeepProc) := by
  intro b hb
  simp only [Native.freeDeepWrapperFunc, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
  obtain ⟨_, rfl, _⟩ := hc
  exact isPrunableReuse_freeDeepProc l

private theorem noPrunableCalls_resetDWrap (l : Native.Layout) (lay : Rt.Rc.CellLayout) (cls : Nat) :
    Prune.NoPrunableCallsInFunc l (Native.mkResetUWrapper l.freeDeepProc lay cls) := by
  intro b hb
  simp only [Native.mkResetUWrapper, List.toList_toArray, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
  rcases hb with (rfl | ⟨j, _, rfl | rfl⟩) | rfl
  · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hc
    rcases hc with ⟨_, _, h1⟩ | (h2 | ⟨_, _, h3⟩)
    · cases h1
    · cases h2
    · cases h3
  · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
  · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
    obtain ⟨_, rfl, _⟩ := hc
    exact isPrunableReuse_freeDeepProc l
  · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩

theorem rawDeepPublicProgram_noRuntimeReuseCalls {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    Prune.NoRuntimeReuseCalls l (rawDeepPublicProgram l sites funcs main) := by
  intro fi F hge hget
  by_cases hlt : fi < l.staticFreeBase
  · rw [rawDeepPublic_get_runtime l sites hlen main hge hlt] at hget
    exact rawPublicProgram_noRuntimeReuseCalls hlen main fi F hge hget
  · by_cases hsf : fi < l.staticFreeBase + 3 + l.ctors.length
    · have hoff : fi - l.staticFreeBase < 3 + l.ctors.length := by omega
      have hfeq : fi = l.staticFreeBase + (fi - l.staticFreeBase) := by omega
      rw [hfeq, rawDeepPublic_get_staticFree l sites hlen main hoff] at hget
      have hmem := List.mem_of_getElem? hget
      simp only [Native.staticFreeProcs, Native.resetDWrappers, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_map] at hmem
      rcases hmem with (rfl | rfl | rfl) | ⟨c, _, rfl⟩
      · exact Prune.noPrunableCalls_of_funcHasNoCalls (by decide)
      · exact noPrunableCalls_freeDeepWrap l
      · exact Prune.noPrunableCalls_of_funcHasNoCalls (by decide)
      · exact noPrunableCalls_resetDWrap l _ _
    · have hsz : (rawDeepPublicProgram l sites funcs main).funcs.size =
          l.staticFreeBase + 3 + l.ctors.length + 1 := by
        simp [rawDeepPublicProgram, rawDeepProgram_length l sites hlen main]
      have hltP := (Array.getElem?_eq_some_iff.mp hget).1
      have hfeq : fi = l.staticFreeBase + 3 + l.ctors.length := by omega
      subst hfeq
      rw [rawDeepPublic_get_dropWrapper l sites hlen main, Option.some.injEq] at hget
      subst hget
      intro b hb
      simp only [dropWrapper, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
      obtain ⟨_, rfl, _⟩ := hc
      unfold Prune.isPrunableReuse
      rw [decide_eq_false_iff_not]
      simp only [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc, Native.Layout.incProc]
      omega

theorem prunedDeepPublicProgram_wrapperRuntime {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    InlineWrappers.WrapperRuntime l
      (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main))) := by
  have hr := rawDeepPublicProgram_runtimeFuncs (sites := sites) hlen main
  refine {
    incProc := by
      have hge : l.sourceCount ≤ l.incProc := by simp [Native.Layout.incProc]; omega
      have hle : l.incProc ≤ l.isUniqueProc := by simp [Native.Layout.isUniqueProc, Native.Layout.init]; omega
      rw [Prune.pruneUnusedReuse_get_le hle, Inline.inlineProgram_get_ge _ _ hge]; exact hr.incProc
    decProc := by
      have hge : l.sourceCount ≤ l.decProc := by simp [Native.Layout.decProc, Native.Layout.incProc]; omega
      have hle : l.decProc ≤ l.isUniqueProc := by simp [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc]; omega
      rw [Prune.pruneUnusedReuse_get_le hle, Inline.inlineProgram_get_ge _ _ hge]; exact hr.decProc
    isUniqueProc := by
      have hge : l.sourceCount ≤ l.isUniqueProc := by simp [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]; omega
      rw [Prune.pruneUnusedReuse_get_le (Nat.le_refl _), Inline.inlineProgram_get_ge _ _ hge]; exact hr.isUniqueProc
    allocProc := fun i c hc => by
      have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
      have hge : l.sourceCount ≤ l.allocProc i := by simp [Native.Layout.allocProc, Native.Layout.incProc]; omega
      have hle : l.allocProc i ≤ l.isUniqueProc := by simp [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.allocProc]; omega
      rw [Prune.pruneUnusedReuse_get_le hle, Inline.inlineProgram_get_ge _ _ hge]; exact hr.allocProc i c hc }

theorem preDecDeepPublicProgram_decProc {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    (InlineWrappers.inlineProgram l
      (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main)))).funcs[l.decProc]? =
      some Rt.Rc.Gen.dec := by
  have hle : l.decProc ≤ l.isUniqueProc := by
    simp [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc]; omega
  rw [InlineWrappers.inlineProgram_get_le hle]
  exact (prunedDeepPublicProgram_wrapperRuntime hlen main).decProc

private theorem postDecDeep_get_ge_staticFree {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (main : Nat) {f : Nat} (hge : l.staticFreeBase ≤ f) :
    (postDecDeepPublicProgram l sites funcs main).funcs[f]? =
      (rawDeepPublicProgram l sites funcs main).funcs[f]? := by
  have hneDec : f ≠ l.decProc := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.decProc, Native.Layout.init,
      Native.Layout.incProc] at hge ⊢; omega
  have hnp : Prune.isPrunableReuse l f = false := by
    unfold Prune.isPrunableReuse
    rw [decide_eq_false_iff_not]
    simp only [Native.Layout.isUniqueProc, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc] at hge ⊢
    omega
  have hsrc : l.sourceCount ≤ f := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hge; omega
  rw [postDecDeepPublicProgram, FastDec.install_get_ne _ _ hneDec,
    InlineWrappers.inlineProgram_get_not_prunable hnp,
    Prune.pruneUnusedReuse_get_not_prunable hnp,
    Inline.inlineProgram_get_ge _ _ hsrc]

theorem postDecDeepPublicProgram_staticFreeRuntime {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    StaticFree.StaticFreeRuntime l (postDecDeepPublicProgram l sites funcs main) where
  freeDeepProc := by
    rw [postDecDeep_get_ge_staticFree main (by simp [Native.Layout.freeDeepProc])]
    have h := rawDeepPublic_get_staticFree l sites hlen main (off := 0) (by omega)
    simpa [Native.Layout.freeDeepProc, Native.staticFreeProcs] using h
  freeDeepWrap := by
    rw [postDecDeep_get_ge_staticFree main (by simp [Native.Layout.freeDeepWrapper])]
    have h := rawDeepPublic_get_staticFree l sites hlen main (off := 1) (by omega)
    simpa [Native.Layout.freeDeepWrapper, Native.staticFreeProcs] using h
  freeLeafProc := by
    rw [postDecDeep_get_ge_staticFree main (by simp [Native.Layout.freeLeafProc])]
    have h := rawDeepPublic_get_staticFree l sites hlen main (off := 2) (by omega)
    simpa [Native.Layout.freeLeafProc, Native.staticFreeProcs] using h
  resetDWrap := fun i c cls hc hcls => by
    have hi : i < l.ctors.length := (List.getElem?_eq_some_iff.mp hc).1
    rw [postDecDeep_get_ge_staticFree main (by simp [Native.Layout.resetDWrapper]; omega)]
    rw [show l.resetDWrapper i = l.staticFreeBase + (3 + i) by simp [Native.Layout.resetDWrapper]; omega]
    rw [rawDeepPublic_get_staticFree l sites hlen main (off := 3 + i) (by omega)]
    rw [show 3 + i = i + 3 by omega]
    simp [Native.staticFreeProcs, Native.resetDWrappers, List.getElem?_map, hc, hcls]

private theorem noDeadRuntimeCalls_freeDeepWrap (l : Native.Layout) :
    Prune.NoDeadRuntimeCallsInFunc l (Native.freeDeepWrapperFunc l.freeDeepProc) := by
  intro b hb
  simp only [Native.freeDeepWrapperFunc, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
  obtain ⟨_, rfl, _⟩ := hc
  apply Prune.isPrunableDeadRuntime_of_gt_isUnique
  simp only [Native.Layout.freeDeepProc, Native.Layout.staticFreeBase, Native.Layout.isUniqueProc]; omega

private theorem noDeadRuntimeCalls_resetDWrap (l : Native.Layout) (lay : Rt.Rc.CellLayout) (cls : Nat) :
    Prune.NoDeadRuntimeCallsInFunc l (Native.mkResetUWrapper l.freeDeepProc lay cls) := by
  intro b hb
  simp only [Native.mkResetUWrapper, List.toList_toArray, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
  rcases hb with (rfl | ⟨j, _, rfl | rfl⟩) | rfl
  · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hc
    rcases hc with ⟨_, _, h1⟩ | (h2 | ⟨_, _, h3⟩)
    · cases h1
    · cases h2
    · cases h3
  · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
  · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
    obtain ⟨_, rfl, _⟩ := hc
    apply Prune.isPrunableDeadRuntime_of_gt_isUnique
    simp only [Native.Layout.freeDeepProc, Native.Layout.staticFreeBase, Native.Layout.isUniqueProc]; omega
  · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩

theorem postSfDeepPublicProgram_noDeadRuntimeCalls {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    Prune.NoDeadRuntimeCalls l (postSfDeepPublicProgram l sites funcs main) := by
  intro fi F hge hnotReuse hget
  have hsrc : l.sourceCount ≤ fi := by simp only [Native.Layout.incProc] at hge; omega
  rw [postSfDeepPublicProgram, StaticFree.inlineProgram_get_ge l _ hsrc] at hget
  by_cases hdec : fi = l.decProc
  · subst hdec
    have hfd : (postDecDeepPublicProgram l sites funcs main).funcs[l.decProc]? = some FastDec.fastDec :=
      FastDec.install_get_dec l _ (preDecDeepPublicProgram_decProc hlen main)
    rw [hfd, Option.some.injEq] at hget; subst hget
    exact Prune.noDeadRuntimeCalls_of_funcHasNoCalls (by decide)
  · have hnp : Prune.isPrunableReuse l fi = false := by
      simp only [Prune.isPrunableReuse, decide_eq_false_iff_not]; exact hnotReuse
    have hraw : (rawDeepPublicProgram l sites funcs main).funcs[fi]? = some F := by
      rw [postDecDeepPublicProgram, FastDec.install_get_ne _ _ hdec,
        InlineWrappers.inlineProgram_get_not_prunable hnp,
        Prune.pruneUnusedReuse_get_not_prunable hnp,
        Inline.inlineProgram_get_ge _ _ hsrc] at hget
      exact hget
    by_cases hlt : fi < l.staticFreeBase
    · rw [rawDeepPublic_get_runtime l sites hlen main hsrc hlt] at hraw
      have hpost : (postDecPublicProgram l funcs main).funcs[fi]? = some F := by
        rw [postDecPublicProgram, FastDec.install_get_ne _ _ hdec,
          InlineWrappers.inlineProgram_get_not_prunable hnp,
          Prune.pruneUnusedReuse_get_not_prunable hnp,
          Inline.inlineProgram_get_ge _ _ hsrc]
        exact hraw
      exact postDecPublicProgram_noDeadRuntimeCalls hlen main fi F hge hnotReuse hpost
    · by_cases hsf : fi < l.staticFreeBase + 3 + l.ctors.length
      · have hoff : fi - l.staticFreeBase < 3 + l.ctors.length := by omega
        have hfeq : fi = l.staticFreeBase + (fi - l.staticFreeBase) := by omega
        rw [hfeq, rawDeepPublic_get_staticFree l sites hlen main hoff] at hraw
        have hmem := List.mem_of_getElem? hraw
        simp only [Native.staticFreeProcs, Native.resetDWrappers, List.mem_append, List.mem_cons,
          List.not_mem_nil, or_false, List.mem_map] at hmem
        rcases hmem with (rfl | rfl | rfl) | ⟨c, _, rfl⟩
        · exact Prune.noDeadRuntimeCalls_of_funcHasNoCalls (by decide)
        · exact noDeadRuntimeCalls_freeDeepWrap l
        · exact Prune.noDeadRuntimeCalls_of_funcHasNoCalls (by decide)
        · exact noDeadRuntimeCalls_resetDWrap l _ _
      · have hsz : (rawDeepPublicProgram l sites funcs main).funcs.size =
            l.staticFreeBase + 3 + l.ctors.length + 1 := by
          simp [rawDeepPublicProgram, rawDeepProgram_length l sites hlen main]
        have hltP := (Array.getElem?_eq_some_iff.mp hraw).1
        have hfeq : fi = l.staticFreeBase + 3 + l.ctors.length := by omega
        subst hfeq
        rw [rawDeepPublic_get_dropWrapper l sites hlen main, Option.some.injEq] at hraw
        subst hraw
        intro b hb
        simp only [dropWrapper, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb
        refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
        obtain ⟨_, rfl, _⟩ := hc
        exact Prune.isPrunableDeadRuntime_decProc l

theorem postSfDeepPublicProgram_noWrapperToWrapperCalls {l : Native.Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) :
    Prune.NoWrapperToWrapperCalls l (postSfDeepPublicProgram l sites funcs main) := by
  intro fi F hlo hhi hget
  rw [postSfDeepPublicProgram, StaticFree.inlineProgram_get_ge l _ hlo] at hget
  have hneDec : fi ≠ l.decProc := by simp only [Native.Layout.decProc]; omega
  have hle : fi ≤ l.isUniqueProc := by simp only [Native.Layout.isUniqueProc, Native.Layout.init]; omega
  have hltSf : fi < l.staticFreeBase := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hhi ⊢; omega
  have hraw : (rawPublicProgram l funcs main).funcs[fi]? = some F := by
    rw [postDecDeepPublicProgram, FastDec.install_get_ne _ _ hneDec,
      InlineWrappers.inlineProgram_get_le hle,
      Prune.pruneUnusedReuse_get_le hle,
      Inline.inlineProgram_get_ge _ _ hlo,
      rawDeepPublic_get_runtime l sites hlen main hlo hltSf] at hget
    exact hget
  have hpost : (postDecPublicProgram l funcs main).funcs[fi]? = some F := by
    rw [postDecPublicProgram, FastDec.install_get_ne _ _ hneDec,
      InlineWrappers.inlineProgram_get_le hle,
      Prune.pruneUnusedReuse_get_le hle,
      Inline.inlineProgram_get_ge _ _ hlo]
    exact hraw
  exact postDecPublicProgram_noWrapperToWrapperCalls hlen main fi F hlo hhi hpost

theorem postSfDeepPublicProgram_deadRuntimeSizeBound {l : Native.Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount)
    (hok : l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true) (main : Nat) :
    Prune.DeadRuntimeSizeBound l (postSfDeepPublicProgram l sites funcs main) := by
  intro fi F hpr hget
  have hpr' := hpr
  simp only [Prune.isPrunableDeadRuntime, decide_eq_true_eq] at hpr'
  have hge : l.sourceCount ≤ fi := by
    simp only [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc,
      Native.Layout.incProc] at hpr' ⊢; omega
  have hle : fi ≤ l.isUniqueProc := by
    simp only [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc,
      Native.Layout.incProc] at hpr' ⊢; omega
  have hneDec : fi ≠ l.decProc := by
    simp only [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc,
      Native.Layout.incProc] at hpr' ⊢; omega
  have hltSf : fi < l.staticFreeBase := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.isUniqueProc] at hle ⊢; omega
  rw [postSfDeepPublicProgram, StaticFree.inlineProgram_get_ge l _ hge,
    postDecDeepPublicProgram, FastDec.install_get_ne _ _ hneDec,
    InlineWrappers.inlineProgram_get_le hle,
    Prune.pruneUnusedReuse_get_le hle,
    Inline.inlineProgram_get_ge _ _ hge,
    rawDeepPublic_get_runtime l sites hlen main hge hltSf] at hget
  have hpost : (postDecPublicProgram l funcs main).funcs[fi]? = some F := by
    rw [postDecPublicProgram, FastDec.install_get_ne _ _ hneDec,
      InlineWrappers.inlineProgram_get_le hle,
      Prune.pruneUnusedReuse_get_le hle,
      Inline.inlineProgram_get_ge _ _ hge]
    exact hget
  exact postDecPublicProgram_deadRuntimeSizeBound hlen hok main fi F hpr hpost

private theorem mkResetUWrapper_size_le (callee : Nat) (lay : Rt.Rc.CellLayout) (cls : Nat) :
    (Native.mkResetUWrapper callee lay cls).size = 5 * lay.nobj + 3 := by
  have hloop : ∀ (xs : List Nat),
      ((xs.flatMap fun j => [
        ({ term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
             ⟨1 + 2 * j + 2, []⟩ ⟨1 + 2 * j + 1, []⟩ } : Lir.Block),
        ({ body := #[.call [] callee [.v (2 + j)]],
           term := .jump ⟨1 + 2 * j + 2, []⟩ } : Lir.Block)
      ]).map Lir.Block.size).sum = 3 * xs.length := by
    intro xs; induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Lir.Block.size, List.size_toArray, List.length_cons,
        List.length_nil, ih]
      omega
  rw [Inline.func_size_eq_sum]
  unfold Native.mkResetUWrapper
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, hloop, List.length_range, Lir.Block.size, List.size_toArray,
    List.length_append, List.length_cons, List.length_nil, List.length_map]
  omega

theorem postSfDeepPublicProgram_staticFreeSizeBound {l : Native.Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount)
    (hok : l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true) (main : Nat) :
    StaticFree.StaticFreeSizeBound l (postSfDeepPublicProgram l sites funcs main) := by
  intro fi F hpr hget
  simp only [StaticFree.isPrunableStaticFree, decide_eq_true_eq] at hpr
  have hsrc : l.sourceCount ≤ fi := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hpr; omega
  rw [postSfDeepPublicProgram, StaticFree.inlineProgram_get_ge l _ hsrc,
    postDecDeep_get_ge_staticFree main hpr.1] at hget
  have hoff : fi - l.staticFreeBase < 3 + l.ctors.length := by omega
  have hfeq : fi = l.staticFreeBase + (fi - l.staticFreeBase) := by omega
  rw [hfeq, rawDeepPublic_get_staticFree l sites hlen main hoff] at hget
  have hmem := List.mem_of_getElem? hget
  simp only [Native.staticFreeProcs, Native.resetDWrappers, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hmem
  rcases hmem with (rfl | rfl | rfl) | ⟨c, hcMem, rfl⟩
  · decide
  · simp [Native.freeDeepWrapperFunc, Native.decrementWrapper, Lir.Func.size, Lir.Block.size]
  · decide
  · have hcOk := List.all_eq_true.mp hok c hcMem
    simp only [Rt.Rc.CellLayout.ok, Rt.Rc.CellLayout.ofFields, Bool.and_eq_true] at hcOk
    have har : c.arity ≤ Rt.maxFields := of_decide_eq_true hcOk.1.1.2
    have hmf : Rt.maxFields = 254 := rfl
    rw [mkResetUWrapper_size_le]
    simp only [Rt.Rc.CellLayout.ofFields]
    omega

private theorem isPrunableStaticFree_of_lt (l : Native.Layout) {g : Nat} (hlt : g < l.staticFreeBase) :
    StaticFree.isPrunableStaticFree l g = false := by
  simp only [StaticFree.isPrunableStaticFree, decide_eq_false_iff_not]; omega

private theorem noStaticFreeCalls_expandBlocks (l : Native.Layout) (rel : Lir.Label → Lir.Label) :
    ∀ (bs : List Lir.Block) (cur nextTmp : Nat),
      (∀ b ∈ bs,
        (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → StaticFree.isPrunableStaticFree l g = false) ∧
        (∀ g as, b.term = .tail g as → StaticFree.isPrunableStaticFree l g = false)) →
      ∀ b ∈ InlineWrappers.expandBlocks l rel bs cur nextTmp,
        (∀ rs g as, Lir.Stmt.call rs g as ∈ b.body.toList → StaticFree.isPrunableStaticFree l g = false) ∧
        (∀ g as, b.term = .tail g as → StaticFree.isPrunableStaticFree l g = false)
  | [], _, _, _, _, hmem => by cases hmem
  | b :: bs, cur, nextTmp, hall, b', hmem => by
    simp only [InlineWrappers.expandBlocks, List.mem_append] at hmem
    rcases hmem with hhead | htail
    · have hb := hall b (List.mem_cons_self ..)
      have htermPres : ∀ g as, Inline.relabelTerm rel b.term = .tail g as →
          StaticFree.isPrunableStaticFree l g = false := fun g as ht => by
        cases hbt : b.term with
        | tail g' as' =>
          rw [hbt] at ht
          simp only [Inline.relabelTerm, Lir.Term.tail.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact hb.2 g' as' hbt
        | jump _ | br _ _ _ _ _ _ | brOvf _ _ _ _ _ _ | ret _ | fail _ | trap =>
          rw [hbt] at ht
          simp [Inline.relabelTerm] at ht
      unfold InlineWrappers.expandBlock at hhead
      cases hfind : InlineWrappers.findUniqueSite l b.body.toList with
      | none =>
        rw [hfind] at hhead
        simp only [List.mem_singleton] at hhead; subst hhead
        exact ⟨hb.1, htermPres⟩
      | some triple =>
        rcases triple with ⟨pre, site, post⟩
        obtain ⟨s0, hsplit, _⟩ := InlineWrappers.findUniqueSite_spec hfind
        have hsubPre : ∀ s ∈ pre, s ∈ b.body.toList := fun s hs => by
          rw [hsplit]; exact List.mem_append_left _ hs
        have hsubPost : ∀ s ∈ post, s ∈ b.body.toList := fun s hs => by
          rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hs)
        rw [hfind] at hhead
        cases site with
        | inc x =>
          simp only [InlineWrappers.expandSite, List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPre _ hc), fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPost _ hc), htermPres⟩
        | isUnique dst x =>
          simp only [InlineWrappers.expandSite, List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl | rfl | rfl
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPre _ hc), fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPost _ hc), htermPres⟩
        | dec x =>
          simp only [InlineWrappers.expandSite, List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPre _ hc), fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
            obtain ⟨_, rfl, _⟩ := hc
            exact isPrunableStaticFree_of_lt l (by
              simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun rs g as hc => hb.1 rs g as (hsubPost _ hc), htermPres⟩
        | alloc dst idx lay cls =>
          simp only [InlineWrappers.expandSite, List.mem_cons, List.not_mem_nil, or_false] at hhead
          rcases hhead with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
            simp only [List.mem_append, List.mem_singleton] at hc
            rcases hc with h1 | h2
            · exact hb.1 rs g as (hsubPre _ h1)
            · cases h2
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
          · refine ⟨fun rs g as hc => ?_, htermPres⟩
            simp only [List.mem_cons] at hc
            rcases hc with h1 | h2
            · cases h1
            · exact hb.1 rs g as (hsubPost _ h2)
    · exact noStaticFreeCalls_expandBlocks l rel bs _ _ (fun b hb => hall b (List.mem_cons_of_mem _ hb)) b' htail

private theorem noStaticFreeCalls_inlineWrappers (l : Native.Layout) {F : Lir.Func}
    (h : StaticFree.NoStaticFreeCallsInFunc l F) :
    StaticFree.NoStaticFreeCallsInFunc l (InlineWrappers.inlineFunc l F) := by
  intro b hb
  exact noStaticFreeCalls_expandBlocks l _ F.blocks.toList 0 _ h b (by simpa [InlineWrappers.inlineFunc] using hb)

private theorem noStaticFreeCalls_of_rawRuntime {l : Native.Layout} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) {fi : Nat} {F : Lir.Func}
    (hge : l.sourceCount ≤ fi) (hlt : fi < l.staticFreeBase)
    (hget : (rawPublicProgram l funcs main).funcs[fi]? = some F) :
    StaticFree.NoStaticFreeCallsInFunc l F := by
  have hltRaw : fi < (rawProgram l funcs main).funcs.size := by
    simp only [rawProgram, List.size_toArray, List.length_append, List.length_cons, List.length_nil,
      hlen, wrappers_length, procedures_length, reuseProcs, resetWrappers, resetUWrappers,
      reuseWrappers, reuseUWrappers, List.length_map, List.length_zipIdx]
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hlt; omega
  rw [rawPublicProgram, Array.getElem?_push_lt hltRaw, ← Array.getElem?_eq_getElem hltRaw,
    ← Array.getElem?_toList] at hget
  simp only [rawProgram, List.append_assoc] at hget
  rw [List.getElem?_append_right (by omega)] at hget
  have hmem := List.mem_of_getElem? hget
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hw | hp | (rfl | rfl | rfl) | hre
  · simp only [wrappers, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hw
    rcases hw with (rfl | rfl) | ⟨⟨c, i⟩, hci, rfl⟩
    · intro b hb; simp only [Native.incrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
      refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
      obtain ⟨_, rfl, _⟩ := hc
      exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
    · intro b hb; simp only [Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
      refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
      obtain ⟨_, rfl, _⟩ := hc
      exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
    · have hi : i < l.ctors.length := by have := List.mem_zipIdx hci; omega
      intro b hb; simp only [Native.allocationWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
      refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with h1 | ⟨_, _, h2⟩
      · cases h1; exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.allocProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
      · cases h2
  · simp only [procedures, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hp
    rcases hp with (rfl | rfl) | ⟨c, _, rfl⟩
    · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
    · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
    · unfold Rt.Rc.Gen.alloc
      cases (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? with
      | none => dsimp only; exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
      | some cls =>
        dsimp only; split
        · intro b hb; simp only [Rt.Rc.Gen.allocFunc, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
        · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
  · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
  · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
  · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
  · simp only [reuseProcs, resetWrappers, resetUWrappers, reuseWrappers, reuseUWrappers,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hre
    rcases hre with (((rfl | ⟨c, _, rfl⟩) | ⟨c, _, rfl⟩) | ⟨⟨c, i⟩, hci, rfl⟩) | ⟨c, _, rfl⟩
    · exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
    · intro b hb
      simp only [Native.mkResetWrapper, List.toList_toArray, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
      rcases hb with ((((rfl | rfl) | ⟨j, _, rfl | rfl⟩) | rfl) | ⟨j, _, rfl | rfl⟩) | rfl
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
        obtain ⟨_, rfl, _⟩ := hc
        exact isPrunableStaticFree_of_lt l (by simp only [Native.Layout.isUniqueProc, Native.Layout.staticFreeBase]; omega)
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hc
        rcases hc with ⟨_, _, h1⟩ | (h2 | ⟨_, _, h3⟩)
        · cases h1
        · cases h2
        · cases h3
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
        obtain ⟨_, rfl, _⟩ := hc
        exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with h1 | h2
        · cases h1
        · cases h2
          exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
        obtain ⟨_, rfl, _⟩ := hc
        exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
    · intro b hb
      simp only [Native.mkResetUWrapper, List.toList_toArray, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
      rcases hb with (rfl | ⟨j, _, rfl | rfl⟩) | rfl
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hc
        rcases hc with ⟨_, _, h1⟩ | (h2 | ⟨_, _, h3⟩)
        · cases h1
        · cases h2
        · cases h3
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
        obtain ⟨_, rfl, _⟩ := hc
        exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
    · have hi : i < l.ctors.length := by have := List.mem_zipIdx hci; omega
      intro b hb
      simp only [Native.mkReuseWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact ⟨fun _ _ _ hc => by simp at hc, fun _ _ ht => by cases ht⟩
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.mem_map] at hc
        rcases hc with h1 | ⟨_, _, h2⟩
        · cases h1
        · cases h2
      · refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.mem_map] at hc
        rcases hc with h1 | ⟨_, _, h2⟩
        · cases h1; exact isPrunableStaticFree_of_lt l (by simp [Native.Layout.allocProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
        · cases h2
    · intro b hb
      simp only [Native.mkReuseUWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
      simp only [List.mem_cons, List.mem_map] at hc
      rcases hc with h1 | ⟨_, _, h2⟩
      · cases h1
      · cases h2

theorem postPruneRuntime_noStaticFreeCalls {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    StaticFree.NoStaticFreeCalls l (Prune.pruneDeadRuntime l (postSfDeepPublicProgram l sites funcs main)) := by
  intro fi F hge hneW hnotR hget
  simp only [Prune.pruneDeadRuntime, Array.getElem?_mapIdx] at hget
  cases h5 : (postSfDeepPublicProgram l sites funcs main).funcs[fi]? with
  | none => simp [h5] at hget
  | some F5 =>
    simp only [h5, Option.map_some, Option.some.injEq] at hget
    split at hget
    · subst F
      exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by simp [Prune.funcHasNoCalls, Prune.pruneStub, Prune.termNotTail])
    · subst F
      rw [postSfDeepPublicProgram, StaticFree.inlineProgram_get_ge l _ hge] at h5
      by_cases hlt : fi < l.staticFreeBase
      · by_cases hdec : fi = l.decProc
        · subst hdec
          have hfd := FastDec.install_get_dec l _ (preDecDeepPublicProgram_decProc (sites := sites) hlen main)
          rw [postDecDeepPublicProgram, hfd, Option.some.injEq] at h5; subst h5
          exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
        · rw [postDecDeepPublicProgram, FastDec.install_get_ne _ _ hdec] at h5
          simp only [InlineWrappers.inlineProgram, Array.getElem?_mapIdx] at h5
          cases h1 : (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main))).funcs[fi]? with
          | none => simp [h1] at h5
          | some F1 =>
            simp only [h1, Option.map_some, Option.some.injEq] at h5
            have hF1 : StaticFree.NoStaticFreeCallsInFunc l F1 := by
              simp only [Prune.pruneUnusedReuse, Array.getElem?_mapIdx] at h1
              cases h0 : (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs main)).funcs[fi]? with
              | none => simp [h0] at h1
              | some F0 =>
                simp only [h0, Option.map_some, Option.some.injEq] at h1
                split at h1
                · subst F1
                  exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls
                    (by simp [Prune.funcHasNoCalls, Prune.pruneStub, Prune.termNotTail])
                · subst F1
                  rw [Inline.inlineProgram_get_ge _ _ hge,
                    rawDeepPublic_get_runtime l sites hlen main hge hlt] at h0
                  exact noStaticFreeCalls_of_rawRuntime hlen main hge hlt h0
            split at h5
            · subst F5; exact noStaticFreeCalls_inlineWrappers l hF1
            · subst F5; exact hF1
      · have hgeSf : l.staticFreeBase ≤ fi := Nat.le_of_not_lt hlt
        rw [postDecDeep_get_ge_staticFree main hgeSf] at h5
        by_cases hsf : fi < l.staticFreeBase + 3 + l.ctors.length
        · have hcase : fi = l.freeDeepProc ∨ fi = l.freeLeafProc := by
            simp only [Native.Layout.freeDeepProc, Native.Layout.freeDeepWrapper,
              Native.Layout.freeLeafProc, Native.Layout.resetDWrapper] at hneW hnotR ⊢
            omega
          rcases hcase with rfl | rfl
          · have h := rawDeepPublic_get_staticFree l sites hlen main (off := 0) (by omega)
            simp only [Nat.add_zero, Native.staticFreeProcs] at h
            change (rawDeepPublicProgram l sites funcs main).funcs[l.staticFreeBase]? = some F5 at h5
            rw [h] at h5; simp at h5; subst h5
            exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
          · have h := rawDeepPublic_get_staticFree l sites hlen main (off := 2) (by omega)
            change (rawDeepPublicProgram l sites funcs main).funcs[l.staticFreeBase + 2]? = some F5 at h5
            rw [h] at h5; simp [Native.staticFreeProcs] at h5; subst h5
            exact StaticFree.noStaticFreeCalls_of_funcHasNoCalls (by decide)
        · have hsz : (rawDeepPublicProgram l sites funcs main).funcs.size =
              l.staticFreeBase + 3 + l.ctors.length + 1 := by
            simp [rawDeepPublicProgram, rawDeepProgram_length l sites hlen main]
          have hltP := (Array.getElem?_eq_some_iff.mp h5).1
          have hfeq : fi = l.staticFreeBase + 3 + l.ctors.length := by omega
          subst hfeq
          rw [rawDeepPublic_get_dropWrapper l sites hlen main, Option.some.injEq] at h5
          subst h5
          intro b hb
          simp only [dropWrapper, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb
          subst hb
          refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
          obtain ⟨_, rfl, _⟩ := hc
          exact isPrunableStaticFree_of_lt l (by
            simp [Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)

theorem postPruneRuntime_staticFreeWrappersOnlyCallFreeDeep {l : Native.Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) :
    StaticFree.StaticFreeWrappersOnlyCallFreeDeep l
      (Prune.pruneDeadRuntime l (postSfDeepPublicProgram l sites funcs main)) := by
  intro fi F hfi hget
  have hgt : l.isUniqueProc < fi := by
    rcases hfi with rfl | ⟨h1, _⟩
    · simp only [Native.Layout.freeDeepWrapper, Native.Layout.staticFreeBase, Native.Layout.isUniqueProc]; omega
    · simp only [Native.Layout.resetDWrapper, Native.Layout.staticFreeBase, Native.Layout.isUniqueProc] at h1 ⊢; omega
  have hgeSf : l.staticFreeBase ≤ fi := by
    rcases hfi with rfl | ⟨h1, _⟩
    · simp [Native.Layout.freeDeepWrapper]
    · simp only [Native.Layout.resetDWrapper] at h1; omega
  have hsrc : l.sourceCount ≤ fi := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hgeSf; omega
  have hnd : Prune.isPrunableDeadRuntime l fi = false := Prune.isPrunableDeadRuntime_of_gt_isUnique hgt
  rw [Prune.pruneDeadRuntime_get_not_prunable hnd, postSfDeepPublicProgram,
    StaticFree.inlineProgram_get_ge l _ hsrc, postDecDeep_get_ge_staticFree main hgeSf] at hget
  rcases hfi with rfl | ⟨hlo, hhi⟩
  · have h := rawDeepPublic_get_staticFree l sites hlen main (off := 1) (by omega)
    change (rawDeepPublicProgram l sites funcs main).funcs[l.staticFreeBase + 1]? = some F at hget
    rw [h] at hget; simp [Native.staticFreeProcs] at hget; subst hget
    intro b hb
    simp only [Native.freeDeepWrapperFunc, Native.decrementWrapper, List.mem_cons, List.not_mem_nil, or_false] at hb; subst hb
    refine ⟨fun rs g as hc => ?_, fun _ _ ht => by cases ht⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc
    exact hc.2.1
  · have hoff : fi - l.staticFreeBase < 3 + l.ctors.length := by
      simp only [Native.Layout.resetDWrapper] at hlo hhi; omega
    have hci : fi - l.staticFreeBase = (fi - l.resetDWrapper 0) + 3 := by
      simp only [Native.Layout.resetDWrapper] at hlo hhi ⊢; omega
    have hfeq : fi = l.staticFreeBase + (fi - l.staticFreeBase) := by omega
    rw [hfeq, rawDeepPublic_get_staticFree l sites hlen main hoff, hci] at hget
    simp only [Native.staticFreeProcs, Native.resetDWrappers] at hget
    cases hc : l.ctors[fi - l.resetDWrapper 0]? with
    | none => simp [hc] at hget
    | some c =>
      simp [hc] at hget; subst hget
      intro b hb
      simp only [Native.mkResetUWrapper, List.toList_toArray, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hb
      rcases hb with (rfl | ⟨j, _, rfl | rfl⟩) | rfl
      · refine ⟨fun rs g as hc' => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_append, List.mem_cons, List.mem_map] at hc'
        rcases hc' with ⟨_, _, h1⟩ | (h2 | ⟨_, _, h3⟩)
        · cases h1
        · cases h2
        · cases h3
      · exact ⟨fun _ _ _ hc' => by simp at hc', fun _ _ ht => by cases ht⟩
      · refine ⟨fun rs g as hc' => ?_, fun _ _ ht => by cases ht⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Lir.Stmt.call.injEq] at hc'
        exact hc'.2.1
      · exact ⟨fun _ _ _ hc' => by simp at hc', fun _ _ ht => by cases ht⟩

/-! ## Section 4: Composed 4-Pass + 2-Prune Simulation `sim_rawDeep_to_inlinedDeep` -/

private theorem sfInline_main_upd (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    StaticFree.inlineProgram l { p with main := m } = { StaticFree.inlineProgram l p with main := m } := rfl

private theorem sfPrune_main_upd (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    StaticFree.pruneDeadStaticFree l { p with main := m } = { StaticFree.pruneDeadStaticFree l p with main := m } := rfl

private theorem inline_main_upd_d (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    Inline.inlineProgram l { p with main := m } = { Inline.inlineProgram l p with main := m } := rfl

private theorem pruneReuse_main_upd_d (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    Prune.pruneUnusedReuse l { p with main := m } = { Prune.pruneUnusedReuse l p with main := m } := rfl

private theorem inlineWrap_main_upd_d (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    InlineWrappers.inlineProgram l { p with main := m } = { InlineWrappers.inlineProgram l p with main := m } := rfl

private theorem fastDec_main_upd_d (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    FastDec.install l { p with main := m } = { FastDec.install l p with main := m } := rfl

private theorem pruneDead_main_upd_d (l : Native.Layout) (p : Lir.Program) (m : Nat) :
    Prune.pruneDeadRuntime l { p with main := m } = { Prune.pruneDeadRuntime l p with main := m } := rfl

/-- Composed 4-pass + 2-prune simulation from `rawDeepPublicProgram` to `inlinedDeepPublicProgram`
(`Inline` + `Prune` → `InlineWrappers` → `FastDec` → `StaticFree.inlineProgram` → `pruneDeadRuntime` →
`pruneDeadStaticFree`), indexed by `Inline.inlineClock splitProg`. -/
theorem sim_rawDeep_to_inlinedDeep {l : Native.Layout} {sites : DropDeep.ProgramSites}
    {funcs : List Lir.Func} {main target : Nat}
    (hlen : funcs.length = l.sourceCount)
    (hok : l.ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true)
    (htarget : target < l.sourceCount)
    {splitProg : Lir.Program}
    (hsplit : splitProg = (inlinedDeepPublicProgram l sites funcs main).splitCriticalEdges)
    (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word) :
    Sem.Sim Eq (Inline.inlineClock splitProg)
      (fun clock => Lir.eval (rawDeepPublicProgram l sites funcs target) clock words memory context)
      (fun clock => Lir.eval (inlinedDeepPublicProgram l sites funcs target) clock words memory context) := by
  have hr := rawDeepPublicProgram_runtimeFuncs (sites := sites) hlen target
  have hno := rawDeepPublicProgram_noRuntimeReuseCalls (sites := sites) hlen target
  have hwr := prunedDeepPublicProgram_wrapperRuntime (sites := sites) hlen target
  have hdec := preDecDeepPublicProgram_decProc (sites := sites) hlen target
  have hsfr := postDecDeepPublicProgram_staticFreeRuntime (sites := sites) hlen target
  have hnoDead := postSfDeepPublicProgram_noDeadRuntimeCalls (sites := sites) hlen target
  have hww := postSfDeepPublicProgram_noWrapperToWrapperCalls (sites := sites) hlen target
  have hszDead := postSfDeepPublicProgram_deadRuntimeSizeBound (sites := sites) hlen hok target
  have hszSf := postSfDeepPublicProgram_staticFreeSizeBound (sites := sites) hlen hok target
  have hnoSf := postPruneRuntime_noStaticFreeCalls (sites := sites) hlen target
  have hsfW := postPruneRuntime_staticFreeWrappersOnlyCallFreeDeep (sites := sites) hlen target
  have inlEq := inlinedDeepPublicProgram_eq_inline l sites funcs target hlen
  have hnp : Prune.isPrunableReuse l (rawDeepPublicProgram l sites funcs target).main = false := by
    dsimp only [Prune.isPrunableReuse, rawDeepPublicProgram, rawDeepProgram, rawDeepBaseProgram,
      StaticFree.rewriteProgram, Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]
    exact decide_eq_false fun ⟨h1, _⟩ =>
      Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt htarget) (by omega)) h1
  have hmainSf : (postSfDeepPublicProgram l sites funcs target).main = target := rfl
  have hliveDead : Prune.LiveRuntimeFn l (postSfDeepPublicProgram l sites funcs target)
      (postSfDeepPublicProgram l sites funcs target).main := by
    rw [hmainSf]
    apply Prune.liveRuntimeFn_of_not_prunable
    unfold Prune.isPrunableDeadRuntime
    rw [decide_eq_false_iff_not]
    simp only [Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.decProc, Native.Layout.incProc]
    intro h; rcases h with ⟨h1, _⟩ | h1 | ⟨h1, _⟩ | h1 <;> omega
  have hliveSf : StaticFree.LiveStaticFreeFn l
      (Prune.pruneDeadRuntime l (postSfDeepPublicProgram l sites funcs target))
      (Prune.pruneDeadRuntime l (postSfDeepPublicProgram l sites funcs target)).main := by
    rw [Prune.pruneDeadRuntime_main, hmainSf]
    apply StaticFree.liveStaticFreeFn_of_not_prunable
    exact isPrunableStaticFree_of_lt l (by
      simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
  have hmainEq : inlinedDeepPublicProgram l sites funcs target =
      { inlinedDeepPublicProgram l sites funcs main with main := target } := by
    have hraw : rawDeepProgram l sites funcs target = { rawDeepProgram l sites funcs main with main := target } := rfl
    unfold inlinedDeepPublicProgram inlinedDeepProgram
    rw [hraw, inline_main_upd_d, pruneReuse_main_upd_d, inlineWrap_main_upd_d, fastDec_main_upd_d,
      sfInline_main_upd, pruneDead_main_upd_d, sfPrune_main_upd]
  have hfuel5 : ∀ k, Lir.fuelFor
      (StaticFree.pruneDeadStaticFree l (Prune.pruneDeadRuntime l (postSfDeepPublicProgram l sites funcs target))) k ≤
      Lir.fuelFor splitProg k := fun k => by
    have hle := Inline.fuelFor_le_split (inlinedDeepPublicProgram l sites funcs main) k
    have hsame : Lir.fuelFor (inlinedDeepPublicProgram l sites funcs target) k =
        Lir.fuelFor (inlinedDeepPublicProgram l sites funcs main) k := by
      rw [hmainEq]; rfl
    rw [← hsplit] at hle
    rw [← hsame, inlEq] at hle
    exact hle
  have hfuel4 : ∀ k, Lir.fuelFor (postSfDeepPublicProgram l sites funcs target) k ≤
      1280 * Lir.fuelFor splitProg k := fun k =>
    Nat.le_trans (StaticFree.fuelFor_le_mul_pruneDeadBoth hszDead hszSf k)
      (Nat.mul_le_mul_left 1280 (hfuel5 k))
  have hfuel3 : ∀ k, Lir.fuelFor (postDecDeepPublicProgram l sites funcs target) k ≤
      1280 * Lir.fuelFor splitProg k := fun k =>
    Nat.le_trans (StaticFree.fuelFor_le_inlineProgram l _ k) (hfuel4 k)
  have hfuel2 : ∀ k, Lir.fuelFor
      (InlineWrappers.inlineProgram l
        (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs target)))) k ≤
      1280 * Lir.fuelFor splitProg k := fun k =>
    Nat.le_trans (FastDec.fuelFor_le_install hdec k) (hfuel3 k)
  have hfuel1 : ∀ k, Lir.fuelFor
      (Prune.pruneUnusedReuse l (Inline.inlineProgram l (rawDeepPublicProgram l sites funcs target))) k ≤
      1280 * Lir.fuelFor splitProg k := fun k =>
    Nat.le_trans (InlineWrappers.fuelFor_le_inlineProgram l _ k) (hfuel2 k)
  have hstepBound12 : ∀ {a b : Nat}, a ≤ 1280 * b → ∀ k, k + 12 * a ≤ k + 15360 * b := fun h k => by omega
  have hstepBound3 : ∀ {a b : Nat}, a ≤ 1280 * b → ∀ k, k + 3 * a ≤ k + 15360 * b := fun h k => by omega
  have hsim1 := Prune.pruneUnusedReuse_inlineProgram_sim_clock hr hno hnp words memory context
    (f := Inline.inlineStepClock splitProg) (fun k => hstepBound12 (hfuel1 k) k)
  have hsim2 := InlineWrappers.inlineProgram_sim_clock hwr words memory context
    (f := Inline.inlineStepClock splitProg) (fun k => hstepBound3 (hfuel2 k) k)
  have hsim3 := FastDec.install_sim_clock hdec words memory context
    (f := Inline.inlineStepClock splitProg) (fun k => hstepBound3 (hfuel3 k) k)
  have hsim4 := StaticFree.inlineProgram_sim_clock hsfr words memory context
    (f := Inline.inlineStepClock splitProg) (fun k => hstepBound12 (hfuel4 k) k)
  have hsim12 := (Sem.Sim.comp (Lir.eval_mono _ words memory context) hsim1 hsim2).mono
    (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  have hsim123 := (Sem.Sim.comp (Lir.eval_mono _ words memory context) hsim12 hsim3).mono
    (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  have hsim1234 : Sem.Sim Eq (Inline.inlineClock splitProg)
      (fun clock => Lir.eval (rawDeepPublicProgram l sites funcs target) clock words memory context)
      (fun clock => Lir.eval (postSfDeepPublicProgram l sites funcs target) clock words memory context) :=
    (Sem.Sim.comp (Lir.eval_mono _ words memory context) hsim123 hsim4).mono
      (by rintro _ _ ⟨_, rfl, rfl⟩; rfl)
  have hevFinal : ∀ k, Lir.eval (inlinedDeepPublicProgram l sites funcs target) k words memory context =
      Lir.eval (postSfDeepPublicProgram l sites funcs target) k words memory context := fun k => by
    rw [inlEq,
      StaticFree.pruneDeadStaticFree_eval_eq hnoSf hsfW hliveSf k words memory context,
      Prune.pruneDeadRuntime_eval_eq hnoDead hww hliveDead k words memory context]
  exact {
    forward := fun k hk => by
      obtain ⟨k', hr'⟩ := hsim1234.forward k hk
      exact ⟨k', by rw [hevFinal k']; exact hr'⟩
    timeout := fun k hk => by
      rcases hsim1234.timeout k hk with hto | ⟨r, hfail⟩
      · exact .inl ((hevFinal k).trans hto)
      · exact .inr ⟨r, (hevFinal k).trans hfail⟩ }

end IxCC.Cfg.Rc.Public.Spec
