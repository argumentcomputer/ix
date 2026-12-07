import IxCC.Cfg.Rc.Proof.Deep.Auto
import IxCC.Rt.Rc.Gen.Proof.FreeDeep
import IxCC.Cfg.Rc.Proof.Physical.ReuseWrappers
import IxCC.Cfg.Rc.Proof.Physical.Bridge.ScalarRuntime
import IxCC.Cfg.Rc.Proof.Physical.ConsumedMarkers
import IxCC.Cfg.Rc.Proof.Physical.DropStep

/-! # Transport & Count-Free Runtime Bridges for Deep Static-Free Lowering

Connects the unchanged `sourceStage` (`ConsumedCursor` / `FrameState`) to the rewritten
`deepStage` (`StaticFree.rewriteProgram` over `rawDeepPublicProgram`) via:
1. `maskedStage`: masks `l.decWrapper`, `l.resetUWrapper _`, and `≥ l.staticFreeBase` with an
   empty (unenterable) function so every successful step/trace/failure on `maskedStage`
   transports directly to `deepStage` while keeping `FrameState` identical to `sourceStage`.
2. `wrapper_call_star_to_deep` / `wrapper_call_fails_to_deep`: transports any `sourceStage`
   runtime-wrapper call trace (`inc`, `alloc`, `reuse`, dynamic `dec`, dynamic/all-live `reset`)
   to `deepStage`.
3. `deepUniqVal_pureUniqueTokens`, `deepUniqVal_reset_deadFields_pureUniqueTokens`, and
   `resetD_wrapper_unique_exec`: bridge `Own.Plain.DeepUniqVal` to `Rt.Rc.Gen.PureUniqueTokens`
   and execute `mkResetUWrapper l.freeDeepProc` using `Rt.Rc.Gen.freeDeep_caller_complete_frame`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Public.Spec
open Native.Spec

/-- Public raw deep-static-free program (with `dropWrapper l.decProc` appended). -/
def rawDeepPublicProgram (l : Native.Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  let p := rawDeepProgram l sites funcs main
  { p with funcs := p.funcs.push (dropWrapper l.decProc) }

/-- Public inlined deep-static-free program (with `dropWrapper l.decProc` appended). -/
def inlinedDeepPublicProgram (l : Native.Layout) (sites : DropDeep.ProgramSites)
    (funcs : List Lir.Func) (main : Nat) : Lir.Program :=
  let p := inlinedDeepProgram l sites funcs main
  { p with funcs := p.funcs.push (dropWrapper l.decProc) }

/-- Source-stage deep-static-free LIR program (pre-prune source functions, rewritten static-free
call targets, static-free runtime procedures appended after `reuseProcs`, and `dropWrapper`). -/
def deepStage (P : Program) (sites : DropDeep.ProgramSites) (source : Nat → Lir.Func)
    (main : Nat) : Lir.Program :=
  rawDeepPublicProgram (layoutOf P) sites ((List.range P.base.size).map source) main

theorem assemble_split_deep {original : Rt.Lowered} {l : Native.Layout}
    {sites : DropDeep.ProgramSites} {funcs : List Lir.Func} {main : Nat}
    (hp : original.program = (inlinedDeepProgram l sites funcs main).splitCriticalEdges) :
    (assemble original l).runtime.program =
      (inlinedDeepPublicProgram l sites funcs main).splitCriticalEdges := by
  simp [assemble, inlinedDeepPublicProgram, hp, Lir.Program.splitCriticalEdges_eq,
    Array.map_push, drop_split]

theorem rawDeepBase_length (l : Native.Layout) {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) :
    (rawDeepBaseProgram l funcs main).funcs.size = l.staticFreeBase + 3 + l.ctors.length := by
  simp only [rawDeepBaseProgram, List.size_toArray, List.length_append, List.length_cons,
    List.length_nil, hlen, wrappers_length, procedures_length, reuseProcs, resetWrappers,
    resetUWrappers, reuseWrappers, reuseUWrappers, Native.staticFreeProcs, Native.resetDWrappers,
    List.length_map, List.length_zipIdx, Native.Layout.staticFreeBase, Native.Layout.init,
    Native.Layout.incProc]
  omega

theorem rawDeepProgram_length (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) :
    (rawDeepProgram l sites funcs main).funcs.size = l.staticFreeBase + 3 + l.ctors.length := by
  simp only [rawDeepProgram, StaticFree.rewriteProgram, Array.size_mapIdx]
  exact rawDeepBase_length l hlen main

theorem rawDeepPublic_get_lt (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) {f : Nat}
    (hf : f < l.sourceCount) :
    (rawDeepPublicProgram l sites funcs main).funcs[f]? =
      funcs[f]?.map (StaticFree.rewriteFunc l (sites.getD f {})) := by
  have hsz : f < (rawDeepProgram l sites funcs main).funcs.size := by
    rw [rawDeepProgram_length l sites hlen main]
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega
  unfold rawDeepPublicProgram
  rw [Array.getElem?_push_lt hsz, ← Array.getElem?_eq_getElem hsz]
  unfold rawDeepProgram StaticFree.rewriteProgram
  rw [Array.getElem?_mapIdx]
  have hltSf : f < l.staticFreeBase := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega
  have hbase : (rawDeepBaseProgram l funcs main).funcs[f]? = funcs[f]? := by
    simp only [rawDeepBaseProgram, ← Array.getElem?_toList, List.append_assoc]
    exact List.getElem?_append_left (by omega)
  rw [hbase]
  cases funcs[f]? with
  | none => rfl
  | some F => simp [hf]

theorem rawDeepPublic_get_runtime (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) {f : Nat}
    (hge : l.sourceCount ≤ f) (hlt : f < l.staticFreeBase) :
    (rawDeepPublicProgram l sites funcs main).funcs[f]? =
      (rawPublicProgram l funcs main).funcs[f]? := by
  have hsz1 : f < (rawDeepProgram l sites funcs main).funcs.size := by
    rw [rawDeepProgram_length l sites hlen main]; omega
  have hsz2 : f < (rawProgram l funcs main).funcs.size := by
    simp only [rawProgram, List.size_toArray, List.length_append, List.length_cons,
      List.length_nil, hlen, wrappers_length, procedures_length, reuseProcs, resetWrappers,
      resetUWrappers, reuseWrappers, reuseUWrappers, List.length_map, List.length_zipIdx]
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc] at hlt
    omega
  unfold rawDeepPublicProgram rawPublicProgram
  rw [Array.getElem?_push_lt hsz1, ← Array.getElem?_eq_getElem hsz1,
    Array.getElem?_push_lt hsz2, ← Array.getElem?_eq_getElem hsz2]
  unfold rawDeepProgram StaticFree.rewriteProgram
  rw [Array.getElem?_mapIdx]
  have hlenRaw : (funcs ++ wrappers l ++ procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ reuseProcs l).length =
      l.staticFreeBase := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen, wrappers_length,
      procedures_length, reuseProcs, resetWrappers, resetUWrappers, reuseWrappers, reuseUWrappers,
      List.length_map, List.length_zipIdx, Native.Layout.staticFreeBase, Native.Layout.init,
      Native.Layout.incProc]
    omega
  have hbase : (rawDeepBaseProgram l funcs main).funcs[f]? = (rawProgram l funcs main).funcs[f]? := by
    simp only [rawDeepBaseProgram, rawProgram, ← Array.getElem?_toList]
    exact List.getElem?_append_left (by omega)
  rw [hbase]
  cases (rawProgram l funcs main).funcs[f]? with
  | none => rfl
  | some F => simp [Nat.not_lt.mpr hge]

theorem rawDeepPublic_get_staticFree (l : Native.Layout) (sites : DropDeep.ProgramSites)
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) {off : Nat}
    (hoff : off < 3 + l.ctors.length) :
    (rawDeepPublicProgram l sites funcs main).funcs[l.staticFreeBase + off]? =
      (Native.staticFreeProcs l)[off]? := by
  have hsz : l.staticFreeBase + off < (rawDeepProgram l sites funcs main).funcs.size := by
    rw [rawDeepProgram_length l sites hlen main]; omega
  have hge : l.sourceCount ≤ l.staticFreeBase + off := by
    simp only [Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega
  unfold rawDeepPublicProgram
  rw [Array.getElem?_push_lt hsz, ← Array.getElem?_eq_getElem hsz]
  unfold rawDeepProgram StaticFree.rewriteProgram
  rw [Array.getElem?_mapIdx]
  have hlenRaw : (funcs ++ wrappers l ++ procedures l ++
      [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++ reuseProcs l).length =
      l.staticFreeBase := by
    simp only [List.length_append, List.length_cons, List.length_nil, hlen, wrappers_length,
      procedures_length, reuseProcs, resetWrappers, resetUWrappers, reuseWrappers, reuseUWrappers,
      List.length_map, List.length_zipIdx, Native.Layout.staticFreeBase, Native.Layout.init,
      Native.Layout.incProc]
    omega
  have hbase : (rawDeepBaseProgram l funcs main).funcs[l.staticFreeBase + off]? =
      (Native.staticFreeProcs l)[off]? := by
    simp only [rawDeepBaseProgram, ← Array.getElem?_toList]
    rw [List.getElem?_append_right (by omega), hlenRaw, Nat.add_sub_cancel_left]
  rw [hbase]
  cases (Native.staticFreeProcs l)[off]? with
  | none => rfl
  | some F => simp [Nat.not_lt.mpr hge]

theorem deepStage_get_lt (P : Program) (sites : DropDeep.ProgramSites) (source : Nat → Lir.Func)
    (main : Nat) {f : Nat} (hf : f < P.base.size) :
    (deepStage P sites source main).funcs[f]? =
      some (StaticFree.rewriteFunc (layoutOf P) (sites.getD f {}) (source f)) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  rw [deepStage, rawDeepPublic_get_lt (layoutOf P) sites hlen main hf]
  simp [hf]

theorem deepStage_get_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) {f : Nat}
    (hge : P.base.size ≤ f) (hlt : f < (layoutOf P).staticFreeBase) :
    (deepStage P sites source main).funcs[f]? = (sourceStage P source main).funcs[f]? := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  exact rawDeepPublic_get_runtime (layoutOf P) sites hlen main hge hlt

theorem deepStage_freeDeepProc (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[(layoutOf P).freeDeepProc]? = some Rt.Rc.Gen.freeDeep := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have h := rawDeepPublic_get_staticFree (layoutOf P) sites hlen main (off := 0) (by omega)
  simpa [deepStage, Native.Layout.freeDeepProc, Native.staticFreeProcs] using h

theorem deepStage_freeDeepWrapper (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[(layoutOf P).freeDeepWrapper]? =
      some (Native.freeDeepWrapperFunc (layoutOf P).freeDeepProc) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have h := rawDeepPublic_get_staticFree (layoutOf P) sites hlen main (off := 1) (by omega)
  simpa [deepStage, Native.Layout.freeDeepWrapper, Native.staticFreeProcs] using h

theorem deepStage_freeLeafProc (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[(layoutOf P).freeLeafProc]? = some Rt.Rc.Gen.freeLeaf := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have h := rawDeepPublic_get_staticFree (layoutOf P) sites hlen main (off := 2) (by omega)
  simpa [deepStage, Native.Layout.freeLeafProc, Native.staticFreeProcs] using h

theorem deepStage_resetDWrapper (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) {ci : Nat} {c : Lam.CtorInfo} {cls : Nat}
    (hc : (layoutOf P).ctors[ci]? = some c)
    (hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls) :
    (deepStage P sites source main).funcs[(layoutOf P).resetDWrapper ci]? =
      some (Native.mkResetUWrapper (layoutOf P).freeDeepProc
        (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) := by
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have hci : ci < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have h := rawDeepPublic_get_staticFree (layoutOf P) sites hlen main (off := 3 + ci) (by omega)
  rw [show (layoutOf P).resetDWrapper ci = (layoutOf P).staticFreeBase + (3 + ci) by
    simp [Native.Layout.resetDWrapper]; omega]
  rw [deepStage, h, show 3 + ci = ci + 3 by omega]
  simp [Native.staticFreeProcs, Native.resetDWrappers, List.getElem?_map, hc, hcls]

theorem deepStage_source_stmt {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {f lbl pos : Nat} {F : Lir.Func} {B : Lir.Block}
    {s : Lir.Stmt} (hf : f < P.base.size)
    (hF : (sourceStage P source main).funcs[f]? = some F)
    (hB : F.blocks[lbl]? = some B) (hpos : pos < B.body.size) (hs : B.body[pos] = s) :
    let fs := sites.getD f {}
    let F' := StaticFree.rewriteFunc (layoutOf P) fs F
    let B' := StaticFree.rewriteBlock (layoutOf P) fs B
    (deepStage P sites source main).funcs[f]? = some F' ∧
    F'.blocks[lbl]? = some B' ∧
    ∃ hpos' : pos < B'.body.size,
      B'.body[pos]'hpos' = StaticFree.rewriteStmt (layoutOf P) fs s := by
  have hsrc : F = source f := by
    rw [sourceStage_get] at hF
    simp only [hf, ↓reduceIte, Option.some.injEq] at hF
    exact hF.symm
  subst hsrc
  refine ⟨deepStage_get_lt P sites source main hf, ?_, ?_, ?_⟩
  · simp [StaticFree.rewriteFunc, hB]
  · simpa [StaticFree.rewriteBlock] using hpos
  · simp [StaticFree.rewriteBlock, hs]

theorem deepStage_retAt_iff {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {fr : Lir.Frame} {w : Lir.Word}
    (hf : fr.fn < P.base.size) :
    Rt.Proof.RetAt (deepStage P sites source main) fr w ↔
      Rt.Proof.RetAt (sourceStage P source main) fr w := by
  constructor
  · rintro ⟨hdst, F', B', la, hF', hB', hpos, hterm, heval⟩
    rw [deepStage_get_lt P sites source main hf] at hF'
    cases hF'
    simp only [StaticFree.rewriteFunc, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList] at hB'
    cases hB : (source fr.fn).blocks[fr.label]? with
    | none => simp [hB] at hB'
    | some B =>
      simp only [hB, Option.map_some, Option.some.injEq] at hB'
      subst B'
      refine ⟨hdst, source fr.fn, B, la, by rw [sourceStage_get]; simp [hf],
        hB, ?_, hterm, heval⟩
      simpa [StaticFree.rewriteBlock] using hpos
  · rintro ⟨hdst, F, B, la, hF, hB, hpos, hterm, heval⟩
    rw [sourceStage_get] at hF
    simp only [hf, ↓reduceIte, Option.some.injEq] at hF
    subst F
    refine ⟨hdst, StaticFree.rewriteFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn),
      StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B, la,
      deepStage_get_lt P sites source main hf, ?_, ?_, hterm, heval⟩
    · simp [StaticFree.rewriteFunc, hB]
    · simpa [StaticFree.rewriteBlock] using hpos

/-! ## Section 2: `maskedStage` → `deepStage` Transport -/

def isMasked (l : Native.Layout) (i : Nat) : Bool :=
  decide (i = l.decWrapper ∨
    (l.resetUWrapper 0 ≤ i ∧ i < l.resetUWrapper l.ctors.length) ∨
    l.staticFreeBase ≤ i)

def emptyFunc : Lir.Func :=
  { name := "", params := [], results := 0, blocks := #[] }

def maskedStage (P : Program) (source : Nat → Lir.Func) (main : Nat) : Lir.Program :=
  let base := rawProgram (layoutOf P) ((List.range P.base.size).map source) main
  { base with
    funcs := base.funcs.mapIdx fun i F =>
      if isMasked (layoutOf P) i then emptyFunc else F }

def TopUnmasked (l : Native.Layout) (s : Lir.State) : Prop :=
  match s.stack with
  | [] => True
  | fr :: _ => isMasked l fr.fn = false

theorem isMasked_of_lt_source (l : Native.Layout) {f : Nat} (hf : f < l.sourceCount) :
    isMasked l f = false := by
  unfold isMasked
  rw [decide_eq_false_iff_not]
  simp only [Native.Layout.decWrapper, Native.Layout.resetUWrapper, Native.Layout.staticFreeBase,
    Native.Layout.init, Native.Layout.incProc]
  intro h; rcases h with h1 | ⟨h1, _⟩ | h1 <;> omega

private theorem rawProgram_length_eq (l : Native.Layout) {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) :
    (rawProgram l funcs main).funcs.size = l.staticFreeBase := by
  simp only [rawProgram, List.size_toArray, List.length_append, List.length_cons,
    List.length_nil, hlen, wrappers_length, procedures_length, reuseProcs, resetWrappers,
    resetUWrappers, reuseWrappers, reuseUWrappers, List.length_map, List.length_zipIdx,
    Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]
  omega

theorem maskedStage_get_unmasked (P : Program) (source : Nat → Lir.Func) (main : Nat)
    {f : Nat} (hm : isMasked (layoutOf P) f = false) :
    (maskedStage P source main).funcs[f]? = (sourceStage P source main).funcs[f]? := by
  have hltSf : f < (layoutOf P).staticFreeBase := by
    unfold isMasked at hm; rw [decide_eq_false_iff_not] at hm
    exact Nat.lt_of_not_le (fun h => hm (.inr (.inr h)))
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have hsz : f < (rawProgram (layoutOf P) ((List.range P.base.size).map source) main).funcs.size := by
    rw [rawProgram_length_eq (layoutOf P) hlen main]; exact hltSf
  have hsrc : (sourceStage P source main).funcs[f]? =
      (rawProgram (layoutOf P) ((List.range P.base.size).map source) main).funcs[f]? := by
    unfold sourceStage rawPublicProgram
    rw [Array.getElem?_push_lt hsz, ← Array.getElem?_eq_getElem hsz]
  unfold maskedStage
  rw [Array.getElem?_mapIdx, hsrc]
  cases (rawProgram (layoutOf P) ((List.range P.base.size).map source) main).funcs[f]? with
  | none => rfl
  | some F => simp [hm]

theorem maskedStage_get_lt (P : Program) (source : Nat → Lir.Func) (main : Nat)
    {f : Nat} (hf : f < P.base.size) :
    (maskedStage P source main).funcs[f]? = (sourceStage P source main).funcs[f]? :=
  maskedStage_get_unmasked P source main (isMasked_of_lt_source (layoutOf P) hf)

theorem maskedStage_get_masked (P : Program) (source : Nat → Lir.Func) (main : Nat)
    {f : Nat} (hm : isMasked (layoutOf P) f = true) :
    (maskedStage P source main).funcs[f]? = none ∨
    (maskedStage P source main).funcs[f]? = some emptyFunc := by
  unfold maskedStage
  rw [Array.getElem?_mapIdx]
  cases (rawProgram (layoutOf P) ((List.range P.base.size).map source) main).funcs[f]? with
  | none => exact .inl rfl
  | some _ => exact .inr (by simp [hm])

theorem maskedStage_natPow (P : Program) (pairs : List (Nat × Cfg.Fun))
    (source : Nat → Lir.Func) (main : Nat) :
    (maskedStage P source main).funcs[(tablesOf P pairs).natPow]? = some Rt.Procs.natPow := by
  have hm : isMasked (layoutOf P) (tablesOf P pairs).natPow = false := by
    unfold isMasked tablesOf Raw.rawTables
    rw [decide_eq_false_iff_not]
    simp only [Native.Layout.decWrapper, Native.Layout.resetUWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]
    intro h; rcases h with h1 | ⟨h1, _⟩ | h1 <;> omega
  rw [maskedStage_get_unmasked P source main hm]
  exact (IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.source_stage_scalar_runtime P pairs source main).1

theorem maskedStage_natGcd (P : Program) (pairs : List (Nat × Cfg.Fun))
    (source : Nat → Lir.Func) (main : Nat) :
    (maskedStage P source main).funcs[(tablesOf P pairs).natGcd]? = some Rt.Procs.natGcd := by
  have hm : isMasked (layoutOf P) (tablesOf P pairs).natGcd = false := by
    unfold isMasked tablesOf Raw.rawTables
    rw [decide_eq_false_iff_not]
    simp only [Native.Layout.decWrapper, Native.Layout.resetUWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]
    intro h; rcases h with h1 | ⟨h1, _⟩ | h1 <;> omega
  rw [maskedStage_get_unmasked P source main hm]
  exact (IxCC.Cfg.Rc.Proof.Physical.Bridge.Scalar.source_stage_scalar_runtime P pairs source main).2

theorem frameState_toMasked {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {sourceFn : Nat → Lir.Func} {main : Nat}
    {addresses : Rt.Rc.Procs.AddressMap} {size bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (consuming : consumeAll P = .ok pairs)
    (frame : FrameState P pairs (sourceStage P sourceFn main) addresses size bound fd source target) :
    FrameState P pairs (maskedStage P sourceFn main) addresses size bound fd source target := by
  have hlt : source.fn < P.base.size := consumed_lookup_lt consuming frame.lookup
  obtain ⟨flookup, ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, hfn, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩,
    hwords, hraws, hbound, hcomp⟩ := frame
  refine ⟨flookup, ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩,
    hwords, hraws, hbound, hcomp⟩
  rw [maskedStage_get_lt P sourceFn main hlt]
  exact hfn

theorem frameState_ofMasked {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {sourceFn : Nat → Lir.Func} {main : Nat}
    {addresses : Rt.Rc.Procs.AddressMap} {size bound : Nat} {fd : Cfg.Fun}
    {source : Cfg.Frame} {target : Lir.Frame}
    (consuming : consumeAll P = .ok pairs)
    (frame : FrameState P pairs (maskedStage P sourceFn main) addresses size bound fd source target) :
    FrameState P pairs (sourceStage P sourceFn main) addresses size bound fd source target := by
  have hlt : source.fn < P.base.size := consumed_lookup_lt consuming frame.lookup
  obtain ⟨flookup, ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, hfn, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩,
    hwords, hraws, hbound, hcomp⟩ := frame
  refine ⟨flookup, ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
    hfd, hblk, ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩,
    hwords, hraws, hbound, hcomp⟩
  rw [← maskedStage_get_lt P sourceFn main hlt]
  exact hfn

theorem masked_enter_to_deep {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main g : Nat} {vs : List Lir.Word} {callee : Lir.Frame}
    (hm : isMasked (layoutOf P) g = false)
    (h : Lir.enter (maskedStage P source main) g vs = some callee) :
    Lir.enter (deepStage P sites source main) g vs = some callee := by
  unfold Lir.enter at h ⊢
  rw [maskedStage_get_unmasked P source main hm] at h
  by_cases hlt : g < P.base.size
  · rw [sourceStage_get] at h
    simp only [hlt, ↓reduceIte] at h
    rw [deepStage_get_lt P sites source main hlt]
    simpa [StaticFree.rewriteFunc] using h
  · have hge : P.base.size ≤ g := Nat.le_of_not_lt hlt
    have hltSf : g < (layoutOf P).staticFreeBase := by
      unfold isMasked at hm
      rw [decide_eq_false_iff_not] at hm
      exact Nat.lt_of_not_le (fun h' => hm (.inr (.inr h')))
    rw [deepStage_get_runtime P sites source main hge hltSf]
    exact h

private theorem rewriteStmt_eq_of_unmasked (l : Native.Layout) (fs : DropDeep.FunSites)
    {rs : List Lir.VReg} {g : Lir.FunId} {as : List Lir.Arg}
    (hm : isMasked l g = false) :
    StaticFree.rewriteStmt l fs (.call rs g as) = .call rs g as := by
  unfold isMasked at hm
  rw [decide_eq_false_iff_not] at hm
  unfold StaticFree.rewriteStmt
  cases rs with
  | nil => rfl
  | cons dst rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      cases as with
      | nil => rfl
      | cons a1 as1 =>
        cases a1 with
        | imm _ => rfl
        | v x =>
          cases as1 with
          | nil =>
            have hne : g ≠ l.decWrapper := fun h => hm (.inl h)
            simp [hne]
          | cons a2 as2 =>
            cases a2 with
            | v _ => rfl
            | imm mask =>
              cases as2 with
              | cons _ _ => rfl
              | nil =>
                have hnot : ¬ (l.resetUWrapper 0 ≤ g ∧ g < l.resetUWrapper l.ctors.length) :=
                  fun h => hm (.inr (.inl h))
                have hbf : (decide (l.resetUWrapper 0 ≤ g) && decide (g < l.resetUWrapper l.ctors.length)) = false := by
                  rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]
                  by_cases h1 : l.resetUWrapper 0 ≤ g
                  · exact .inr (fun h2 => hnot ⟨h1, h2⟩)
                  · exact .inl h1
                simp [hbf]

private theorem masked_step_stuck_of_masked {P : Program} {source : Nat → Lir.Func} {main : Nat}
    {mem : X86.Memory} {ctx : Lir.Word} {fr : Lir.Frame} {rest : List Lir.Frame}
    (hm : isMasked (layoutOf P) fr.fn = true) :
    Lir.step (maskedStage P source main) { mem, ctx, stack := fr :: rest } = .stuck := by
  rcases maskedStage_get_masked P source main hm with hnone | hsome
  · simp [Lir.step, hnone]
  · simp [Lir.step, hsome, emptyFunc]

private theorem enter_fn_eq {p : Lir.Program} {g : Lir.FunId} {vs : List Lir.Word} {callee : Lir.Frame}
    (h : Lir.enter p g vs = some callee) : callee.fn = g := by
  unfold Lir.enter at h
  cases hf : p.funcs[g]? with
  | none => simp [hf] at h
  | some F =>
    simp only [hf] at h
    cases hb : Lir.bindParams {} F.params vs with
    | none => simp [hb] at h
    | some ρ => simp [hb] at h; subst h; rfl

private theorem masked_step_noncall_eq {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {s : Lir.State}
    (hne : Lir.step (maskedStage P source main) s ≠ .stuck)
    (hnext : ∀ s' b, Lir.step (maskedStage P source main) s = .next s' b → TopUnmasked (layoutOf P) s') :
    TopUnmasked (layoutOf P) s ∧
    Lir.step (deepStage P sites source main) s = Lir.step (maskedStage P source main) s := by
  cases s with | mk mem ctx stack =>
  cases stack with
  | nil => simp [Lir.step] at hne
  | cons fr rest =>
    cases hm : isMasked (layoutOf P) fr.fn with
    | true => exact absurd (masked_step_stuck_of_masked hm) hne
    | false =>
      refine ⟨hm, ?_⟩
      by_cases hlt : fr.fn < P.base.size
      · have hF1 : (maskedStage P source main).funcs[fr.fn]? = some (source fr.fn) := by
          rw [maskedStage_get_lt P source main hlt, sourceStage_get]; simp [hlt]
        have hF2 : (deepStage P sites source main).funcs[fr.fn]? =
            some (StaticFree.rewriteFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn)) :=
          deepStage_get_lt P sites source main hlt
        cases hB : (source fr.fn).blocks[fr.label]? with
        | none => exact absurd (by simp [Lir.step, hF1, hB]) hne
        | some B =>
          have hB2 : (StaticFree.rewriteFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn)).blocks[fr.label]? =
              some (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B) := by
            simp [StaticFree.rewriteFunc, hB]
          have hsz : (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size = B.body.size := by
            simp [StaticFree.rewriteBlock]
          by_cases hpos : fr.pos < B.body.size
          · have hpos2 : fr.pos < (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size := by
              rw [hsz]; exact hpos
            have hstmt2 : (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B).body[fr.pos]'hpos2 =
                StaticFree.rewriteStmt (layoutOf P) (sites.getD fr.fn {}) (B.body[fr.pos]'hpos) := by
              simp [StaticFree.rewriteBlock]
            cases hs : B.body[fr.pos]'hpos with
            | call rs g as =>
              cases hargs : Lir.evalArgs fr.env as with
              | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs]) hne
              | some vs =>
                cases hent : Lir.enter (maskedStage P source main) g vs with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs, hent]) hne
                | some callee =>
                  have hstep1 := Lir.step_call (mem := mem) (ctx := ctx) (rest := rest) hF1 hB hpos hs hargs hent
                  have htop := hnext _ _ hstep1
                  have hgm : isMasked (layoutOf P) g = false := by
                    simpa [TopUnmasked, enter_fn_eq hent] using htop
                  have hent2 := masked_enter_to_deep (sites := sites) hgm hent
                  have hrew := rewriteStmt_eq_of_unmasked (layoutOf P) (sites.getD fr.fn {}) (rs := rs) (as := as) hgm
                  rw [Lir.step_call hF2 hB2 hpos2 (by rw [hstmt2, hs, hrew]) hargs hent2, hstep1]
            | assign dst rhs =>
              have hrew : StaticFree.rewriteStmt (layoutOf P) (sites.getD fr.fn {}) (.assign dst rhs) = .assign dst rhs := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
            | limb op lo hi =>
              have hrew : StaticFree.rewriteStmt (layoutOf P) (sites.getD fr.fn {}) (.limb op lo hi) = .limb op lo hi := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
            | store w ea v =>
              have hrew : StaticFree.rewriteStmt (layoutOf P) (sites.getD fr.fn {}) (.store w ea v) = .store w ea v := rfl
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hstmt2, hs, hrew]
          · have hpos2 : ¬ fr.pos < (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B).body.size := by
              rw [hsz]; exact hpos
            have htake : ∀ ρ e,
                Lir.takeEdge (StaticFree.rewriteFunc (layoutOf P) (sites.getD fr.fn {}) (source fr.fn))
                  { mem, ctx, stack := fr :: rest } fr rest ρ e =
                Lir.takeEdge (source fr.fn) { mem, ctx, stack := fr :: rest } fr rest ρ e := by
              intro ρ e
              unfold Lir.takeEdge
              cases Lir.evalArgs ρ e.args with
              | none => rfl
              | some vals =>
                simp only [StaticFree.rewriteFunc, List.getElem?_toArray, List.getElem?_map, Array.getElem?_toList]
                cases (source fr.fn).blocks[e.target]? with
                | none => rfl
                | some T => rfl
            have hterm2 : (StaticFree.rewriteBlock (layoutOf P) (sites.getD fr.fn {}) B).term = B.term := rfl
            cases ht : B.term with
            | jump e =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
              exact htake fr.env e
            | br cond w a b' t f =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
              cases a.eval fr.env with
              | none => rfl
              | some va =>
                cases b'.eval fr.env with
                | none => rfl
                | some vb =>
                  cases cond.holds w va vb <;> exact htake fr.env _
            | brOvf op x a b' ok ovf =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
              cases a.eval fr.env with
              | none => rfl
              | some va =>
                cases b'.eval fr.env with
                | none => rfl
                | some vb =>
                  cases (op.eval va vb).2 <;> exact htake _ _
            | ret as =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
            | tail g as =>
              cases hargs : Lir.evalArgs fr.env as with
              | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs]) hne
              | some vs =>
                cases hent : Lir.enter (maskedStage P source main) g vs with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]) hne
                | some callee =>
                  have hstep1 : Lir.step (maskedStage P source main) { mem, ctx, stack := fr :: rest } =
                      .next { mem, ctx, stack := callee :: rest } true := by
                    simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]
                  have htop := hnext _ _ hstep1
                  have hgm : isMasked (layoutOf P) g = false := by
                    simpa [TopUnmasked, enter_fn_eq hent] using htop
                  have hent2 := masked_enter_to_deep (sites := sites) hgm hent
                  rw [hstep1]
                  simp [Lir.step, hF2, hB2, hpos2, hterm2, ht, hargs, hent2]
            | fail r =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
            | trap =>
              unfold Lir.step
              simp only [hF1, hF2, hB, hB2, hpos, hpos2, ↓reduceDIte, hterm2, ht]
      · have hge : P.base.size ≤ fr.fn := Nat.le_of_not_lt hlt
        have hltSf : fr.fn < (layoutOf P).staticFreeBase := by
          unfold isMasked at hm; rw [decide_eq_false_iff_not] at hm
          exact Nat.lt_of_not_le (fun h => hm (.inr (.inr h)))
        have hFeq : (deepStage P sites source main).funcs[fr.fn]? =
            (maskedStage P source main).funcs[fr.fn]? := by
          rw [maskedStage_get_unmasked P source main hm,
            deepStage_get_runtime P sites source main hge hltSf]
        cases hF1 : (maskedStage P source main).funcs[fr.fn]? with
        | none => exact absurd (by simp [Lir.step, hF1]) hne
        | some F =>
          have hF2 : (deepStage P sites source main).funcs[fr.fn]? = some F := hFeq.trans hF1
          cases hB : F.blocks[fr.label]? with
          | none => exact absurd (by simp [Lir.step, hF1, hB]) hne
          | some B =>
            by_cases hpos : fr.pos < B.body.size
            · cases hs : B.body[fr.pos]'hpos with
              | call rs g as =>
                cases hargs : Lir.evalArgs fr.env as with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs]) hne
                | some vs =>
                  cases hent : Lir.enter (maskedStage P source main) g vs with
                  | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, hs, hargs, hent]) hne
                  | some callee =>
                    have hstep1 := Lir.step_call (mem := mem) (ctx := ctx) (rest := rest) hF1 hB hpos hs hargs hent
                    have htop := hnext _ _ hstep1
                    have hgm : isMasked (layoutOf P) g = false := by
                      simpa [TopUnmasked, enter_fn_eq hent] using htop
                    have hent2 := masked_enter_to_deep (sites := sites) hgm hent
                    rw [Lir.step_call hF2 hB hpos hs hargs hent2, hstep1]
              | assign _ _ | limb _ _ _ | store _ _ _ =>
                unfold Lir.step; simp only [hF1, hF2, hB, hpos, ↓reduceDIte, hs]
            · cases ht : B.term with
              | tail g as =>
                cases hargs : Lir.evalArgs fr.env as with
                | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs]) hne
                | some vs =>
                  cases hent : Lir.enter (maskedStage P source main) g vs with
                  | none => exact absurd (by simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]) hne
                  | some callee =>
                    have hstep1 : Lir.step (maskedStage P source main) { mem, ctx, stack := fr :: rest } =
                        .next { mem, ctx, stack := callee :: rest } true := by
                      simp [Lir.step, hF1, hB, hpos, ht, hargs, hent]
                    have htop := hnext _ _ hstep1
                    have hgm : isMasked (layoutOf P) g = false := by
                      simpa [TopUnmasked, enter_fn_eq hent] using htop
                    have hent2 := masked_enter_to_deep (sites := sites) hgm hent
                    rw [hstep1]
                    simp [Lir.step, hF2, hB, hpos, ht, hargs, hent2]
              | jump _ | br _ _ _ _ _ _ | brOvf _ _ _ _ _ _ | ret _ | fail _ | trap =>
                unfold Lir.step; simp only [hF1, hF2, hB, hpos, ↓reduceDIte, ht]

private theorem masked_star_to_deep_aux {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {s s' : Lir.State} {c : Nat}
    (h : Sem.Star (Lir.semStep (maskedStage P source main)) s c s')
    (hu : TopUnmasked (layoutOf P) s') :
    TopUnmasked (layoutOf P) s ∧
    Sem.Star (Lir.semStep (deepStage P sites source main)) s c s' := by
  induction h with
  | refl _ => exact ⟨hu, .refl _⟩
  | @free s0 s1 _ _ hs _ ih =>
    obtain ⟨hu1, hstar⟩ := ih hu
    have hstep := Lir.semStep_next.mp hs
    have hne : Lir.step (maskedStage P source main) s0 ≠ .stuck := by rw [hstep]; intro h; cases h
    obtain ⟨hu0, heq⟩ := masked_step_noncall_eq (sites := sites) hne (fun s' _ h => by
      rw [hstep] at h; cases h; exact hu1)
    exact ⟨hu0, .free (Lir.semStep_next.mpr (heq.trans hstep)) hstar⟩
  | @charge s0 s1 _ _ hs _ ih =>
    obtain ⟨hu1, hstar⟩ := ih hu
    have hstep := Lir.semStep_next.mp hs
    have hne : Lir.step (maskedStage P source main) s0 ≠ .stuck := by rw [hstep]; intro h; cases h
    obtain ⟨hu0, heq⟩ := masked_step_noncall_eq (sites := sites) hne (fun s' _ h => by
      rw [hstep] at h; cases h; exact hu1)
    exact ⟨hu0, .charge (Lir.semStep_next.mpr (heq.trans hstep)) hstar⟩

theorem masked_star_to_deep {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {s s' : Lir.State} {c : Nat}
    (h : Sem.Star (Lir.semStep (maskedStage P source main)) s c s')
    (hu : TopUnmasked (layoutOf P) s') :
    Sem.Star (Lir.semStep (deepStage P sites source main)) s c s' :=
  (masked_star_to_deep_aux (sites := sites) h hu).2

theorem masked_fails_to_deep {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {s : Lir.State}
    (h : Sem.Fails (Lir.semStep (maskedStage P source main)) s) :
    Sem.Fails (Lir.semStep (deepStage P sites source main)) s := by
  obtain ⟨c, t, r, hstar, hfin⟩ := h
  have hstep : Lir.step (maskedStage P source main) t = .fail r := by
    cases hst : Lir.step (maskedStage P source main) t with
    | fail r' => rw [Lir.semStep, hst] at hfin; cases hfin; rfl
    | next _ _ | done _ _ | trap | stuck => rw [Lir.semStep, hst] at hfin; cases hfin
  have hne : Lir.step (maskedStage P source main) t ≠ .stuck := by rw [hstep]; intro h; cases h
  obtain ⟨hut, heq⟩ := masked_step_noncall_eq (sites := sites) hne (fun _ _ h => by rw [hstep] at h; cases h)
  refine ⟨c, t, r, masked_star_to_deep (sites := sites) hstar hut, ?_⟩
  rw [Lir.semStep, heq, hstep]
  rfl

theorem masked_trap_to_deep {P : Program} {sites : DropDeep.ProgramSites}
    {source : Nat → Lir.Func} {main : Nat} {s : Lir.State}
    (h : Lir.step (maskedStage P source main) s = .trap) :
    Lir.step (deepStage P sites source main) s = .trap := by
  have hne : Lir.step (maskedStage P source main) s ≠ .stuck := by rw [h]; intro h'; cases h'
  exact (masked_step_noncall_eq (sites := sites) hne (fun _ _ h' => by rw [h] at h'; cases h')).2.trans h


/-! ## Section 3: `deepStage` Cursor Call & Runtime Lookup Bridges -/

theorem deepStage_cursor_call {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {sites : DropDeep.ProgramSites} {sourceFn : Nat → Lir.Func} {main : Nat}
    {source : Cfg.Frame} {target : Lir.Frame}
    (hsrcLt : source.fn < P.base.size)
    (cursor : ConsumedCursor P pairs (sourceStage P sourceFn main) source target)
    {instruction : Cfg.Instr} {tail : List Cfg.Instr}
    (head : source.rest = instruction :: tail)
    {x callee : Nat} {args : List Fir.Arg}
    (consuming : Native.consume P (layoutOf P) instruction = .ok (.bind x (.fir (.call callee args))))
    (mem : X86.Memory) (context : Lir.Word) (callers : List Lir.Frame) :
    (∃ operands function block,
      Rt.Lower.operandsAt source.fn ((tablesOf P pairs).rawParams callee 0) args = .ok (some operands) ∧
      (deepStage P sites sourceFn main).funcs[target.fn]? = some function ∧
      function.blocks[target.label]? = some block ∧
      ∃ position : target.pos < block.body.size,
        block.body[target.pos] =
          StaticFree.rewriteStmt (layoutOf P) (sites.getD source.fn {}) (.call [x] callee operands) ∧
        ConsumedCursor P pairs (sourceStage P sourceFn main)
          {source with rest := tail} {target with pos := target.pos + 1}) ∨
    Sem.Fails (Lir.semStep (deepStage P sites sourceFn main))
      (Lir.atState mem context target.fn target.label target.pos target.env callers) := by
  have hcurMask : ConsumedCursor P pairs (maskedStage P sourceFn main) source target := by
    obtain ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
      hfd, hblk, hfn, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩ := cursor
    refine ⟨rest, hmap, ⟨fd', block, function, starts, off, chunk, state, final,
      hfd, hblk, ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn, htlbl, htpos⟩⟩
    rw [maskedStage_get_lt P sourceFn main hsrcLt]; exact hfn
  have htfn : target.fn = source.fn := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, htfn, _, _⟩ := cursor
    exact htfn
  rcases hcurMask.call head consuming mem context callers with success | failed
  · obtain ⟨operands, nativeFunction, block, hop, hfnM, hblk, hpos, hstmt, contM⟩ := success
    have hfnS : (sourceStage P sourceFn main).funcs[target.fn]? = some nativeFunction := by
      rw [htfn] at hfnM ⊢
      rw [← maskedStage_get_lt P sourceFn main hsrcLt]; exact hfnM
    obtain ⟨hfnD, hblkD, hposD, hstmtD⟩ :=
      deepStage_source_stmt (sites := sites) (htfn ▸ hsrcLt) hfnS hblk hpos hstmt
    have contS : ConsumedCursor P pairs (sourceStage P sourceFn main)
        {source with rest := tail} {target with pos := target.pos + 1} := by
      obtain ⟨rest, hmap, ⟨fd', block', function', starts, off, chunk, state, final,
        hfd, hblk', hfn', hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn', htlbl, htpos⟩⟩ := contM
      refine ⟨rest, hmap, ⟨fd', block', function', starts, off, chunk, state, final,
        hfd, hblk', ?_, hlow, hst, hheld, hact, hext, hlab, hopen, hsup, hpre, htfn', htlbl, htpos⟩⟩
      rw [← maskedStage_get_lt P sourceFn main hsrcLt]; exact hfn'
    exact .inl ⟨operands, _, _, hop, hfnD, hblkD, hposD, by simpa [htfn] using hstmtD, contS⟩
  · exact .inr (masked_fails_to_deep (sites := sites) failed)

theorem deepStage_increment_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[P.base.size]? =
      some (Native.incrementWrapper (layoutOf P).incProc) ∧
    (deepStage P sites source main).funcs[(layoutOf P).incProc]? = some Rt.Rc.Procs.inc := by
  have h1 := deepStage_get_runtime P sites source main (f := P.base.size) (Nat.le_refl _)
    (by simp [layoutOf, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
  have h2 := deepStage_get_runtime P sites source main (f := (layoutOf P).incProc)
    (by simp [layoutOf, Native.Layout.incProc]; omega)
    (by simp [layoutOf, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
  rw [h1, h2]
  exact Native.source_stage_increment_runtime P source main

theorem deepStage_decrement_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[P.base.size + 1]? =
      some (Native.decrementWrapper (layoutOf P).decProc) ∧
    (deepStage P sites source main).funcs[(layoutOf P).decProc]? = some Rt.Rc.Gen.dec := by
  have h1 := deepStage_get_runtime P sites source main (f := P.base.size + 1) (by omega)
    (by simp [layoutOf, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
  have h2 := deepStage_get_runtime P sites source main (f := (layoutOf P).decProc)
    (by simp [layoutOf, Native.Layout.decProc, Native.Layout.incProc]; omega)
    (by simp [layoutOf, Native.Layout.decProc, Native.Layout.staticFreeBase, Native.Layout.init, Native.Layout.incProc]; omega)
  rw [h1, h2]
  exact Native.source_stage_decrement_runtime P source main

theorem deepStage_isUnique_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) :
    (deepStage P sites source main).funcs[(layoutOf P).isUniqueProc]? = some Rt.Rc.Gen.isUnique := by
  rw [deepStage_get_runtime P sites source main
    (by simp [layoutOf, Native.Layout.isUniqueProc, Native.Layout.init, Native.Layout.incProc]; omega)
    (by simp [layoutOf, Native.Layout.isUniqueProc, Native.Layout.staticFreeBase]; omega)]
  exact Native.source_stage_isUnique_runtime P source main

theorem deepStage_alloc_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) {index : Nat} {c : Lam.CtorInfo}
    (hc : (layoutOf P).ctors[index]? = some c) :
    (deepStage P sites source main).funcs[(layoutOf P).allocWrapper index]? =
      some (Native.allocationWrapper ((layoutOf P).allocProc index) c.arity) ∧
    (deepStage P sites source main).funcs[(layoutOf P).allocProc index]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag)) := by
  have hlt : index < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have hlen : ((List.range P.base.size).map source).length = (layoutOf P).sourceCount := by
    simp [layoutOf]
  have h1 : (layoutOf P).allocWrapper index < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.allocWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  have h2 : (layoutOf P).allocProc index < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.allocProc, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  rw [deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.allocWrapper]; omega) h1,
    deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.allocProc, Native.Layout.incProc]; omega) h2]
  exact ⟨Native.raw_public_runtime (raw_alloc_wrapper hlen main index hc),
    Native.raw_public_runtime (raw_alloc_proc hlen main index hc)⟩

theorem deepStage_reset_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ci : Nat) {c : Lam.CtorInfo} {cls : Nat}
    (hc : (layoutOf P).ctors[ci]? = some c)
    (hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls) :
    (deepStage P sites source main).funcs[(layoutOf P).resetWrapper ci]? =
      some (Native.mkResetWrapper (layoutOf P).isUniqueProc (layoutOf P).incProc
        (layoutOf P).decProc (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) ∧
    (deepStage P sites source main).funcs[(layoutOf P).resetUWrapper ci]? =
      some (Native.mkResetUWrapper (layoutOf P).decProc
        (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) := by
  have hlt : ci < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have h1 : (layoutOf P).resetWrapper ci < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.resetWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  have h2 : (layoutOf P).resetUWrapper ci < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.resetUWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  rw [deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.resetWrapper, Native.Layout.init, Native.Layout.incProc]; omega) h1,
    deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.resetUWrapper, Native.Layout.init, Native.Layout.incProc]; omega) h2]
  exact Native.source_stage_reset_runtime P source main ci hc hcls

theorem deepStage_reuse_runtime (P : Program) (sites : DropDeep.ProgramSites)
    (source : Nat → Lir.Func) (main : Nat) (ci : Nat) {c : Lam.CtorInfo} {cls : Nat}
    (hc : (layoutOf P).ctors[ci]? = some c)
    (hcls : (Rt.Rc.CellLayout.ofFields c.arity c.tag).cls? = some cls) :
    (deepStage P sites source main).funcs[(layoutOf P).reuseWrapper ci]? =
      some (Native.mkReuseWrapper ((layoutOf P).allocProc ci)
        (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) ∧
    (deepStage P sites source main).funcs[(layoutOf P).reuseUWrapper ci]? =
      some (Native.mkReuseUWrapper (Rt.Rc.CellLayout.ofFields c.arity c.tag) cls) ∧
    (deepStage P sites source main).funcs[(layoutOf P).allocProc ci]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields c.arity c.tag)) := by
  have hlt : ci < (layoutOf P).ctors.length := (List.getElem?_eq_some_iff.mp hc).1
  have h1 : (layoutOf P).reuseWrapper ci < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.reuseWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  have h2 : (layoutOf P).reuseUWrapper ci < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.reuseUWrapper, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  have h3 : (layoutOf P).allocProc ci < (layoutOf P).staticFreeBase := by
    simp only [Native.Layout.allocProc, Native.Layout.staticFreeBase,
      Native.Layout.init, Native.Layout.incProc]; omega
  rw [deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.reuseWrapper, Native.Layout.init, Native.Layout.incProc]; omega) h1,
    deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.reuseUWrapper, Native.Layout.init, Native.Layout.incProc]; omega) h2,
    deepStage_get_runtime P sites source main
      (by simp [layoutOf, Native.Layout.allocProc, Native.Layout.incProc]; omega) h3]
  exact Native.source_stage_reuse_runtime P source main ci hc hcls

end IxCC.Cfg.Rc.Public.Spec

/-! ## Section 4: `DeepUniqVal` → `PureUniqueTokens` Bridge & `resetD_wrapper_unique_exec` -/

namespace IxCC.Cfg.Rc.Native.Spec

open IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Own IxCC.Own.Rc

theorem deepUniqVal_pureUniqueTokens {ctors : List Lam.CtorInfo} {H : Own.Heap}
    {external : Nat → Nat} {owned : List Own.RVal} {v : Own.RVal} {strict : Bool}
    (hd : Own.Plain.DeepUniqVal ctors H external owned v strict) :
    Rt.Rc.Gen.PureUniqueTokens H [v] := by
  intro u hu k hk
  simp only [List.mem_singleton] at hu; subst hu
  have hr : Own.Plain.ReachFromVal H u k := by
    induction hk with
    | root hv => exact .root hv
    | step _ hc hm ih => exact .step ih hc hm
  obtain ⟨b, hc, _, _⟩ := hd.2 k hr
  exact ⟨b, hc⟩

private theorem unique_no_heap_edges_local {H : Own.Heap} {external : Nat → Nat}
    {rest : List RVal} {l : Nat} {b : Body}
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hb : Balance H external (.loc l :: rest)) :
    ∀ p rc' m' b', H.cell? p = some (.live rc' m' b') → .loc l ∉ b'.fields := by
  intro p rc' m' b' hcp hm
  have hbal := hb l
  simp only [dynCount, hc, refsIn, ↓reduceIte] at hbal
  have hedge : 0 < edgeCount H l := by
    have hpos : 0 < refsIn l b'.fields := by
      suffices ∀ fs : List RVal, .loc l ∈ fs → 0 < refsIn l fs from this b'.fields hm
      intro fs hmem
      induction fs with
      | nil => cases hmem
      | cons x xs ih =>
        simp only [refsIn]
        rcases List.mem_cons.mp hmem with rfl | hm'
        · simp; omega
        · have := ih hm'
          by_cases hx : x = .loc l <;> simp [hx] <;> omega
    have hle : refsIn l b'.fields ≤ edgeCount H l := by
      have hget : H.cells.toList[p]? = some (.live rc' m' b') := by simpa [Own.Heap.cell?] using hcp
      have htot : ∀ (cs : List Cell) (q : Nat) (c : Cell), cs[q]? = some c →
          fieldRefs l c ≤ total (fieldRefs l) cs := by
        intro cs; induction cs with
        | nil => intro _ _ h; simp at h
        | cons c0 cs ih =>
          intro q c hq
          cases q with
          | zero => simp at hq; subst hq; simp [total]
          | succ q' => have := ih q' c (by simpa using hq); simp [total]; omega
      simpa [edgeCount, fieldRefs] using htot H.cells.toList p (.live rc' m' b') hget
    omega
  omega

private theorem pureUniqueTokens_after_dropAll_aux {external : Nat → Nat} {kept : List RVal}
    (H H' : Own.Heap) (work : List RVal)
    (hb : Balance H external (work ++ kept))
    (hp : Gen.PureUniqueTokens H (work ++ kept))
    (hd : dropAll H work = some H') :
    Gen.PureUniqueTokens H' kept := by
  match work with
  | [] =>
    rw [dropAll] at hd
    cases hd
    simpa using hp
  | v :: vs =>
    cases v with
    | lit c =>
      have hrel : releaseOne H (.lit c) vs = some (H, vs) := rfl
      rw [dropAll, hrel] at hd
      have hb' : Balance H external (vs ++ kept) := fun loc => by
        simpa [List.cons_append, refsIn] using hb loc
      have hp' : Gen.PureUniqueTokens H (vs ++ kept) := fun u hu =>
        hp u (List.mem_cons_of_mem _ hu)
      exact pureUniqueTokens_after_dropAll_aux H H' vs hb' hp' hd
    | ctor0 c =>
      have hrel : releaseOne H (.ctor0 c) vs = some (H, vs) := rfl
      rw [dropAll, hrel] at hd
      have hb' : Balance H external (vs ++ kept) := fun loc => by
        simpa [List.cons_append, refsIn] using hb loc
      have hp' : Gen.PureUniqueTokens H (vs ++ kept) := fun u hu =>
        hp u (List.mem_cons_of_mem _ hu)
      exact pureUniqueTokens_after_dropAll_aux H H' vs hb' hp' hd
    | erased =>
      have hrel : releaseOne H .erased vs = some (H, vs) := rfl
      rw [dropAll, hrel] at hd
      have hb' : Balance H external (vs ++ kept) := fun loc => by
        simpa [List.cons_append, refsIn] using hb loc
      have hp' : Gen.PureUniqueTokens H (vs ++ kept) := fun u hu =>
        hp u (List.mem_cons_of_mem _ hu)
      exact pureUniqueTokens_after_dropAll_aux H H' vs hb' hp' hd
    | loc l =>
      obtain ⟨b, hc⟩ := hp (.loc l) List.mem_cons_self l (.root rfl)
      have hrel : releaseOne H (.loc l) vs = some (setCell H l .dead, b.fields ++ vs) := by
        simp [releaseOne, hc]
      rw [dropAll, hrel] at hd
      have hp1 : Gen.PureUniqueTokens (setCell H l .dead) (b.fields ++ (vs ++ kept)) :=
        Gen.PureUniqueTokens.after_free hc hb hp
      have hb1 : Balance (setCell H l .dead) external (b.fields ++ (vs ++ kept)) := by
        obtain ⟨H1, ps1, hstep, hbal1⟩ := releaseOne_final_balance hc hb
        simp [releaseOne, hc] at hstep
        obtain ⟨rfl, rfl⟩ := hstep
        simpa [List.append_assoc] using hbal1
      exact pureUniqueTokens_after_dropAll_aux (setCell H l .dead) H' (b.fields ++ vs)
        (by simpa [List.append_assoc] using hb1) (by simpa [List.append_assoc] using hp1) hd
termination_by (mass H, work.length)
decreasing_by
  all_goals
    have hdec := Prod.lex_def.mp (releaseOne_decreases hrel)
    apply Prod.lex_def.mpr
    rcases hdec with hlt | ⟨heq, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hlt⟩

private theorem pureUniqueTokens_after_dropAll {H H' : Own.Heap} {external : Nat → Nat}
    {u : RVal} {kept : List RVal}
    (hb : Balance H external (u :: kept))
    (hp : Gen.PureUniqueTokens H (u :: kept))
    (hd : dropAll H [u] = some H') :
    Gen.PureUniqueTokens H' kept :=
  pureUniqueTokens_after_dropAll_aux H H' [u] (by simpa using hb) (by simpa using hp) hd

theorem freeDeep_caller_ready {cmax} {H : Own.Heap} {addresses mem external value context base bump limit slots lists}
    (h : Gen.AllocatorReady cmax H addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (word : Lir.Word) (hw : valueWord addresses value = some word)
    (hpu : Gen.PureUniqueTokens H [value])
    (P : Lir.Program) (fn : Nat) (hfn : P.funcs[fn]? = some Gen.freeDeep)
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdsts : caller.dsts = []) :
    ∃ H' mem' slots' lists' charges,
      dropAll H [value] = some H' ∧
      Gen.AllocatorReady cmax H' addresses mem' external context base bump limit slots' lists' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn, label := 0, pos := 0, env := Gen.decEnv word } :: caller :: callers }
        charges { mem := mem', ctx := context, stack := caller :: callers } := by
  obtain ⟨H', mem', slots', lists', charges, hda, hidle, htrace, hframe⟩ :=
    Gen.freeDeep_caller_complete_frame h.idle word hw hpu P fn hfn caller callers hdsts
  exact ⟨H', mem', slots', lists', charges, hda, h.after_protected hframe hidle, htrace⟩

theorem freeLeaf_caller_ready {cmax} {H : Own.Heap} {addresses mem external value context base bump limit slots lists}
    (h : Gen.AllocatorReady cmax H addresses mem
      (fun location => external location + refsIn location [value])
      context base bump limit slots lists)
    (word : Lir.Word) (hw : valueWord addresses value = some word)
    (hleaf : ∀ l, value = .loc l → ∃ b, H.cell? l = some (.live 1 .dyn b) ∧ ∀ k, refsIn k b.fields = 0)
    (P : Lir.Program) (fn : Nat) (hfn : P.funcs[fn]? = some Gen.freeLeaf)
    (caller : Lir.Frame) (callers : List Lir.Frame) {dst : Nat} (hdsts : caller.dsts = [dst]) :
    ∃ H' mem' slots' lists',
      dropAll H [value] = some H' ∧
      Gen.AllocatorReady cmax H' addresses mem' external context base bump limit slots' lists' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn, label := 0, pos := 0, env := Gen.decEnv word } :: caller :: callers }
        0 { mem := mem', ctx := context, stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: callers } := by
  obtain ⟨H', mem', slots', lists', hda, hidle, htrace, hframe⟩ :=
    Gen.freeLeaf_caller_complete_frame h.idle word hw hleaf P fn hfn caller callers hdsts
  exact ⟨H', mem', slots', lists', hda, h.after_protected hframe hidle, htrace⟩

theorem deepUniqVal_reset_deadFields_pureUniqueTokens {ctors : List Lam.CtorInfo}
    {H H₁ : Own.Heap} {external : Nat → Nat} {rest : List Own.RVal}
    {l : Nat} {b : Body} {ctor : Fir.CtorInfo} {mask : Nat} {strict : Bool}
    (hd : Own.Plain.DeepUniqVal ctors H external (.loc l :: rest) (.loc l) strict)
    (hbal : Balance H external (.loc l :: rest))
    (hc : H.cell? l = some (.live 1 .dyn b))
    (hrc : reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁))
    (hok : HeapOk H) :
    Rt.Rc.Gen.PureUniqueTokens H₁
      (b.fields.zipIdx.filterMap (fun (u, j) => if !Nat.testBit mask j then some u else none)) := by
  obtain ⟨_, rfl⟩ := reuseCell_of_some hc hrc
  have hlLt : l < H.size := Own.Proof.cell?_some hc
  have hedges := unique_no_heap_edges_local hc hbal
  have hcellReuse : ∀ k, (reusedHeap H l (Own.Plain.resetShell ctor)).cell? k =
      if k = H.size then some (.live 1 .dyn (Own.Plain.resetShell ctor))
      else if k = l then some .dead
      else H.cell? k := by
    intro k
    unfold reusedHeap Own.Heap.alloc Own.Heap.cell?
    have hsz : (setCell H l .dead).cells.size = H.size := setCell_size H l .dead
    by_cases hkH : k = H.size
    · subst hkH
      rw [← hsz, Array.getElem?_push_size]; simp [AllocPol.mode]
    · by_cases hkLt : k < H.size
      · have hkSz : k < (setCell H l .dead).cells.size := by omega
        rw [Array.getElem?_push_lt hkSz, ← Array.getElem?_eq_getElem hkSz]
        change (setCell H l .dead).cell? k = _
        rw [setCell_cell H l .dead hlLt k]
        by_cases hkl : k = l
        · subst hkl; simp [hkH]
        · have hlk : l ≠ k := Ne.symm hkl
          simp [hkH, hkl, hlk]; rfl
      · rw [Array.getElem?_eq_none (by simp [hsz]; omega)]
        have hneL : k ≠ l := by omega
        simp [hkH, hneL]
        simp only [Own.Heap.size] at hkLt; omega
  intro u hu k hk
  have huMem : u ∈ b.fields := Own.Plain.zipIdx_filterMap_mem_fst (fun j => !Nat.testBit mask j) hu
  have huBounded : Own.Plain.Bounded H.size u := by
    cases u with
    | lit _ | ctor0 _ | erased => trivial
    | loc q => exact Nat.lt_trans ((hok l 1 .dyn b hc).2.2.2.2 q huMem) hlLt
  have hreach : k < H.size ∧ k ≠ l ∧ Own.Plain.ReachFromVal H u k := by
    induction hk with
    | @root l' hv =>
      have hkLt : l' < H.size := by rw [hv] at huBounded; exact huBounded
      have hkNe : l' ≠ l := fun hkl => hedges l 1 .dyn b hc (by rw [← hkl, ← hv]; exact huMem)
      exact ⟨hkLt, hkNe, .root hv⟩
    | @step p rc' m' b' q _ hcp hmq ih =>
      obtain ⟨hpLt, hpNe, hrp⟩ := ih
      have hcp0 : H.cell? p = some (.live rc' m' b') := by
        rw [hcellReuse p] at hcp
        simp only [Nat.ne_of_lt hpLt, hpNe, ↓reduceIte] at hcp
        exact hcp
      have hqLt : q < H.size := Nat.lt_trans ((hok p rc' m' b' hcp0).2.2.2.2 q hmq) hpLt
      have hrq : Own.Plain.ReachFromVal H u q := .step hrp hcp0 hmq
      have hqNe : q ≠ l := fun hql => hedges p rc' m' b' hcp0 (hql ▸ hmq)
      exact ⟨hqLt, hqNe, hrq⟩
  obtain ⟨hkLt, hkNe, hrk⟩ := hreach
  have hrFromL : Own.Plain.ReachFromVal H (.loc l) k :=
    Own.Plain.ReachFromVal.step_field hc huMem hrk
  obtain ⟨bk, hck, _, _⟩ := hd.2 k hrFromL
  refine ⟨bk, ?_⟩
  rw [hcellReuse k]
  simp only [Nat.ne_of_lt hkLt, hkNe, ↓reduceIte]
  exact hck

/-- Free-deep loop execution for `mkResetUWrapper freeDeepProc`: runs `Gen.freeDeep_caller_complete_frame`
on every dead field (`!Nat.testBit mask j`) while preserving `PureUniqueTokens` via `after_free`. -/
theorem freeDeepLoop_exec {P : Lir.Program} {wrapper freeDeepProc baseLabel regBase n mask : Nat}
    {fn : Lir.Func} {bfields : List RVal}
    (hfn : P.funcs[wrapper]? = some fn)
    (hfd : P.funcs[freeDeepProc]? = some Gen.freeDeep)
    (hlen : bfields.length = n) (h61 : n ≤ 61) (hmask : mask < 2 ^ 61)
    (hbr : ∀ j < n, fn.blocks[baseLabel + 2 * j]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
        ⟨baseLabel + 2 * j + 2, []⟩ ⟨baseLabel + 2 * j + 1, []⟩ })
    (hcall : ∀ j < n, fn.blocks[baseLabel + 2 * j + 1]? = some {
      body := #[.call [] freeDeepProc [.v (regBase + j)]]
      term := .jump ⟨baseLabel + 2 * j + 2, []⟩ })
    (hretBlk : ∃ b, fn.blocks[baseLabel + 2 * n]? = some b ∧ b.params = [])
    {addresses : AddressMap} {external : Nat → Nat} {kept : List RVal}
    {context base bump limit : Lir.Word} {env : Lir.Env} {oldWords : Nat → Lir.Word}
    (hmaskEnv : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (hregs : ∀ j < n, env[regBase + j]? = some (oldWords j))
    (hvals : ∀ j u, bfields[j]? = some u → valueWord addresses u = some (oldWords j))
    (callers : List Lir.Frame) :
    ∀ (k : Nat), k ≤ n → ∀ (H : Heap false) (mem : X86.Memory)
      (slots : List Slot) (lists : Nat → List Lir.Word),
      let rem := ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (u, j) => if !Nat.testBit mask j then some u else none)
      Gen.AllocatorReady maxClass H addresses mem (holdRoots external (rem ++ kept))
        context base bump limit slots lists →
      Gen.PureUniqueTokens H rem →
      ∃ H' mem' slots' lists' cost,
        dropAll H rem = some H' ∧
        Gen.AllocatorReady maxClass H' addresses mem' (holdRoots external kept)
          context base bump limit slots' lists' ∧
        Sem.Star (Lir.semStep P)
          { mem, ctx := context,
            stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers }
          cost
          { mem := mem', ctx := context,
            stack := { fn := wrapper, label := baseLabel + 2 * n, pos := 0, env } :: callers } := by
  intro k
  induction k with
  | zero =>
    intro _ H mem slots lists rem hready _
    have hrem : rem = [] := by
      dsimp only [rem]; rw [Nat.sub_zero, List.drop_eq_nil_iff.mpr (by omega)]; rfl
    rw [hrem] at hready ⊢
    refine ⟨H, mem, slots, lists, 0, by simp [dropAll], by simpa using hready, ?_⟩
    simpa [Nat.sub_zero] using Sem.Star.refl _
  | succ k ih =>
    intro hk H mem slots lists rem hready hpure
    let j := n - (k + 1)
    have hj : j < n := by omega
    have hj1 : n - k = j + 1 := by omega
    have hjB : j < bfields.length := by omega
    let u := bfields[j]
    have hdrop : bfields.drop j = u :: bfields.drop (j + 1) := List.drop_eq_getElem_cons hjB
    have hremEq : rem = (if !Nat.testBit mask j then [u] else []) ++
        ((bfields.drop (j + 1)).zipIdx (j + 1)).filterMap
          (fun (v, idx) => if !Nat.testBit mask idx then some v else none) := by
      dsimp only [rem]
      rw [show n - (k + 1) = j from rfl, hdrop, List.zipIdx_cons, List.filterMap_cons]
      cases Nat.testBit mask j <;> simp
    have hnextBlk : ∃ tb, fn.blocks[baseLabel + 2 * j + 2]? = some tb ∧ tb.params = [] := by
      by_cases hlt : j + 1 < n
      · have hb := hbr (j + 1) hlt
        rw [show baseLabel + 2 * (j + 1) = baseLabel + 2 * j + 2 by omega] at hb
        exact ⟨_, hb, rfl⟩
      · have heq : baseLabel + 2 * j + 2 = baseLabel + 2 * n := by omega
        simpa [heq] using hretBlk
    have htb := testBit_tagged_mask hmask (by omega : j < 61)
    cases hbit : Nat.testBit mask j with
    | true =>
      have hrem' : rem = ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
          (fun (v, idx) => if !Nat.testBit mask idx then some v else none) := by
        rw [hremEq, hbit, ← hj1]; simp
      have hstep :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers }
            false := by
        obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = true := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨baseLabel + 2 * j + 2, []⟩) (vals := []) (tb := tb)
          hfn (hbr j hj) rfl rfl (by simp only [Lir.Arg.eval, hmaskEnv]) rfl
          (by rw [hholds]; rfl) rfl htbBlk (by simp [htbPar, Lir.bindParams])
        simpa [Lir.atState, show baseLabel + 2 * j + 2 = baseLabel + 2 * (n - k) by omega,
          show ¬ (baseLabel + 2 * (n - k) ≤ baseLabel + 2 * j) by omega] using hbrStep
      obtain ⟨H', mem', slots', lists', cost, hda, hready', hstar⟩ :=
        ih (by omega) H mem slots lists (by rw [← hrem']; exact hready) (by rw [← hrem']; exact hpure)
      exact ⟨H', mem', slots', lists', cost, by rw [hrem']; exact hda, hready',
        by simpa using (Sem.Star.single (Lir.semStep_next.mpr hstep)).trans hstar⟩
    | false =>
      let remNext := ((bfields.drop (n - k)).zipIdx (n - k)).filterMap
        (fun (v, idx) => if !Nat.testBit mask idx then some v else none)
      have hrem' : rem = u :: remNext := by
        rw [hremEq, hbit, ← hj1]; simp [remNext]
      have hstep1 :
          Lir.step P
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j, pos := 0, env } :: callers } =
          .next
            { mem := mem, ctx := context,
              stack := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 0, env } :: callers }
            false := by
        have hholds : Lir.Cond.holds .tnz .w64 (UInt64.ofNat (2 * mask + 1)) (UInt64.ofNat (2 ^ (j + 1))) = false := by
          rw [htb, hbit]
        have hbrStep := Lir.br_at (p := P) (mem := mem) (ctx := context) (rest := callers)
          (pos := 0) (ρ := env) (ρ' := env)
          (va := UInt64.ofNat (2 * mask + 1)) (vb := UInt64.ofNat (2 ^ (j + 1)))
          (e := ⟨baseLabel + 2 * j + 1, []⟩) (vals := [])
          hfn (hbr j hj) rfl rfl (by simp only [Lir.Arg.eval, hmaskEnv]) rfl
          (by rw [hholds]; rfl) rfl (hcall j hj) (by simp [Lir.bindParams])
        simpa [Lir.atState, show ¬ (baseLabel + 2 * j + 1 ≤ baseLabel + 2 * j) by omega] using hbrStep
      have henterFd : Lir.enter P freeDeepProc [oldWords j] =
          some { fn := freeDeepProc, label := 0, pos := 0, env := Gen.decEnv (oldWords j) } := by
        simp [Lir.enter, hfd, Gen.freeDeep, Lir.bindParams, Gen.decEnv]
      let afterCall : Lir.Frame := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 1, env, dsts := [] }
      have hstep2 := Lir.step_call (p := P) (mem := mem) (ctx := context) (rest := callers)
        (fr := { fn := wrapper, label := baseLabel + 2 * j + 1, pos := 0, env })
        hfn (hcall j hj) (by simp) rfl (vs := [oldWords j])
        (by simp [Lir.evalArgs, Lir.Arg.eval, hregs j hj]) henterFd
      have hreadySplit : Gen.AllocatorReady maxClass H addresses mem
          (fun loc => holdRoots external (remNext ++ kept) loc + refsIn loc [u])
          context base bump limit slots lists := by
        have heq : (fun loc => holdRoots external (remNext ++ kept) loc + refsIn loc [u]) =
            holdRoots external (rem ++ kept) := by
          funext loc; rw [hrem']; simp only [holdRoots, List.cons_append, refsIn_append, refsIn]; omega
        rw [heq]; exact hready
      have hpureU : Gen.PureUniqueTokens H [u] := fun v hv => by
        simp only [List.mem_singleton] at hv; subst hv
        exact hpure u (by rw [hrem']; exact List.mem_cons_self)
      have hpureAll : Gen.PureUniqueTokens H (u :: remNext) := by rwa [← hrem']
      have huWord : valueWord addresses u = some (oldWords j) :=
        hvals j u (List.getElem?_eq_getElem hjB)
      obtain ⟨H₁, mem₁, slots₁, lists₁, costDec, hda1, hready₁, hdecTrace⟩ :=
        freeDeep_caller_ready hreadySplit (oldWords j) huWord hpureU P freeDeepProc hfd afterCall callers rfl
      have hbalAll : Balance H (holdRoots external kept) (u :: remNext) := by
        have hb := Gen.balance_idle.mp hready.idle.balance
        apply balance_hold.mp
        refine Own.Plain.SameRefs.balance ?_ (by rw [hrem'] at hb; exact hb)
        intro loc; simp only [List.cons_append, refsIn_append, refsIn]
      have hpureNext : Gen.PureUniqueTokens H₁ remNext :=
        pureUniqueTokens_after_dropAll hbalAll hpureAll hda1
      have hstep3 :
          Lir.step P { mem := mem₁, ctx := context, stack := afterCall :: callers } =
          .next { mem := mem₁, ctx := context,
                  stack := { fn := wrapper, label := baseLabel + 2 * (n - k), pos := 0, env } :: callers }
          false := by
        obtain ⟨tb, htbBlk, htbPar⟩ := hnextBlk
        have hjp := Lir.jump_at (p := P) (mem := mem₁) (ctx := context) (rest := callers)
          (pos := 1) (ρ := env) (ρ' := env) (vals := []) (tb := tb)
          hfn (hcall j hj) (by simp) rfl rfl htbBlk (by simp [htbPar, Lir.bindParams])
        simpa [Lir.atState, afterCall, show baseLabel + 2 * j + 2 = baseLabel + 2 * (n - k) by omega,
          show ¬ (baseLabel + 2 * (n - k) ≤ baseLabel + 2 * j + 1) by omega] using hjp
      obtain ⟨H₂, mem₂, slots₂, lists₂, costRest, hda2, hready₂, hrestTrace⟩ :=
        ih (by omega) H₁ mem₁ slots₁ lists₁ hready₁ hpureNext
      have hdaFull : dropAll H rem = some H₂ := by
        rw [hrem', show u :: remNext = [u] ++ remNext from rfl, dropAll_append, hda1]
        exact hda2
      refine ⟨H₂, mem₂, slots₂, lists₂, 1 + costDec + costRest, hdaFull, hready₂, ?_⟩
      have hcomb := (Sem.Star.single (Lir.semStep_next.mpr hstep1)).trans
        ((Sem.Star.single (Lir.semStep_next.mpr hstep2)).trans
          (hdecTrace.trans ((Sem.Star.single (Lir.semStep_next.mpr hstep3)).trans hrestTrace)))
      simpa [afterCall, Nat.add_assoc] using hcomb

private theorem execList_append_local (env : Lir.Env) (mem : X86.Memory) (ctx : Lir.Word)
    (xs ys : List Lir.Stmt) :
    Lir.execList env mem ctx (xs ++ ys) =
      (Lir.execList env mem ctx xs).bind fun (env', mem') => Lir.execList env' mem' ctx ys := by
  induction xs generalizing env mem with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.cons_append, Lir.execList]
    cases Lir.Stmt.exec env mem ctx s with
    | none => rfl
    | some p => exact ih p.1 p.2

/-- Execute `mkResetUWrapper freeDeepProc` on a `DeepUniqVal` unique live cell `l` (`rc = 1, mode = .dyn`). -/
theorem resetD_wrapper_unique_exec {P : Lir.Program} {wrapper freeDeepProc dst mask : Nat}
    {ctor : Fir.CtorInfo} {cls : Nat}
    (hfn : P.funcs[wrapper]? = some (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls))
    (hfd : P.funcs[freeDeepProc]? = some Gen.freeDeep)
    (hvc : Own.Plain.Ctx.validReuseCtor ctor = some cls) (hmask : mask < 2 ^ 61)
    {H : Heap false} {addresses : AddressMap} {mem : X86.Memory}
    {external : Nat → Nat} {l : Nat} {a : Lir.Word} {b : Body} {rest : List RVal}
    {context base bump limit : Lir.Word} {slots : List Slot} {lists : Nat → List Lir.Word}
    (ready : Gen.AllocatorReady maxClass H addresses mem
      (holdRoots external (.loc l :: rest)) context base bump limit slots lists)
    (hc : H.cell? l = some (.live 1 .dyn b)) (ha : addresses l = some a) (hbctor : b.ctor = ctor)
    {ctors : List Lam.CtorInfo} {strict : Bool}
    (hd : Own.Plain.DeepUniqVal ctors H external (.loc l :: rest) (.loc l) strict)
    (hok : HeapOk H)
    {env : Lir.Env}
    (h0 : env[0]? = some a) (h1 : env[1]? = some (UInt64.ofNat (2 * mask + 1)))
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdst : caller.dsts = [dst]) :
    let deadFields := b.fields.zipIdx.filterMap (fun (u, j) => if !Nat.testBit mask j then some u else none)
    let liveFields := b.fields.zipIdx.filterMap (fun (u, j) => if Nat.testBit mask j then some u else none)
    ∃ H₁ H₂ mem' slots' lists' cost,
      reuseCell H l (Own.Plain.resetShell ctor) = some (.loc H.size, H₁) ∧
      dropAll H₁ deadFields = some H₂ ∧
      Gen.AllocatorReady maxClass H₂ (placeFresh addresses H.size a) mem'
        (holdRoots external (.loc H.size :: (liveFields ++ rest)))
        context base bump limit slots' lists' ∧
      Sem.Star (Lir.semStep P)
        { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
        cost
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert dst a, dsts := [] } :: callers } := by
  intro deadFields liveFields
  obtain ⟨hpos, h61, _, _, hnsc, hnobj, hfk, hlayC, hokC, _, hclsC, _⟩ := validReuseCtor_full hvc
  obtain ⟨-, a0, ha0, cell0⟩ := ready.idle.live.cell l 1 .dyn b hc
  have ea0 : a0 = a := Option.some.inj (ha0.symm.trans ha)
  have cell : Gen.LiveCell addresses mem a 1 b := ea0 ▸ cell0
  have hblen : b.fields.length = ctor.arity := by
    have := cell.arity; rw [hbctor, hnobj, hnsc] at this; omega
  have hfieldWords : ∀ j < ctor.arity, ∃ w,
      valueWord addresses b.fields[j]! = some w ∧
      Lir.loadWord mem .w64 .zero (fieldAddress a j) = some w := by
    intro j hj
    have hjB : j < b.fields.length := by omega
    obtain ⟨w, hw, hwat⟩ := cell.scanned (List.getElem?_eq_getElem hjB) (by rw [hbctor, hnobj]; exact hj)
    have hbang : b.fields[j]! = b.fields[j] := by simp [hjB]
    refine ⟨w, by rwa [hbang], ?_⟩
    have haddr : fieldAddress a j = a + UInt64.ofNat (8 + 8 * j) := by
      simp [fieldAddress, show 8 * (j + 1) = 8 + 8 * j by omega]
    rw [haddr]; simp only [Lir.loadWord, hwat.read64]
  let oldWords : Nat → Lir.Word := fun j =>
    if hj : j < ctor.arity then (Classical.choose (hfieldWords j hj)) else 0
  have holdSpec : ∀ j (hj : j < ctor.arity),
      valueWord addresses b.fields[j]! = some (oldWords j) ∧
      Lir.loadWord mem .w64 .zero (fieldAddress a j) = some (oldWords j) := by
    intro j hj; simp only [oldWords, hj, ↓reduceDIte]
    exact Classical.choose_spec (hfieldWords j hj)
  obtain ⟨env', hloadEx, hloadKeep, hloadSet⟩ := loadOld_exec (List.range ctor.arity) 2 (Nat.le_refl 2)
    a oldWords mem context (fun j hj => (holdSpec j (List.mem_range.mp hj)).2) List.nodup_range env h0
  have h0' : env'[0]? = some a := by rw [hloadKeep 0 (fun j _ => by omega)]; exact h0
  have h1' : env'[1]? = some (UInt64.ofNat (2 * mask + 1)) := by
    rw [hloadKeep 1 (fun j _ => by omega)]; exact h1
  have hlenBytes : 8 * (1 + (Own.Plain.resetShell ctor).fields.length) ≤ Gen.cellBytesOf b.ctor := by
    have h1 := (Gen.cellBytesOf_le hokC).2.1
    rw [hbctor]; simp only [Own.Plain.resetShell, List.length_replicate] at h1 ⊢; omega
  obtain ⟨hhdrW, hpayW⟩ := liveCell_writable_header_fields cell hlenBytes
  have hshellFw : ∀ j u, (Own.Plain.resetShell ctor).fields[j]? = some u →
      Gen.fieldWord addresses ctor j u = some 1 := by
    intro j u hj
    simp only [Own.Plain.resetShell, List.getElem?_replicate] at hj
    split at hj
    · rename_i hlt; cases hj; simp [Gen.fieldWord, hnobj, hlt, valueWord]
    · cases hj
  have hwriteEx := writeHeader_and_fields_exec (addresses := addresses) (b := Own.Plain.resetShell ctor)
    (cls := cls) (env := env') (mem := mem) (ctx := context) (words := fun _ => 1)
    (valArg := fun _ => .imm 1) h0' (by simp [Own.Plain.resetShell, hnobj])
    (fun _ _ => rfl) hshellFw hhdrW hpayW
  have hwriteEx' : Lir.execList env' mem context
      (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)) =
      some (env', Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls) := by
    simpa [Own.Plain.resetShell, hnobj] using hwriteEx
  have hcombEx : Lir.execList env mem context
      ((List.range ctor.arity).map (fun j =>
          Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)) =
      some (env', Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls) := by
    rw [execList_append_local, hloadEx]; exact hwriteEx'
  have hloadBlk : (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[0]? = some {
      body := ((List.range ctor.arity).map (fun j =>
          Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 }
          (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
        (List.range ctor.arity).map (fun j =>
          Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1))).toArray
      term := .jump ⟨1, []⟩ } := by
    simp [mkResetUWrapper, CellLayout.ofFields]
  have hshape := Inline.mkResetUWrapper_decLoopShape freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls
  have hbr : ∀ j < ctor.arity, (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[1 + 2 * j]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ (j + 1))))
        ⟨1 + 2 * j + 2, []⟩ ⟨1 + 2 * j + 1, []⟩ } := by
    intro j hj; simpa [CellLayout.ofFields] using hshape.brBlk j (by simpa [CellLayout.ofFields] using hj)
  have hcall : ∀ j < ctor.arity, (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[1 + 2 * j + 1]? = some {
      body := #[.call [] freeDeepProc [.v (2 + j)]]
      term := .jump ⟨1 + 2 * j + 2, []⟩ } := by
    intro j hj; simpa [CellLayout.ofFields] using hshape.callBlk j (by simpa [CellLayout.ofFields] using hj)
  have hretBlk : (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[1 + 2 * ctor.arity]? =
      some { term := .ret [.v 0] } := by
    simpa [CellLayout.ofFields] using hshape.retBlk
  have hstmts := Lir.star_stmts (p := P) (ctx := context) (rest := caller :: callers) (dsts := [])
    hfn hloadBlk (pre := []) (post := []) (by simp) (by
      intro s hs
      rcases List.mem_append.mp hs with hL | hR
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hL; rfl
      · rcases List.mem_cons.mp hR with rfl | hR'
        · rfl
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hR'; rfl) hcombEx
  have hdecStartBlk : (mkResetUWrapper freeDeepProc (CellLayout.ofFields ctor.arity ctor.tag) cls).blocks[1]? = some {
      term := .br .tnz .w64 (.v 1) (.imm (UInt64.ofNat (2 ^ 1)))
        ⟨3, []⟩ ⟨2, []⟩ } := by
    simpa using hbr 0 hpos
  let loadLen : Nat :=
    ((List.range ctor.arity).map (fun j =>
        Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
      Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm (dynamicHeader ctor.arity cls ctor.tag 1)) ::
      (List.range ctor.arity).map fun j =>
        Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.imm 1)).length
  have hjump1 :
      Lir.step P
        { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls,
          ctx := context,
          stack := { fn := wrapper, label := 0, pos := loadLen, env := env' } :: caller :: callers } =
      .next
        { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls,
          ctx := context,
          stack := { fn := wrapper, label := 1, pos := 0, env := env' } :: caller :: callers }
        false := by
    have hjp := Lir.jump_at (p := P)
      (mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls)
      (ctx := context) (rest := caller :: callers) (pos := loadLen) (ρ := env') (ρ' := env') (vals := [])
      hfn hloadBlk (by simp [loadLen]) rfl rfl hdecStartBlk (by simp [Lir.bindParams])
    simpa [Lir.atState] using hjp
  have hrefsRepErased : ∀ (k n : Nat), refsIn k (List.replicate n RVal.erased) = 0 := by
    intro k n; induction n with
    | zero => rfl
    | succ m ih => simp [List.replicate, refsIn, ih]
  have hmassSimple : ∀ k, refsIn k (b.fields ++ rest) =
      refsIn k ((Own.Plain.resetShell ctor).fields ++ (b.fields ++ rest)) := by
    intro k; simp only [Own.Plain.resetShell, refsIn_append, hrefsRepErased, Nat.zero_add]
  obtain ⟨H₁, slots₁, hrc, hready₁⟩ := Gen.inPlace_ready (b' := Own.Plain.resetShell ctor)
    (kept := b.fields ++ rest) ready hc ha hokC
    (by simp [Own.Plain.resetShell, hnobj, hnsc])
    (by dsimp only [Own.Plain.resetShell]; rw [hnobj]; exact hfk)
    (by dsimp only [Own.Plain.resetShell]; rw [hbctor])
    hmassSimple (fun j u hj => by dsimp only [Own.Plain.resetShell] at hj ⊢; rw [hshellFw j u hj]; rfl)
  rw [hbctor, hclsC] at hready₁
  have hrebase₁ : (fun k => external k + refsIn k (.loc H.size :: (b.fields ++ rest))) =
      holdRoots external (deadFields ++ (.loc H.size :: (liveFields ++ rest))) := by
    funext k
    have hpart := Own.Plain.refsIn_zipIdx_partition mask b.fields 0 k
    simp only [holdRoots, refsIn_append, refsIn, deadFields, liveFields] at hpart ⊢; omega
  rw [hrebase₁] at hready₁
  change Gen.AllocatorReady maxClass H₁ (placeFresh addresses H.size a)
    (Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls)
    (holdRoots external (deadFields ++ (.loc H.size :: (liveFields ++ rest))))
    context base bump limit slots₁ lists at hready₁
  have hvalsNew : ∀ j u, b.fields[j]? = some u →
      valueWord (placeFresh addresses H.size a) u = some (oldWords j) := by
    intro j u hj
    have hlt : j < ctor.arity := by have := (List.getElem?_eq_some_iff.mp hj).1; omega
    have hu : u = b.fields[j]! := by
      have hjB : j < b.fields.length := by omega
      rw [List.getElem?_eq_getElem hjB] at hj; cases hj; simp [hjB]
    have hbound : Own.Plain.Bounded H.size u := by
      cases u with
      | lit _ | ctor0 _ | erased => trivial
      | loc k =>
        obtain ⟨_, _, hck⟩ := ready.idle.live.fields_live l 1 b k hc (List.mem_of_getElem? hj)
        exact Own.Proof.cell?_some hck
    rw [placeFresh_old hbound, hu]; exact (holdSpec j hlt).1
  have hpureDead : Gen.PureUniqueTokens H₁ deadFields :=
    deepUniqVal_reset_deadFields_pureUniqueTokens hd (Gen.balance_idle.mp ready.idle.balance) hc hrc hok
  obtain ⟨H₂, mem₂, slots₂, lists₂, costLoop, hda, hready₂, hloopTrace⟩ :=
    freeDeepLoop_exec (addresses := placeFresh addresses H.size a)
      (external := external) (kept := .loc H.size :: (liveFields ++ rest))
      hfn hfd hblen h61 hmask hbr hcall ⟨_, hretBlk, rfl⟩ h1'
      (fun j hj => hloadSet j (List.mem_range.mpr hj)) hvalsNew (caller :: callers)
      ctor.arity (Nat.le_refl _) H₁ (Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls)
      slots₁ lists (by simpa [deadFields] using hready₁) (by simpa [deadFields] using hpureDead)
  have hret := Lir.step_ret_caller (p := P) (vals := [a]) (ρ := caller.env.insert dst a)
    (mem := mem₂) (ctx := context)
    (fr := { fn := wrapper, label := 1 + 2 * ctor.arity, pos := 0, env := env' })
    (caller := caller) (rest' := callers) hfn hretBlk rfl rfl
    (by simp [Lir.evalArgs, Lir.Arg.eval, h0']) (by simp [hdst, Lir.bindParams])
  refine ⟨H₁, H₂, mem₂, slots₂, lists₂, costLoop, hrc, by simpa [deadFields] using hda, hready₂, ?_⟩
  have hstmts' : Sem.Star (Lir.semStep P)
      { mem, ctx := context, stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 0
      { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls, ctx := context,
        stack := { fn := wrapper, label := 0, pos := loadLen, env := env' } :: caller :: callers } := by
    simpa [loadLen] using hstmts
  have hloopTrace' : Sem.Star (Lir.semStep P)
      { mem := Gen.writeCell mem addresses a (Own.Plain.resetShell ctor) cls, ctx := context,
        stack := { fn := wrapper, label := 1, pos := 0, env := env' } :: caller :: callers }
      costLoop
      { mem := mem₂, ctx := context,
        stack := { fn := wrapper, label := 1 + 2 * ctor.arity, pos := 0, env := env' } :: caller :: callers } := by
    simpa [Nat.sub_self] using hloopTrace
  simpa using hstmts'.trans ((Sem.Star.single (Lir.semStep_next.mpr hjump1)).trans
    (hloopTrace'.trans (Sem.Star.single (Lir.semStep_next.mpr hret))))

end IxCC.Cfg.Rc.Native.Spec
