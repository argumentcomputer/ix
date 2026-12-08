import IxCC.Cfg.Rc.Proof.Array.ReuseInlineLayout

/-! # Single-site and fused-pair operational equivalence for `ArrayInline.inlineReuseProgram`

Proves exact operational equivalence (with zero heap invariant) between the raw
`arrResetWrapper` / `arrResetUWrapper` / `arrReuseWrapper` / `arrReuseUWrapper` calls
and the inlined fast-path / fused-pair expansions in `ArrayInline.inlineReuseProgram`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.ArrayInline

open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.ArrayNative
open IxCC.Cfg.Rc.Inline (cellAddr ctxAddr mkFieldStores mkShellStores mkDeadLoads mkDeadDecs
  deadFields argsContainVReg relabelEdge relabelTerm freshBase AgreeBelow
  stmt_le_maxVReg term_le_maxVReg call_args_lt_freshBase
  argMax argsMax stmtMax termMax edgeMax le_argMax le_argsMax le_stmtMax le_termMax le_edgeMax
  vreg_le_argMax mem_le_argsMax mem_le_maxList
  reaches_of_star_reuse star_zero_split reaches_cast star_cast
  getElem?_append_right_add blocks_idx_cast lt_length_of_getElem?_eq_some
  writeShellMem writeReuseMem writeReuseMem_after_writeShellMem writeFieldsMem
  loadFieldsMem loadFieldsMem_length loadFieldsMem_get loadFieldsMem_sublist
  mkFieldStores_length mkShellStores_length mkDeadLoads_length mkDeadDecs_length
  deadFields_lt deadFields_bit_zero deadFrom deadFrom_zero deadFrom_eq_nil deadFrom_step
  deadFields_singleton_split
  exec_mkFieldStores exec_mkDeadLoads exec_loadOld exec_mkShellStores exec_writeReuse
  exec_fusedResetU1_join
  evalAllocReserve exec_inlineAlloc_blocks InlineAllocShape
  UniqueCheck evalUniqueCheck DecLoopShape mkResetWrapper_decLoopShape mkResetUWrapper_decLoopShape
  addr_cell addr_ctx w32_eq_zero evalArgs_length bindParams_range_lookup
  argsContainVReg_false evalArgs_insert_not_mem star_reaches)

/-! ## Layout & runtime helpers -/

theorem reuseStmtsExtra_cons_nonPair {l : Layout} {s : Lir.Stmt} {rest : List Lir.Stmt}
    (hnp : ∀ s2 rest2, rest = s2 :: rest2 → classifyReusePair l s s2 = none) :
    reuseStmtsExtra l (s :: rest) = reuseStmtExtra l s + reuseStmtsExtra l rest := by
  cases rest with
  | nil => simp [reuseStmtsExtra]
  | cons s2 rest2 => exact reuseStmtsExtra_cons_none l s s2 rest2 (hnp s2 rest2 rfl)

private theorem classifyReuse_ne_none_of_classifyReusePair {l : Layout} {s1 s2 : Lir.Stmt}
    {fp : ArrReusePair} (h : classifyReusePair l s1 s2 = some fp) :
    classifyReuse l s1 ≠ none := by
  intro hnone
  rw [classifyReusePair_none_of_classify_none hnone] at h
  cases h

theorem ReuseChunkPos.firstBlock_of_expandStmts (l : Layout) (rel : Lir.Label → Lir.Label)
    (term : Lir.Term) (cold : Bool)
    (ss : List Lir.Stmt) (cur nextTmp : Nat) (params : List Lir.VReg) (acc : List Lir.Stmt) :
    ∃ blk post,
      (expandReuseStmts l rel term cold ss cur nextTmp params acc).1[0]? = some blk ∧
      blk.params = params ∧
      blk.body.toList = acc.reverse ++ post ∧
      (∀ s rest', ss = s :: rest' → classifyReuse l s = none → post.head? = some s) ∧
      (ss = [] → post = [] ∧ blk.term = relabelTerm rel term) := by
  match ss with
  | [] =>
    rw [expandReuseStmts_nil]
    exact ⟨_, [], rfl, rfl, (by simp), (fun _ _ h _ => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩
  | s :: rest =>
    by_cases hpair : ∃ s2 rest2 fp, rest = s2 :: rest2 ∧ classifyReusePair l s s2 = some fp
    · obtain ⟨s2, rest2, fp, rfl, hp⟩ := hpair
      have hne := classifyReuse_ne_none_of_classifyReusePair hp
      rw [expandReuseStmts_cons_pair l rel term cold s s2 rest2 cur nextTmp params acc hp]
      cases fp with
      | fusedResetUReuseU slot x dst lay2 cls args =>
        dsimp only [stepReusePair, List.nil_append]
        let fused : List Lir.Stmt :=
          .store .w64 (cellAddr x 0) (.imm (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1)) ::
            mkFieldStores x 0 args ++ [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
        obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
          ReuseChunkPos.firstBlock_of_expandStmts l rel term cold rest2 cur nextTmp params (fused.reverse ++ acc)
        refine ⟨blk, fused ++ post, h0, hpar, ?_, ?_, fun h => by cases h⟩
        · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hbody
        · intro _ _ heq hnc; cases heq; exact absurd hnc hne
      | fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls args =>
        dsimp only [stepReusePair, List.cons_append]
        exact ⟨_, [.assign nextTmp (.load .w64 .zero (cellAddr x (Int.ofNat (8 * (deadIdx + 1)))))],
          rfl, rfl, (by simp [List.reverse_cons]),
          (fun _ _ heq hnc => by cases heq; exact absurd hnc hne), (fun h => by cases h)⟩
      | fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls args =>
        dsimp only [stepReusePair, List.cons_append]
        exact ⟨_, [], rfl, rfl, (by simp),
          (fun _ _ heq hnc => by cases heq; exact absurd hnc hne), (fun h => by cases h)⟩
    · have hnp : ∀ s2 rest2, rest = s2 :: rest2 → classifyReusePair l s s2 = none := by
        intro s2 rest2 hr
        cases h : classifyReusePair l s s2 with
        | none => rfl
        | some fp => exact absurd ⟨s2, rest2, fp, hr, h⟩ hpair
      rw [expandReuseStmts_cons_single l rel term cold s rest cur nextTmp params acc hnp]
      unfold stepReuseSingle
      cases hc : classifyReuse l s with
      | none =>
        dsimp only [List.nil_append]
        obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
          ReuseChunkPos.firstBlock_of_expandStmts l rel term cold rest cur nextTmp params (s :: acc)
        refine ⟨blk, s :: post, h0, hpar, ?_, ?_, fun h => by cases h⟩
        · simpa [List.reverse_cons, List.append_assoc] using hbody
        · intro s' _ heq _; cases heq; rfl
      | some site =>
        cases site with
        | reset _ _ _ _ _ _ =>
          exact ⟨_, [], rfl, rfl, (by simp),
            (fun _ _ heq hnc => by cases heq; rw [hc] at hnc; cases hnc), (fun h => by cases h)⟩
        | resetU dst x _ lay cls mask =>
          dsimp only [List.nil_append]
          let bodyStmts : List Lir.Stmt :=
            mkDeadLoads x nextTmp (deadFields lay.nobj mask) ++
              mkShellStores x (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj ++
              mkDeadDecs l.decProc nextTmp (deadFields lay.nobj mask) ++
              [.assign dst (.arg (.v x))]
          obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
            ReuseChunkPos.firstBlock_of_expandStmts l rel term cold rest cur
              (nextTmp + (deadFields lay.nobj mask).length) params (bodyStmts.reverse ++ acc)
          refine ⟨blk, bodyStmts ++ post, h0, hpar, ?_, ?_, fun h => by cases h⟩
          · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hbody
          · intro _ _ heq hnc; cases heq; rw [hc] at hnc; cases hnc
        | reuse _ _ _ _ _ _ =>
          exact ⟨_, [], rfl, rfl, (by simp),
            (fun _ _ heq hnc => by cases heq; rw [hc] at hnc; cases hnc), (fun h => by cases h)⟩
        | reuseU dst slot _ lay cls args =>
          dsimp only [List.nil_append]
          let bodyStmts : List Lir.Stmt :=
            .store .w64 (cellAddr slot 0) (.imm (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1)) ::
              mkFieldStores slot 0 args ++ [.assign dst (.arg (.v slot))]
          obtain ⟨blk, post, h0, hpar, hbody, _, _⟩ :=
            ReuseChunkPos.firstBlock_of_expandStmts l rel term cold rest cur nextTmp params (bodyStmts.reverse ++ acc)
          refine ⟨blk, bodyStmts ++ post, h0, hpar, ?_, ?_, fun h => by cases h⟩
          · simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hbody
          · intro _ _ heq hnc; cases heq; rw [hc] at hnc; cases hnc
termination_by ss.length

private theorem decArr_b0 : Rt.Rc.Gen.decArr.blocks[0]? =
    some { term := .jump ⟨1, [.v 0, .imm 0]⟩ } := rfl
private theorem decArr_b1 : Rt.Rc.Gen.decArr.blocks[1]? =
    some { params := [1, 2], term := .br .tnz .w64 (.v 1) (.imm 1) ⟨6, [.v 2]⟩ ⟨2, []⟩ } := rfl
private theorem decArr_b6 : Rt.Rc.Gen.decArr.blocks[6]? =
    some { params := [8], term := .br .eq .w64 (.v 8) (.imm 0) ⟨10, []⟩ ⟨7, []⟩ } := rfl
private theorem decArr_b10 : Rt.Rc.Gen.decArr.blocks[10]? = some { term := .ret [] } := rfl

/-- `Gen.decArr` on an odd immediate (`tnz v 1 = true`) returns immediately in 0 ticks. -/
theorem decArr_imm_star_reuse {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {mem : X86.Memory} {ctx v : Lir.Word} {caller : Lir.Frame} {rest : List Lir.Frame}
    (htag : Lir.Cond.holds .tnz .w64 v 1 = true) (hcDsts : caller.dsts = []) :
    Sem.Star (Lir.semStep raw)
      { mem, ctx, stack := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 v } :: caller :: rest }
      0 { mem, ctx, stack := { caller with dsts := [] } :: rest } := by
  let e0 : Lir.Env := ({} : Lir.Env).insert 0 v
  let e1 : Lir.Env := (e0.insert 1 v).insert 2 0
  let e2 : Lir.Env := e1.insert 8 0
  have he1_1 : e1[1]? = some v := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e0]
  have he1_2 : e1[2]? = some 0 := by simp [e1]
  have h0 : Lir.semStep raw { mem, ctx, stack := { fn := l.decProc, label := 0, pos := 0, env := e0 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 1, pos := 0, env := e1 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := { fn := l.decProc, label := 0, pos := 0, env := e0 }) hr.decProc decArr_b0 rfl]
    simp [Lir.takeEdge, Lir.evalArgs, Lir.Arg.eval, decArr_b1, Lir.bindParams, e0, e1]
  have h1 : Lir.semStep raw { mem, ctx, stack := { fn := l.decProc, label := 1, pos := 0, env := e1 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := e2 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := { fn := l.decProc, label := 1, pos := 0, env := e1 }) hr.decProc decArr_b1 rfl]
    simp [Lir.Arg.eval, he1_1, he1_2, htag, Lir.takeEdge, Lir.evalArgs, decArr_b6, Lir.bindParams, e2]
  have h2 : Lir.semStep raw { mem, ctx, stack := { fn := l.decProc, label := 6, pos := 0, env := e2 } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := e2 } :: caller :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := { fn := l.decProc, label := 6, pos := 0, env := e2 }) hr.decProc decArr_b6 rfl]
    have h00 : Lir.Cond.holds .eq .w64 0 0 = true := by decide
    simp [Lir.Arg.eval, e2, h00, Lir.takeEdge, Lir.evalArgs, decArr_b10, Lir.bindParams]
  have h3 : Lir.semStep raw { mem, ctx, stack := { fn := l.decProc, label := 10, pos := 0, env := e2 } :: caller :: rest } =
      .next { mem, ctx, stack := { caller with dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := { fn := l.decProc, label := 10, pos := 0, env := e2 }) hr.decProc decArr_b10 rfl]
    simp [Lir.evalArgs, hcDsts, Lir.bindParams]
  exact .free h0 (.free h1 (.free h2 (.free h3 (.refl _))))

/-! ## `allocProc` & `isUniqueProc` execution over `ArrReuseRuntimeFuncs` -/

theorem raw_arrAllocProc_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {idx : Nat} {c : Lam.CtorInfo} {lay : Rt.Rc.CellLayout} {cls : Nat}
    {ctx : Lir.Word} {mem : X86.Memory} {caller : Lir.Frame} {rest : List Lir.Frame}
    {dst : Lir.VReg}
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hok : lay.ok = true)
    (hdst : caller.dsts = [dst]) :
    let pFr0 : Lir.Frame := { fn := l.allocProc idx, label := 0, pos := 0, env := {} }
    match evalAllocReserve lay cls mem ctx with
    | .ok addr mem₂ =>
      Sem.Star (Lir.semStep raw) { mem, ctx, stack := pFr0 :: caller :: rest } 0
        { mem := mem₂, ctx, stack := { caller with env := caller.env.insert dst addr, dsts := [] } :: rest }
    | .oom =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := pFr0 :: caller :: rest } 0 (.resource .heap)
    | .stuck =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := pFr0 :: caller :: rest } 0 .stuck := by
  intro pFr0
  have hprocF : raw.funcs[l.allocProc idx]? = some (Rt.Rc.Gen.allocFunc lay cls) := by
    have := hr.allocProc idx c hc
    rw [← hlay, Rt.Rc.Gen.alloc_eq hok hcls] at this
    exact this
  let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
  have hfinish : ∀ (addr : Lir.Word) (mem₁ : X86.Memory) (envP : Lir.Env),
      match mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
      | .error _ =>
        Sem.Reaches (Lir.semStep raw)
          { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: caller :: rest } 0 .stuck
      | .ok mem₂ =>
        Sem.Star (Lir.semStep raw)
          { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: caller :: rest } 0
          { mem := mem₂, ctx, stack := { caller with env := caller.env.insert dst addr, dsts := [] } :: rest } := by
    intro addr mem₁ envP
    cases hwH : mem₁.write? .w64 (addr + Lir.dispWord 0) hdr with
    | error _ =>
      dsimp only
      apply Sem.Reaches.final
      have hst : Lir.step raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: caller :: rest } = .stuck := by
        unfold Lir.step
        simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec,
          addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH]
      rw [Lir.semStep, hst]; exact .stuck
    | ok mem₂ =>
      dsimp only
      have s5_0 : Lir.semStep raw
          { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr } :: caller :: rest } =
          .next { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 5, pos := 0, env := envP.insert 5 addr })
          hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
          (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec,
            addr_cell (envP.insert 5 addr) ctx 5 addr 0 (by simp), Lir.Arg.eval, hdr, hwH])
      have s5_1 : Lir.semStep raw
          { mem := mem₂, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr } :: caller :: rest } =
          .next { mem := mem₂, ctx, stack := { caller with env := caller.env.insert dst addr, dsts := [] } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 5, pos := 1, env := envP.insert 5 addr })
          hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams]
      exact .free s5_0 (.free s5_1 (.refl _))
  unfold evalAllocReserve
  dsimp only
  cases hload0 : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord (Int.ofNat (8 * cls))) with
  | none =>
    dsimp only
    apply Sem.Reaches.final
    have hst : Lir.step raw { mem, ctx, stack := pFr0 :: caller :: rest } = .stuck := by
      unfold Lir.step
      have h0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]? = some (Rt.Rc.Gen.allocFunc lay cls).blocks[0]! := rfl
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0] =
          .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      simp only [hprocF, pFr0, h0, hlt0, ↓reduceDIte, hget0,
        Lir.Stmt.exec, Lir.Rhs.eval, Rt.Rc.Procs.ctx, addr_ctx, Option.bind_eq_bind, Option.bind_some,
        Option.bind_none, hload0]
    rw [Lir.semStep, hst]; exact .stuck
  | some p0 =>
    dsimp only
    let e0 : Lir.Env := ({} : Lir.Env).insert 0 p0
    have s0 : Lir.semStep raw { mem, ctx, stack := pFr0 :: caller :: rest } =
        .next { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      have hlt0 : 0 < (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body.size := by simp [Rt.Rc.Gen.allocFunc]
      have hget0 : (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!.body[0]'hlt0 =
          .assign 0 (.load .w64 .zero (Rt.Rc.Procs.ctx (Int.ofNat (8 * cls)))) := rfl
      exact Lir.step_stmt (fr := pFr0) (B := (Rt.Rc.Gen.allocFunc lay cls).blocks[0]!)
        hprocF rfl hlt0 hget0 rfl
        (by simp only [Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx,
          Option.bind_eq_bind, Option.bind_some, hload0, pFr0, e0])
    by_cases hp0 : Lir.Cond.holds .eq .w64 p0 0 = true
    · simp only [hp0, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
          e0, hp0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hlb : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.bumpOff) with
      | none =>
        dsimp only
        refine .free s0 (.free s1 (.final ?_))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: caller :: rest } = .stuck := by
          unfold Lir.step
          simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb]
        rw [Lir.semStep, hst]; exact .stuck
      | some b0 =>
        dsimp only
        let e2 := e0.insert 2 b0
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 } :: caller :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: caller :: rest } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
            (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hlb, e2])
        cases hll : Lir.loadWord mem .w64 .zero (ctx + Lir.dispWord Rt.limitOff) with
        | none =>
          dsimp only
          refine .free s0 (.free s1 (.free s2 (.final ?_)))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: caller :: rest } = .stuck := by
            unfold Lir.step
            simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll]
          rw [Lir.semStep, hst]; exact .stuck
        | some lim =>
          dsimp only
          let e3 := e2.insert 3 lim
          have he3_2 : e3[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e2]
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 } :: caller :: rest } =
              .next { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: caller :: rest } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 2, pos := 1, env := e2 })
              hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
              (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Lir.Stmt.exec, Lir.Rhs.eval, addr_ctx, hll, e3])
          cases hovf : Lir.Ovf.eval .addC b0 (UInt64.ofNat (Rt.Rc.classBytes cls)) with
          | mk b1 ovf =>
            dsimp only
            let e4 := e3.insert 4 b1
            cases ovf with
            | true =>
              simp only [↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: caller :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: caller :: rest } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
                  he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              refine .free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.final ?_)))))
              have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: caller :: rest } = .fail .heap := by
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
              rw [Lir.semStep, hst]; exact .fail
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have s4 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 } :: caller :: rest } =
                  .next { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: caller :: rest } false := by
                apply Lir.semStep_next.mpr
                rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 2, pos := 2, env := e3 }) hprocF (by rfl) (by rfl)]
                simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
                  he3_2, hovf, Lir.takeEdge, Lir.evalArgs, Lir.bindParams, e4]
              have he4_3 : e4[3]? = some lim := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e3]
              have he4_2 : e4[2]? = some b0 := by rw [Lir.env_insert_ne _ _ (by decide)]; exact he3_2
              by_cases hule : Lir.Cond.holds .ule .w64 b1 lim = true
              · simp only [hule, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: caller :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: caller :: rest } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                    e4, he4_3, hule, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                cases hwb : mem.write? .w64 (ctx + Lir.dispWord Rt.bumpOff) b1 with
                | error _ =>
                  dsimp only
                  refine .free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))
                  have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: caller :: rest } = .stuck := by
                    unfold Lir.step
                    simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec,
                      addr_ctx, Lir.Arg.eval, e4, hwb]
                  rw [Lir.semStep, hst]; exact .stuck
                | ok mem₁ =>
                  dsimp only
                  have s6 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 } :: caller :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: caller :: rest } false := by
                    apply Lir.semStep_next.mpr
                    exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 4, pos := 0, env := e4 })
                      hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
                      (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, Lir.Stmt.exec,
                        addr_ctx, Lir.Arg.eval, e4, hwb])
                  have s7 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 } :: caller :: rest } =
                      .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e4.insert 5 b0 } :: caller :: rest } false := by
                    apply Lir.semStep_next.mpr
                    rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 4, pos := 1, env := e4 }) hprocF (by rfl) (by rfl)]
                    simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                      he4_2, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                  have hf := hfinish b0 mem₁ e4
                  cases hwH : mem₁.write? .w64 (b0 + Lir.dispWord 0) hdr with
                  | error _ =>
                    rw [hwH] at hf
                    exact .free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))
                  | ok mem₂ =>
                    rw [hwH] at hf
                    exact .free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.free s6 (.free s7 hf)))))))
              · have huleF : Lir.Cond.holds .ule .w64 b1 lim = false := by simpa using hule
                simp only [huleF, Bool.false_eq_true, ↓reduceIte]
                have s5 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 } :: caller :: rest } =
                    .next { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: caller :: rest } false := by
                  apply Lir.semStep_next.mpr
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 3, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]
                  simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
                    e4, he4_3, huleF, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
                refine .free s0 (.free s1 (.free s2 (.free s3 (.free s4 (.free s5 (.final ?_))))))
                have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 } :: caller :: rest } = .fail .heap := by
                  rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 6, pos := 0, env := e4 }) hprocF (by rfl) (by rfl)]; rfl
                rw [Lir.semStep, hst]; exact .fail
    · have hp0F : Lir.Cond.holds .eq .w64 p0 0 = false := by simpa using hp0
      simp only [hp0F, Bool.false_eq_true, ↓reduceIte]
      have s1 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 0, pos := 1, env := e0 }) hprocF (by rfl) (by rfl)]
        simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
          e0, hp0F, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
      cases hln : Lir.loadWord mem .w64 .zero (p0 + Lir.dispWord 0) with
      | none =>
        dsimp only
        refine .free s0 (.free s1 (.final ?_))
        have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: caller :: rest } = .stuck := by
          unfold Lir.step
          simp [hprocF, Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
            addr_cell e0 ctx 0 p0 0 (by simp [e0]), hln]
        rw [Lir.semStep, hst]; exact .stuck
      | some nextH =>
        dsimp only
        let e1 := e0.insert 1 nextH
        have he1_0 : e1[0]? = some p0 := by rw [Lir.env_insert_ne _ _ (by decide)]; simp [e0]
        have s2 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 } :: caller :: rest } =
            .next { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: caller :: rest } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 0, env := e0 })
            hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
            (by simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
              addr_cell e0 ctx 0 p0 0 (by simp [e0]), hln, e1])
        cases hwh : mem.write? .w64 (ctx + Lir.dispWord (Int.ofNat (8 * cls))) nextH with
        | error _ =>
          dsimp only
          refine .free s0 (.free s1 (.free s2 (.final ?_)))
          have hst : Lir.step raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: caller :: rest } = .stuck := by
            unfold Lir.step
            simp only [hprocF, Rt.Rc.Gen.allocFunc, List.size_toArray, List.length_cons, List.length_nil,
              show 1 < 7 by decide, ↓reduceDIte, Array.getElem?_eq_getElem, List.getElem_toArray,
              List.getElem_cons_succ, List.getElem_cons_zero, show 1 < 2 by decide,
              Lir.Stmt.exec, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v, addr_ctx, Lir.Arg.eval,
              e1, Lir.env_insert_self, Option.bind_eq_bind, Option.bind_some, hwh]
          rw [Lir.semStep, hst]; exact .stuck
        | ok mem₁ =>
          dsimp only
          have s3 : Lir.semStep raw { mem, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 } :: caller :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: caller :: rest } false := by
            apply Lir.semStep_next.mpr
            exact Lir.step_stmt (fr := { fn := l.allocProc idx, label := 1, pos := 1, env := e1 })
              hprocF (by rfl) (by simp [Rt.Rc.Gen.allocFunc]) rfl rfl
              (by simp only [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.ctx, Rt.Rc.Procs.v,
                List.getElem_toArray, List.getElem_cons_succ, List.getElem_cons_zero,
                Lir.Stmt.exec, addr_ctx, Lir.Arg.eval, e1, Lir.env_insert_self,
                Option.bind_eq_bind, Option.bind_some, hwh])
          have s4 : Lir.semStep raw { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 } :: caller :: rest } =
              .next { mem := mem₁, ctx, stack := { fn := l.allocProc idx, label := 5, pos := 0, env := e1.insert 5 p0 } :: caller :: rest } false := by
            apply Lir.semStep_next.mpr
            rw [Lir.step_term (fr := { fn := l.allocProc idx, label := 1, pos := 2, env := e1 }) hprocF (by rfl) (by rfl)]
            simp [Rt.Rc.Gen.allocFunc, Rt.Rc.Procs.v, Rt.Rc.Procs.to, Lir.Arg.eval,
              he1_0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
          have hf := hfinish p0 mem₁ e1
          cases hwH : mem₁.write? .w64 (p0 + Lir.dispWord 0) hdr with
          | error _ =>
            rw [hwH] at hf
            exact .free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))
          | ok mem₂ =>
            rw [hwH] at hf
            exact .free s0 (.free s1 (.free s2 (.free s3 (.free s4 hf))))

theorem exec_arrIsUniqueProc {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {xVal ctx : Lir.Word} {mem : X86.Memory} {caller : Lir.Frame} {rest : List Lir.Frame}
    {dst : Lir.VReg} (hdst : caller.dsts = [dst]) :
    let uFr : Lir.Frame := { fn := arrIsUniqueProc l, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
    match evalUniqueCheck xVal mem with
    | .unique =>
      Sem.Star (Lir.semStep raw) { mem, ctx, stack := uFr :: caller :: rest } 0
        { mem, ctx, stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: rest }
    | .shared =>
      Sem.Star (Lir.semStep raw) { mem, ctx, stack := uFr :: caller :: rest } 0
        { mem, ctx, stack := { caller with env := caller.env.insert dst 0, dsts := [] } :: rest }
    | .stuck =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := uFr :: caller :: rest } 0 .stuck := by
  intro uFr
  have huF := hr.isUniqueProc
  unfold evalUniqueCheck
  by_cases htag : Lir.Cond.holds .tnz .w64 xVal 1 = true
  · simp only [htag, ↓reduceIte]
    have s0 : Lir.semStep raw { mem, ctx, stack := uFr :: caller :: rest } =
        .next { mem, ctx, stack := { uFr with label := 3 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := uFr) huF rfl rfl]
      simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, uFr,
        Lir.Arg.eval, htag, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
    have s1 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 3 } :: caller :: rest } =
        .next { mem, ctx, stack := { caller with env := caller.env.insert dst 0, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { uFr with label := 3 }) huF rfl rfl]
      simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.i, Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams]
    exact .free s0 (.free s1 (.refl _))
  · have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by simpa using htag
    simp only [htagF, Bool.false_eq_true, ↓reduceIte]
    have s0 : Lir.semStep raw { mem, ctx, stack := uFr :: caller :: rest } =
        .next { mem, ctx, stack := { uFr with label := 1 } :: caller :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := uFr) huF rfl rfl]
      simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, uFr,
        Lir.Arg.eval, htagF, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
    have hub1 : Rt.Rc.Gen.isUnique.blocks[1]? =
        some { body := #[.assign 1 (.load .w32 .zero (Rt.Rc.Procs.cellAddr 0 4))],
               term := .br .eq .w32 (.v 1) (.imm 0) ⟨2, []⟩ ⟨3, []⟩ } := rfl
    cases hload : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | none =>
      dsimp only
      refine .free s0 (.final ?_)
      have hst : Lir.step raw { mem, ctx, stack := { uFr with label := 1 } :: caller :: rest } = .stuck := by
        unfold Lir.step
        simp [uFr, huF, hub1, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
          addr_cell uFr.env ctx 0 xVal 4 (by simp [uFr]), hload]
      rw [Lir.semStep, hst]; exact .stuck
    | some cnt =>
      dsimp only
      let env1 := uFr.env.insert 1 cnt
      have s1 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 1 } :: caller :: rest } =
          .next { mem, ctx, stack := { uFr with label := 1, pos := 1, env := env1 } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { uFr with label := 1 }) (ρ' := env1) (mem' := mem)
          huF hub1 (by simp [uFr]) rfl rfl
          (by simp [uFr, Rt.Rc.Procs.cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
            addr_cell uFr.env ctx 0 xVal 4 (by simp [uFr]), hload, env1])
      by_cases hz : (X86.Width.w32.truncate cnt).toNat = 0
      · simp only [hz, ↓reduceIte]
        have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = true := by rw [w32_eq_zero]; simp [hz]
        have s2 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 1, pos := 1, env := env1 } :: caller :: rest } =
            .next { mem, ctx, stack := { uFr with label := 2, pos := 0, env := env1 } :: caller :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { uFr with label := 1, pos := 1, env := env1 }) huF rfl rfl]
          simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
            env1, heq0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
        have s3 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 2, pos := 0, env := env1 } :: caller :: rest } =
            .next { mem, ctx, stack := { caller with env := caller.env.insert dst 1, dsts := [] } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { uFr with label := 2, pos := 0, env := env1 }) huF rfl rfl]
          simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.i, Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams]
        exact .free s0 (.free s1 (.free s2 (.free s3 (.refl _))))
      · simp only [hz, ↓reduceIte]
        have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = false := by rw [w32_eq_zero]; simp [hz]
        have s2 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 1, pos := 1, env := env1 } :: caller :: rest } =
            .next { mem, ctx, stack := { uFr with label := 3, pos := 0, env := env1 } :: caller :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { uFr with label := 1, pos := 1, env := env1 }) huF rfl rfl]
          simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.v, Rt.Rc.Procs.i, Rt.Rc.Procs.to, Lir.Arg.eval,
            env1, heq0, Lir.takeEdge, Lir.evalArgs, Lir.bindParams]
        have s3 : Lir.semStep raw { mem, ctx, stack := { uFr with label := 3, pos := 0, env := env1 } :: caller :: rest } =
            .next { mem, ctx, stack := { caller with env := caller.env.insert dst 0, dsts := [] } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { uFr with label := 3, pos := 0, env := env1 }) huF rfl rfl]
          simp [Rt.Rc.Gen.isUnique, Rt.Rc.Procs.i, Lir.evalArgs, Lir.Arg.eval, hdst, Lir.bindParams]
        exact .free s0 (.free s1 (.free s2 (.free s3 (.refl _))))

/-! ## `reuseU` and `reuse` (hot & cold) execution -/

private theorem mkReuseU_stores_eq (n : Nat) (hdr : UInt64) :
    (Lir.Stmt.store .w64 { base := some (.v 0), disp := 0 } (.imm hdr) ::
      (List.range n).map fun j =>
        Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))) =
      Lir.Stmt.store .w64 (cellAddr 0 0) (.imm hdr) ::
        mkFieldStores 0 0 ((List.range n).map fun j => Lir.Arg.v (j + 1)) := by
  congr 1
  have haux : ∀ k m, ((List.range' k m).map fun j =>
      Lir.Stmt.store .w64 { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))) =
      mkFieldStores 0 k ((List.range' k m).map fun j => Lir.Arg.v (j + 1)) := by
    intro k m; induction m generalizing k with
    | zero => rfl
    | succ m ih =>
      simp only [List.range'_succ, List.map_cons, mkFieldStores, cellAddr]
      exact congrArg _ (ih (k + 1))
  rw [List.range_eq_range']; exact haux 0 n

private theorem evalArgs_range_v (ρ : Lir.Env) :
    ∀ (k : Nat) (vs : List Lir.Word),
      (∀ i, (hi : i < vs.length) → ρ[k + i + 1]? = some vs[i]) →
      Lir.evalArgs ρ ((List.range' k vs.length).map fun j => Lir.Arg.v (j + 1)) = some vs
  | _, [], _ => rfl
  | k, v :: vs, h => by
    simp only [List.length_cons, List.range'_succ, List.map_cons, Lir.evalArgs, List.mapM_cons,
      Lir.Arg.eval, Option.bind_eq_bind]
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    rw [h0]; simp only [Option.bind_some]
    have ih := evalArgs_range_v ρ (k + 1) vs (fun i hi => by
      have := h (i + 1) (by simp; omega)
      have hidx : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
      simpa [hidx] using this)
    rw [show List.mapM (Lir.Arg.eval ρ) ((List.range' (k + 1) vs.length).map fun j => Lir.Arg.v (j + 1)) =
      some vs from ih]
    rfl

theorem raw_arrReuseU_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst slot : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {slotVal : Lir.Word} {vals : List Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hlen : args.length = c.arity)
    (hstmt : B.body[fr.pos] = .call [dst] (arrReuseUWrapper l idx) (.v slot :: args))
    (hslot : fr.env[slot]? = some slotVal)
    (hargs : Lir.evalArgs fr.env args = some vals) :
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    match writeReuseMem mem slotVal hdr vals with
    | some mem' =>
      ∃ s₁, Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
        Sem.Star (Lir.semStep raw) s₁ 0
          { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst slotVal, dsts := [] } :: rest }
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck := by
  intro hdr
  have hvlen : vals.length = c.arity := by have := evalArgs_length hargs; omega
  have hfullArgs : Lir.evalArgs fr.env (.v slot :: args) = some (slotVal :: vals) := by
    simp only [Lir.evalArgs, List.mapM_cons, Lir.Arg.eval, hslot, Option.bind_eq_bind, Option.bind_some]
    rw [show List.mapM (Lir.Arg.eval fr.env) args = some vals from hargs]; rfl
  obtain ⟨wEnv, hwBind, _, hwLookup⟩ :=
    bindParams_range_lookup (c.arity + 1) 0 (slotVal :: vals) {} (by simp [hvlen])
  rw [← List.range_eq_range'] at hwBind
  have hwrapF : raw.funcs[arrReuseUWrapper l idx]? = some (mkReuseUWrapper lay cls) := by
    rw [hlay]; exact hr.reuseUWrap idx c cls hc (by rwa [← hlay])
  have hnobj : lay.nobj = c.arity := by rw [hlay]; rfl
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := arrReuseUWrapper l idx, label := 0, pos := 0, env := wEnv }
  have hstep1 : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call hF hB hpos hstmt hfullArgs
      (by simp [Lir.enter, hwrapF, mkReuseUWrapper, hnobj, hwBind, wFr0])
  have hw0 : wEnv[0]? = some slotVal := by simpa using hwLookup 0 (by omega)
  have hwa : Lir.evalArgs wEnv ((List.range c.arity).map fun j => Lir.Arg.v (j + 1)) = some vals := by
    rw [List.range_eq_range', ← hvlen]
    exact evalArgs_range_v wEnv 0 vals (fun i hi => by
      have h1 := hwLookup (i + 1) (by omega)
      simpa [Nat.add_comm] using h1)
  have hblk0 : (mkReuseUWrapper lay cls).blocks[0]? = some (mkReuseUWrapper lay cls).blocks[0]! := rfl
  have hbody0 : (mkReuseUWrapper lay cls).blocks[0]!.body.toList =
      [] ++ (.store .w64 (cellAddr 0 0) (.imm hdr) ::
        mkFieldStores 0 0 ((List.range c.arity).map fun j => Lir.Arg.v (j + 1))) ++ [] := by
    simp only [mkReuseUWrapper, hnobj, List.nil_append, List.append_nil, Array.getElem!_eq_getD,
      Array.getD, List.size_toArray, List.length_cons, List.length_nil, Nat.zero_lt_succ, ↓reduceDIte]
    simpa [hdr, hnobj] using mkReuseU_stores_eq c.arity hdr
  have hwr := exec_writeReuse (p := raw) (F := mkReuseUWrapper lay cls)
    (B := (mkReuseUWrapper lay cls).blocks[0]!) (fn := arrReuseUWrapper l idx) (lbl := 0)
    (base := 0) (addr := slotVal) (hdr := hdr) (ctx := ctx) (rest := caller' :: rest)
    hwrapF hblk0 hw0 hbody0 hwa (mem := mem)
  cases hwm : writeReuseMem mem slotVal hdr vals with
  | none =>
    rw [hwm] at hwr
    exact .charge hstep1 (by simpa [wFr0] using hwr)
  | some mem' =>
    rw [hwm] at hwr
    have sRet : Lir.semStep raw
        { mem := mem', ctx, stack := { fn := arrReuseUWrapper l idx, label := 0, pos := 1 + c.arity, env := wEnv, dsts := [] } :: caller' :: rest } =
        .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst slotVal, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fn := arrReuseUWrapper l idx, label := 0, pos := 1 + c.arity, env := wEnv, dsts := [] })
        hwrapF hblk0 (by simp [mkReuseUWrapper, hnobj]; omega)]
      simp [mkReuseUWrapper, Lir.evalArgs, Lir.Arg.eval, hw0, Lir.bindParams, caller']
    have hwr' : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: caller' :: rest } 0
        { mem := mem', ctx, stack := { fn := arrReuseUWrapper l idx, label := 0, pos := 1 + c.arity, env := wEnv, dsts := [] } :: caller' :: rest } := by
      simpa [wFr0, List.length_map, List.length_range] using hwr
    exact ⟨_, hstep1, hwr'.trans (.free sRet (.refl _))⟩

theorem inl_arrReuseU_exec {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst slot : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {slotVal : Lir.Word} {vals : List Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrReuseUWrapper l idx) (.v slot :: args) :: restStmts)
    (hclsSite : classifyReuse l (.call [dst] (arrReuseUWrapper l idx) (.v slot :: args)) =
      some (.reuseU dst slot idx lay cls args))
    (hposB : rawPos < B.body.size)
    (hgetB : B.body[rawPos] = .call [dst] (arrReuseUWrapper l idx) (.v slot :: args))
    (hslot : fr.env[slot]? = some slotVal)
    (hargs : Lir.evalArgs fr.env args = some vals) :
    let inl := inlineReuseProgram l raw
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    ReuseChunkPos l F b B (rawPos + 1) fr.label (fr.pos + (2 + args.length)) ∧
    match writeReuseMem mem slotVal hdr vals with
    | some mem' =>
      ∃ s₂, Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
        Sem.Star (Lir.semStep inl) s₂ 0
          { mem := mem', ctx, stack := { fr with pos := fr.pos + (2 + args.length), env := fr.env.insert dst slotVal, dsts := [] } :: rest }
    | none =>
      Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 .stuck := by
  intro inl hdr
  have hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrReuseUWrapper l idx) (.v slot :: args)) s2 = none :=
    fun s2 _ _ => by simp [classifyReusePair, hclsSite]
  let bodyStmts : List Lir.Stmt :=
    .store .w64 (cellAddr slot 0) (.imm hdr) :: mkFieldStores slot 0 args ++ [.assign dst (.arg (.v slot))]
  have hbodyLen : bodyStmts.length = 2 + args.length := by
    simp [bodyStmts, mkFieldStores_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts fr.label tmp params (bodyStmts.reverse ++ acc) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
    simp [stepReuseSingle, hclsSite, bodyStmts, hdr]
  have cpNext : ReuseChunkAt l F b B (rawPos + 1) fr.label (fr.pos + (2 + args.length)) tmp params
      (bodyStmts.reverse ++ acc) restStmts := {
    bLookup := hcp.bLookup
    tmpGe := hcp.tmpGe
    split := by
      have htake : B.body.toList.take (rawPos + 1) =
          B.body.toList.take rawPos ++ [.call [dst] (arrReuseUWrapper l idx) (.v slot :: args)] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB, hgetB]; simp
      rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => hcp.blocksMatch k blk (by rw [hexp]; exact hk)
    inPosEq := by rw [hcp.inPosEq, List.length_append, List.length_reverse, hbodyLen]; omega
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_nonPair hnp, reuseStmtExtra, hclsSite] at this
      simpa [reuseSiteExtra] using this }
  refine ⟨⟨_, _, _, _, cpNext⟩, ?_⟩
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  obtain ⟨blk, post, h0, _, hblkBody, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold restStmts fr.label tmp params
      (bodyStmts.reverse ++ acc)
  have hblk : (inlineReuseFunc l F).blocks[fr.label]? = some blk := by
    simpa using cpNext.blocksMatch 0 blk h0
  have hbodySplit : blk.body.toList = acc.reverse ++
      (.store .w64 (cellAddr slot 0) (.imm hdr) :: mkFieldStores slot 0 args) ++
      ([.assign dst (.arg (.v slot))] ++ post) := by
    simpa [bodyStmts, List.reverse_append, List.reverse_reverse, List.append_assoc] using hblkBody
  have hwr := exec_writeReuse (p := inl) (F := inlineReuseFunc l F) (B := blk) (fn := fr.fn) (lbl := fr.label)
    (base := slot) (addr := slotVal) (hdr := hdr) (ctx := ctx) (rest := rest)
    hF' hblk hslot hbodySplit hargs (mem := mem)
  have hpreLen : acc.reverse.length = fr.pos := by rw [List.length_reverse, ← hcp.inPosEq]
  have hfrEq : ({ fn := fr.fn, label := fr.label, pos := acc.reverse.length, env := fr.env, dsts := [] } : Lir.Frame) = fr := by
    cases fr; simp only [hpreLen] at *; subst hdsts; rfl
  cases hwm : writeReuseMem mem slotVal hdr vals with
  | none =>
    rw [hwm] at hwr
    rwa [hfrEq] at hwr
  | some mem' =>
    rw [hwm] at hwr
    have hposAsn : fr.pos + (1 + args.length) < blk.body.size := by
      have := congrArg List.length hbodySplit
      simp only [Array.length_toList, List.length_append, List.length_cons, mkFieldStores_length, hpreLen] at this
      omega
    have hgetAsn : blk.body[fr.pos + (1 + args.length)] = .assign dst (.arg (.v slot)) := by
      have h1 : blk.body.toList[fr.pos + (1 + args.length)]? = some (.assign dst (.arg (.v slot))) := by
        rw [hbodySplit]
        have hlen1 : (acc.reverse ++ (.store .w64 (cellAddr slot 0) (.imm hdr) :: mkFieldStores slot 0 args)).length =
            fr.pos + (1 + args.length) := by
          simp [hpreLen, mkFieldStores_length]; omega
        rw [List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hposAsn, Option.some.injEq] at h1
      exact h1
    have sAsn : Lir.semStep inl
        { mem := mem', ctx, stack := { fr with pos := fr.pos + (1 + args.length), dsts := [] } :: rest } =
        .next { mem := mem', ctx, stack := { fr with pos := fr.pos + (2 + args.length), env := fr.env.insert dst slotVal, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      have h1 := Lir.step_stmt (fr := { fr with pos := fr.pos + (1 + args.length), dsts := [] })
        (mem := mem') (ctx := ctx) (rest := rest) (ρ' := fr.env.insert dst slotVal) (mem' := mem')
        hF' hblk hposAsn hgetAsn rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hslot])
      have hidx : fr.pos + (1 + args.length) + 1 = fr.pos + (2 + args.length) := by omega
      simpa [hidx] using h1
    have hstar : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
        { mem := mem', ctx, stack := { fr with pos := fr.pos + (2 + args.length), env := fr.env.insert dst slotVal, dsts := [] } :: rest } := by
      have hwr' : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
          { mem := mem', ctx, stack := { fr with pos := fr.pos + (1 + args.length), dsts := [] } :: rest } := by
        have h2 : { fn := fr.fn, label := fr.label, pos := acc.reverse.length + (1 + args.length), env := fr.env, dsts := [] } =
            { fr with pos := fr.pos + (1 + args.length), dsts := [] } := by
          cases fr; simp [hpreLen]
        rwa [hfrEq, h2] at hwr
      exact hwr'.trans (.free sAsn (.refl _))
    exact star_zero_split hstar (fun heq => by
      have hst := congrArg (fun s => (s.stack.head?.map (·.pos))) heq
      simp at hst)

theorem raw_arrReuse_hot_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst slot : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {slotVal : Lir.Word} {vals : List Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hlen : args.length = c.arity)
    (hstmt : B.body[fr.pos] = .call [dst] (arrReuseWrapper l idx) (.v slot :: args))
    (hslot : fr.env[slot]? = some slotVal)
    (hargs : Lir.evalArgs fr.env args = some vals)
    (hcell : Lir.Cond.holds .tnz .w64 slotVal 1 = false) :
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    match writeReuseMem mem slotVal hdr vals with
    | some mem' =>
      ∃ s₁, Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
        Sem.Star (Lir.semStep raw) s₁ 0
          { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst slotVal, dsts := [] } :: rest }
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck := by
  intro hdr
  have hvlen : vals.length = c.arity := by have := evalArgs_length hargs; omega
  have hfullArgs : Lir.evalArgs fr.env (.v slot :: args) = some (slotVal :: vals) := by
    simp only [Lir.evalArgs, List.mapM_cons, Lir.Arg.eval, hslot, Option.bind_eq_bind, Option.bind_some]
    rw [show List.mapM (Lir.Arg.eval fr.env) args = some vals from hargs]; rfl
  obtain ⟨wEnv, hwBind, _, hwLookup⟩ :=
    bindParams_range_lookup (c.arity + 1) 0 (slotVal :: vals) {} (by simp [hvlen])
  rw [← List.range_eq_range'] at hwBind
  have hwrapF : raw.funcs[arrReuseWrapper l idx]? = some (mkReuseWrapper (l.allocProc idx) lay cls) := by
    rw [hlay]; exact hr.reuseWrap idx c cls hc (by rwa [← hlay])
  have hnobj : lay.nobj = c.arity := by rw [hlay]; rfl
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := arrReuseWrapper l idx, label := 0, pos := 0, env := wEnv }
  have hstep1 : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call hF hB hpos hstmt hfullArgs
      (by simp [Lir.enter, hwrapF, mkReuseWrapper, hnobj, hwBind, wFr0])
  have hw0 : wEnv[0]? = some slotVal := by simpa using hwLookup 0 (by omega)
  have hblk0 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ } := rfl
  have hblk1 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[1]? =
      some (mkReuseWrapper (l.allocProc idx) lay cls).blocks[1]! := rfl
  have hstepBr : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := { fn := arrReuseWrapper l idx, label := 1, pos := 0, env := wEnv } :: caller' :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := wFr0) hwrapF hblk0 rfl]
    simp [wFr0, Lir.Arg.eval, hw0, hcell, Lir.takeEdge, Lir.evalArgs, mkReuseWrapper, Lir.bindParams]
  have hwa : Lir.evalArgs wEnv ((List.range c.arity).map fun j => Lir.Arg.v (j + 1)) = some vals := by
    rw [List.range_eq_range', ← hvlen]
    exact evalArgs_range_v wEnv 0 vals (fun i hi => by
      have h1 := hwLookup (i + 1) (by omega)
      simpa [Nat.add_comm] using h1)
  have hbody1 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[1]!.body.toList =
      [] ++ (.store .w64 (cellAddr 0 0) (.imm hdr) ::
        mkFieldStores 0 0 ((List.range c.arity).map fun j => Lir.Arg.v (j + 1))) ++ [] := by
    simp only [mkReuseWrapper, hnobj, List.nil_append, List.append_nil, Array.getElem!_eq_getD,
      Array.getD, List.size_toArray, List.length_cons, List.length_nil,
      show 1 < 3 by decide, ↓reduceDIte]
    simpa [hdr, hnobj] using mkReuseU_stores_eq c.arity hdr
  have hwr := exec_writeReuse (p := raw) (F := mkReuseWrapper (l.allocProc idx) lay cls)
    (B := (mkReuseWrapper (l.allocProc idx) lay cls).blocks[1]!) (fn := arrReuseWrapper l idx) (lbl := 1)
    (base := 0) (addr := slotVal) (hdr := hdr) (ctx := ctx) (rest := caller' :: rest)
    hwrapF hblk1 hw0 hbody1 hwa (mem := mem)
  cases hwm : writeReuseMem mem slotVal hdr vals with
  | none =>
    rw [hwm] at hwr
    exact .charge hstep1 (.free hstepBr (by simpa using hwr))
  | some mem' =>
    rw [hwm] at hwr
    have sRet : Lir.semStep raw
        { mem := mem', ctx, stack := { fn := arrReuseWrapper l idx, label := 1, pos := 1 + c.arity, env := wEnv, dsts := [] } :: caller' :: rest } =
        .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst slotVal, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fn := arrReuseWrapper l idx, label := 1, pos := 1 + c.arity, env := wEnv, dsts := [] })
        hwrapF hblk1 (by simp [mkReuseWrapper, hnobj]; omega)]
      simp [mkReuseWrapper, Lir.evalArgs, Lir.Arg.eval, hw0, Lir.bindParams, caller']
    have hwr' : Sem.Star (Lir.semStep raw)
        { mem, ctx, stack := { fn := arrReuseWrapper l idx, label := 1, pos := 0, env := wEnv } :: caller' :: rest } 0
        { mem := mem', ctx, stack := { fn := arrReuseWrapper l idx, label := 1, pos := 1 + c.arity, env := wEnv, dsts := [] } :: caller' :: rest } := by
      simpa [List.length_map, List.length_range] using hwr
    exact ⟨_, hstep1, .free hstepBr (hwr'.trans (.free sRet (.refl _)))⟩

theorem raw_arrReuse_cold_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst slot : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {slotVal : Lir.Word} {vals : List Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls) (hok : lay.ok = true) (hlen : args.length = c.arity)
    (hstmt : B.body[fr.pos] = .call [dst] (arrReuseWrapper l idx) (.v slot :: args))
    (hslot : fr.env[slot]? = some slotVal)
    (hargs : Lir.evalArgs fr.env args = some vals)
    (himm : Lir.Cond.holds .tnz .w64 slotVal 1 = true) :
    match evalAllocReserve lay cls mem ctx with
    | .ok addr mem₂ =>
      match writeFieldsMem mem₂ addr 0 vals with
      | some mem' =>
        ∃ s₁, Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
          Sem.Star (Lir.semStep raw) s₁ 1
            { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest }
      | none =>
        Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck
    | .oom =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 (.resource .heap)
    | .stuck =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  have hvlen : vals.length = c.arity := by have := evalArgs_length hargs; omega
  have hfullArgs : Lir.evalArgs fr.env (.v slot :: args) = some (slotVal :: vals) := by
    simp only [Lir.evalArgs, List.mapM_cons, Lir.Arg.eval, hslot, Option.bind_eq_bind, Option.bind_some]
    rw [show List.mapM (Lir.Arg.eval fr.env) args = some vals from hargs]; rfl
  obtain ⟨wEnv, hwBind, _, hwLookup⟩ :=
    bindParams_range_lookup (c.arity + 1) 0 (slotVal :: vals) {} (by simp [hvlen])
  rw [← List.range_eq_range'] at hwBind
  have hwrapF : raw.funcs[arrReuseWrapper l idx]? = some (mkReuseWrapper (l.allocProc idx) lay cls) := by
    rw [hlay]; exact hr.reuseWrap idx c cls hc (by rwa [← hlay])
  have hprocF : raw.funcs[l.allocProc idx]? = some (Rt.Rc.Gen.allocFunc lay cls) := by
    have := hr.allocProc idx c hc
    rw [← hlay, Rt.Rc.Gen.alloc_eq hok hcls] at this
    exact this
  have hnobj : lay.nobj = c.arity := by rw [hlay]; rfl
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := arrReuseWrapper l idx, label := 0, pos := 0, env := wEnv }
  have hstep1 : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call hF hB hpos hstmt hfullArgs
      (by simp [Lir.enter, hwrapF, mkReuseWrapper, hnobj, hwBind, wFr0])
  have hw0 : wEnv[0]? = some slotVal := by simpa using hwLookup 0 (by omega)
  have hblk0 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[0]? =
      some { term := .br .tnz .w64 (.v 0) (.imm 1) ⟨2, []⟩ ⟨1, []⟩ } := rfl
  have hblk2 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[2]? =
      some (mkReuseWrapper (l.allocProc idx) lay cls).blocks[2]! := rfl
  have hstepBr : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := { fn := arrReuseWrapper l idx, label := 2, pos := 0, env := wEnv } :: caller' :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := wFr0) hwrapF hblk0 rfl]
    simp [wFr0, Lir.Arg.eval, hw0, himm, Lir.takeEdge, Lir.evalArgs, mkReuseWrapper, Lir.bindParams]
  let pFr0 : Lir.Frame := { fn := l.allocProc idx, label := 0, pos := 0, env := {} }
  let wRet : Lir.Frame := { fn := arrReuseWrapper l idx, label := 2, pos := 1, env := wEnv, dsts := [c.arity + 1] }
  have hstepCall : Lir.semStep raw
      { mem, ctx, stack := { fn := arrReuseWrapper l idx, label := 2, pos := 0, env := wEnv } :: caller' :: rest } =
      .next { mem, ctx, stack := pFr0 :: wRet :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (fr := { fn := arrReuseWrapper l idx, label := 2, pos := 0, env := wEnv })
      (rs := [c.arity + 1]) (g := l.allocProc idx) (as := []) (vs := [])
      hwrapF hblk2 (by simp [mkReuseWrapper]) (by simp [mkReuseWrapper, hnobj])
      (by simp [Lir.evalArgs]) (by simp [Lir.enter, hprocF, Rt.Rc.Gen.allocFunc, Lir.bindParams, pFr0])
  have halloc := raw_arrAllocProc_exec hr hc hlay hcls hok (ctx := ctx) (mem := mem)
    (caller := wRet) (rest := caller' :: rest) (dst := c.arity + 1) rfl
  cases hres : evalAllocReserve lay cls mem ctx with
  | oom =>
    dsimp only
    rw [hres] at halloc
    exact .charge hstep1 (.free hstepBr (.charge hstepCall halloc))
  | stuck =>
    dsimp only
    rw [hres] at halloc
    exact .charge hstep1 (.free hstepBr (.charge hstepCall halloc))
  | ok addr mem₂ =>
    dsimp only
    rw [hres] at halloc
    let wEnv1 := wEnv.insert (c.arity + 1) addr
    have hw1Addr : wEnv1[c.arity + 1]? = some addr := by simp [wEnv1]
    have hwa1 : Lir.evalArgs wEnv1 ((List.range c.arity).map fun j => Lir.Arg.v (j + 1)) = some vals := by
      rw [List.range_eq_range', ← hvlen]
      exact evalArgs_range_v wEnv1 0 vals (fun i hi => by
        rw [Lir.env_insert_ne _ _ (by omega)]
        have h1 := hwLookup (i + 1) (by omega)
        simpa [Nat.add_comm] using h1)
    have hstoresEq : ((List.range c.arity).map fun j =>
        Lir.Stmt.store .w64 { base := some (.v (c.arity + 1)), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))) =
        mkFieldStores (c.arity + 1) 0 ((List.range c.arity).map fun j => Lir.Arg.v (j + 1)) := by
      have haux : ∀ k m, ((List.range' k m).map fun j =>
          Lir.Stmt.store .w64 { base := some (.v (c.arity + 1)), disp := Int.ofNat (8 * (j + 1)) } (.v (j + 1))) =
          mkFieldStores (c.arity + 1) k ((List.range' k m).map fun j => Lir.Arg.v (j + 1)) := by
        intro k m; induction m generalizing k with
        | zero => rfl
        | succ m ih =>
          simp only [List.range'_succ, List.map_cons, mkFieldStores, cellAddr]
          exact congrArg _ (ih (k + 1))
      rw [List.range_eq_range']; exact haux 0 c.arity
    have hbody2 : (mkReuseWrapper (l.allocProc idx) lay cls).blocks[2]!.body.toList =
        [Lir.Stmt.call [c.arity + 1] (l.allocProc idx) []] ++
          mkFieldStores (c.arity + 1) 0 ((List.range c.arity).map fun j => Lir.Arg.v (j + 1)) ++ [] := by
      simp only [mkReuseWrapper, hnobj, List.cons_append, List.nil_append, List.append_nil,
        Array.getElem!_eq_getD, Array.getD, List.size_toArray, List.length_cons, List.length_nil,
        show 2 < 3 by decide, ↓reduceDIte]
      rw [hstoresEq]
      rfl
    have hfs := exec_mkFieldStores (p := raw) (F := mkReuseWrapper (l.allocProc idx) lay cls)
      (B := (mkReuseWrapper (l.allocProc idx) lay cls).blocks[2]!)
      (fn := arrReuseWrapper l idx) (lbl := 2) (dst := c.arity + 1) (addr := addr)
      (ctx := ctx) (rest := caller' :: rest) (env := wEnv1)
      hwrapF hblk2 hw1Addr hbody2 hwa1 (mem := mem₂)
    cases hwf : writeFieldsMem mem₂ addr 0 vals with
    | none =>
      dsimp only
      rw [hwf] at hfs
      exact .charge hstep1 (.free hstepBr (.charge hstepCall
        (star_reaches halloc (by simpa [wRet, wEnv1] using hfs))))
    | some mem' =>
      dsimp only
      rw [hwf] at hfs
      have sRet : Lir.semStep raw
          { mem := mem', ctx, stack := { fn := arrReuseWrapper l idx, label := 2, pos := 1 + c.arity, env := wEnv1, dsts := [] } :: caller' :: rest } =
          .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env := fr.env.insert dst addr, dsts := [] } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := arrReuseWrapper l idx, label := 2, pos := 1 + c.arity, env := wEnv1, dsts := [] })
          hwrapF hblk2 (by simp [mkReuseWrapper, hnobj]; omega)]
        simp [mkReuseWrapper, hnobj, Lir.evalArgs, Lir.Arg.eval, hw1Addr, Lir.bindParams, caller']
      have hfs' : Sem.Star (Lir.semStep raw)
          { mem := mem₂, ctx, stack := { wRet with env := wEnv1, dsts := [] } :: caller' :: rest } 0
          { mem := mem', ctx, stack := { fn := arrReuseWrapper l idx, label := 2, pos := 1 + c.arity, env := wEnv1, dsts := [] } :: caller' :: rest } := by
        simpa [wRet, wEnv1, List.length_map, List.length_range] using hfs
      exact ⟨_, hstep1, .free hstepBr (.charge hstepCall (halloc.trans (hfs'.trans (.free sRet (.refl _)))))⟩

theorem inl_arrReuse_exec {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst slot : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {slotVal : Lir.Word} {vals : List Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrReuseWrapper l idx) (.v slot :: args) :: restStmts)
    (hclsSite : classifyReuse l (.call [dst] (arrReuseWrapper l idx) (.v slot :: args)) =
      some (.reuse dst slot idx lay cls args))
    (hposB : rawPos < B.body.size)
    (hgetB : B.body[rawPos] = .call [dst] (arrReuseWrapper l idx) (.v slot :: args))
    (hslot : fr.env[slot]? = some slotVal)
    (hargs : Lir.evalArgs fr.env args = some vals)
    (hargsLt : argsMax args 0 < freshBase F) :
    let inl := inlineReuseProgram l raw
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    ReuseChunkPos l F b B (rawPos + 1) (fr.label + 7) (1 + args.length) ∧
    (Lir.Cond.holds .tnz .w64 slotVal 1 = false →
      match writeReuseMem mem slotVal hdr vals with
      | some mem' =>
        ∃ s₂, Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
          Sem.Star (Lir.semStep inl) s₂ 0
            { mem := mem', ctx, stack := { fr with label := fr.label + 7, pos := 1 + args.length, env := fr.env.insert dst slotVal, dsts := [] } :: rest }
      | none =>
        Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 .stuck) ∧
    (Lir.Cond.holds .tnz .w64 slotVal 1 = true →
      match evalAllocReserve lay cls mem ctx with
      | .ok addr mem₂ =>
        match writeFieldsMem mem₂ addr 0 vals with
        | some mem' =>
          ∃ env' s₂,
            Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
            Sem.Star (Lir.semStep inl) s₂ 0
              { mem := mem', ctx, stack := { fr with label := fr.label + 7, pos := 1 + args.length, env := env', dsts := [] } :: rest } ∧
            AgreeBelow (freshBase F) (fr.env.insert dst addr) env'
        | none =>
          Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 .stuck
      | .oom =>
        Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 (.resource .heap)
      | .stuck =>
        Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 .stuck) := by
  intro inl hdr
  obtain ⟨c, hc, hlay, hclsOk, hlen, _, _, hnoDst, _⟩ := classifyReuse_eq_reuse hclsSite
  have hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrReuseWrapper l idx) (.v slot :: args)) s2 = none :=
    fun s2 _ _ => by simp [classifyReusePair, hclsSite]
  let pubInit : List Lir.Stmt :=
    Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr) :: mkFieldStores dst 0 args
  have hpubLen : pubInit.length = 1 + args.length := by
    simp only [pubInit, List.length_cons, mkFieldStores_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReuseSingle l B.cold (.call [dst] (arrReuseWrapper l idx) (.v slot :: args)) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
  have cpNext : ReuseChunkAt l F b B (rawPos + 1) (fr.label + 7) (1 + args.length) (tmp + 5) [dst] pubInit.reverse restStmts := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake : B.body.toList.take (rawPos + 1) =
          B.body.toList.take rawPos ++ [.call [dst] (arrReuseWrapper l idx) (.v slot :: args)] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB, hgetB]; simp
      rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => by
      have h := hcp.blocksMatch (7 + k) blk (by
        rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rw [Nat.add_comm 7 k]; exact hk)
      simpa [Nat.add_assoc] using h
    inPosEq := by rw [List.length_reverse, hpubLen]
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_nonPair hnp, reuseStmtExtra, hclsSite] at this
      simp only [reuseSiteExtra] at this
      dsimp only [Lir.Label] at this ⊢; omega }
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some ({
      params, body := acc.reverse.toArray,
      term := .br .tnz .w64 (.v slot) (.imm 1) ⟨fr.label + 1, []⟩ ⟨fr.label + 7, [.v slot]⟩, cold := B.cold } : Lir.Block) := by
    simpa using hcp.blocksMatch 0 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some ({
      body := #[.assign tmp (.load .w64 .zero (ctxAddr (Int.ofNat (8 * cls))))],
      term := .br .eq .w64 (.v tmp) (.imm 0) ⟨fr.label + 3, []⟩ ⟨fr.label + 2, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 1 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb2 : (inlineReuseFunc l F).blocks[fr.label + 2]? = some ({
      body := #[.assign (tmp + 1) (.load .w64 .zero (cellAddr tmp)),
        .store .w64 (ctxAddr (Int.ofNat (8 * cls))) (.v (tmp + 1))],
      term := .jump ⟨fr.label + 7, [.v tmp]⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 2 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb3 : (inlineReuseFunc l F).blocks[fr.label + 3]? = some ({
      body := #[.assign (tmp + 2) (.load .w64 .zero (ctxAddr Rt.bumpOff)),
        .assign (tmp + 3) (.load .w64 .zero (ctxAddr Rt.limitOff))],
      term := .brOvf .addC (tmp + 4) (.v (tmp + 2)) (.imm (UInt64.ofNat (Rt.Rc.classBytes cls)))
        ⟨fr.label + 4, []⟩ ⟨fr.label + 6, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 3 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb4 : (inlineReuseFunc l F).blocks[fr.label + 4]? = some ({
      body := #[],
      term := .br .ule .w64 (.v (tmp + 4)) (.v (tmp + 3)) ⟨fr.label + 5, []⟩ ⟨fr.label + 6, []⟩,
      cold := true } : Lir.Block) :=
    hcp.blocksMatch 4 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb5 : (inlineReuseFunc l F).blocks[fr.label + 5]? = some ({
      body := #[.store .w64 (ctxAddr Rt.bumpOff) (.v (tmp + 4))],
      term := .jump ⟨fr.label + 7, [.v (tmp + 2)]⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 5 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb6 : (inlineReuseFunc l F).blocks[fr.label + 6]? = some ({
      body := #[], term := .fail .heap, cold := true } : Lir.Block) :=
    hcp.blocksMatch 6 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  obtain ⟨pubBlk, postJ, hpub0, hpubP, hpubBody0, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold restStmts (fr.label + 7) (tmp + 5) [dst] pubInit.reverse
  have hpub : (inlineReuseFunc l F).blocks[fr.label + 7]? = some pubBlk := by
    simpa using cpNext.blocksMatch 0 pubBlk hpub0
  have hpubBody : pubBlk.body.toList = [.store .w64 (cellAddr dst) (.imm hdr)] ++ mkFieldStores dst 0 args ++ postJ := by
    simpa [pubInit, List.reverse_reverse, List.cons_append] using hpubBody0
  have hpos0 : fr.pos = acc.reverse.toArray.size := by simp [hcp.inPosEq]
  refine ⟨⟨_, _, _, _, cpNext⟩, ?_, ?_⟩
  · intro hcell
    have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 7, pos := 0, env := fr.env.insert dst slotVal } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term hF' hb0 hpos0]
      have hfwd : ¬ (fr.label + 7 ≤ fr.label) := by dsimp only [Lir.Label]; omega
      simp [Lir.Arg.eval, hslot, hcell, Lir.takeEdge, Lir.evalArgs, hpub, hpubP, Lir.bindParams, hfwd]
    have hargsIns : Lir.evalArgs (fr.env.insert dst slotVal) args = some vals := by
      rw [evalArgs_insert_not_mem (argsContainVReg_false hnoDst), hargs]
    have hpubBody' : pubBlk.body.toList =
        [] ++ (.store .w64 (cellAddr dst 0) (.imm hdr) :: mkFieldStores dst 0 args) ++ postJ := by
      simpa [cellAddr] using hpubBody
    have hwr := exec_writeReuse (p := inl) (F := inlineReuseFunc l F) (B := pubBlk)
      (fn := fr.fn) (lbl := fr.label + 7) (base := dst) (addr := slotVal) (hdr := hdr)
      (ctx := ctx) (rest := rest) (env := fr.env.insert dst slotVal)
      hF' hpub (by simp) hpubBody' hargsIns (mem := mem)
    have hfrPub : ({ fn := fr.fn, label := fr.label + 7, pos := 0, env := fr.env.insert dst slotVal, dsts := [] } : Lir.Frame) =
        { fr with label := fr.label + 7, pos := 0, env := fr.env.insert dst slotVal } := by
      cases fr; dsimp only at hdsts; subst hdsts; rfl
    cases hwm : writeReuseMem mem slotVal hdr vals with
    | none =>
      rw [hwm] at hwr
      exact .free s1 (by simpa [hfrPub] using hwr)
    | some mem' =>
      rw [hwm] at hwr
      exact ⟨_, s1, by simpa [hfrPub] using hwr⟩
  · intro himm
    have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term hF' hb0 hpos0]
      have hfwd : ¬ (fr.label + 1 ≤ fr.label) := by dsimp only [Lir.Label]; omega
      simp [Lir.Arg.eval, hslot, himm, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams, hfwd]
    have hall := exec_inlineAlloc_blocks (p := inl) (F' := inlineReuseFunc l F) (pubBlk := pubBlk)
      (fn := fr.fn) (base := fr.label + 1) (pubLbl := fr.label + 7)
      (aBase := tmp) (bound := freshBase F) (dst := dst) (lay := lay) (cls := cls)
      (args := args) (vals := vals) (postJ := postJ) (pre := none)
      (env0 := fr.env) (mem := mem) (ctx := ctx) (rest := rest)
      hF' (by dsimp only [Lir.Label]; omega) hcp.tmpGe hargsLt hnoDst (fun _ _ _ h => by cases h)
      hargs hpubP hpubBody hb1
      (by simpa [Nat.add_assoc] using hb2)
      (by simpa [Nat.add_assoc] using hb3)
      (by simpa [Nat.add_assoc] using hb4)
      (by simpa [Nat.add_assoc] using hb5)
      (by simpa [Nat.add_assoc] using hb6) hpub
    have hfr1 : ({ fn := fr.fn, label := fr.label + 1, pos := 0, env := fr.env } : Lir.Frame) =
        { fr with label := fr.label + 1, pos := 0 } := by
      cases fr; dsimp only at hdsts; subst hdsts; rfl
    cases hres : evalAllocReserve lay cls mem ctx with
    | oom =>
      dsimp only
      rw [hres] at hall
      exact .free s1 (by simpa [hfr1] using hall)
    | stuck =>
      dsimp only
      rw [hres] at hall
      exact .free s1 (by simpa [hfr1] using hall)
    | ok addr mem₂ =>
      dsimp only
      rw [hres] at hall
      dsimp only at hall
      cases hwf : writeFieldsMem mem₂ addr 0 vals with
      | none =>
        dsimp only
        rw [hwf] at hall
        exact .free s1 (by simpa [hfr1] using hall)
      | some mem' =>
        dsimp only
        rw [hwf] at hall
        dsimp only at hall
        obtain ⟨env', hstar, hag⟩ := hall
        exact ⟨env', _, s1, by simpa [hfr1] using hstar, hag⟩

/-! ## Raw `decArr` loop & `reset` / `resetU` prefixes -/

theorem raw_arrDecLoop_step {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {wrapFn n base oldBase : Nat} {W : Lir.Func}
    (hW : raw.funcs[wrapFn]? = some W)
    (hshape : DecLoopShape l.decProc n base oldBase W)
    {wEnv : Lir.Env} {xVal mask ctx : Lir.Word} {mem : X86.Memory}
    {caller : Lir.Frame} {rest : List Lir.Frame} {dst : Lir.VReg}
    (hw0 : wEnv[0]? = some xVal) (hw1 : wEnv[1]? = some mask) (hdst : caller.dsts = [dst])
    (hvals : ∀ j < n, ∃ v, wEnv[oldBase + j]? = some v) :
    ∀ k, k ≤ n →
      match deadFrom n mask k with
      | [] =>
        Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } 0
          { mem, ctx, stack := { caller with env := caller.env.insert dst xVal, dsts := [] } :: rest }
      | j :: rem =>
        ∃ _hj : j < n, ∃ val, wEnv[oldBase + j]? = some val ∧
          rem = deadFrom n mask (j + 1) ∧
          Sem.Star (Lir.semStep raw)
            { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } 1
            { mem, ctx, stack :=
              { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
              { fn := wrapFn, label := base + 2 * j + 1, pos := 1, env := wEnv, dsts := [] } :: caller :: rest } := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst k
    rw [deadFrom_eq_nil n mask (Nat.le_refl n)]
    have sRet : Lir.semStep raw
        { mem, ctx, stack := { fn := wrapFn, label := base + 2 * n, pos := 0, env := wEnv } :: caller :: rest } =
        .next { mem, ctx, stack := { caller with env := caller.env.insert dst xVal, dsts := [] } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * n, pos := 0, env := wEnv }) hW hshape.retBlk rfl]
      simp [Lir.evalArgs, Lir.Arg.eval, hw0, hdst, Lir.bindParams]
    exact .free sRet (.refl _)
  | succ d ih =>
    have hlt : k < n := by omega
    rw [deadFrom_step mask hlt]
    by_cases hbit : (mask &&& UInt64.ofNat (2 ^ (k + 1))) == 0
    · simp only [hbit, ↓reduceIte]
      have htnz : Lir.Cond.holds .tnz .w64 mask (UInt64.ofNat (2 ^ (k + 1))) = false := by
        simp [Lir.Cond.holds, beq_iff_eq.mp hbit]
      have sBr : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv }) hW (hshape.brBlk k hlt) rfl]
        have hfwd : ¬ (base + 2 * k + 1 ≤ base + 2 * k) := by omega
        simp [Lir.Arg.eval, hw1, htnz, Lir.takeEdge, Lir.evalArgs, hshape.callBlk k hlt, Lir.bindParams, hfwd]
      obtain ⟨val, hval⟩ := hvals k hlt
      have sCall : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack :=
            { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 val } ::
            { fn := wrapFn, label := base + 2 * k + 1, pos := 1, env := wEnv, dsts := [] } :: caller :: rest } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (fr := { fn := wrapFn, label := base + 2 * k + 1, pos := 0, env := wEnv })
          (vs := [val]) hW (hshape.callBlk k hlt) (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, hval])
          (by simp [Lir.enter, hr.decProc, Rt.Rc.Gen.decArr, Lir.bindParams])
      exact ⟨hlt, val, hval, by simp, .free sBr (.charge sCall (.refl _))⟩
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hne0 : (mask &&& UInt64.ofNat (2 ^ (k + 1))) ≠ 0 := by
        intro heq; exact hbit (beq_iff_eq.mpr heq)
      have htnz : Lir.Cond.holds .tnz .w64 mask (UInt64.ofNat (2 ^ (k + 1))) = true := by
        simp [Lir.Cond.holds, hne0]
      have hnextBlk : ∃ nb, W.blocks[base + 2 * (k + 1)]? = some nb ∧ nb.params = [] := by
        by_cases hkn : k + 1 < n
        · exact ⟨_, hshape.brBlk (k + 1) hkn, rfl⟩
        · have heq : k + 1 = n := by omega
          rw [heq]; exact ⟨_, hshape.retBlk, rfl⟩
      obtain ⟨nb, hnb, hnbp⟩ := hnextBlk
      have sBr : Lir.semStep raw
          { mem, ctx, stack := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv } :: caller :: rest } =
          .next { mem, ctx, stack := { fn := wrapFn, label := base + 2 * (k + 1), pos := 0, env := wEnv } :: caller :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * k, pos := 0, env := wEnv }) hW (hshape.brBlk k hlt) rfl]
        have heq2 : base + 2 * k + 2 = base + 2 * (k + 1) := by omega
        simp [Lir.Arg.eval, hw1, htnz, Lir.takeEdge, Lir.evalArgs, heq2, hnb, hnbp, Lir.bindParams]
      have hrec := ih (k + 1) (by omega) (by omega)
      cases hdf : deadFrom n mask (k + 1) with
      | nil =>
        rw [hdf] at hrec
        exact .free sBr hrec
      | cons j rem =>
        rw [hdf] at hrec
        obtain ⟨hj, val, hval, hrem, hst⟩ := hrec
        exact ⟨hj, val, hval, hrem, .free sBr hst⟩

theorem raw_arrDecLoop_after_call {l : Layout} {raw : Lir.Program}
    {wrapFn n base oldBase j : Nat} {W : Lir.Func}
    (hW : raw.funcs[wrapFn]? = some W)
    (hshape : DecLoopShape l.decProc n base oldBase W)
    (hj : j < n) {wEnv : Lir.Env} {mem : X86.Memory} {ctx : Lir.Word}
    {caller : Lir.Frame} {rest : List Lir.Frame} :
    Lir.semStep raw
      { mem, ctx, stack := { fn := wrapFn, label := base + 2 * j + 1, pos := 1, env := wEnv, dsts := [] } :: caller :: rest } =
      .next { mem, ctx, stack := { fn := wrapFn, label := base + 2 * (j + 1), pos := 0, env := wEnv, dsts := [] } :: caller :: rest } false := by
  have hnextBlk : ∃ nb, W.blocks[base + 2 * (j + 1)]? = some nb ∧ nb.params = [] := by
    by_cases hjn : j + 1 < n
    · exact ⟨_, hshape.brBlk (j + 1) hjn, rfl⟩
    · have heq : j + 1 = n := by omega
      rw [heq]; exact ⟨_, hshape.retBlk, rfl⟩
  obtain ⟨nb, hnb, hnbp⟩ := hnextBlk
  apply Lir.semStep_next.mpr
  rw [Lir.step_term (fr := { fn := wrapFn, label := base + 2 * j + 1, pos := 1, env := wEnv, dsts := [] })
    hW (hshape.callBlk j hj) rfl]
  have heq2 : base + 2 * j + 2 = base + 2 * (j + 1) := by omega
  simp [Lir.takeEdge, Lir.evalArgs, heq2, hnb, hnbp, Lir.bindParams]
  omega

theorem raw_arrReset_stuck_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls)
    (hstmt : B.body[fr.pos] = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal)
    (hstuck : evalUniqueCheck xVal mem = .stuck) :
    Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck := by
  have hwrapF : raw.funcs[arrResetWrapper l idx]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls) := by
    rw [hlay]; exact hr.resetWrap idx c cls hc (by rwa [← hlay])
  let e0 : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
  have he0_0 : e0[0]? = some xVal := by rw [Lir.env_insert_ne _ _ (by decide)]; simp
  let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
  let wFr0 : Lir.Frame := { fn := arrResetWrapper l idx, label := 0, pos := 0, env := e0 }
  let wFr0' : Lir.Frame := { fn := arrResetWrapper l idx, label := 0, pos := 1, env := e0, dsts := [2] }
  let uFr : Lir.Frame := { fn := arrIsUniqueProc l, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
  have sCallWrap : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (vs := [xVal, mask]) hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
      (by simp [Lir.enter, hwrapF, mkResetWrapper, Lir.bindParams, e0, wFr0])
  have sCallU : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := uFr :: wFr0' :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (fr := wFr0) (g := arrIsUniqueProc l) (as := [.v 0]) (vs := [xVal])
      hwrapF rfl (by simp [wFr0, mkResetWrapper])
      (by simp [wFr0, mkResetWrapper]) (by simp [wFr0, Lir.evalArgs, Lir.Arg.eval, he0_0])
      (by simp [Lir.enter, hr.isUniqueProc, Rt.Rc.Gen.isUnique, Lir.bindParams, uFr])
  have hUstar := exec_arrIsUniqueProc hr (xVal := xVal) (ctx := ctx) (mem := mem)
    (caller := wFr0') (rest := caller' :: rest) (dst := 2) rfl
  rw [hstuck] at hUstar
  exact .charge sCallWrap (.charge sCallU hUstar)

theorem raw_arrReset_hot_prefix {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls)
    (hstmt : B.body[fr.pos] = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal)
    (huniq : evalUniqueCheck xVal mem = .unique) :
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
    match loadFieldsMem mem xVal (List.range lay.nobj) with
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck
    | some allVals =>
      match writeShellMem mem xVal hdr lay.nobj with
      | none =>
        Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 2 .stuck
      | some mem₁ =>
        ∃ wEnv s₁,
          wEnv[0]? = some xVal ∧ wEnv[1]? = some mask ∧
          (∀ j < lay.nobj, wEnv[3 + j]? = allVals[j]?) ∧
          Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
          Sem.Star (Lir.semStep raw) s₁ 1
            { mem := mem₁, ctx, stack := { fn := arrResetWrapper l idx, label := 2, pos := 0, env := wEnv } :: caller' :: rest } := by
  intro hdr caller'
  have hwrapF : raw.funcs[arrResetWrapper l idx]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls) := by
    rw [hlay]; exact hr.resetWrap idx c cls hc (by rwa [← hlay])
  let e0 : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
  have he0_0 : e0[0]? = some xVal := by rw [Lir.env_insert_ne _ _ (by decide)]; simp
  have he0_1 : e0[1]? = some mask := by simp [e0]
  let wFr0 : Lir.Frame := { fn := arrResetWrapper l idx, label := 0, pos := 0, env := e0 }
  let wFr0' : Lir.Frame := { fn := arrResetWrapper l idx, label := 0, pos := 1, env := e0, dsts := [2] }
  let uFr : Lir.Frame := { fn := arrIsUniqueProc l, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 xVal }
  have sCallWrap : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (vs := [xVal, mask]) hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
      (by simp [Lir.enter, hwrapF, mkResetWrapper, Lir.bindParams, e0, wFr0])
  have sCallU : Lir.semStep raw { mem, ctx, stack := wFr0 :: caller' :: rest } =
      .next { mem, ctx, stack := uFr :: wFr0' :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (fr := wFr0) (g := arrIsUniqueProc l) (as := [.v 0]) (vs := [xVal])
      hwrapF rfl (by simp [wFr0, mkResetWrapper])
      (by simp [wFr0, mkResetWrapper]) (by simp [wFr0, Lir.evalArgs, Lir.Arg.eval, he0_0])
      (by simp [Lir.enter, hr.isUniqueProc, Rt.Rc.Gen.isUnique, Lir.bindParams, uFr])
  have hUstar := exec_arrIsUniqueProc hr (xVal := xVal) (ctx := ctx) (mem := mem)
    (caller := wFr0') (rest := caller' :: rest) (dst := 2) rfl
  rw [huniq] at hUstar
  let e1 := e0.insert 2 1
  have he1_0 : e1[0]? = some xVal := by rw [Lir.env_insert_ne _ _ (by decide)]; exact he0_0
  have he1_1 : e1[1]? = some mask := by rw [Lir.env_insert_ne _ _ (by decide)]; exact he0_1
  have hblk0 : (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls).blocks[0]? =
      some { body := #[.call [2] (arrIsUniqueProc l) [.v 0]],
             term := .br .eq .w64 (.v 2) (.imm 1) ⟨1, []⟩ ⟨3 + 2 * lay.nobj, []⟩ } := rfl
  let loadStmts1 : List Lir.Stmt := (List.range lay.nobj).map fun j =>
    Lir.Stmt.assign (3 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let blk1 : Lir.Block :=
    { body := (loadStmts1 ++ mkShellStores 0 hdr lay.nobj).toArray
      term := .jump ⟨2, []⟩ }
  have hblk1 : (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls).blocks[1]? = some blk1 := by
    simp [mkResetWrapper, blk1, loadStmts1, mkShellStores, cellAddr, hdr]
  have sBr1 : Lir.semStep raw
      { mem, ctx, stack := { wFr0' with env := e1, dsts := [] } :: caller' :: rest } =
      .next { mem, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := 0, env := e1 } :: caller' :: rest } false := by
    apply Lir.semStep_next.mpr
    rw [Lir.step_term (fr := { wFr0' with env := e1, dsts := [] }) hwrapF hblk0 rfl]
    simp [wFr0', Lir.Arg.eval, e1, Lir.Cond.holds,
      Lir.takeEdge, Lir.evalArgs, hblk1, blk1, Lir.bindParams]
  have hbody1 : blk1.body.toList =
      [] ++ ((List.range' 0 lay.nobj).map fun j =>
        Lir.Stmt.assign (3 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        mkShellStores 0 hdr lay.nobj := by
    simp [blk1, loadStmts1, List.range_eq_range']
  have hlo := exec_loadOld (p := raw) (F := mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls)
    (fn := arrResetWrapper l idx) (lbl := 1) (xVal := xVal) (ctx := ctx) (rest := caller' :: rest)
    (oldBase := 3) hwrapF hblk1 (by omega) (k := 0) (m := lay.nobj) he1_0 hbody1 (mem := mem)
  rw [← List.range_eq_range'] at hlo
  cases hlf : loadFieldsMem mem xVal (List.range lay.nobj) with
  | none =>
    rw [hlf] at hlo
    exact .charge sCallWrap (.charge sCallU (reaches_of_star_reuse hUstar (.free sBr1 (by simpa using hlo))))
  | some allVals =>
    rw [hlf] at hlo
    obtain ⟨wEnv, hloStar, hagW, hvalsW⟩ := hlo
    have hw0 : wEnv[0]? = some xVal := by rw [hagW 0 (by omega)]; exact he1_0
    have hw1 : wEnv[1]? = some mask := by rw [hagW 1 (by omega)]; exact he1_1
    have hbody1' : blk1.body.toList = loadStmts1 ++ mkShellStores 0 hdr lay.nobj ++ [] := by
      simp [blk1]
    have hsh := exec_mkShellStores (p := raw) (F := mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls)
      (fn := arrResetWrapper l idx) (lbl := 1) (x := 0) (xVal := xVal) (hdr := hdr) (ctx := ctx)
      (rest := caller' :: rest) hwrapF hblk1 hw0 hbody1' (mem := mem)
    have hpreLen : loadStmts1.length = lay.nobj := by simp [loadStmts1]
    cases hws : writeShellMem mem xVal hdr lay.nobj with
    | none =>
      rw [hws] at hsh
      have htot := hUstar.trans (.free sBr1 (by simpa using hloStar))
      exact .charge sCallWrap (.charge sCallU (reaches_of_star_reuse htot (by simpa [hpreLen] using hsh)))
    | some mem₁ =>
      rw [hws] at hsh
      have hshape := mkResetWrapper_decLoopShape (arrIsUniqueProc l) l.incProc l.decProc lay cls
      have hblk2 : ∃ b2, (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls).blocks[2]? = some b2 ∧ b2.params = [] := by
        cases h0 : lay.nobj with
        | zero => exact ⟨_, by simpa [h0] using hshape.retBlk, rfl⟩
        | succ m => exact ⟨_, by simpa using hshape.brBlk 0 (by omega), rfl⟩
      obtain ⟨b2, hb2, hb2p⟩ := hblk2
      have sJmp2 : Lir.semStep raw
          { mem := mem₁, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } =
          .next { mem := mem₁, ctx, stack := { fn := arrResetWrapper l idx, label := 2, pos := 0, env := wEnv, dsts := [] } :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := arrResetWrapper l idx, label := 1, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] })
          hwrapF hblk1 (by simp [blk1, loadStmts1, mkShellStores_length])]
        simp [blk1, Lir.takeEdge, Lir.evalArgs, hb2, hb2p, Lir.bindParams]
      have hloStar' : Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := 0, env := e1 } :: caller' :: rest } 0
          { mem, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa using hloStar
      have hsh' : Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } 0
          { mem := mem₁, ctx, stack := { fn := arrResetWrapper l idx, label := 1, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa [hpreLen] using hsh
      have htot1 : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: caller' :: rest } 1
          { mem := mem₁, ctx, stack := { fn := arrResetWrapper l idx, label := 2, pos := 0, env := wEnv } :: caller' :: rest } := by
        have h1 := Sem.Star.charge sCallU (hUstar.trans (.free sBr1 (hloStar'.trans (hsh'.trans (.free sJmp2 (.refl _))))))
        simpa using h1
      refine ⟨wEnv, _, hw0, hw1, fun j hj => ?_, sCallWrap, htot1⟩
      simpa using hvalsW j hj

theorem raw_arrResetU_prefix {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {dst x : Lir.VReg} {idx : Nat} {c : Lam.CtorInfo}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hF : raw.funcs[fr.fn]? = some F) (hB : F.blocks[fr.label]? = some B)
    (hpos : fr.pos < B.body.size)
    (hc : l.ctors[idx]? = some c)
    (hlay : lay = Rt.Rc.CellLayout.ofFields c.arity c.tag)
    (hcls : lay.cls? = some cls)
    (hstmt : B.body[fr.pos] = .call [dst] (arrResetUWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal) :
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let caller' : Lir.Frame := { fr with pos := fr.pos + 1, dsts := [dst] }
    match loadFieldsMem mem xVal (List.range lay.nobj) with
    | none =>
      Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck
    | some allVals =>
      match writeShellMem mem xVal hdr lay.nobj with
      | none =>
        Sem.Reaches (Lir.semStep raw) { mem, ctx, stack := fr :: rest } 1 .stuck
      | some mem₁ =>
        ∃ wEnv s₁,
          wEnv[0]? = some xVal ∧ wEnv[1]? = some mask ∧
          (∀ j < lay.nobj, wEnv[2 + j]? = allVals[j]?) ∧
          Lir.semStep raw { mem, ctx, stack := fr :: rest } = .next s₁ true ∧
          Sem.Star (Lir.semStep raw) s₁ 0
            { mem := mem₁, ctx, stack := { fn := arrResetUWrapper l idx, label := 1, pos := 0, env := wEnv } :: caller' :: rest } := by
  intro hdr caller'
  have hwrapF : raw.funcs[arrResetUWrapper l idx]? =
      some (mkResetUWrapper l.decProc lay cls) := by
    rw [hlay]; exact hr.resetUWrap idx c cls hc (by rwa [← hlay])
  let e0 : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
  have he0_0 : e0[0]? = some xVal := by rw [Lir.env_insert_ne _ _ (by decide)]; simp
  have he0_1 : e0[1]? = some mask := by simp [e0]
  let wFr0 : Lir.Frame := { fn := arrResetUWrapper l idx, label := 0, pos := 0, env := e0 }
  have sCallWrap : Lir.semStep raw { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := wFr0 :: caller' :: rest } true := by
    apply Lir.semStep_next.mpr
    exact Lir.step_call (vs := [xVal, mask]) hF hB hpos hstmt
      (by simp [Lir.evalArgs, Lir.Arg.eval, hx])
      (by simp [Lir.enter, hwrapF, mkResetUWrapper, Lir.bindParams, e0, wFr0])
  let loadStmts0 : List Lir.Stmt := (List.range lay.nobj).map fun j =>
    Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })
  let blk0 : Lir.Block :=
    { body := (loadStmts0 ++ mkShellStores 0 hdr lay.nobj).toArray
      term := .jump ⟨1, []⟩ }
  have hblk0 : (mkResetUWrapper l.decProc lay cls).blocks[0]? = some blk0 := by
    simp [mkResetUWrapper, blk0, loadStmts0, mkShellStores, cellAddr, hdr]
  have hbody0 : blk0.body.toList =
      [] ++ ((List.range' 0 lay.nobj).map fun j =>
        Lir.Stmt.assign (2 + j) (.load .w64 .zero { base := some (.v 0), disp := Int.ofNat (8 * (j + 1)) })) ++
        mkShellStores 0 hdr lay.nobj := by
    simp [blk0, loadStmts0, List.range_eq_range']
  have hlo := exec_loadOld (p := raw) (F := mkResetUWrapper l.decProc lay cls)
    (fn := arrResetUWrapper l idx) (lbl := 0) (xVal := xVal) (ctx := ctx) (rest := caller' :: rest)
    (oldBase := 2) hwrapF hblk0 (by omega) (k := 0) (m := lay.nobj) he0_0 hbody0 (mem := mem)
  rw [← List.range_eq_range'] at hlo
  cases hlf : loadFieldsMem mem xVal (List.range lay.nobj) with
  | none =>
    rw [hlf] at hlo
    exact .charge sCallWrap (by simpa [wFr0] using hlo)
  | some allVals =>
    rw [hlf] at hlo
    obtain ⟨wEnv, hloStar, hagW, hvalsW⟩ := hlo
    have hw0 : wEnv[0]? = some xVal := by rw [hagW 0 (by omega)]; exact he0_0
    have hw1 : wEnv[1]? = some mask := by rw [hagW 1 (by omega)]; exact he0_1
    have hbody0' : blk0.body.toList = loadStmts0 ++ mkShellStores 0 hdr lay.nobj ++ [] := by
      simp [blk0]
    have hsh := exec_mkShellStores (p := raw) (F := mkResetUWrapper l.decProc lay cls)
      (fn := arrResetUWrapper l idx) (lbl := 0) (x := 0) (xVal := xVal) (hdr := hdr) (ctx := ctx)
      (rest := caller' :: rest) hwrapF hblk0 hw0 hbody0' (mem := mem)
    have hpreLen : loadStmts0.length = lay.nobj := by simp [loadStmts0]
    cases hws : writeShellMem mem xVal hdr lay.nobj with
    | none =>
      rw [hws] at hsh
      exact .charge sCallWrap (reaches_of_star_reuse (by simpa [wFr0] using hloStar) (by simpa [hpreLen] using hsh))
    | some mem₁ =>
      rw [hws] at hsh
      have hshape := mkResetUWrapper_decLoopShape l.decProc lay cls
      have hblk1 : ∃ b1, (mkResetUWrapper l.decProc lay cls).blocks[1]? = some b1 ∧ b1.params = [] := by
        cases h0 : lay.nobj with
        | zero => exact ⟨_, by simpa [h0] using hshape.retBlk, rfl⟩
        | succ m => exact ⟨_, by simpa using hshape.brBlk 0 (by omega), rfl⟩
      obtain ⟨b1, hb1, hb1p⟩ := hblk1
      have sJmp1 : Lir.semStep raw
          { mem := mem₁, ctx, stack := { fn := arrResetUWrapper l idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } =
          .next { mem := mem₁, ctx, stack := { fn := arrResetUWrapper l idx, label := 1, pos := 0, env := wEnv, dsts := [] } :: caller' :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fn := arrResetUWrapper l idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] })
          hwrapF hblk0 (by simp [blk0, loadStmts0, mkShellStores_length])]
        simp [blk0, Lir.takeEdge, Lir.evalArgs, hb1, hb1p, Lir.bindParams]
      have hloStar' : Sem.Star (Lir.semStep raw) { mem, ctx, stack := wFr0 :: caller' :: rest } 0
          { mem, ctx, stack := { fn := arrResetUWrapper l idx, label := 0, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa [wFr0] using hloStar
      have hsh' : Sem.Star (Lir.semStep raw)
          { mem, ctx, stack := { fn := arrResetUWrapper l idx, label := 0, pos := lay.nobj, env := wEnv, dsts := [] } :: caller' :: rest } 0
          { mem := mem₁, ctx, stack := { fn := arrResetUWrapper l idx, label := 0, pos := lay.nobj + (1 + lay.nobj), env := wEnv, dsts := [] } :: caller' :: rest } := by
        simpa [hpreLen] using hsh
      refine ⟨wEnv, _, hw0, hw1, fun j hj => ?_, sCallWrap, ?_⟩
      · simpa using hvalsW j hj
      · exact hloStar'.trans (hsh'.trans (.free sJmp1 (.refl _)))

/-! ## Inlined `reset` (hot, cold, stuck), `resetU`, and fused pairs -/

theorem inl_arrReset_hot_prefix {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem mem₁ : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word} {allVals : List Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask] :: restStmts)
    (hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) s2 = none)
    (hclsSite : classifyReuse l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) =
      some (.reset dst x idx lay cls mask))
    (hposB : rawPos < B.body.size)
    (hgetB : B.body[rawPos] = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal) (hxLt : (x : Nat) < freshBase F)
    (huniq : evalUniqueCheck xVal mem = .unique)
    (hlf : loadFieldsMem mem xVal (List.range lay.nobj) = some allVals)
    (hws : writeShellMem mem xVal (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj = some mem₁) :
    let inl := inlineReuseProgram l raw
    let dead := deadFields lay.nobj mask
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let hotBody : List Lir.Stmt :=
      mkDeadLoads x (tmp + 2) dead ++ mkShellStores x hdr lay.nobj ++ mkDeadDecs l.decProc (tmp + 2) dead
    ReuseChunkPos l F b B (rawPos + 1) (fr.label + 4) 0 ∧
    (inlineReuseFunc l F).blocks[fr.label + 2]? =
      some { body := hotBody.toArray, term := .jump ⟨fr.label + 4, [.v x]⟩, cold := B.cold } ∧
    (∃ jb, (inlineReuseFunc l F).blocks[fr.label + 4]? = some jb ∧ jb.params = [dst]) ∧
    ∃ env' s₂,
      Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
      Sem.Star (Lir.semStep inl) s₂ 0
        { mem := mem₁, ctx, stack :=
          { fr with label := fr.label + 2, pos := dead.length + (1 + lay.nobj), env := env', dsts := [] } :: rest } ∧
      AgreeBelow (freshBase F) fr.env env' ∧
      env'[x]? = some xVal ∧
      (∀ i, (hi : i < dead.length) →
        env'[tmp + 2 + i]? = some (allVals[dead[i]]'(by
          have h1 := loadFieldsMem_length hlf; simp at h1
          have h2 := deadFields_lt lay.nobj mask (List.getElem_mem hi); omega))) := by
  intro inl dead hdr hotBody
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReuseSingle l B.cold (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  have cpNext : ReuseChunkAt l F b B (rawPos + 1) (fr.label + 4) 0 (tmp + 2 + dead.length) [dst] [] restStmts := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake : B.body.toList.take (rawPos + 1) =
          B.body.toList.take rawPos ++ [.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB, hgetB]; simp
      rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => by
      have h := hcp.blocksMatch (4 + k) blk (by
        rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rw [Nat.add_comm 4 k]; exact hk)
      simpa [Nat.add_assoc] using h
    inPosEq := rfl
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_nonPair hnp, reuseStmtExtra, hclsSite] at this
      simp only [reuseSiteExtra] at this
      dsimp only [Lir.Label] at this ⊢; omega }
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some {
      params, body := acc.reverse.toArray,
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr.label + 3, []⟩ ⟨fr.label + 1, []⟩, cold := B.cold } := by
    simpa using hcp.blocksMatch 0 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some {
      body := #[.assign tmp (.load .w32 .zero (cellAddr x 4))],
      term := .br .eq .w32 (.v tmp) (.imm 0) ⟨fr.label + 2, []⟩ ⟨fr.label + 3, []⟩, cold := B.cold } :=
    hcp.blocksMatch 1 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb2 : (inlineReuseFunc l F).blocks[fr.label + 2]? = some {
      body := hotBody.toArray, term := .jump ⟨fr.label + 4, [.v x]⟩, cold := B.cold } :=
    hcp.blocksMatch 2 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  obtain ⟨jb, _, hj0, hjp, _, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold restStmts
      (fr.label + 4) (tmp + 2 + dead.length) [dst] []
  have hb4 : (inlineReuseFunc l F).blocks[fr.label + 4]? = some jb := by
    simpa using cpNext.blocksMatch 0 jb hj0
  have hpos0 : fr.pos = acc.reverse.toArray.size := by simp [hcp.inPosEq]
  unfold evalUniqueCheck at huniq
  have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by
    cases ht : Lir.Cond.holds .tnz .w64 xVal 1
    · rfl
    · simp [ht] at huniq
  simp only [htagF, Bool.false_eq_true, ↓reduceIte] at huniq
  cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
  | none => simp [hlc] at huniq
  | some cnt =>
    simp only [hlc] at huniq
    have hz : (X86.Width.w32.truncate cnt).toNat = 0 := by
      by_cases h0 : (X86.Width.w32.truncate cnt).toNat = 0
      · exact h0
      · simp [h0] at huniq
    have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = true := by rw [w32_eq_zero]; simp [hz]
    have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term hF' hb0 hpos0]
      simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
    let env1 := fr.env.insert tmp cnt
    have hx1 : env1[x]? = some xVal := by
      rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega), hx]
    have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } false := by
      apply Lir.semStep_next.mpr
      exact Lir.step_stmt (fr := { fr with label := fr.label + 1, pos := 0 }) (ρ' := env1) (mem' := mem)
        hF' hb1 (by simp) rfl rfl
        (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc, env1])
    have s3 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0, env := env1 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fr with label := fr.label + 1, pos := 1, env := env1 }) hF' hb1 rfl]
      simp [Lir.Arg.eval, env1, heq0, Lir.takeEdge, Lir.evalArgs, hb2, Lir.bindParams]
    obtain ⟨deadVals, hdeadLoad, _, hdeadGet⟩ :=
      loadFieldsMem_sublist hlf dead (fun j hj => deadFields_lt lay.nobj mask hj)
    have hbody2L : ({ body := hotBody.toArray, term := .jump ⟨fr.label + 4, [.v x]⟩, cold := B.cold } : Lir.Block).body.toList =
        [] ++ mkDeadLoads x (tmp + 2) dead ++ (mkShellStores x hdr lay.nobj ++ mkDeadDecs l.decProc (tmp + 2) dead) := by
      simp [hotBody, List.append_assoc]
    obtain ⟨env', hdlStar, hagD, hvalsD⟩ :=
      exec_mkDeadLoads (p := inl) (F := inlineReuseFunc l F) (fn := fr.fn) (lbl := fr.label + 2)
        (x := x) (xVal := xVal) (ctx := ctx) (rest := rest) hF' hb2
        (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega) hx1 hbody2L hdeadLoad
    have hx' : env'[x]? = some xVal := by
      rw [hagD x (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega)]; exact hx1
    have hbody2S : ({ body := hotBody.toArray, term := .jump ⟨fr.label + 4, [.v x]⟩, cold := B.cold } : Lir.Block).body.toList =
        mkDeadLoads x (tmp + 2) dead ++ mkShellStores x hdr lay.nobj ++ mkDeadDecs l.decProc (tmp + 2) dead := by
      simp [hotBody]
    have hsh := exec_mkShellStores (p := inl) (F := inlineReuseFunc l F) (fn := fr.fn) (lbl := fr.label + 2)
      (x := x) (xVal := xVal) (hdr := hdr) (ctx := ctx) (rest := rest) hF' hb2 hx' hbody2S (mem := mem)
    rw [hws] at hsh
    have hfr2 : ({ fn := fr.fn, label := fr.label + 2, pos := 0, env := env1, dsts := [] } : Lir.Frame) =
        { fr with label := fr.label + 2, pos := 0, env := env1 } := by
      cases fr; dsimp only at hdsts; subst hdsts; rfl
    have hdlStar' : Sem.Star (Lir.semStep inl)
        { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0, env := env1 } :: rest } 0
        { mem, ctx, stack := { fr with label := fr.label + 2, pos := dead.length, env := env', dsts := [] } :: rest } := by
      simpa [hfr2] using hdlStar
    have hsh' : Sem.Star (Lir.semStep inl)
        { mem, ctx, stack := { fr with label := fr.label + 2, pos := dead.length, env := env', dsts := [] } :: rest } 0
        { mem := mem₁, ctx, stack := { fr with label := fr.label + 2, pos := dead.length + (1 + lay.nobj), env := env', dsts := [] } :: rest } := by
      simpa [mkDeadLoads_length] using hsh
    refine ⟨⟨_, _, _, _, cpNext⟩, hb2, ⟨jb, hb4, hjp⟩, env', _, s1,
      .free s2 (.free s3 (hdlStar'.trans hsh')),
      fun r hr => by
        rw [hagD r (by dsimp only [Lir.VReg]; have := hcp.tmpGe; omega),
          Lir.env_insert_ne _ _ (by have := hcp.tmpGe; omega)],
      hx', fun i hi => by rw [hvalsD i hi, hdeadGet i hi]⟩

theorem inl_arrReset_stuck_exec {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask] :: restStmts)
    (hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) s2 = none)
    (hclsSite : classifyReuse l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) =
      some (.reset dst x idx lay cls mask))
    (hx : fr.env[x]? = some xVal)
    (hstuck : evalUniqueCheck xVal mem = .stuck) :
    Sem.Reaches (Lir.semStep (inlineReuseProgram l raw)) { mem, ctx, stack := fr :: rest } 0 .stuck := by
  let inl := inlineReuseProgram l raw
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReuseSingle l B.cold (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some {
      params, body := acc.reverse.toArray,
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr.label + 3, []⟩ ⟨fr.label + 1, []⟩, cold := B.cold } := by
    simpa using hcp.blocksMatch 0 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some {
      body := #[.assign tmp (.load .w32 .zero (cellAddr x 4))],
      term := .br .eq .w32 (.v tmp) (.imm 0) ⟨fr.label + 2, []⟩ ⟨fr.label + 3, []⟩, cold := B.cold } :=
    hcp.blocksMatch 1 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hpos0 : fr.pos = acc.reverse.toArray.size := by simp [hcp.inPosEq]
  unfold evalUniqueCheck at hstuck
  have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by
    cases ht : Lir.Cond.holds .tnz .w64 xVal 1
    · rfl
    · simp [ht] at hstuck
  simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hstuck
  cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
  | some cnt =>
    rw [hlc] at hstuck; dsimp only at hstuck
    split at hstuck <;> cases hstuck
  | none =>
    have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term hF' hb0 hpos0]
      simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
    refine .free s1 (.final ?_)
    have hst : Lir.step inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } = .stuck := by
      unfold Lir.step
      simp [hF', hb1, cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc]
    rw [Lir.semStep, hst]; exact .stuck

theorem inl_arrReset_cold_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (_hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask] :: restStmts)
    (hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) s2 = none)
    (hclsSite : classifyReuse l (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) =
      some (.reset dst x idx lay cls mask))
    (hposB : rawPos < B.body.size)
    (hgetB : B.body[rawPos] = .call [dst] (arrResetWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal) (hxLt : (x : Nat) < freshBase F)
    (hshared : evalUniqueCheck xVal mem = .shared) :
    let inl := inlineReuseProgram l raw
    ReuseChunkPos l F b B (rawPos + 1) (fr.label + 4) 0 ∧
    (∃ jb, (inlineReuseFunc l F).blocks[fr.label + 4]? = some jb ∧ jb.params = [dst]) ∧
    (inlineReuseFunc l F).blocks[fr.label + 3]? =
      some { body := #[.call [tmp + 1] (arrResetWrapper l idx) [.v x, .imm mask]],
             term := .jump ⟨fr.label + 4, [.v (tmp + 1)]⟩, cold := true } ∧
    ∃ callee env' s₂,
      Lir.enter raw (arrResetWrapper l idx) [xVal, mask] = some callee ∧
      AgreeBelow (freshBase F) fr.env env' ∧
      Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
      Sem.Star (Lir.semStep inl) s₂ 1
        { mem, ctx, stack := callee :: { fr with label := fr.label + 3, pos := 1, env := env', dsts := [tmp + 1] } :: rest } := by
  intro inl
  obtain ⟨c, hc, hlay, hclsOk, _, _, _⟩ := classifyReuse_eq_reset hclsSite
  let dead := deadFields lay.nobj mask
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReuseSingle l B.cold (.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
  have cpNext : ReuseChunkAt l F b B (rawPos + 1) (fr.label + 4) 0 (tmp + 2 + dead.length) [dst] [] restStmts := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake : B.body.toList.take (rawPos + 1) =
          B.body.toList.take rawPos ++ [.call [dst] (arrResetWrapper l idx) [.v x, .imm mask]] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB, hgetB]; simp
      rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => by
      have h := hcp.blocksMatch (4 + k) blk (by
        rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rw [Nat.add_comm 4 k]; exact hk)
      simpa [Nat.add_assoc] using h
    inPosEq := rfl
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_nonPair hnp, reuseStmtExtra, hclsSite] at this
      simp only [reuseSiteExtra] at this
      dsimp only [Lir.Label] at this ⊢; omega }
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some {
      params, body := acc.reverse.toArray,
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr.label + 3, []⟩ ⟨fr.label + 1, []⟩, cold := B.cold } := by
    simpa using hcp.blocksMatch 0 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some {
      body := #[.assign tmp (.load .w32 .zero (cellAddr x 4))],
      term := .br .eq .w32 (.v tmp) (.imm 0) ⟨fr.label + 2, []⟩ ⟨fr.label + 3, []⟩, cold := B.cold } :=
    hcp.blocksMatch 1 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  have hb3 : (inlineReuseFunc l F).blocks[fr.label + 3]? = some {
      body := #[.call [tmp + 1] (arrResetWrapper l idx) [.v x, .imm mask]],
      term := .jump ⟨fr.label + 4, [.v (tmp + 1)]⟩, cold := true } :=
    hcp.blocksMatch 3 _ (by rw [hexp]; dsimp only [stepReuseSingle]; rw [hclsSite]; rfl)
  obtain ⟨jb, _, hj0, hjp, _, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold restStmts (fr.label + 4) (tmp + 2 + dead.length) [dst] []
  have hb4 : (inlineReuseFunc l F).blocks[fr.label + 4]? = some jb := by
    simpa using cpNext.blocksMatch 0 jb hj0
  have hpos0 : fr.pos = acc.reverse.toArray.size := by simp [hcp.inPosEq]
  have hwrapRaw : raw.funcs[arrResetWrapper l idx]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls) := by
    rw [hlay]; exact hr.resetWrap idx c cls hc (by rwa [← hlay])
  have hwrapInl : inl.funcs[arrResetWrapper l idx]? =
      some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay cls) := by
    rw [hlay]; exact inlineReuseProgram_resetWrap l raw hr hc (by rwa [← hlay])
  let eW : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
  let callee : Lir.Frame := { fn := arrResetWrapper l idx, label := 0, pos := 0, env := eW }
  have hentRaw : Lir.enter raw (arrResetWrapper l idx) [xVal, mask] = some callee := by
    simp [Lir.enter, hwrapRaw, mkResetWrapper, Lir.bindParams, eW, callee]
  have hentInl : Lir.enter inl (arrResetWrapper l idx) [xVal, mask] = some callee := by
    simp [Lir.enter, hwrapInl, mkResetWrapper, Lir.bindParams, eW, callee]
  refine ⟨⟨_, _, _, _, cpNext⟩, ⟨jb, hb4, hjp⟩, hb3, ?_⟩
  unfold evalUniqueCheck at hshared
  by_cases htag : Lir.Cond.holds .tnz .w64 xVal 1 = true
  · have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 3, pos := 0 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term hF' hb0 hpos0]
      simp [Lir.Arg.eval, hx, htag, Lir.takeEdge, Lir.evalArgs, hb3, Lir.bindParams]
    have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 3, pos := 0 } :: rest } =
        .next { mem, ctx, stack := callee :: { fr with label := fr.label + 3, pos := 1, dsts := [tmp + 1] } :: rest } true := by
      apply Lir.semStep_next.mpr
      exact Lir.step_call (fr := { fr with label := fr.label + 3, pos := 0 }) hF' hb3 (by simp) rfl
        (by simp [Lir.evalArgs, Lir.Arg.eval, hx]) hentInl
    exact ⟨callee, fr.env, _, hentRaw, AgreeBelow.refl, s1, .charge s2 (.refl _)⟩
  · have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by simpa using htag
    simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hshared
    cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | none => simp [hlc] at hshared
    | some cnt =>
      simp only [hlc] at hshared
      have hnz : (X86.Width.w32.truncate cnt).toNat ≠ 0 := by
        intro hz; simp [hz] at hshared
      have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = false := by rw [w32_eq_zero]; simp [hnz]
      have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
      let env1 := fr.env.insert tmp cnt
      have hx1 : env1[x]? = some xVal := by
        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega), hx]
      have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fr with label := fr.label + 1, pos := 0 }) (ρ' := env1) (mem' := mem)
          hF' hb1 (by simp) rfl rfl
          (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc, env1])
      have s3 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 3, pos := 0, env := env1 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fr with label := fr.label + 1, pos := 1, env := env1 }) hF' hb1 rfl]
        simp [Lir.Arg.eval, env1, heq0, Lir.takeEdge, Lir.evalArgs, hb3, Lir.bindParams]
      have s4 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 3, pos := 0, env := env1 } :: rest } =
          .next { mem, ctx, stack := callee :: { fr with label := fr.label + 3, pos := 1, env := env1, dsts := [tmp + 1] } :: rest } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (fr := { fr with label := fr.label + 3, pos := 0, env := env1 }) hF' hb3 (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, hx1]) hentInl
      exact ⟨callee, env1, _, hentRaw, AgreeBelow.refl.insert_ge hcp.tmpGe cnt, s1,
        .free s2 (.free s3 (.charge s4 (.refl _)))⟩

theorem inl_arrResetU_prefix {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem mem₁ : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 restStmts : List Lir.Stmt} {dst x : Lir.VReg} {idx : Nat}
    {lay : Rt.Rc.CellLayout} {cls : Nat} {mask xVal : Lir.Word} {allVals : List Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = .call [dst] (arrResetUWrapper l idx) [.v x, .imm mask] :: restStmts)
    (hnp : ∀ s2 rest2, restStmts = s2 :: rest2 →
      classifyReusePair l (.call [dst] (arrResetUWrapper l idx) [.v x, .imm mask]) s2 = none)
    (hclsSite : classifyReuse l (.call [dst] (arrResetUWrapper l idx) [.v x, .imm mask]) =
      some (.resetU dst x idx lay cls mask))
    (hposB : rawPos < B.body.size)
    (hgetB : B.body[rawPos] = .call [dst] (arrResetUWrapper l idx) [.v x, .imm mask])
    (hx : fr.env[x]? = some xVal) (hxLt : (x : Nat) < freshBase F)
    (hlf : loadFieldsMem mem xVal (List.range lay.nobj) = some allVals)
    (hws : writeShellMem mem xVal (Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1) lay.nobj = some mem₁) :
    let inl := inlineReuseProgram l raw
    let dead := deadFields lay.nobj mask
    let hdr := Rt.Rc.dynamicHeader lay.nobj cls lay.tag 1
    let endPos := fr.pos + (dead.length + (1 + lay.nobj) + dead.length + 1)
    ReuseChunkPos l F b B (rawPos + 1) fr.label endPos ∧
    ∃ blk post env' s₂,
      (inlineReuseFunc l F).blocks[fr.label]? = some blk ∧
      blk.body.toList = acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
        mkDeadDecs l.decProc tmp dead ++ [.assign dst (.arg (.v x))] ++ post ∧
      Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s₂ false ∧
      Sem.Star (Lir.semStep inl) s₂ 0
        { mem := mem₁, ctx, stack :=
          { fr with pos := fr.pos + (dead.length + (1 + lay.nobj)), env := env', dsts := [] } :: rest } ∧
      AgreeBelow (freshBase F) fr.env env' ∧
      env'[x]? = some xVal ∧
      (∀ i, (hi : i < dead.length) →
        env'[tmp + i]? = some (allVals[dead[i]]'(by
          have h1 := loadFieldsMem_length hlf; simp at h1
          have h2 := deadFields_lt lay.nobj mask (List.getElem_mem hi); omega))) := by
  intro inl dead hdr endPos
  let bodyStmts : List Lir.Stmt :=
    mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
      mkDeadDecs l.decProc tmp dead ++ [.assign dst (.arg (.v x))]
  have hbodyLen : bodyStmts.length = dead.length + (1 + lay.nobj) + dead.length + 1 := by
    simp [bodyStmts, mkDeadLoads_length, mkShellStores_length, mkDeadDecs_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      expandReuseStmts l (newReuseLabel l F) B.term B.cold restStmts fr.label (tmp + dead.length) params
        (bodyStmts.reverse ++ acc) := by
    rw [hrest, expandReuseStmts_cons_single _ _ _ _ _ _ _ _ _ _ hnp]
    simp [stepReuseSingle, hclsSite, bodyStmts, dead, hdr]
  have cpNext : ReuseChunkAt l F b B (rawPos + 1) fr.label endPos (tmp + dead.length) params
      (bodyStmts.reverse ++ acc) restStmts := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake : B.body.toList.take (rawPos + 1) =
          B.body.toList.take rawPos ++ [.call [dst] (arrResetUWrapper l idx) [.v x, .imm mask]] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB, hgetB]; simp
      rw [htake, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => hcp.blocksMatch k blk (by rw [hexp]; exact hk)
    inPosEq := by dsimp only [endPos]; rw [hcp.inPosEq, List.length_append, List.length_reverse, hbodyLen]; omega
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_nonPair hnp, reuseStmtExtra, hclsSite] at this
      simpa [reuseSiteExtra] using this }
  refine ⟨⟨_, _, _, _, cpNext⟩, ?_⟩
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  obtain ⟨blk, post, h0, _, hblkBody, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold restStmts fr.label
      (tmp + dead.length) params (bodyStmts.reverse ++ acc)
  have hblk : (inlineReuseFunc l F).blocks[fr.label]? = some blk := by
    simpa using cpNext.blocksMatch 0 blk h0
  have hfull : blk.body.toList = acc.reverse ++ mkDeadLoads x tmp dead ++ mkShellStores x hdr lay.nobj ++
      mkDeadDecs l.decProc tmp dead ++ [.assign dst (.arg (.v x))] ++ post := by
    simpa [bodyStmts, List.reverse_append, List.reverse_reverse, List.append_assoc] using hblkBody
  obtain ⟨deadVals, hdeadLoad, _, hdeadGet⟩ :=
    loadFieldsMem_sublist hlf dead (fun j hj => deadFields_lt lay.nobj mask hj)
  have hbodyL : blk.body.toList = acc.reverse ++ mkDeadLoads x tmp dead ++
      (mkShellStores x hdr lay.nobj ++ mkDeadDecs l.decProc tmp dead ++ [.assign dst (.arg (.v x))] ++ post) := by
    simpa [List.append_assoc] using hfull
  obtain ⟨env', hdlStar, hagD, hvalsD⟩ :=
    exec_mkDeadLoads (p := inl) (F := inlineReuseFunc l F) (fn := fr.fn) (lbl := fr.label)
      (x := x) (xVal := xVal) (ctx := ctx) (rest := rest) hF' hblk
      (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega) hx hbodyL hdeadLoad
  have hx' : env'[x]? = some xVal := by
    rw [hagD x (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega)]; exact hx
  have hbodyS : blk.body.toList = (acc.reverse ++ mkDeadLoads x tmp dead) ++ mkShellStores x hdr lay.nobj ++
      (mkDeadDecs l.decProc tmp dead ++ [.assign dst (.arg (.v x))] ++ post) := by
    simpa [List.append_assoc] using hfull
  have hsh := exec_mkShellStores (p := inl) (F := inlineReuseFunc l F) (fn := fr.fn) (lbl := fr.label)
    (x := x) (xVal := xVal) (hdr := hdr) (ctx := ctx) (rest := rest) hF' hblk hx' hbodyS (mem := mem)
  rw [hws] at hsh
  have hpreLen : acc.reverse.length = fr.pos := by rw [List.length_reverse, ← hcp.inPosEq]
  have hfrEq : ({ fn := fr.fn, label := fr.label, pos := acc.reverse.length, env := fr.env, dsts := [] } : Lir.Frame) = fr := by
    cases fr; simp only [hpreLen] at *; subst hdsts; rfl
  have hfrMid : ({ fn := fr.fn, label := fr.label, pos := acc.reverse.length + dead.length, env := env', dsts := [] } : Lir.Frame) =
      { fr with pos := fr.pos + dead.length, env := env', dsts := [] } := by
    cases fr; simp [hpreLen]
  have htot : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
      { mem := mem₁, ctx, stack := { fr with pos := fr.pos + (dead.length + (1 + lay.nobj)), env := env', dsts := [] } :: rest } := by
    have h1 : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
        { mem, ctx, stack := { fr with pos := fr.pos + dead.length, env := env', dsts := [] } :: rest } := by
      rwa [hfrEq, hfrMid] at hdlStar
    have h2 : Sem.Star (Lir.semStep inl)
        { mem, ctx, stack := { fr with pos := fr.pos + dead.length, env := env', dsts := [] } :: rest } 0
        { mem := mem₁, ctx, stack := { fr with pos := fr.pos + (dead.length + (1 + lay.nobj)), env := env', dsts := [] } :: rest } := by
      simpa [List.length_append, hpreLen, mkDeadLoads_length, Nat.add_assoc] using hsh
    exact h1.trans h2
  obtain ⟨_, hs, htail⟩ := star_zero_split htot (fun heq => by
    have hst := congrArg (fun s => (s.stack.head?.map (·.pos))) heq
    simp at hst)
  exact ⟨blk, post, env', _, hblk, hfull, hs, htail,
    fun r hr => (hagD r (by dsimp only [Lir.VReg] at hr ⊢; have := hcp.tmpGe; omega)).symm,
    hx', fun i hi => by rw [hvalsD i hi, hdeadGet i hi]⟩

theorem inl_arrFusedResetUReuseU_exec {l : Layout} {raw : Lir.Program}
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem mem' : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 rest2 : List Lir.Stmt} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {xVal : Lir.Word} {vals : List Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = s1 :: s2 :: rest2)
    (hp : classifyReusePair l s1 s2 = some (.fusedResetUReuseU slot x dst lay2 cls args))
    (hposB1 : rawPos < B.body.size) (hgetB1 : B.body[rawPos] = s1)
    (hposB2 : rawPos + 1 < B.body.size) (hgetB2 : B.body[rawPos + 1] = s2)
    (hx : fr.env[x]? = some xVal)
    (hargs : Lir.evalArgs fr.env args = some vals)
    (hwr : writeReuseMem mem xVal (Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1) vals = some mem') :
    let inl := inlineReuseProgram l raw
    let env' := (fr.env.insert slot xVal).insert dst xVal
    ReuseChunkPos l F b B (rawPos + 2) fr.label (fr.pos + (3 + args.length)) ∧
    ∃ s', Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s' false ∧
      Sem.Star (Lir.semStep inl) s' 0
        { mem := mem', ctx, stack := { fr with pos := fr.pos + (3 + args.length), env := env', dsts := [] } :: rest } := by
  intro inl env'
  obtain ⟨_, _, _, _, _, _, _, _, _, hsx, _, _, _⟩ := classifyReusePair_eq_fusedResetUReuseU hp
  let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
  let fused : List Lir.Stmt :=
    .store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args ++
      [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
  have hfLen : fused.length = 3 + args.length := by simp [fused, mkFieldStores_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      expandReuseStmts l (newReuseLabel l F) B.term B.cold rest2 fr.label tmp params (fused.reverse ++ acc) := by
    rw [hrest, expandReuseStmts_cons_pair _ _ _ _ _ _ _ _ _ _ _ hp]
    simp [stepReusePair, fused, hdr2]
  have cpNext : ReuseChunkAt l F b B (rawPos + 2) fr.label (fr.pos + (3 + args.length)) tmp params
      (fused.reverse ++ acc) rest2 := {
    bLookup := hcp.bLookup
    tmpGe := hcp.tmpGe
    split := by
      have htake1 : B.body.toList.take (rawPos + 1) = B.body.toList.take rawPos ++ [s1] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB1, hgetB1]; simp
      have htake2 : B.body.toList.take (rawPos + 2) = B.body.toList.take (rawPos + 1) ++ [s2] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB2, hgetB2]; simp
      rw [htake2, htake1, List.append_assoc, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => hcp.blocksMatch k blk (by rw [hexp]; exact hk)
    inPosEq := by rw [hcp.inPosEq, List.length_append, List.length_reverse, hfLen]; omega
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_pair _ _ _ _ hp] at this
      simpa [reusePairExtra] using this }
  refine ⟨⟨_, _, _, _, cpNext⟩, ?_⟩
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  obtain ⟨blk, post, h0, _, hblkBody, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold rest2 fr.label tmp params
      (fused.reverse ++ acc)
  have hblk : (inlineReuseFunc l F).blocks[fr.label]? = some blk := by
    simpa using cpNext.blocksMatch 0 blk h0
  have hbodySplit : blk.body.toList = acc.reverse ++
      (.store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args) ++
      ([.assign slot (.arg (.v x)), .assign dst (.arg (.v x))] ++ post) := by
    simpa [fused, List.reverse_append, List.reverse_reverse, List.append_assoc] using hblkBody
  have hwrStar := exec_writeReuse (p := inl) (F := inlineReuseFunc l F) (B := blk) (fn := fr.fn) (lbl := fr.label)
    (base := x) (addr := xVal) (hdr := hdr2) (ctx := ctx) (rest := rest)
    hF' hblk hx hbodySplit hargs (mem := mem)
  rw [hwr] at hwrStar
  have hpreLen : acc.reverse.length = fr.pos := by rw [List.length_reverse, ← hcp.inPosEq]
  have hfrEq : ({ fn := fr.fn, label := fr.label, pos := acc.reverse.length, env := fr.env, dsts := [] } : Lir.Frame) = fr := by
    cases fr; simp only [hpreLen] at *; subst hdsts; rfl
  have hpos1 : fr.pos + (1 + args.length) < blk.body.size := by
    have := congrArg List.length hbodySplit
    simp only [Array.length_toList, List.length_append, List.length_cons, mkFieldStores_length, hpreLen] at this
    omega
  have hpos2 : fr.pos + (2 + args.length) < blk.body.size := by
    have := congrArg List.length hbodySplit
    simp only [Array.length_toList, List.length_append, List.length_cons, mkFieldStores_length, hpreLen] at this
    omega
  have hget1 : blk.body[fr.pos + (1 + args.length)] = .assign slot (.arg (.v x)) := by
    have h1 : blk.body.toList[fr.pos + (1 + args.length)]? = some (.assign slot (.arg (.v x))) := by
      rw [hbodySplit]
      have hl : (acc.reverse ++ (.store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args)).length =
          fr.pos + (1 + args.length) := by simp [hpreLen, mkFieldStores_length]; omega
      rw [List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl
    simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hpos1, Option.some.injEq] at h1
    exact h1
  have hget2 : blk.body[fr.pos + (2 + args.length)] = .assign dst (.arg (.v x)) := by
    have h1 : blk.body.toList[fr.pos + (2 + args.length)]? = some (.assign dst (.arg (.v x))) := by
      rw [hbodySplit]
      have hl : (acc.reverse ++ (.store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args)).length =
          fr.pos + (1 + args.length) := by simp [hpreLen, mkFieldStores_length]; omega
      rw [List.getElem?_append_right (by omega), hl]
      have hsub : fr.pos + (2 + args.length) - (fr.pos + (1 + args.length)) = 1 := by omega
      rw [hsub]; rfl
    simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hpos2, Option.some.injEq] at h1
    exact h1
  let env1 := fr.env.insert slot xVal
  have hx1 : env1[x]? = some xVal := by rw [Lir.env_insert_ne _ _ hsx, hx]
  have sAsn1 : Lir.semStep inl
      { mem := mem', ctx, stack := { fr with pos := fr.pos + (1 + args.length), dsts := [] } :: rest } =
      .next { mem := mem', ctx, stack := { fr with pos := fr.pos + (2 + args.length), env := env1, dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    have h1 := Lir.step_stmt (fr := { fr with pos := fr.pos + (1 + args.length), dsts := [] })
      (mem := mem') (ctx := ctx) (rest := rest) (ρ' := env1) (mem' := mem')
      hF' hblk hpos1 hget1 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hx, env1])
    have hidx : fr.pos + (1 + args.length) + 1 = fr.pos + (2 + args.length) := by omega
    simpa [hidx] using h1
  have sAsn2 : Lir.semStep inl
      { mem := mem', ctx, stack := { fr with pos := fr.pos + (2 + args.length), env := env1, dsts := [] } :: rest } =
      .next { mem := mem', ctx, stack := { fr with pos := fr.pos + (3 + args.length), env := env', dsts := [] } :: rest } false := by
    apply Lir.semStep_next.mpr
    have h1 := Lir.step_stmt (fr := { fr with pos := fr.pos + (2 + args.length), env := env1, dsts := [] })
      (mem := mem') (ctx := ctx) (rest := rest) (ρ' := env') (mem' := mem')
      hF' hblk hpos2 hget2 rfl (by simp [Lir.Stmt.exec, Lir.Rhs.eval, Lir.Arg.eval, hx1, env', env1])
    have hidx : fr.pos + (2 + args.length) + 1 = fr.pos + (3 + args.length) := by omega
    simpa [hidx] using h1
  have htot : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
      { mem := mem', ctx, stack := { fr with pos := fr.pos + (3 + args.length), env := env', dsts := [] } :: rest } := by
    have hwr' : Sem.Star (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0
        { mem := mem', ctx, stack := { fr with pos := fr.pos + (1 + args.length), dsts := [] } :: rest } := by
      have h2 : { fn := fr.fn, label := fr.label, pos := acc.reverse.length + (1 + args.length), env := fr.env, dsts := [] } =
          { fr with pos := fr.pos + (1 + args.length), dsts := [] } := by
        cases fr; simp [hpreLen]
      rwa [hfrEq, h2] at hwrStar
    exact hwr'.trans (.free sAsn1 (.free sAsn2 (.refl _)))
  exact star_zero_split htot (fun heq => by
    have hst := congrArg (fun s => (s.stack.head?.map (·.pos))) heq
    simp at hst)

theorem inl_arrFusedResetReuse_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 rest2 : List Lir.Stmt} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {idx1 : Nat} {lay1 : Rt.Rc.CellLayout} {mask : UInt64}
    {idx2 : Nat} {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {xVal : Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = s1 :: s2 :: rest2)
    (hp : classifyReusePair l s1 s2 = some (.fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls args))
    (hposB1 : rawPos < B.body.size) (hgetB1 : B.body[rawPos] = s1)
    (hposB2 : rawPos + 1 < B.body.size) (hgetB2 : B.body[rawPos + 1] = s2)
    (hx : fr.env[x]? = some xVal) (hxLt : (x : Nat) < freshBase F)
    (hargsLt : argsMax args 0 < freshBase F) :
    let inl := inlineReuseProgram l raw
    let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
    ReuseChunkPos l F b B (rawPos + 2) (fr.label + 9) (1 + args.length) ∧
    (∃ pubBlk postJ, InlineAllocShape (inlineReuseFunc l F) (fr.label + 3) (fr.label + 9) (tmp + 2) slot dst (.v (tmp + 1)) lay2 cls args pubBlk postJ) ∧
    (inlineReuseFunc l F).blocks[fr.label + 2]? =
      some {
        body := #[.call [tmp + 1] (arrResetWrapper l idx1) [.v x, .imm mask]],
        term := .br .tnz .w64 (.v (tmp + 1)) (.imm 1) ⟨fr.label + 3, []⟩ ⟨fr.label + 9, [.v (tmp + 1), .v (tmp + 1)]⟩,
        cold := true } ∧
    (∀ {vals mem'}, evalUniqueCheck xVal mem = .unique →
      Lir.evalArgs fr.env args = some vals →
      writeReuseMem mem xVal hdr2 vals = some mem' →
      ∃ env' s',
        AgreeBelow (freshBase F) ((fr.env.insert slot xVal).insert dst xVal) env' ∧
        Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s' false ∧
        Sem.Star (Lir.semStep inl) s' 0
          { mem := mem', ctx, stack := { fr with label := fr.label + 9, pos := 1 + args.length, env := env', dsts := [] } :: rest }) ∧
    (evalUniqueCheck xVal mem = .shared →
      ∃ callee env' s',
        Lir.enter raw (arrResetWrapper l idx1) [xVal, mask] = some callee ∧
        AgreeBelow (freshBase F) fr.env env' ∧
        Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s' false ∧
        Sem.Star (Lir.semStep inl) s' 1
          { mem, ctx, stack := callee :: { fr with label := fr.label + 2, pos := 1, env := env', dsts := [tmp + 1] } :: rest }) ∧
    (evalUniqueCheck xVal mem = .stuck →
      Sem.Reaches (Lir.semStep inl) { mem, ctx, stack := fr :: rest } 0 .stuck) := by
  intro inl hdr2
  obtain ⟨hc1, _, _, _, _, _, _, hnd, hns⟩ := classifyReusePair_eq_fusedResetReuse hp
  obtain ⟨c1, hc1', hlay1, hcls1, _, _, _⟩ := classifyReuse_eq_reset hc1
  let pubInit : List Lir.Stmt := Lir.Stmt.store .w64 (cellAddr dst) (.imm hdr2) :: mkFieldStores dst 0 args
  have hpubLen : pubInit.length = 1 + args.length := by
    simp only [pubInit, List.length_cons, mkFieldStores_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReusePair l B.cold (.fusedResetReuse slot x dst idx1 lay1 mask idx2 lay2 cls args) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold rest2 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_pair _ _ _ _ _ _ _ _ _ _ _ hp]
  have cpNext : ReuseChunkAt l F b B (rawPos + 2) (fr.label + 9) (1 + args.length) (tmp + 7) [slot, dst] pubInit.reverse rest2 := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake1 : B.body.toList.take (rawPos + 1) = B.body.toList.take rawPos ++ [s1] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB1, hgetB1]; simp
      have htake2 : B.body.toList.take (rawPos + 2) = B.body.toList.take (rawPos + 1) ++ [s2] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB2, hgetB2]; simp
      rw [htake2, htake1, List.append_assoc, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => by
      have h := hcp.blocksMatch (9 + k) blk (by
        rw [hexp]; dsimp only [stepReusePair]; rw [Nat.add_comm 9 k]; exact hk)
      simpa [Nat.add_assoc] using h
    inPosEq := by rw [List.length_reverse, hpubLen]
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_pair _ _ _ _ hp] at this
      simp only [reusePairExtra] at this
      dsimp only [Lir.Label] at this ⊢; omega }
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some ({
      params, body := acc.reverse.toArray,
      term := .br .tnz .w64 (.v x) (.imm 1) ⟨fr.label + 2, []⟩ ⟨fr.label + 1, []⟩, cold := B.cold } : Lir.Block) := by
    simpa using hcp.blocksMatch 0 _ (by rw [hexp]; rfl)
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some ({
      body := #[.assign tmp (.load .w32 .zero (cellAddr x 4))],
      term := .br .eq .w32 (.v tmp) (.imm 0) ⟨fr.label + 9, [.v x, .v x]⟩ ⟨fr.label + 2, []⟩, cold := B.cold } : Lir.Block) :=
    hcp.blocksMatch 1 _ (by rw [hexp]; rfl)
  have hb2 : (inlineReuseFunc l F).blocks[fr.label + 2]? = some ({
      body := #[.call [tmp + 1] (arrResetWrapper l idx1) [.v x, .imm mask]],
      term := .br .tnz .w64 (.v (tmp + 1)) (.imm 1) ⟨fr.label + 3, []⟩ ⟨fr.label + 9, [.v (tmp + 1), .v (tmp + 1)]⟩,
      cold := true } : Lir.Block) :=
    hcp.blocksMatch 2 _ (by rw [hexp]; rfl)
  have hb3 : (inlineReuseFunc l F).blocks[fr.label + 3]? = some ({
      body := #[.assign (tmp + 2) (.load .w64 .zero (ctxAddr (Int.ofNat (8 * cls))))],
      term := .br .eq .w64 (.v (tmp + 2)) (.imm 0) ⟨fr.label + 5, []⟩ ⟨fr.label + 4, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 3 _ (by rw [hexp]; rfl)
  have hb4 : (inlineReuseFunc l F).blocks[fr.label + 4]? = some ({
      body := #[.assign (tmp + 3) (.load .w64 .zero (cellAddr (tmp + 2))),
        .store .w64 (ctxAddr (Int.ofNat (8 * cls))) (.v (tmp + 3))],
      term := .jump ⟨fr.label + 9, [.v (tmp + 1), .v (tmp + 2)]⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 4 _ (by rw [hexp]; rfl)
  have hb5 : (inlineReuseFunc l F).blocks[fr.label + 5]? = some ({
      body := #[.assign (tmp + 4) (.load .w64 .zero (ctxAddr Rt.bumpOff)),
        .assign (tmp + 5) (.load .w64 .zero (ctxAddr Rt.limitOff))],
      term := .brOvf .addC (tmp + 6) (.v (tmp + 4)) (.imm (UInt64.ofNat (Rt.Rc.classBytes cls)))
        ⟨fr.label + 6, []⟩ ⟨fr.label + 8, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 5 _ (by rw [hexp]; rfl)
  have hb6 : (inlineReuseFunc l F).blocks[fr.label + 6]? = some ({
      body := #[],
      term := .br .ule .w64 (.v (tmp + 6)) (.v (tmp + 5)) ⟨fr.label + 7, []⟩ ⟨fr.label + 8, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 6 _ (by rw [hexp]; rfl)
  have hb7 : (inlineReuseFunc l F).blocks[fr.label + 7]? = some ({
      body := #[.store .w64 (ctxAddr Rt.bumpOff) (.v (tmp + 6))],
      term := .jump ⟨fr.label + 9, [.v (tmp + 1), .v (tmp + 4)]⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 7 _ (by rw [hexp]; rfl)
  have hb8 : (inlineReuseFunc l F).blocks[fr.label + 8]? = some ({ body := #[], term := .fail .heap, cold := true } : Lir.Block) :=
    hcp.blocksMatch 8 _ (by rw [hexp]; rfl)
  obtain ⟨pubBlk, postJ, hpub0, hpubP, hpubBody0, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold rest2
      (fr.label + 9) (tmp + 7) [slot, dst] pubInit.reverse
  have hpub : (inlineReuseFunc l F).blocks[fr.label + 9]? = some pubBlk := by
    simpa using cpNext.blocksMatch 0 pubBlk hpub0
  have hpubBody : pubBlk.body.toList = [.store .w64 (cellAddr dst) (.imm hdr2)] ++ mkFieldStores dst 0 args ++ postJ := by
    simpa [pubInit, List.reverse_reverse, List.cons_append] using hpubBody0
  have hshape : InlineAllocShape (inlineReuseFunc l F) (fr.label + 3) (fr.label + 9) (tmp + 2) slot dst (.v (tmp + 1)) lay2 cls args pubBlk postJ := {
    pubGt := by dsimp only [Lir.Label]; omega
    pubLookup := hpub
    pubParams := hpubP
    pubBody := hpubBody
    b0 := hb3
    b1 := by simpa [Nat.add_assoc] using hb4
    b2 := by simpa [Nat.add_assoc] using hb5
    b3 := by simpa [Nat.add_assoc] using hb6
    b4 := by simpa [Nat.add_assoc] using hb7
    b5 := by simpa [Nat.add_assoc] using hb8 }
  have hpos0 : fr.pos = acc.reverse.toArray.size := by simp [hcp.inPosEq]
  refine ⟨⟨_, _, _, _, cpNext⟩, ⟨pubBlk, postJ, hshape⟩, hb2, ?_, ?_, ?_⟩
  · intro vals mem' huniq hargs hwr
    unfold evalUniqueCheck at huniq
    have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by
      cases ht : Lir.Cond.holds .tnz .w64 xVal 1
      · rfl
      · simp [ht] at huniq
    simp only [htagF, Bool.false_eq_true, ↓reduceIte] at huniq
    cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | none => simp [hlc] at huniq
    | some cnt =>
      simp only [hlc] at huniq
      have hz : (X86.Width.w32.truncate cnt).toNat = 0 := by
        by_cases h0 : (X86.Width.w32.truncate cnt).toNat = 0
        · exact h0
        · simp [h0] at huniq
      have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = true := by rw [w32_eq_zero]; simp [hz]
      have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
      let env1 := fr.env.insert tmp cnt
      have hx1 : env1[x]? = some xVal := by
        rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega), hx]
      have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } false := by
        apply Lir.semStep_next.mpr
        exact Lir.step_stmt (fr := { fr with label := fr.label + 1, pos := 0 }) (ρ' := env1) (mem' := mem)
          hF' hb1 (by simp) rfl rfl
          (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc, env1])
      let env2 := (env1.insert slot xVal).insert dst xVal
      have s3 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 9, pos := 0, env := env2 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term (fr := { fr with label := fr.label + 1, pos := 1, env := env1 }) hF' hb1 rfl]
        have hfwd : ¬ (fr.label + 9 ≤ fr.label + 1) := by dsimp only [Lir.Label]; omega
        simp [Lir.Arg.eval, env1, hx1, heq0, Lir.takeEdge, Lir.evalArgs, hpub, hpubP, Lir.bindParams, hfwd, env2]
      have hargs2 : Lir.evalArgs env2 args = some vals := by
        simp only [env2]
        rw [evalArgs_insert_not_mem (argsContainVReg_false hnd),
          evalArgs_insert_not_mem (argsContainVReg_false hns),
          ← (AgreeBelow.refl.insert_ge hcp.tmpGe cnt).evalArgs_eq hargsLt, hargs]
      have hpubBody' : pubBlk.body.toList =
          [] ++ (.store .w64 (cellAddr dst 0) (.imm hdr2) :: mkFieldStores dst 0 args) ++ postJ := by
        simpa [cellAddr] using hpubBody
      have hwrStar := exec_writeReuse (p := inl) (F := inlineReuseFunc l F) (B := pubBlk)
        (fn := fr.fn) (lbl := fr.label + 9) (base := dst) (addr := xVal) (hdr := hdr2)
        (ctx := ctx) (rest := rest) (env := env2) hF' hpub (by simp [env2]) hpubBody' hargs2 (mem := mem)
      rw [hwr] at hwrStar
      have hfrPub : ({ fn := fr.fn, label := fr.label + 9, pos := 0, env := env2, dsts := [] } : Lir.Frame) =
          { fr with label := fr.label + 9, pos := 0, env := env2 } := by
        cases fr; dsimp only at hdsts; subst hdsts; rfl
      refine ⟨env2, _, ((AgreeBelow.refl.insert_ge hcp.tmpGe cnt).insert_same slot xVal).insert_same dst xVal,
        s1, .free s2 (.free s3 (by simpa [hfrPub] using hwrStar))⟩
  · intro hshared
    have hwrapRaw : raw.funcs[arrResetWrapper l idx1]? =
        some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay1 cls) := by
      rw [hlay1]; exact hr.resetWrap idx1 c1 cls hc1' (by rwa [← hlay1])
    have hwrapInl : inl.funcs[arrResetWrapper l idx1]? =
        some (mkResetWrapper (arrIsUniqueProc l) l.incProc l.decProc lay1 cls) := by
      rw [hlay1]; exact inlineReuseProgram_resetWrap l raw hr hc1' (by rwa [← hlay1])
    let eW : Lir.Env := (({} : Lir.Env).insert 0 xVal).insert 1 mask
    let callee : Lir.Frame := { fn := arrResetWrapper l idx1, label := 0, pos := 0, env := eW }
    have hentRaw : Lir.enter raw (arrResetWrapper l idx1) [xVal, mask] = some callee := by
      simp [Lir.enter, hwrapRaw, mkResetWrapper, Lir.bindParams, eW, callee]
    have hentInl : Lir.enter inl (arrResetWrapper l idx1) [xVal, mask] = some callee := by
      simp [Lir.enter, hwrapInl, mkResetWrapper, Lir.bindParams, eW, callee]
    unfold evalUniqueCheck at hshared
    by_cases htag : Lir.Cond.holds .tnz .w64 xVal 1 = true
    · have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        simp [Lir.Arg.eval, hx, htag, Lir.takeEdge, Lir.evalArgs, hb2, Lir.bindParams]
      have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0 } :: rest } =
          .next { mem, ctx, stack := callee :: { fr with label := fr.label + 2, pos := 1, dsts := [tmp + 1] } :: rest } true := by
        apply Lir.semStep_next.mpr
        exact Lir.step_call (fr := { fr with label := fr.label + 2, pos := 0 }) hF' hb2 (by simp) rfl
          (by simp [Lir.evalArgs, Lir.Arg.eval, hx]) hentInl
      exact ⟨callee, fr.env, _, hentRaw, AgreeBelow.refl, s1, .charge s2 (.refl _)⟩
    · have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by simpa using htag
      simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hshared
      cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
      | none => simp [hlc] at hshared
      | some cnt =>
        simp only [hlc] at hshared
        have hnz : (X86.Width.w32.truncate cnt).toNat ≠ 0 := by intro hz; simp [hz] at hshared
        have heq0 : Lir.Cond.holds .eq .w32 cnt 0 = false := by rw [w32_eq_zero]; simp [hnz]
        have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
            .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term hF' hb0 hpos0]
          simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
        let env1 := fr.env.insert tmp cnt
        have hx1 : env1[x]? = some xVal := by
          rw [Lir.env_insert_ne _ _ (by dsimp only [Lir.VReg] at hxLt ⊢; have := hcp.tmpGe; omega), hx]
        have s2 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } =
            .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } false := by
          apply Lir.semStep_next.mpr
          exact Lir.step_stmt (fr := { fr with label := fr.label + 1, pos := 0 }) (ρ' := env1) (mem' := mem)
            hF' hb1 (by simp) rfl rfl
            (by simp [cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc, env1])
        have s3 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 1, env := env1 } :: rest } =
            .next { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0, env := env1 } :: rest } false := by
          apply Lir.semStep_next.mpr
          rw [Lir.step_term (fr := { fr with label := fr.label + 1, pos := 1, env := env1 }) hF' hb1 rfl]
          simp [Lir.Arg.eval, env1, heq0, Lir.takeEdge, Lir.evalArgs, hb2, Lir.bindParams]
        have s4 : Lir.semStep inl { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0, env := env1 } :: rest } =
            .next { mem, ctx, stack := callee :: { fr with label := fr.label + 2, pos := 1, env := env1, dsts := [tmp + 1] } :: rest } true := by
          apply Lir.semStep_next.mpr
          exact Lir.step_call (fr := { fr with label := fr.label + 2, pos := 0, env := env1 }) hF' hb2 (by simp) rfl
            (by simp [Lir.evalArgs, Lir.Arg.eval, hx1]) hentInl
        exact ⟨callee, env1, _, hentRaw, AgreeBelow.refl.insert_ge hcp.tmpGe cnt, s1,
          .free s2 (.free s3 (.charge s4 (.refl _)))⟩
  · intro hstuck
    unfold evalUniqueCheck at hstuck
    have htagF : Lir.Cond.holds .tnz .w64 xVal 1 = false := by
      cases ht : Lir.Cond.holds .tnz .w64 xVal 1
      · rfl
      · simp [ht] at hstuck
    simp only [htagF, Bool.false_eq_true, ↓reduceIte] at hstuck
    cases hlc : Lir.loadWord mem .w32 .zero (xVal + Lir.dispWord 4) with
    | some cnt =>
      rw [hlc] at hstuck; dsimp only at hstuck
      split at hstuck <;> cases hstuck
    | none =>
      have s1 : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
          .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } false := by
        apply Lir.semStep_next.mpr
        rw [Lir.step_term hF' hb0 hpos0]
        simp [Lir.Arg.eval, hx, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams]
      refine .free s1 (.final ?_)
      have hst : Lir.step inl { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0 } :: rest } = .stuck := by
        unfold Lir.step
        simp [hF', hb1, cellAddr, Lir.Stmt.exec, Lir.Rhs.eval, addr_cell fr.env ctx x xVal 4 hx, hlc]
      rw [Lir.semStep, hst]; exact .stuck

theorem inl_arrFusedResetUReuseU1_exec {l : Layout} {raw : Lir.Program} (hr : ArrReuseRuntimeFuncs l raw)
    {F : Lir.Func} {B : Lir.Block} {fr : Lir.Frame} {rest : List Lir.Frame}
    {mem : X86.Memory} {ctx : Lir.Word} {b rawPos tmp : Nat} {params : List Lir.VReg}
    {acc rest0 rest2 : List Lir.Stmt} {s1 s2 : Lir.Stmt}
    {slot x dst : Lir.VReg} {lay1 : Rt.Rc.CellLayout} {mask : UInt64} {deadIdx : Nat}
    {lay2 : Rt.Rc.CellLayout} {cls : Nat} {args : List Lir.Arg}
    {xVal deadVal : Lir.Word}
    (hltFn : fr.fn < l.sourceCount) (hF : raw.funcs[fr.fn]? = some F)
    (hdsts : fr.dsts = [])
    (hcp : ReuseChunkAt l F b B rawPos fr.label fr.pos tmp params acc rest0)
    (hrest : rest0 = s1 :: s2 :: rest2)
    (hp : classifyReusePair l s1 s2 = some (.fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls args))
    (hposB1 : rawPos < B.body.size) (hgetB1 : B.body[rawPos] = s1)
    (hposB2 : rawPos + 1 < B.body.size) (hgetB2 : B.body[rawPos + 1] = s2)
    (hx : fr.env[x]? = some xVal) (hxLt : (x : Nat) < freshBase F)
    (hargsLt : argsMax args 0 < freshBase F)
    (hload : Lir.loadWord mem .w64 .zero (xVal + Lir.dispWord (Int.ofNat (8 * (deadIdx + 1)))) = some deadVal) :
    let inl := inlineReuseProgram l raw
    let hdr1 := Rt.Rc.dynamicHeader lay1.nobj cls lay1.tag 1
    let hdr2 := Rt.Rc.dynamicHeader lay2.nobj cls lay2.tag 1
    let pFr0 : Lir.Frame := { fn := l.decProc, label := 0, pos := 0, env := ({} : Lir.Env).insert 0 deadVal }
    ReuseChunkPos l F b B (rawPos + 2) (fr.label + 2) (3 + args.length) ∧
    (inlineReuseFunc l F).blocks[fr.label + 1]? =
      some { body := (mkShellStores x hdr1 lay1.nobj ++ [Lir.Stmt.call [] l.decProc [.v tmp]]).toArray,
             term := .jump ⟨fr.label + 2, []⟩, cold := true } ∧
    (∃ jb postJ, (inlineReuseFunc l F).blocks[fr.label + 2]? = some jb ∧ jb.params = [] ∧
      jb.body.toList = (.store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args) ++
        [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))] ++ postJ) ∧
    (∀ {vals mem'}, Lir.Cond.holds .tnz .w64 deadVal 1 = true →
      Lir.evalArgs fr.env args = some vals →
      writeReuseMem mem xVal hdr2 vals = some mem' →
      ∃ env' s',
        AgreeBelow (freshBase F) ((fr.env.insert slot xVal).insert dst xVal) env' ∧
        Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s' false ∧
        Sem.Star (Lir.semStep inl) s' 0
          { mem := mem', ctx, stack := { fr with label := fr.label + 2, pos := 3 + args.length, env := env', dsts := [] } :: rest }) ∧
    (∀ {mem_sh}, Lir.Cond.holds .tnz .w64 deadVal 1 = false →
      writeShellMem mem xVal hdr1 lay1.nobj = some mem_sh →
      ∃ env1 s',
        AgreeBelow (freshBase F) fr.env env1 ∧
        Lir.semStep inl { mem, ctx, stack := fr :: rest } = .next s' false ∧
        Sem.Star (Lir.semStep inl) s' 1
          { mem := mem_sh, ctx, stack := pFr0 ::
            { fr with label := fr.label + 1, pos := (1 + lay1.nobj) + 1, env := env1, dsts := [] } :: rest }) := by
  intro inl hdr1 hdr2 pFr0
  obtain ⟨_, _, _, _, _, _, _, hsx, _, _, _⟩ := classifyReusePair_eq_fusedResetUReuseU1 hp
  let fused : List Lir.Stmt :=
    .store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args ++
      [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))]
  have hfLen : fused.length = 3 + args.length := by simp [fused, mkFieldStores_length]; omega
  have hexp : expandReuseStmts l (newReuseLabel l F) B.term B.cold rest0 fr.label tmp params acc =
      let r := stepReusePair l B.cold (.fusedResetUReuseU1 slot x dst lay1 mask deadIdx lay2 cls args) fr.label tmp params acc
      let t := expandReuseStmts l (newReuseLabel l F) B.term B.cold rest2 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
      (r.1 ++ t.1, t.2) := by
    rw [hrest, expandReuseStmts_cons_pair _ _ _ _ _ _ _ _ _ _ _ hp]
  have cpNext : ReuseChunkAt l F b B (rawPos + 2) (fr.label + 2) (3 + args.length) (tmp + 1) [] fused.reverse rest2 := {
    bLookup := hcp.bLookup
    tmpGe := by have := hcp.tmpGe; omega
    split := by
      have htake1 : B.body.toList.take (rawPos + 1) = B.body.toList.take rawPos ++ [s1] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB1, hgetB1]; simp
      have htake2 : B.body.toList.take (rawPos + 2) = B.body.toList.take (rawPos + 1) ++ [s2] := by
        rw [List.take_add_one, Array.getElem?_toList, Array.getElem?_eq_getElem hposB2, hgetB2]; simp
      rw [htake2, htake1, List.append_assoc, List.append_assoc]; simpa [hrest] using hcp.split
    posLe := by omega
    blocksMatch := fun k blk hk => by
      have h := hcp.blocksMatch (2 + k) blk (by
        rw [hexp]; dsimp only [stepReusePair]; rw [Nat.add_comm 2 k]; exact hk)
      simpa [Nat.add_assoc] using h
    inPosEq := by rw [List.length_reverse, hfLen]
    endLbl := by
      have := hcp.endLbl
      rw [hrest, reuseStmtsExtra_cons_pair _ _ _ _ hp] at this
      simp only [reusePairExtra] at this
      dsimp only [Lir.Label] at this ⊢; omega }
  have hF' : inl.funcs[fr.fn]? = some (inlineReuseFunc l F) := by
    rw [inlineReuseProgram_get_lt l raw hltFn, hF]; rfl
  let loadStmt : Lir.Stmt := .assign tmp (.load .w64 .zero (cellAddr x (Int.ofNat (8 * (deadIdx + 1)))))
  have hb0 : (inlineReuseFunc l F).blocks[fr.label]? = some ({
      params, body := (loadStmt :: acc).reverse.toArray,
      term := .br .tnz .w64 (.v tmp) (.imm 1) ⟨fr.label + 2, []⟩ ⟨fr.label + 1, []⟩, cold := B.cold } : Lir.Block) := by
    have h0 := hcp.blocksMatch 0 _ (by rw [hexp]; rfl)
    rw [Nat.add_zero] at h0
    exact h0
  have hb1 : (inlineReuseFunc l F).blocks[fr.label + 1]? = some ({
      body := (mkShellStores x hdr1 lay1.nobj ++ [Lir.Stmt.call [] l.decProc [.v tmp]]).toArray,
      term := .jump ⟨fr.label + 2, []⟩, cold := true } : Lir.Block) :=
    hcp.blocksMatch 1 _ (by rw [hexp]; rfl)
  obtain ⟨jb, postJ, hj0, hjp, hjbBody0, _, _⟩ :=
    ReuseChunkPos.firstBlock_of_expandStmts l (newReuseLabel l F) B.term B.cold rest2
      (fr.label + 2) (tmp + 1) [] fused.reverse
  have hb2 : (inlineReuseFunc l F).blocks[fr.label + 2]? = some jb := by
    simpa using cpNext.blocksMatch 0 jb hj0
  have hjbBody : jb.body.toList = (.store .w64 (cellAddr x 0) (.imm hdr2) :: mkFieldStores x 0 args) ++
      [.assign slot (.arg (.v x)), .assign dst (.arg (.v x))] ++ postJ := by
    simpa [fused, List.reverse_reverse, List.append_assoc] using hjbBody0
  have hpos0Lt : fr.pos < ((loadStmt :: acc).reverse.toArray).size := by
    simp [hcp.inPosEq]
  have hget0 : ((loadStmt :: acc).reverse.toArray)[fr.pos]'hpos0Lt = loadStmt := by
    have h1 : (loadStmt :: acc).reverse[fr.pos]? = some loadStmt := by
      rw [List.reverse_cons, List.getElem?_append_right (by simp [hcp.inPosEq])]
      simp [hcp.inPosEq]
    have h2 : ((loadStmt :: acc).reverse.toArray)[fr.pos]? = some loadStmt := by
      rw [List.getElem?_toArray]; exact h1
    rw [Array.getElem?_eq_getElem hpos0Lt] at h2
    exact Option.some.inj h2
  let env1 := fr.env.insert tmp deadVal
  have hag1 : AgreeBelow (freshBase F) fr.env env1 := AgreeBelow.refl.insert_ge hcp.tmpGe deadVal
  have hx1 : env1[x]? = some xVal := by rw [← hag1 x hxLt, hx]
  have sLd : Lir.semStep inl { mem, ctx, stack := fr :: rest } =
      .next { mem, ctx, stack := { fr with pos := fr.pos + 1, env := env1 } :: rest } false := by
    apply Lir.semStep_next.mpr
    exact Lir.step_stmt (fr := fr) (ρ' := env1) (mem' := mem)
      hF' hb0 hpos0Lt hget0 rfl
      (by simp only [loadStmt, cellAddr, Lir.Stmt.exec, Lir.Rhs.eval,
        addr_cell fr.env ctx x xVal _ hx, Option.bind_eq_bind, Option.bind_some, hload, env1])
  have hpos0End : fr.pos + 1 = ((loadStmt :: acc).reverse.toArray).size := by simp [hcp.inPosEq]
  refine ⟨⟨_, _, _, _, cpNext⟩, hb1, ⟨jb, postJ, hb2, hjp, hjbBody⟩, ?_, ?_⟩
  · intro vals mem' htag hargs hwr
    have sBr : Lir.semStep inl { mem, ctx, stack := { fr with pos := fr.pos + 1, env := env1 } :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 2, pos := 0, env := env1 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fr with pos := fr.pos + 1, env := env1 }) hF' hb0 hpos0End]
      have hfwd : ¬ (fr.label + 2 ≤ fr.label) := by dsimp only [Lir.Label]; omega
      simp [Lir.Arg.eval, env1, htag, Lir.takeEdge, Lir.evalArgs, hb2, hjp, Lir.bindParams, hfwd]
    have hargs1 : Lir.evalArgs env1 args = some vals := by
      rw [← hag1.evalArgs_eq hargsLt, hargs]
    have hjoin := exec_fusedResetU1_join (p := inl) (F' := inlineReuseFunc l F) (joinBlk := jb)
      (fn := fr.fn) (joinLbl := fr.label + 2) (slot := slot) (x := x) (dst := dst)
      (lay2 := lay2) (cls := cls) (args := args) (postJ := postJ)
      (xVal := xVal) (ctx := ctx) (vals := vals) (env := env1) (mem := mem) (mem' := mem') (rest := rest)
      hF' hb2 hsx hx1 hargs1 hjbBody hwr
    have hfr2 : ({ fn := fr.fn, label := fr.label + 2, pos := 0, env := env1, dsts := [] } : Lir.Frame) =
        { fr with label := fr.label + 2, pos := 0, env := env1 } := by
      cases fr; dsimp only at hdsts; subst hdsts; rfl
    refine ⟨(env1.insert slot xVal).insert dst xVal, _, (hag1.insert_same slot xVal).insert_same dst xVal,
      sLd, .free sBr (by simpa [hfr2] using hjoin)⟩
  · intro mem_sh htagF hws
    have sBr : Lir.semStep inl { mem, ctx, stack := { fr with pos := fr.pos + 1, env := env1 } :: rest } =
        .next { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0, env := env1 } :: rest } false := by
      apply Lir.semStep_next.mpr
      rw [Lir.step_term (fr := { fr with pos := fr.pos + 1, env := env1 }) hF' hb0 hpos0End]
      have hfwd : ¬ (fr.label + 1 ≤ fr.label) := by dsimp only [Lir.Label]; omega
      simp [Lir.Arg.eval, env1, htagF, Lir.takeEdge, Lir.evalArgs, hb1, Lir.bindParams, hfwd]
    let blk1 : Lir.Block :=
      { body := (mkShellStores x hdr1 lay1.nobj ++ [Lir.Stmt.call [] l.decProc [.v tmp]]).toArray,
        term := .jump ⟨fr.label + 2, []⟩, cold := true }
    have hbody1 : blk1.body.toList = [] ++ mkShellStores x hdr1 lay1.nobj ++ [Lir.Stmt.call [] l.decProc [.v tmp]] := by
      simp [blk1]
    have hsh := exec_mkShellStores (p := inl) (F := inlineReuseFunc l F) (B := blk1)
      (fn := fr.fn) (lbl := fr.label + 1) (x := x) (xVal := xVal) (hdr := hdr1)
      (ctx := ctx) (rest := rest) (env := env1) hF' hb1 hx1 hbody1 (mem := mem)
    rw [hws] at hsh
    have hdecInl : inl.funcs[l.decProc]? = some Rt.Rc.Gen.decArr := inlineReuseProgram_decProc l raw hr
    have hposCall : 1 + lay1.nobj < blk1.body.size := by
      simp only [blk1, List.size_toArray, List.length_append, mkShellStores_length, List.length_cons,
        List.length_nil]
      omega
    have hgetCall : blk1.body[1 + lay1.nobj]'hposCall = .call [] l.decProc [.v tmp] := by
      have h1 : blk1.body.toList[1 + lay1.nobj]? = some (.call [] l.decProc [.v tmp]) := by
        simp only [blk1]
        rw [List.getElem?_append_right (by rw [mkShellStores_length]; exact Nat.le_refl _), mkShellStores_length, Nat.sub_self]; rfl
      simp only [Array.getElem?_toList, Array.getElem?_eq_getElem hposCall, Option.some.injEq] at h1
      exact h1
    have sCall : Lir.semStep inl
        { mem := mem_sh, ctx, stack := { fn := fr.fn, label := fr.label + 1, pos := 1 + lay1.nobj, env := env1, dsts := [] } :: rest } =
        .next { mem := mem_sh, ctx, stack := pFr0 :: { fr with label := fr.label + 1, pos := (1 + lay1.nobj) + 1, env := env1, dsts := [] } :: rest } true := by
      apply Lir.semStep_next.mpr
      have h1 := Lir.step_call (p := inl) (F := inlineReuseFunc l F) (B := blk1)
        (fr := { fn := fr.fn, label := fr.label + 1, pos := 1 + lay1.nobj, env := env1, dsts := [] })
        (mem := mem_sh) (ctx := ctx) (rest := rest)
        (rs := []) (g := l.decProc) (as := [.v tmp]) (vs := [deadVal]) (callee := pFr0)
        hF' hb1 hposCall hgetCall (by simp [Lir.evalArgs, Lir.Arg.eval, env1])
        (by simp [Lir.enter, hdecInl, Rt.Rc.Gen.decArr, Lir.bindParams, pFr0])
      cases fr; exact h1
    have hfr1 : ({ fn := fr.fn, label := fr.label + 1, pos := 0, env := env1, dsts := [] } : Lir.Frame) =
        { fr with label := fr.label + 1, pos := 0, env := env1 } := by
      cases fr; dsimp only at hdsts; subst hdsts; rfl
    have hsh' : Sem.Star (Lir.semStep inl)
        { mem, ctx, stack := { fr with label := fr.label + 1, pos := 0, env := env1 } :: rest } 0
        { mem := mem_sh, ctx, stack := { fn := fr.fn, label := fr.label + 1, pos := 1 + lay1.nobj, env := env1, dsts := [] } :: rest } := by
      simpa [hfr1] using hsh
    exact ⟨env1, _, hag1, sLd, .free sBr (hsh'.trans (.charge sCall (.refl _)))⟩

end IxCC.Cfg.Rc.ArrayInline
