import IxCC.Lir.Proof.Opt.Sim

/-!
# Soundness of the optimisation-trace checker (`replayTrace`)

By induction on the trace, one case per step kind, each reusing the step's simulation lemma
(which holds for every program and site the step applies to):

| step | lemma |
|---|---|
| `inlineCall` | `inlineCallSite_sim` |
| `inlineTail` | `inlineTailSite_sim` |
| `versionOddFunc` | `versionOddFuncSite_sim` |
| `versionOddLoop` | `versionOddLoopSite_sim` |
| `ifConv` | `ifConvDiamondSiteWith_sim` |
| `unroll` | `unrollLoopSite_sim` |
| `stripMine` | `stripMine4LoopSite_sim` |
| `mergeJump` | `mergeJumpSite_sim` |
| `splitEdges` | `splitCriticalEdgesAt_sim` |
| `sinkLoad` | `sinkLoadSite_sim` |
| `check` | `checkProgramWithPlan_setFuncSelf`, `checkProgramWithPlan_sim` |

None of them assumes anything of the program the step is applied to beyond the step applying.
The copy gate only refuses steps, so it adds no case to the simulation; `replaySteps_cons` states
that every accepted step passed it.
-/

set_option autoImplicit false

namespace IxCC.Lir.Opt

open IxCC.Lir (FunId Func Program Word eval)
open IxCC.Sem (Sim)

theorem checkStep_withMain (p : Program) (g fi : FunId) (pt : FuncPatch) (pl : PlanCode) :
    checkStep { p with main := g } fi pt pl = (checkStep p fi pt pl).map fun q => { q with main := g } := by
  unfold checkStep
  rw [progSums_withMain]
  cases p.funcs[fi]? with
  | none => rfl
  | some F =>
      dsimp only
      split
      · split
        · rfl
        · split
          · rfl
          · split <;> rfl
      · rfl

theorem applyStep_withMain (p : Program) (g : FunId) (s : Step) :
    applyStep { p with main := g } s = (applyStep p s).map fun q => { q with main := g } := by
  cases s with
  | inlineCall fi blk pos => exact inlineCallSite_withMain p g fi blk pos
  | inlineTail fi blk => exact inlineTailSite_withMain p g fi blk
  | versionOddFunc fi odd => exact versionOddFuncSite_withMain p g fi odd
  | versionOddLoop fi h idxs outers => exact versionOddLoopSite_withMain p g fi h idxs outers
  | ifConv fi b av => exact ifConvDiamondSiteWith_withMain (expandAvail av) p g fi b
  | unroll fi h U =>
      simp only [applyStep]
      split
      · exact unrollLoopSite_withMain p g fi h U
      · rfl
  | stripMine fi ph h b ivIdx step => exact stripMine4LoopSite_withMain p g fi ph h b ivIdx step
  | mergeJump fi a b => exact mergeJumpSite_withMain p g fi a b
  | relabel fi perm => exact relabelSite_withMain p g fi perm
  | splitEdges fi =>
      simp only [applyStep, Option.map_some]
      rw [splitCriticalEdgesAt_withMain]
  | sinkLoad fi b pos x w ext addr t1 in1 t2 in2 => exact sinkLoadSite_withMain g
  | check fi pt pl => exact checkStep_withMain p g fi pt pl

theorem checkStep_spec {p q : Program} {fi : FunId} {pt : FuncPatch} {pc : PlanCode}
    (h : checkStep p fi pt pc = some q) :
    ∃ F pl sums, p.funcs[fi]? = some F ∧ pc.expand (planListBound F (pt.apply F)) = some pl ∧
      checkSummaries p sums = true ∧
      checkFuncWithPlan F (pt.apply F) pl sums (some fi) = true ∧
      q = { p with funcs := p.funcs.set! fi (pt.apply F) } := by
  unfold checkStep at h
  cases hF : p.funcs[fi]? with
  | none => simp [hF] at h
  | some F =>
      simp only [hF] at h
      split at h
      · split at h
        · cases h
        · rename_i pl hpl
          split at h
          · rename_i hc0
            cases h
            exact ⟨F, pl, #[], rfl, hpl, rfl, hc0, rfl⟩
          · split at h
            · rename_i hc1
              cases h
              exact ⟨F, pl, progSums p, rfl, hpl, checkSummaries_progSums p, hc1, rfl⟩
            · cases h
      · cases h
/-- One step simulates under its clock map. -/
theorem applyStep_sim {p q : Program} {s : Step} (h : applyStep p s = some q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sim Eq (stepClock s) (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) := by
  cases s with
  | inlineCall fi blk pos => exact inlineCallSite_sim h args mem ctx
  | inlineTail fi blk => exact inlineTailSite_sim h args mem ctx
  | versionOddFunc fi odd => exact versionOddFuncSite_sim h args mem ctx
  | versionOddLoop fi hl idxs outers => exact versionOddLoopSite_sim h args mem ctx
  | ifConv fi b av => exact ifConvDiamondSiteWith_sim h args mem ctx
  | unroll fi hl U =>
      simp only [applyStep] at h
      split at h
      · have hU : U ≠ 0 := by
          intro h0
          subst h0
          simp [unrollLoopSite] at h
        have hc : stepClock (.unroll fi hl U) = fun k => U * k + (U - 1) := by
          funext k
          simp [stepClock, hU]
        rw [hc]
        exact unrollLoopSite_sim h args mem ctx
      · cases h
  | stripMine fi ph hl b ivIdx step => exact stripMine4LoopSite_sim h args mem ctx
  | mergeJump fi a b => exact mergeJumpSite_sim h args mem ctx
  | relabel fi perm =>
      have hlen : perm.length ≠ 0 := by
        intro h0
        unfold applyStep relabelSite isValidBlockPerm at h
        cases hpfi : p.funcs[fi]? with
        | none => simp [hpfi] at h
        | some F =>
            simp only [hpfi] at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.size_toArray] at hc
              omega
            · cases h
      have hc : stepClock (.relabel fi perm) = fun k => perm.length * k + perm.length := by
        funext k; simp [stepClock, hlen]
      rw [hc]
      exact relabelSite_sim h args mem ctx
  | splitEdges fi =>
      simp only [applyStep, Option.some.injEq] at h
      subst h
      exact splitCriticalEdgesAt_sim p fi args mem ctx
  | sinkLoad fi b pos x w ext addr t1 in1 t2 in2 => exact sinkLoadSite_sim h args mem ctx
  | check fi pt pl =>
      obtain ⟨F, _, _, hF, _, hs, hc, rfl⟩ := checkStep_spec h
      exact checkProgramWithPlan_sim (checkProgramWithPlan_setFuncSelf hF hs hc) args mem ctx

/-- One step preserves `main`, the function count and every function's interface. -/
theorem applyStep_sameIface {p q : Program} {s : Step} (h : applyStep p s = some q) :
    SameIface p q := by
  cases s with
  | inlineCall fi blk pos => exact (inlineCallSite_sameIfaceAt h).1
  | inlineTail fi blk => exact (inlineTailSite_sameIfaceAt h).1
  | versionOddFunc fi odd => exact (versionOddFuncSite_sameIfaceAt h).1
  | versionOddLoop fi hl idxs outers => exact (versionOddLoopSite_sameIfaceAt h).1
  | ifConv fi b av => exact (ifConvDiamondSiteWith_sameIfaceAt h).1
  | unroll fi hl U =>
      simp only [applyStep] at h
      split at h
      · exact (unrollLoopSite_sameIfaceAt h).1
      · cases h
  | stripMine fi ph hl b ivIdx step => exact stripMine4LoopSite_sameIface h
  | mergeJump fi a b => exact (mergeJumpSite_sameIfaceAt h).1
  | relabel fi perm => exact (relabelSite_sameIfaceAt h).1
  | splitEdges fi =>
      simp only [applyStep, Option.some.injEq] at h
      subst h
      exact (splitCriticalEdgesAt_sameIfaceAt p fi).1
  | sinkLoad fi b pos x w ext addr t1 in1 t2 in2 => exact (sinkLoadSite_sameIfaceAt h).1
  | check fi pt pl =>
      obtain ⟨F, _, _, hF, _, _, hc, rfl⟩ := checkStep_spec h
      unfold checkFuncWithPlan at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact sameIface_of_set hF hc.1.1.1.1.2 hc.1.1.1.1.1.1 hc.1.1.1.1.1.2

/-- The copy gate reads only the functions of the program, not its entry. -/
theorem stepCopyDenied_withMain (deny : CopyDeny) (p : Program) (g : FunId) (s : Step) :
    stepCopyDenied deny { p with main := g } s = stepCopyDenied deny p s := by
  cases s <;> rfl

theorem replaySteps_withMain (deny : CopyDeny) (g : FunId) :
    ∀ (t : Trace) (i : Nat) (p : Program),
      replaySteps deny i { p with main := g } t =
        (replaySteps deny i p t).map fun q => { q with main := g }
  | [], _, _ => rfl
  | s :: t, i, p => by
      simp only [replaySteps, applyStep_withMain, stepCopyDenied_withMain]
      cases stepCopyDenied deny p s with
      | true => rfl
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases applyStep p s with
          | none => rfl
          | some q => exact replaySteps_withMain deny g t (i + 1) q

/-- An accepted replay of `s :: t` passed the copy gate on `s`, applied `s`, and replayed `t` on
the result. -/
theorem replaySteps_cons {deny : CopyDeny} {i : Nat} {p q : Program} {s : Step} {t : Trace}
    (h : replaySteps deny i p (s :: t) = .ok q) :
    stepCopyDenied deny p s = false ∧
      ∃ p1, applyStep p s = some p1 ∧ replaySteps deny (i + 1) p1 t = .ok q := by
  simp only [replaySteps] at h
  cases hd : stepCopyDenied deny p s with
  | true => simp [hd] at h
  | false =>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : applyStep p s with
      | none => simp [hs] at h
      | some p1 =>
          simp only [hs] at h
          exact ⟨rfl, p1, rfl, h⟩

theorem replaySteps_sim (deny : CopyDeny) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    ∀ (t : Trace) (i : Nat) (p q : Program), replaySteps deny i p t = .ok q →
      Sim Eq (traceClock t) (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx)
  | [], _, p, q, h => by
      simp only [replaySteps, Except.ok.injEq] at h
      subst h
      exact Sem.Sim.refl (fun _ => rfl) _
  | s :: t, i, p, q, h => by
      obtain ⟨-, p1, hs, h⟩ := replaySteps_cons h
      exact (show Sim Eq (fun k => stepClock s (traceClock t k)) _ _ from
        sim_eq_comp (eval_mono q args mem ctx) (applyStep_sim hs args mem ctx)
          (replaySteps_sim deny args mem ctx t (i + 1) p1 q h))

theorem replaySteps_sameIface (deny : CopyDeny) :
    ∀ (t : Trace) (i : Nat) (p q : Program), replaySteps deny i p t = .ok q → SameIface p q
  | [], _, p, q, h => by
      simp only [replaySteps, Except.ok.injEq] at h
      subst h
      exact SameIface.refl p
  | s :: t, i, p, q, h => by
      obtain ⟨-, p1, hs, h⟩ := replaySteps_cons h
      exact (applyStep_sameIface hs).trans (replaySteps_sameIface deny t (i + 1) p1 q h)

theorem replayTrace_spec {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q) :
    replaySteps deny 0 p t = .ok q ∧ q.wellFormed = true := by
  unfold replayTrace at h
  cases hr : replaySteps deny 0 p t with
  | error e => simp [hr] at h
  | ok q' =>
      simp only [hr] at h
      cases hc : q'.check with
      | error e => simp [hc] at h
      | ok u =>
          simp only [hc, Except.ok.injEq] at h
          subst h
          exact ⟨rfl, by simp [Lir.Program.wellFormed, hc, Except.toBool]⟩

/-- **The trace checker's output is well formed.** -/
theorem replayTrace_wellFormed {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q) :
    q.wellFormed = true :=
  (replayTrace_spec h).2

/-- **The trace checker's output simulates its input**, under the trace's clock map. -/
theorem replayTrace_sim {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sim Eq (traceClock t) (fun k => eval p k args mem ctx) (fun k => eval q k args mem ctx) :=
  replaySteps_sim deny args mem ctx t 0 p q (replayTrace_spec h).1

/-- `replayTrace_sim` at any entry function `g`. -/
theorem replayTrace_sim_at {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q) (g : FunId)
    (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sim Eq (traceClock t)
      (fun k => eval { p with main := g } k args mem ctx)
      (fun k => eval { q with main := g } k args mem ctx) := by
  have hr : replaySteps deny 0 { p with main := g } t = .ok { q with main := g } := by
    rw [replaySteps_withMain, (replayTrace_spec h).1]; rfl
  exact replaySteps_sim deny args mem ctx t 0 _ _ hr

/-- The trace checker preserves `main`, the function count and every function's interface. -/
theorem replayTrace_sameIface {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q) :
    SameIface p q :=
  replaySteps_sameIface deny t 0 p q (replayTrace_spec h).1

theorem replayTrace_func_iface {deny : CopyDeny} {p q : Program} {t : Trace}
    (h : replayTrace deny p t = .ok q)
    {g : FunId} {F : Func} (hF : p.funcs[g]? = some F) :
    ∃ G, q.funcs[g]? = some G ∧ G.conv = F.conv ∧ G.params = F.params ∧ G.results = F.results :=
  (replayTrace_sameIface h).2.2 g F hF

theorem stepClock_ge (s : Step) (k : Nat) : k ≤ stepClock s k := by
  cases s with
  | unroll fi h U =>
      simp only [stepClock]
      split
      · exact Nat.le_refl _
      · rename_i hU
        have := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hU)
        omega
  | inlineCall => simp only [stepClock]; omega
  | inlineTail => simp only [stepClock]; omega
  | stripMine => simp only [stepClock]; omega
  | relabel fi perm =>
      simp only [stepClock]
      split
      · exact Nat.le_refl _
      · rename_i hlen
        have := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hlen)
        omega
  | _ => exact Nat.le_refl _

/-- A trace's clock map is everywhere at least the identity. -/
theorem traceClock_ge : ∀ (t : Trace) (k : Nat), k ≤ traceClock t k
  | [], _ => Nat.le_refl _
  | s :: t, k => Nat.le_trans (traceClock_ge t k) (stepClock_ge s _)

end IxCC.Lir.Opt
