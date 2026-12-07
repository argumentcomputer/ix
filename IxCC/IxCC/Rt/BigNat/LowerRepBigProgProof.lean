import IxCC.Rt.BigNat.LowerRepBigFrameProof

/-! # Program-Level Refinement & Soundness for `lowerRepBig` (`IxCC.Rt.BigNat.LowerRepBigProgProof`)

Proves end-to-end instruction, call, terminator, forward-diagram, and program-level
soundness of `Rt.BigNat.lowerRepBig` across unpruned lowering, dead-block pruning,
and critical-edge splitting:

* `step_instr_repBig`: non-call instructions, fused strict-64 comparisons, and
  deferred two-step `matchLimbPair` execution.
* `step_call_instr_repBig`: call argument coercion (`operandsAtRepsBig`) and
  suspended caller frame setup (direct return, `box64`, `promoteRaw64ToNatVal`).
* `take_edge_repBig`, `step_term_repBig`, `final_trap_repBig`: edge transfers,
  all terminator forms, and traps.
* `diagram_repBig`: zero-`natOverflow` forward diagram (`ForwardNoOvf`).
* **`lowerRepBig_sound`**: clocked simulation `Sem.Sim` from `Cfg.run .immortal P`
  to `Lir.eval { lo.program with main := g }`.
* **`lowerRepBig_eval_ne_natOverflow`**: runtime zero-`.natOverflow` guarantee.

Strictly standard axioms `[propext, Classical.choice, Quot.sound]`; zero `sorry`. -/

set_option autoImplicit false

namespace IxCC.Rt.BigNat

open IxCC
open IxCC.Fir (FunId)
open IxCC.Lir (VReg Label Word)
open IxCC.Rt
open IxCC.Rt.Lower
open IxCC.Rt.LowerRep
open IxCC.Rt.Proof
open IxCC.Src (NatMap)
open IxCC.X86 (Memory)
/-! ## Section 5: Instruction and Call Steps -/

private theorem evalArgs_getElem? : ∀ {ρ : Own.Env} {as : List Fir.Arg} {vs : List Own.RVal}
    {i : Nat} {a : Fir.Arg}, Own.evalArgs ρ as = some vs → as[i]? = some a →
    vs[i]? = Own.evalArg ρ a
  | _, [], _, _, _, _, ha => by simp at ha
  | ρ, a0 :: as, vs, i, a, hvs, ha => by
    simp only [Own.evalArgs] at hvs
    cases h0 : Own.evalArg ρ a0 with
    | none => simp [h0] at hvs
    | some v0 =>
      simp only [h0] at hvs
      cases h1 : Own.evalArgs ρ as with
      | none => simp [h1] at hvs
      | some vs' =>
        simp only [h1, Option.some.injEq] at hvs
        subst hvs
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at ha ⊢; subst ha; exact h0.symm
        | succ i => simp only [List.getElem?_cons_succ] at ha ⊢; exact evalArgs_getElem? h1 ha

private theorem matchLimbPair_defs {i1 i2 : Cfg.Instr} {kind : LimbPairKind}
    {r1 r2 : VReg} {as : List Fir.Arg}
    (h : matchLimbPair i1 i2 = some (kind, r1, r2, as)) :
    ∃ o1 o2 x1 x2, i1 = .bind x1 (.fir (.prim (.word .w64 o1) as)) ∧
      i2 = .bind x2 (.fir (.prim (.word .w64 o2) as)) ∧ x1 ≠ x2 ∧
      ((x1 = r1 ∧ x2 = r2) ∨ (x1 = r2 ∧ x2 = r1)) := by
  cases i1 with | bind x1 rhs1 =>
  cases i2 with | bind x2 rhs2 =>
  cases rhs1 with | alloc _ _ _ | proj _ _ _ => simp [matchLimbPair] at h | fir f1 =>
  cases rhs2 with | alloc _ _ _ | proj _ _ _ => simp [matchLimbPair] at h | fir f2 =>
  cases f1 with | arg _ | call _ _ | ctor _ _ | proj _ _ _ => simp [matchLimbPair] at h | prim p1 as1 =>
  cases f2 with | arg _ | call _ _ | ctor _ _ | proj _ _ _ => simp [matchLimbPair] at h | prim p2 as2 =>
  cases p1 with | word w1 o1 => _ | _ => simp [matchLimbPair] at h
  cases p2 with | word w2 o2 => _ | _ => simp [matchLimbPair] at h
  cases w1 with | w64 => _ | _ => simp [matchLimbPair] at h
  cases w2 with | w64 => _ | _ => simp [matchLimbPair] at h
  simp only [matchLimbPair] at h
  by_cases hbad : (x1 == x2 || as1 != as2 || as1.any fun x => x == Fir.Arg.var x1) = true
  · simp only [hbad, ↓reduceIte] at h; cases h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    have hne : x1 ≠ x2 := by
      intro heq; apply hbad; simp [heq]
    have hasEq : as1 = as2 := by
      by_cases he : as1 = as2
      · exact he
      · exfalso; apply hbad
        have : (as1 != as2) = true := bne_iff_ne.2 he
        simp [this]
    subst hasEq
    cases o1 <;> try cases h
    all_goals (cases o2 <;> try cases h)
    all_goals (
      rcases as1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases h
      first
      | exact ⟨_, _, _, _, rfl, rfl, hne, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨_, _, _, _, rfl, rfl, hne, Or.inr ⟨rfl, rfl⟩⟩)

private theorem evalRhs_prim_heap_eq {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap}
    {op : Lam.Prim} {as : List Fir.Arg} {v : Own.RVal}
    (h : Own.evalRhs .immortal T ρ H (.fir (.prim op as)) = .ok (v, H')) : H' = H := by
  simp only [Own.evalRhs] at h
  cases has : Own.evalArgs ρ as with
  | none => simp [has] at h
  | some vs =>
    simp only [has] at h
    cases hp : Own.primResult T op vs with
    | ok w =>
      simp only [hp, Sem.Result.map, Sem.Result.bind, Sem.Result.ok.injEq, Prod.mk.injEq] at h
      exact h.2.symm
    | _ => simp [hp, Sem.Result.map, Sem.Result.bind] at h

/-- **A non-call instruction simulates Cfg's step** (handling normal instructions, fused
comparisons, and deferred two-step `matchLimbPair` execution) with zero `.natOverflow`. -/
theorem step_instr_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    {fr : Cfg.Frame} {stk : List (Cfg.Frame × Nat)} {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.run fr stk H) s₂)
    (hok : StateRepOk P cert (.run fr stk H))
    {x : Nat} {r : Own.Rhs} {is : List Cfg.Instr} (hfr : fr.rest = .bind x r :: is)
    (hnc : ∀ g as, r ≠ .fir (.call g as)) {v : Own.RVal} {H' : Own.Heap}
    (hev : Own.evalRhs .immortal P.tables fr.env H r = .ok (v, H')) :
    (∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim
        (.run { fr with rest := is, env := fr.env.insert x v } stk H') s₂') ∨
    FailsNoOvf lp s₂ := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, hst, ⟨hd, fd, blk, hmode⟩, hstk⟩ := hrel
  have hs₂ := state_eq hst hd
  rcases hmode with ⟨hpos, hρ, hfz⟩ |
      ⟨i1, i2, is', kind, r1, r2, as, x1, rhs1, ρOld, v1, hrest2, hi1, hmatch, henvEq, hev1, hvarsP, hpos, hρOld⟩
  · -- Normal mode
    obtain ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, hrun, hC, hl, ho, hsup,
      ⟨pre, hpre⟩, hfn, hlab, hposn⟩ := hpos
    rw [hfr] at hrun hpre
    rw [hfn, hlab, hposn] at hs₂
    have hx := instr_def_lt hblk hpre
    have hlive : ∀ y ∈ Cfg.Check.rhsVars r, ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y :=
      fun y hy hD => instr_live (T := tables P) hblk hpre y hy hD.toFused
    have hokB := hok fd blk hfd hblk
    rw [hfr] at hokB
    by_cases hcmp : (fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk).isSome = true ∧ is = []
    · -- Fused strict raw-64 comparison: Lir does nothing (0 steps)
      obtain ⟨hfs, rfl⟩ := hcmp
      obtain ⟨⟨init, c, a, a'⟩, hf⟩ := Option.isSome_iff_exists.1 hfs
      obtain ⟨y, op, alts, d, hi, rfl, hc, hterm⟩ := fused_last (fusableRepBig_some hf).1 hpre
      simp only [Cfg.Instr.bind.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      have hD : FusedRepBig (tables P) (cert.funCert fr.fn) fd x :=
        ⟨fr.blk, blk, pre, c, a, a', alts, d, hblk, hf, hterm⟩
      obtain ⟨rfl, vs, hvs, hres⟩ := evalRhs_prim hev
      obtain ⟨va, vb, rfl⟩ := evalArgs_two hvs
      have hnx : ∀ y ∈ Cfg.Check.argVars [a, a'], y ≠ x := fun y hy e => by
        subst e; exact hlive y (by simpa [Cfg.Check.rhsVars] using hy) hD
      left
      refine ⟨0, s₂, .refl _, hctx, Pw, b, hheap, lfr, lrest, hst,
        ⟨hd, fd, blk, Or.inl ⟨?_, hρ.insert_dead hx hD, ?_⟩⟩, hstk⟩
      · refine ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, ?_, hC, hl, ho, hsup,
          ⟨pre ++ [.bind x (.fir (.prim op [a, a']))], by simpa using hpre⟩, hfn, hlab, hposn⟩
        unfold restActRepBig at hrun ⊢
        simp only [hf] at hrun ⊢
        simpa using hrun
      · intro init' c' a1 a2 hf' _
        rw [hf] at hf'; cases hf'
        exact ⟨x, op, va, vb, v, by simpa using hpre.symm, by rw [evalArgs_insert_irrel hnx]; exact hvs,
          hres, by simp [NatMap.get?_insert]⟩
    · -- Check whether `(.bind x r)` pairs with the next instruction via `matchLimbPair`
      have hnotFused : (fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk).isSome = true → is ≠ [] := by
        intro hfs hnil; exact hcmp ⟨hfs, hnil⟩
      by_cases hpair : ∃ i2 is' kind r1 r2 as, is = i2 :: is' ∧ matchLimbPair (.bind x r) i2 = some (kind, r1, r2, as)
      · -- Deferred limb-pair step 1: 0 Lir steps, transition to pendingLimbPair
        obtain ⟨i2, is', kind, r1, r2, as, rfl, hmatch⟩ := hpair
        obtain ⟨o1, o2, x1, x2, hr1Eq, hi2Eq, -, -⟩ := matchLimbPair_defs hmatch
        simp only [Cfg.Instr.bind.injEq] at hr1Eq
        obtain ⟨rfl, rfl⟩ := hr1Eq
        have hH' : H' = H := evalRhs_prim_heap_eq hev
        subst hH'
        have hvars1 : ∀ a ∈ as, ∀ y, a = .var y →
            ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y ∧ (cert.funCert fr.fn).varRep y ≠ .erased := by
          intro a ha y hy
          have hne : (cert.funCert fr.fn).varRep y ≠ .erased := by
            have := hokB.1
            simp only [hmatch] at this
            exact this a ha y hy
          have hlv : ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
            apply hlive y
            subst hy
            exact argVars_of_mem ha
          exact ⟨hlv, hne⟩
        left
        refine ⟨0, s₂, .refl _, hctx, Pw, b, hheap, lfr, lrest, hst,
          ⟨hd, fd, blk, Or.inr ⟨.bind x (.fir (.prim (.word .w64 o1) as)), i2, is', kind, r1, r2, as, x,
            .fir (.prim (.word .w64 o1) as), fr.env, v, rfl, rfl, hmatch, rfl, hev, hvars1,
            ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, hrun, hC, hl, ho, hsup,
              ⟨pre, hpre⟩, hfn, hlab, hposn⟩, hρ⟩⟩, hstk⟩
      · -- Single non-call instruction: run `instrRepBig_sim`
        have hnoPair : ∀ i2 is', is = i2 :: is' → matchLimbPair (.bind x r) i2 = none := by
          intro i2 is' his
          cases hm : matchLimbPair (.bind x r) i2 with
          | none => rfl
          | some p =>
            obtain ⟨kind, r1, r2, as⟩ := p
            exact absurd ⟨i2, is', kind, r1, r2, as, his, hm⟩ hpair
        obtain ⟨st1, restInstrs, hi, hrest1⟩ := restActRepBig_cons_single hrun hnotFused hnoPair
        obtain ⟨hg1, hl1, ho1⟩ := SafeM.instrRepBig_safe fr.fn (tables P) procs cert (cert.funCert fr.fn)
          (.bind x r) sc bc rc ht.rcOff .leaf .leaf restInstrs hi hl ho
        have hg1F : Grows st1 stF := restActRepBig_grows ht.rcOff hrest1 hl1 ho1
        have hC1 : Ext C st1 := hg1F.ext hC
        have hokI : InstrRepOk (tables P) cert (cert.funCert fr.fn)
            (FusedRepBig (tables P) (cert.funCert fr.fn) fd) fr.env v (.bind x r) := by
          have h2 := hokB.2
          cases r with
          | fir e =>
            cases e with
            | call g as => exact absurd rfl (hnc g as)
            | arg _ | prim _ _ | ctor _ _ | proj _ _ _ => exact h2 v H' hev
          | alloc _ _ _ | proj _ _ _ => exact h2 v H' hev
        rcases instrRepBig_sim (rest := lrest) ht.noOvf ht.rcOff ht.ctorCert ht.bools ht.boolWords
            ht.noRodata ht.env hF hH hnc hi hC1 hl ho hsup hx hheap hρ hokI hev with
          ⟨cSteps, ρl', mem', b', Pw', w, hstar, hext, hheap', hble, hPpre, hrv, hrx, hfrE⟩ | hfail
        · have hfz' : FusedDoneRepBig (tables P) (cert.funCert fr.fn) fd blk
              { fr with rest := is, env := fr.env.insert x v } := by
            intro init c a a' hf hnil
            exact absurd hnil (hnotFused (by simp [hf]))
          have hρ' := (hρ.mono hheap.bumpAt hheap'.bumpAt hext hble hPpre).insert_frame hx hrx hrv hfrE
          left
          refine ⟨cSteps, Lir.atState mem' ctx fr.fn (off + st1.cur) st1.acc.length ρl' lrest,
            by rw [hs₂, hctx]; exact hstar, rfl, Pw', b', hheap', _, lrest, rfl,
            ⟨rfl, fd, blk, Or.inl ⟨⟨F, starts, off, C, st1, stF, hfd, hblk, hF, hL, hoff, hH,
              hrest1, hC, hl1, ho1, Nat.le_trans hsup hg1.fresh, ⟨pre ++ [.bind x r], by simpa using hpre⟩,
              rfl, rfl, rfl⟩, hρ', hfz'⟩⟩,
            hstk.mono hheap.bumpAt hheap'.bumpAt hext hble hPpre⟩
        · exact Or.inr (by rw [hs₂, hctx]; exact hfail)
  · -- Pending limb-pair step 2: execute `emitLimbPairBig_sim` and return to normal mode!
    rw [hrest2] at hfr
    simp only [List.cons.injEq] at hfr
    obtain ⟨rfl, rfl⟩ := hfr
    obtain ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, hrun, hC, hl, ho, hsup,
      ⟨pre, hpre⟩, hfn, hlab, hposn⟩ := hpos
    simp only at hrun hpre hfn hlab hposn
    rw [hfn, hlab, hposn] at hs₂
    obtain ⟨o1, o2, x1', x2', hr1Eq, hr2Eq, hxne, hordR⟩ := matchLimbPair_defs hmatch
    rw [hi1] at hr1Eq
    simp only [Cfg.Instr.bind.injEq] at hr1Eq hr2Eq
    obtain ⟨rfl, rfl⟩ := hr1Eq
    obtain ⟨rfl, rfl⟩ := hr2Eq
    have hH' : H' = H := evalRhs_prim_heap_eq hev
    subst hH'
    have hx1Lt : x1 < supOf fd := by
      have hi1' : i1 = .bind x1 (.fir (.prim (.word .w64 o1) as)) := hi1
      rw [hi1'] at hpre
      exact instr_def_lt hblk hpre
    have hx2Lt : x < supOf fd :=
      instr_def_lt hblk (pre := pre ++ [i1]) (by simpa [List.append_assoc] using hpre)
    have hr1Lt : r1 < supOf fd := by rcases hordR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hr2Lt : r2 < supOf fd := by rcases hordR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨st1, hlp, hrest1⟩ := restActRepBig_cons_limbPair hpre hmatch hrun
    obtain ⟨hg1, hl1, ho1⟩ := SafeM.emitLimbPairBig_safe fr.fn (cert.funCert fr.fn) kind r1 r2 as hlp hl ho
    have hg1F : Grows st1 stF := restActRepBig_grows ht.rcOff hrest1 hl1 ho1
    have hC1 : Ext C st1 := hg1F.ext hC
    rw [henvEq] at hev
    rcases emitLimbPairBig_sim (rest := lrest) hF hH hmatch hlp hC1 hl ho hsup hr1Lt hr2Lt
        hi1 rfl hheap.bumpAt hρOld hvarsP hev1 hev with
      ⟨cSteps, ρl', mem', b', w1, w2, hstar, hext, hb', hble, hrv1, hrv2, hr1W, hr2W, hfrE⟩ | hfail
    · obtain ⟨b'', hheap', -⟩ := hheap.of_ext hext
      have hbeq : b'' = b' := hheap'.bumpAt.unique_bump hb'; subst hbeq
      have hρ' := (hρOld.mono hheap.bumpAt hb' hext hble (List.prefix_refl Pw)).insert2_frame
        hx1Lt hx2Lt hxne hr1W hr2W hrv1 hrv2 hfrE
      have hfz' : FusedDoneRepBig (tables P) (cert.funCert fr.fn) fd blk
          { fr with rest := is', env := (ρOld.insert x1 v1).insert x v } := by
        intro init c a a' hf hnil
        subst hnil
        exact False.elim (matchLimbPair_not_fused_last hf hpre hmatch)
      left
      refine ⟨cSteps, Lir.atState mem' ctx fr.fn (off + st1.cur) st1.acc.length ρl' lrest,
        by rw [hs₂, hctx]; exact hstar, rfl, Pw, b'', hheap', _, lrest, rfl,
        ⟨rfl, fd, blk, Or.inl ⟨⟨F, starts, off, C, st1, stF, hfd, hblk, hF, hL, hoff, hH,
          hrest1, hC, hl1, ho1, Nat.le_trans hsup hg1.fresh,
          ⟨pre ++ [i1, .bind x (.fir (.prim (.word .w64 o2) as))], by simpa [List.append_assoc] using hpre⟩,
          rfl, rfl, rfl⟩, by simpa [henvEq] using hρ', by simpa [henvEq] using hfz'⟩⟩,
        hstk.mono hheap.bumpAt hb' hext hble (List.prefix_refl Pw)⟩
    · exact Or.inr (by rw [hs₂, hctx]; exact hfail)

private theorem call_step_at_open {lp : Lir.Program} {fn L : Nat} {F : Lir.Func} {B : Lir.Block}
    {pre post : List Lir.Stmt} {dsts : List VReg} {g : FunId} {las : List Lir.Arg}
    {mem : Memory} {ctx : Word} {ρl : Lir.Env} {lrest : List Lir.Frame}
    {ws : List Word} {callee : Lir.Frame}
    (hF : lp.funcs[fn]? = some F) (hB : F.blocks[L]? = some B)
    (hbody : B.body.toList = pre.reverse ++ [Lir.Stmt.call dsts g las] ++ post)
    (hlas : Lir.evalArgs ρl las = some ws) (henter : Lir.enter lp g ws = some callee) :
    Lir.step lp (Lir.atState mem ctx fn L pre.length ρl lrest) =
      .next { mem, ctx, stack := callee :: { fn, label := L, pos := pre.length + 1, env := ρl, dsts } :: lrest } true := by
  have hposb : pre.length < B.body.size := by
    rw [← Array.length_toList, hbody]; simp
  have hcall : B.body[pre.length] = .call dsts g las := by
    rw [← Array.getElem_toList (h := hposb)]
    simp only [hbody]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  exact Lir.step_call (p := lp) (mem := mem) (ctx := ctx) (rest := lrest)
    (fr := { fn, label := L, pos := pre.length, env := ρl }) hF hB hposb hcall hlas henter

/-- **A call instruction simulates Cfg's call transition**: runs `operandsAtRepsBig` to coerce
all call arguments to the callee's parameter representations, then positions Lir at `.call`
with the caller suspended in `SuspAtRepBig` (handling direct return, `box64`, and
`promoteRaw64ToNatVal` post-call coercions). -/
theorem step_call_instr_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    {fr : Cfg.Frame} {stk : List (Cfg.Frame × Nat)} {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.run fr stk H) s₂)
    (hok : StateRepOk P cert (.run fr stk H))
    {x : Nat} {g : Nat} {as : List Fir.Arg} {is : List Cfg.Instr}
    (hfr : fr.rest = .bind x (.fir (.call g as)) :: is)
    {vs : List Own.RVal} (hvs : Own.evalArgs fr.env as = some vs) :
    (∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim
        (.call g vs (({ fr with rest := is }, x) :: stk) H) s₂') ∨
    FailsNoOvf lp s₂ := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, hst, ⟨hd, fd, blk, hmode⟩, hstk⟩ := hrel
  have hs₂ := state_eq hst hd
  rcases hmode with ⟨hpos, hρ, _⟩ | ⟨i1, i2, is', kind, r1, r2, as', x1, rhs1, ρOld, v1, hrest2, _, hmatch, _⟩
  · obtain ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, hrun, hC, hl, ho, hsup,
      ⟨pre, hpre⟩, hfn, hlab, hposn⟩ := hpos
    rw [hfr] at hrun hpre
    rw [hfn, hlab, hposn] at hs₂
    have hx := instr_def_lt hblk hpre
    have hnotFused : (fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk).isSome = true → is ≠ [] := by
      intro hfs hnil
      subst hnil
      obtain ⟨⟨init, c, a, a'⟩, hf⟩ := Option.isSome_iff_exists.1 hfs
      obtain ⟨_, _, _, _, hi, -⟩ := fused_last (fusableRepBig_some hf).1 hpre
      cases hi
    have hnoPair : ∀ i2 is', is = i2 :: is' → matchLimbPair (.bind x (.fir (.call g as))) i2 = none := by
      intro i2 is' _; simp [matchLimbPair]
    obtain ⟨st1, restInstrs, hi, hrest1⟩ := restActRepBig_cons_single hrun hnotFused hnoPair
    -- Unfold `instrRepBig` on `.bind x (.fir (.call g as))` with `rc.enabled = false`
    have hi' : (do
        let las ← operandsAtRepsBig fr.fn (cert.funCert fr.fn) as (cert.funCert g).params sc bc
        let rx := (cert.funCert fr.fn).varRep x
        if (cert.funCert g).ret == Fir.Rep.word && rx == Fir.Rep.obj then do
          let tmp ← freshReg
          emit (.call [tmp] g las)
          box64 x (.v tmp)
        else if (cert.funCert g).ret == Fir.Rep.word && rx == Fir.Rep.tobj then do
          let tmp ← freshReg
          emit (.call [tmp] g las)
          promoteRaw64ToNatVal x (.v tmp)
        else
          emit (.call [x] g las)).run st = .ok ((), st1) := by
      unfold instrRepBig at hi
      dsimp only at hi
      rw [emitIncCallArgs_disabled ht.rcOff] at hi
      simpa [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] using hi
    obtain ⟨las, stOp, hops, hpostRun⟩ := run_bind hi'
    obtain ⟨hgOp, hlOp, hoOp⟩ := SafeM.operandsAtRepsBig_safe fr.fn (cert.funCert fr.fn) as
      (cert.funCert g).params sc bc hops hl ho
    have hgOp1 : Grows stOp st1 := by
      dsimp only at hpostRun
      split at hpostRun
      · obtain ⟨tmp, stF0, hfrR, hrem⟩ := run_bind hpostRun
        obtain ⟨hgF0, hlF0, hoF0⟩ := SafeM.freshReg_safe hfrR hlOp hoOp
        obtain ⟨_, stEm, hem, hbx⟩ := run_bind hrem
        obtain ⟨hgEm, hlEm, hoEm⟩ := SafeM.emit_safe _ hem hlF0 hoF0
        obtain ⟨hgBx, -, -⟩ := SafeM.box64_safe _ _ hbx hlEm hoEm
        exact (hgF0.trans hgEm).trans hgBx
      · split at hpostRun
        · obtain ⟨tmp, stF0, hfrR, hrem⟩ := run_bind hpostRun
          obtain ⟨hgF0, hlF0, hoF0⟩ := SafeM.freshReg_safe hfrR hlOp hoOp
          obtain ⟨_, stEm, hem, hpr⟩ := run_bind hrem
          obtain ⟨hgEm, hlEm, hoEm⟩ := SafeM.emit_safe _ hem hlF0 hoF0
          obtain ⟨hgPr, -, -⟩ := SafeM.promoteRaw64ToNatVal_safe _ _ hpr hlEm hoEm
          exact (hgF0.trans hgEm).trans hgPr
        · exact (SafeM.emit_safe _ hpostRun hlOp hoOp).1
    have hg1F : Grows st1 stF := by
      obtain ⟨hgI, hlI, hoI⟩ := SafeM.instrRepBig_safe fr.fn (tables P) procs cert (cert.funCert fr.fn)
        (.bind x (.fir (.call g as))) sc bc rc ht.rcOff .leaf .leaf restInstrs hi hl ho
      exact restActRepBig_grows ht.rcOff hrest1 hlI hoI
    have hCOp : Ext C stOp := (hgOp1.trans hg1F).ext hC
    have hokB := hok fd blk hfd hblk
    rw [hfr] at hokB
    obtain ⟨⟨hcompatA, hwordA, hpromA⟩, hretC⟩ := hokB.2
    have hvarsA : ∀ a ∈ as, ∀ y, a = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
      intro a ha y hy hD
      apply instr_live (T := tables P) hblk hpre y _ hD.toFused
      subst hy
      exact argVars_of_mem ha
    have hvsWord : ∀ i a va, as[i]? = some a → vs[i]? = some va →
        (cert.funCert g).params.getD i .tobj = .word →
        (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
        (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ (cert.funCert fr.fn).varRep y = .word)) := by
      intro i a va ha hva hw
      exact hwordA i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hw
    have hvsProm : ∀ i a va, as[i]? = some a → vs[i]? = some va →
        ((cert.funCert g).params.getD i .tobj = .tobj ∨ (cert.funCert g).params.getD i .tobj = .obj) →
        ∀ y, a = .var y → (cert.funCert fr.fn).varRep y = .word → ∃ n, va = .lit (.nat n) := by
      intro i a va ha hva hto y hy hyw
      exact hpromA i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hto y hy hyw
    rcases operandsAtRepsBig_full_sim (rest := lrest) ht.env hF hH hops hCOp hl ho hsup
        hheap.bumpAt hρ hvs hcompatA hvarsA hvsWord hvsProm with
      ⟨cOp, ρlOp, memOp, bOp, ws, hstarOp, hextOp, hbOp, hbleOp, hlasOp, -, hwlen, hrelWs, hfrOp⟩ | hfailOp
    · obtain ⟨bOp', hheapOp, -⟩ := hheap.of_ext hextOp
      have hbeq : bOp' = bOp := hheapOp.bumpAt.unique_bump hbOp; subst hbeq
      have hρOp : RepEnvRel (tables P) (cert.funCert fr.fn) Pw (FusedRepBig (tables P) (cert.funCert fr.fn) fd)
          (supOf fd) ctx bOp' lim memOp fr.env ρlOp :=
        (hρ.mono hheap.bumpAt hbOp hextOp hbleOp (List.prefix_refl Pw)).frame
          (fun z hz => hfrOp z (Nat.lt_of_lt_of_le hz hsup))
      have hstkOp := hstk.mono hheap.bumpAt hbOp hextOp hbleOp (List.prefix_refl Pw)
      have hfusDisj : (fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk).isNone = true ∨ is ≠ [] := by
        cases hf : fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk with
        | none => exact Or.inl rfl
        | some _ => exact Or.inr (hnotFused (by simp [hf]))
      have hsupOp : supOf fd ≤ stOp.fresh := Nat.le_trans hsup hgOp.fresh
      dsimp only at hpostRun
      by_cases hboxC : ((cert.funCert g).ret == Fir.Rep.word && (cert.funCert fr.fn).varRep x == Fir.Rep.obj) = true
      · simp only [hboxC, ↓reduceIte] at hpostRun
        have hgrW : (cert.funCert g).ret = .word := by
          have := (Bool.and_eq_true_iff.1 hboxC).1; simpa using this
        have hrxO : (cert.funCert fr.fn).varRep x = .obj := by
          have := (Bool.and_eq_true_iff.1 hboxC).2; simpa using this
        obtain ⟨tmp, stF0, hfrR, hrem⟩ := run_bind hpostRun
        rw [freshReg_run] at hfrR
        simp only [Except.ok.injEq, Prod.mk.injEq] at hfrR
        obtain ⟨rfl, rfl⟩ := hfrR
        obtain ⟨_, stEm, hem, hbx⟩ := run_bind hrem
        rw [emit_run] at hem
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hem
        subst hem
        have hlF0 : Labels { stOp with fresh := stOp.fresh + 1 } := ⟨hlOp.cur, hlOp.done⟩
        have hoF0 : Open { stOp with fresh := stOp.fresh + 1 } := hoOp
        obtain ⟨hgEm, hlEm, hoEm⟩ := SafeM.emit_safe _ (emit_run (st := { stOp with fresh := stOp.fresh + 1 }) _) hlF0 hoF0
        obtain ⟨hgBx, -, -⟩ := SafeM.box64_safe x (.v stOp.fresh) hbx hlEm hoEm
        have hCEm : Ext C { stOp with acc := Lir.Stmt.call [stOp.fresh] g las :: stOp.acc, fresh := stOp.fresh + 1 } :=
          (hgBx.trans hg1F).ext hC
        obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.call [stOp.fresh] g las] (stOp.fresh + 1) hCEm hoOp
        left
        refine ⟨cOp, Lir.atState memOp ctx fr.fn (off + stOp.cur) stOp.acc.length ρlOp lrest,
          by rw [hs₂, hctx]; exact hstarOp, rfl, Pw, bOp', hheapOp, ws,
          { fn := fr.fn, label := off + stOp.cur, pos := stOp.acc.length + 1,
            env := ρlOp, dsts := [stOp.fresh] } :: lrest,
          hwlen, hrelWs, ?_, ?_⟩
        · refine .cons (.refl _) ⟨fd, blk, ?_, hρOp, hx, hfusDisj⟩ hstkOp
          rw [hgrW]
          exact .coerceBox64 rfl hrxO hfd hblk hF hL hoff hH hbx hrest1 hC hlEm hoEm
            (Nat.le_succ_of_le hsupOp) (Nat.lt_succ_self _) hsupOp
            ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using hpre⟩
            rfl rfl rfl
        · intro callee henter
          exact call_step_at_open hF hB hbody hlasOp henter
      · simp only [hboxC, Bool.false_eq_true, ↓reduceIte] at hpostRun
        by_cases hpromC : ((cert.funCert g).ret == Fir.Rep.word && (cert.funCert fr.fn).varRep x == Fir.Rep.tobj) = true
        · simp only [hpromC, ↓reduceIte] at hpostRun
          have hgrW : (cert.funCert g).ret = .word := by
            have := (Bool.and_eq_true_iff.1 hpromC).1; simpa using this
          have hrxT : (cert.funCert fr.fn).varRep x = .tobj := by
            have := (Bool.and_eq_true_iff.1 hpromC).2; simpa using this
          obtain ⟨tmp, stF0, hfrR, hrem⟩ := run_bind hpostRun
          rw [freshReg_run] at hfrR
          simp only [Except.ok.injEq, Prod.mk.injEq] at hfrR
          obtain ⟨rfl, rfl⟩ := hfrR
          obtain ⟨_, stEm, hem, hpr⟩ := run_bind hrem
          rw [emit_run] at hem
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hem
          subst hem
          have hlF0 : Labels { stOp with fresh := stOp.fresh + 1 } := ⟨hlOp.cur, hlOp.done⟩
          have hoF0 : Open { stOp with fresh := stOp.fresh + 1 } := hoOp
          obtain ⟨hgEm, hlEm, hoEm⟩ := SafeM.emit_safe _ (emit_run (st := { stOp with fresh := stOp.fresh + 1 }) _) hlF0 hoF0
          obtain ⟨hgPr, -, -⟩ := SafeM.promoteRaw64ToNatVal_safe x (.v stOp.fresh) hpr hlEm hoEm
          have hCEm : Ext C { stOp with acc := Lir.Stmt.call [stOp.fresh] g las :: stOp.acc, fresh := stOp.fresh + 1 } :=
            (hgPr.trans hg1F).ext hC
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.call [stOp.fresh] g las] (stOp.fresh + 1) hCEm hoOp
          left
          refine ⟨cOp, Lir.atState memOp ctx fr.fn (off + stOp.cur) stOp.acc.length ρlOp lrest,
            by rw [hs₂, hctx]; exact hstarOp, rfl, Pw, bOp', hheapOp, ws,
            { fn := fr.fn, label := off + stOp.cur, pos := stOp.acc.length + 1,
              env := ρlOp, dsts := [stOp.fresh] } :: lrest,
            hwlen, hrelWs, ?_, ?_⟩
          · refine .cons (.refl _) ⟨fd, blk, ?_, hρOp, hx, hfusDisj⟩ hstkOp
            rw [hgrW]
            exact .coercePromote rfl hrxT hfd hblk hF hL hoff hH hpr hrest1 hC hlEm hoEm
              (Nat.le_succ_of_le hsupOp) (Nat.lt_succ_self _) hsupOp
              ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using hpre⟩
              rfl rfl rfl
          · intro callee henter
            exact call_step_at_open hF hB hbody hlasOp henter
        · -- Direct `emit (.call [x] g las)`
          simp only [hpromC, Bool.false_eq_true, ↓reduceIte] at hpostRun
          rw [emit_run] at hpostRun
          simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hpostRun
          subst hpostRun
          obtain ⟨hgEm, hlEm, hoEm⟩ := SafeM.emit_safe _ (emit_run (st := stOp) _) hlOp hoOp
          have hCEm : Ext C { stOp with acc := Lir.Stmt.call [x] g las :: stOp.acc } := hg1F.ext hC
          obtain ⟨B, post, hB, -, hbody⟩ := holds_open hH [.call [x] g las] stOp.fresh hCEm hoOp
          have hcompatR : RetCompat (cert.funCert g).ret ((cert.funCert fr.fn).varRep x) := by
            rcases hretC with hrc' | ⟨hgrW, hrxOT⟩
            · exact hrc'
            · rcases hrxOT with hrxO | hrxT
              · exact absurd (by simp [hgrW, hrxO]) hboxC
              · exact absurd (by simp [hgrW, hrxT]) hpromC
          left
          refine ⟨cOp, Lir.atState memOp ctx fr.fn (off + stOp.cur) stOp.acc.length ρlOp lrest,
            by rw [hs₂, hctx]; exact hstarOp, rfl, Pw, bOp', hheapOp, ws,
            { fn := fr.fn, label := off + stOp.cur, pos := stOp.acc.length + 1,
              env := ρlOp, dsts := [x] } :: lrest,
            hwlen, hrelWs, ?_, ?_⟩
          · refine .cons (.refl _) ⟨fd, blk, .direct rfl hcompatR ?_, hρOp, hx, hfusDisj⟩ hstkOp
            exact ⟨F, starts, off, C, { stOp with acc := Lir.Stmt.call [x] g las :: stOp.acc }, stF,
              hfd, hblk, hF, hL, hoff, hH, hrest1, hC, hlEm, hoEm, hsupOp,
              ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using hpre⟩,
              rfl, rfl, rfl⟩
          · intro callee henter
            exact call_step_at_open hF hB hbody hlasOp henter
    · exact Or.inr (by rw [hs₂, hctx]; exact hfailOp)
  · -- Pending limb-pair cannot have `.call` as `i2`
    rw [hrest2] at hfr
    simp only [List.cons.injEq] at hfr
    obtain ⟨rfl, _⟩ := hfr
    obtain ⟨_, _, _, _, _, hi2Eq, -, -⟩ := matchLimbPair_defs hmatch
    cases hi2Eq

/-! ## Section 6: Terminator Steps & The Zero-`natOverflow` Forward Diagram -/

theorem fusedRepBig_once {T : Tables} {fc : Fir.Rep.FunCert} {fd : Cfg.Fun} {y : Nat}
    (hD : FusedRepBig T fc fd y) {j : Nat} {bj : Cfg.Block}
    (hj : fd.blocks[j]? = some bj) :
    y ∉ otherUses bj ∧ ∀ alts d, bj.term = .switch y alts d →
      (fusableRepBig T fc (useCounts fd) bj).isSome = true := by
  refine ⟨(fused_once hD.toFused hj).1, fun alts₂ d₂ ht₂ => ?_⟩
  obtain ⟨i, b, init, c, a, a', alts, d, hi, hf, ht⟩ := hD
  by_cases hij : i = j
  · subst hij; rw [hi] at hj; cases hj; simp [hf]
  · exfalso
    obtain ⟨x, op, alts', d', -, -, ht', hu, -⟩ := fusable_some (fusableRepBig_some hf).1
    rw [ht] at ht'; cases ht'
    rw [useCounts_getD] at hu
    have hcount := count_blockUses b y
    rw [ht] at hcount; simp only [↓reduceIte] at hcount
    have hcount2 := count_blockUses bj y
    rw [ht₂] at hcount2; simp only [↓reduceIte] at hcount2
    have h2 := two_le_sum_map (fun b => (blockUses b).count y) hij hi hj
    rw [show (fd.blocks.map fun b => (blockUses b).count y).sum = (fd.blocks.flatMap blockUses).count y by
      rw [List.count_flatMap]; rfl] at h2
    omega

/-- **Taking a Cfg edge from a reached `EdgeOkRepBig` edge** enters the target block's chunk
with `e.back.toNat ≤ c` and all block parameters bound to related words, or fails without `.natOverflow`. -/
theorem take_edge_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    {fr : Cfg.Frame} {fd : Cfg.Fun} {blk : Cfg.Block} {F : Lir.Func} {starts : NatMap Nat}
    {off : Nat} {C : List PBlock} {e : Cfg.Edge} {pe : PEdge} {le : Lir.Edge}
    (hfd : P.fun? fr.fn = some fd) (hblk : fd.blocks[fr.blk]? = some blk)
    (heMem : e ∈ blk.term.edges) (hF : lp.funcs[fr.fn]? = some F)
    (hL : LoweredRepBig (tables P) procs cert sc bc rc fr.fn fd F starts)
    (hoff : starts.get? fr.blk = some off) (hH : Holds fr.fn F off starts C)
    (hokE : EdgeOkRepBig C fr.fn (cert.funCert fr.fn) (blockRepsOf (cert.funCert fr.fn) fd)
      sc bc (supOf fd) e pe)
    (hbackEq : e.back = decide (e.target ≤ fr.blk))
    (hres : resolveEdge fr.fn off starts pe = .ok le)
    {Pw : List Word} {H : Own.Heap} {ρl : Lir.Env} {mem : Memory} {b : Word}
    {stk : List (Cfg.Frame × Nat)} {lrest : List Lir.Frame} {s : Lir.State}
    (hreach : ReachesEdge lp fr.fn F mem ctx lrest off s le ρl)
    (hheap : BigHeapAt (tables P) cert Pw H ctx mem b lim)
    (hρ : RepEnvRel (tables P) (cert.funCert fr.fn) Pw
      (FusedRepBig (tables P) (cert.funCert fr.fn) fd) (supOf fd) ctx b lim mem fr.env ρl)
    (hstk : StackRelRepBig P procs cert sc bc rc lp Pw ctx b lim mem rootRet
      (cert.funCert fr.fn).ret stk lrest)
    (hvars : ∀ a ∈ e.args, ∀ y, a = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y)
    (hargsOk : ∀ tb, fd.blocks[e.target]? = some tb →
      ArgsRepOk (cert.funCert fr.fn) (tb.params.map (fun p => (cert.funCert fr.fn).varRep p.1)) fr.env e.args)
    {s₁' : Cfg.State} {bb : Bool}
    (htake : Cfg.takeEdge fd fr stk H e = .next s₁' bb) :
    (∃ c s₂', Sem.Star (Lir.semStep lp) s c s₂' ∧ bb.toNat ≤ c ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim s₁' s₂') ∨
    FailsNoOvf lp s := by
  have hbb := takeEdge_charge htake
  subst hbb
  simp only [Cfg.takeEdge, Cfg.Fun.block?] at htake
  cases htbC : fd.blocks[e.target]? with
  | none => simp [htbC] at htake
  | some tb =>
    simp only [htbC] at htake
    cases hvs : Own.evalArgs fr.env e.args with
    | none => simp [hvs] at htake
    | some vs =>
      simp only [hvs] at htake
      split at htake
      · rename_i hlen
        simp only [Sem.Step.next.injEq, and_true] at htake
        subst htake
        obtain ⟨ot, -, -, -, hot, -⟩ := hL.chunk htbC
        obtain ⟨ltb, hltb, hltp⟩ := hL.head htbC hot
        have hltp' : ltb.params = tb.params.map (·.1) := by
          rw [hltp]; unfold headParams
          split
          · rename_i hm
            obtain ⟨hm1, hm2⟩ := Bool.and_eq_true_iff.1 hm
            simp only [beq_iff_eq] at hm2
            exfalso
            unfold mergedOf at hm1
            simp only [Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true] at hm1
            have hbMem : blk ∈ fd.blocks := List.mem_of_getElem? hblk
            have h1 := hm1 blk hbMem
            have h2 := h1 e heMem
            simp [hm2] at h2
          · rfl
        have hbrEq : (blockRepsOf (cert.funCert fr.fn) fd).getD e.target (List.replicate e.args.length .tobj) =
            (tb.params.map (·.1)).map (cert.funCert fr.fn).varRep := by
          rw [blockRepsOf_getD htbC, List.map_map]; rfl
        obtain ⟨hcompat, hword, hprom⟩ := hargsOk tb htbC
        have hrepsEq : tb.params.map (fun p => (cert.funCert fr.fn).varRep p.1) =
            (tb.params.map (·.1)).map (cert.funCert fr.fn).varRep := by
          rw [List.map_map]; rfl
        rw [hrepsEq] at hcompat hword hprom
        have hvalWord : ∀ i a va, e.args[i]? = some a → vs[i]? = some va →
            ((tb.params.map (·.1)).map (cert.funCert fr.fn).varRep).getD i .tobj = .word →
            (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
            (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ (cert.funCert fr.fn).varRep y = .word)) := by
          intro i a va ha hva hw
          exact hword i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hw
        have hvalProm : ∀ i a va, e.args[i]? = some a → vs[i]? = some va →
            (((tb.params.map (·.1)).map (cert.funCert fr.fn).varRep).getD i .tobj = .tobj ∨
             ((tb.params.map (·.1)).map (cert.funCert fr.fn).varRep).getD i .tobj = .obj) →
            ∀ y, a = .var y → (cert.funCert fr.fn).varRep y = .word → ∃ n, va = .lit (.nat n) := by
          intro i a va ha hva hto y hy hyw
          exact hprom i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hto y hy hyw
        have hbackMono : e.back = true → ot ≤ off ∧ ot ≤ off := by
          intro hbk
          rw [hbackEq] at hbk
          have hle := of_decide_eq_true hbk
          have := hL.mono hot hoff hle
          exact ⟨this, this⟩
        rcases edgeRepBig_complete ht.env hF hH hokE hres hreach hheap hρ hvs
            (by simp [hlen]) (params_lt_sup htbC) hbrEq hcompat hvars hvalWord hvalProm
            hot hltb hltp' hbackMono with
          ⟨c, ρt, mem', b', hstar, hc, hext, hheap', hble, hρt⟩ | hfail
        · left
          refine ⟨c, _, hstar, hc, rfl, Pw, b', hheap', _, lrest, rfl,
            runAt_head_repBig ht.rcOff hfd hF hL htbC hot hρt,
            hstk.mono hheap.bumpAt hheap'.bumpAt hext hble (List.prefix_refl Pw)⟩
        · exact Or.inr hfail
      · cases htake

/-- **A terminator simulates Cfg's step** (fused strict-64 switch, jump, arbitrary-precision `Nat`
or constructor switch, return, tail call) with zero `.natOverflow`. -/
theorem step_term_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    {fr : Cfg.Frame} {stk : List (Cfg.Frame × Nat)} {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.run fr stk H) s₂)
    (hok : StateRepOk P cert (.run fr stk H))
    (hfr : fr.rest = [])
    {s₁' : Cfg.State} {bb : Bool}
    (hs : Cfg.step .immortal P (.run fr stk H) = .next s₁' bb) :
    (∃ c s₂', Sem.Star (Lir.semStep lp) s₂ c s₂' ∧ bb.toNat ≤ c ∧
      RelRepBig P procs cert sc bc rc lp rootRet ctx lim s₁' s₂') ∨
    FailsNoOvf lp s₂ := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, hst, ⟨hd, fd, blk, hmode⟩, hstk⟩ := hrel
  rcases hmode with ⟨hpos, hρ, hfz⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hrest2, _⟩
  · obtain ⟨F, starts, off, C, st, stF, hfd, hblk, hF, hL, hoff, hH, hrun, hC, hl, ho, hsup,
      -, hfn, hlab, hposn⟩ := hpos
    rw [hfr] at hrun
    have hs₂ := state_eq hst hd
    rw [hfn, hlab, hposn] at hs₂
    have hcode := restActRepBig_nil hrun
    have hokB := hok fd blk hfd hblk
    rw [hfr] at hokB
    simp only [Cfg.step, hfr, hfd, Cfg.Fun.block?, hblk] at hs
    cases hfus : fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk with
    | some p =>
      obtain ⟨init, c, a, a'⟩ := p
      simp only [hfus] at hcode
      obtain ⟨hfBase, hstrict⟩ := fusableRepBig_some hfus
      obtain ⟨x, op, alts, d, hbody, hcmp, hterm, -, -⟩ := fusable_some hfBase
      rw [hterm] at hs hokB
      simp only [hfus] at hokB
      obtain ⟨x', op', va, vb, v, hbody', hvs, hresP, hxv⟩ := hfz init c a a' hfus hfr
      have hxx : x' = x ∧ op' = op := by
        rw [hbody] at hbody'
        obtain ⟨-, h2⟩ := List.append_inj' hbody' rfl
        simp only [List.cons.injEq, Cfg.Instr.bind.injEq, Own.Rhs.fir.injEq, Fir.Rhs.prim.injEq, and_true] at h2
        exact ⟨h2.1.symm, h2.2.symm⟩
      obtain ⟨rfl, rfl⟩ := hxx
      dsimp only at hs
      rw [hxv] at hs
      cases hac : v.asCtor P.known H with
      | none => simp [hac] at hs
      | some cfs =>
        obtain ⟨key, fs⟩ := cfs
        simp only [hac] at hs
        cases hsel : Cfg.selectEdge key alts d with
        | none => simp [hsel] at hs
        | some e =>
          simp only [hsel] at hs
          have hvarsF : ∀ arg ∈ [a, a'], ∀ y, arg = .var y →
              ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y ∧ (cert.funCert fr.fn).varRep y ≠ .erased := by
            intro arg harg y hy
            refine ⟨fun hD => ?_, hokB.1 arg harg y hy⟩
            have hlv := instr_live (T := tables P) hblk (pre := init) (is := []) (by simpa using hbody.symm)
            apply hlv y _ hD.toFused
            subst hy
            exact argVars_of_mem harg
          obtain ⟨pe, le, ρl', hokE, hbkEq, hresE, hreach, hρ'⟩ :=
            fusedSwitchRepBig_sim ht.rcOff hF hH hterm hcmp hstrict hcode hl ho (Grows.refl _) hC
              hρ hsup hvarsF hvs hresP hac hsel
          have heMem : e ∈ blk.term.edges := by
            rw [hterm]; simp only [Cfg.Term.edges]
            rw [selectEdge_dflt] at hsel
            cases h1 : Cfg.selectEdge key alts none with
            | some e' =>
              rw [h1] at hsel; cases hsel
              obtain ⟨q, hq, rfl⟩ := selectEdge_mem h1
              exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
            | none =>
              rw [h1] at hsel
              cases d with | none => cases hsel | some de => cases hsel; simp
          have hvarsE : ∀ arg ∈ e.args, ∀ y, arg = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
            intro arg harg y hy hD
            exact term_live hblk (fun z hz => by
              simp only [otherUses, hterm, List.mem_append, List.mem_flatMap]
              right; exact ⟨e, by simpa [Cfg.Term.edges, hterm] using heMem, argVars_of_mem hz⟩) arg harg y hy hD.toFused
          rw [hs₂, hctx]
          exact take_edge_repBig ht hfd hblk heMem hF hL hoff hH hokE hbkEq hresE hreach hheap hρ'
            hstk hvarsE (fun tb htb => hokB.2 e tb (hterm ▸ heMem) htb) hs
    | none =>
      simp only [hfus] at hcode
      cases hterm : blk.term with
      | jump e =>
        rw [hterm] at hs hcode hokB
        unfold termRepBig at hcode
        obtain ⟨pe, st1, he, hcl⟩ := run_bind hcode
        rw [close_run] at hcl
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
        subst hcl
        obtain ⟨hbkEq, hg1, hl1, hc1, ha1, -, -, ho1, hokE⟩ := edgeRepBig_facts ht.rcOff he hl
        have ho1' := ho1 ho
        have hg1F : Grows st1 (closeSt st1 (.jump pe)) := grows_close ho1' (.jump pe)
        have hokE' := hokE hsup hg1F hC
        obtain ⟨le, hresE, hreach⟩ := closed_jump (mem := s₂.mem) (ctx := ctx) (rest := lrest)
          hF hH (Grows.refl _) hC lfr.env
        rw [hc1, ha1] at hreach
        have hreach' : ReachesEdge lp fr.fn F s₂.mem ctx lrest off
            (Lir.atState s₂.mem ctx fr.fn (off + st.cur) st.acc.length lfr.env lrest) le lfr.env := by
          obtain ⟨c0, L, pos, hL0, hst0, hstep0⟩ := hreach
          exact ⟨c0, L, pos, Nat.le_trans (Nat.le_add_right off st.cur) hL0, hst0, hstep0⟩
        have heMem : e ∈ blk.term.edges := by rw [hterm]; simp [Cfg.Term.edges]
        have hvarsE : ∀ arg ∈ e.args, ∀ y, arg = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
          intro arg harg y hy hD
          exact term_live hblk (fun z hz => by
            simp only [otherUses, hterm, Cfg.Check.termVars, List.mem_append]
            right; exact argVars_of_mem hz) arg harg y hy hD.toFused
        rw [hs₂, hctx]
        exact take_edge_repBig ht hfd hblk heMem hF hL hoff hH hokE' hbkEq hresE hreach' hheap hρ
          hstk hvarsE hokB hs
      | switch x alts d =>
        rw [hterm] at hs hcode hokB
        simp only [hfus] at hokB
        unfold termRepBig at hcode
        cases hv : fr.env.get? x with
        | none => simp [hv] at hs
        | some v =>
          simp only [hv] at hs
          cases hac : v.asCtor P.known H with
          | none => simp [hac] at hs
          | some cfs =>
            obtain ⟨key, fs⟩ := cfs
            simp only [hac] at hs
            cases hsel : Cfg.selectEdge key alts d with
            | none => simp [hsel] at hs
            | some e =>
              simp only [hsel] at hs
              have hxLive : ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd x := by
                intro hD
                have := (fusedRepBig_once hD hblk).2 alts d hterm
                rw [hfus] at this
                cases this
              rcases switchRepBig_sim (rest := lrest) ht.rcOff hF hH hcode hl ho (Grows.refl _) hC
                  hheap hρ hsup hxLive hokB.1.1 hv hac hsel (hokB.1.2 v hv) with
                ⟨pe, le, ρl', mem', b', hokE, hbkEq, hresE, hext, hheap', hble, hreach, hρ'⟩ | hfail
              · have heMem : e ∈ blk.term.edges := by
                  rw [hterm]; simp only [Cfg.Term.edges]
                  rw [selectEdge_dflt] at hsel
                  cases h1 : Cfg.selectEdge key alts none with
                  | some e' =>
                    rw [h1] at hsel; cases hsel
                    obtain ⟨q, hq, rfl⟩ := selectEdge_mem h1
                    exact List.mem_append_left _ (List.mem_map.2 ⟨q, hq, rfl⟩)
                  | none =>
                    rw [h1] at hsel
                    cases d with | none => cases hsel | some de => cases hsel; simp
                have hvarsE : ∀ arg ∈ e.args, ∀ y, arg = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
                  intro arg harg y hy hD
                  exact term_live hblk (fun z hz => by
                    simp only [otherUses, hterm, List.mem_append, List.mem_flatMap]
                    right; exact ⟨e, by simpa [Cfg.Term.edges, hterm] using heMem, argVars_of_mem hz⟩) arg harg y hy hD.toFused
                rw [hs₂, hctx]
                exact take_edge_repBig ht hfd hblk heMem hF hL hoff hH hokE hbkEq hresE hreach
                  hheap' hρ' (hstk.mono hheap.bumpAt hheap'.bumpAt hext hble (List.prefix_refl Pw))
                  hvarsE (fun tb htb => hokB.2 e tb (hterm ▸ heMem) htb) hs
              · exact Or.inr (by rw [hs₂, hctx]; exact hfail)
      | ret a =>
        rw [hterm] at hs hcode hokB
        unfold termRepBig at hcode
        obtain ⟨la, st1, hop, hcl⟩ := run_bind hcode
        rw [close_run] at hcl
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
        subst hcl
        cases ha : Own.evalArg fr.env a with
        | none => simp [ha] at hs
        | some v =>
          simp only [ha, Sem.Step.next.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandAtRepBig_safe fr.fn (cert.funCert fr.fn) a
            (cert.funCert fr.fn).ret sc bc hop hl ho
          have hC1 : Ext C st1 := (grows_close ho1 (.ret la)).ext hC
          have hvarA : ∀ y, a = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
            intro y hy hD
            exact term_live hblk (fun z hz => by
              simp only [otherUses, List.mem_append, Cfg.Check.termVars, hterm]
              right; exact argVars_of_mem hz) a (by simp) y hy hD.toFused
          obtain ⟨hcompatA, hwordA, hpromA⟩ := hokB
          rcases operandAtRepBig_full_sim (rest := lrest) ht.env hF hH hop hC1 hl ho hsup
              hheap.bumpAt hρ ha hcompatA hvarA (hwordA v ha) (hpromA v ha) with
            ⟨cOp, ρl', mem', b', w, hstar, hext, hb', hble, hla, -, hrv, _⟩ | hfail
          · obtain ⟨b'', hheap', -⟩ := hheap.of_ext hext
            have hbeq : b'' = b' := hheap'.bumpAt.unique_bump hb'; subst hbeq
            obtain ⟨lb, hlb, hsz, htermL⟩ := closedAt_of hH (Grows.refl _) hC
              (lt := .ret [la]) (by simp [resolveTerm, pure, Except.pure])
            left
            refine ⟨cOp, Lir.atState mem' ctx fr.fn (off + st1.cur) st1.acc.length ρl' lrest,
              by rw [hs₂, hctx]; exact hstar, by simp, rfl, Pw, b'', hheap',
              _, lrest, (cert.funCert fr.fn).ret, w, rfl, hrv,
              ⟨rfl, F, lb, la, hF, hlb, hsz.symm, htermL, hla⟩,
              hstk.mono hheap.bumpAt hb' hext hble (List.prefix_refl Pw)⟩
          · exact Or.inr (by rw [hs₂, hctx]; exact hfail)
      | tcall g as =>
        rw [hterm] at hs hcode hokB
        unfold termRepBig at hcode
        dsimp only at hcode
        rw [emitIncCallArgs_disabled ht.rcOff] at hcode
        have hcode' : (do
            let las ← operandsAtRepsBig fr.fn (cert.funCert fr.fn) as (cert.funCert g).params sc bc
            close (.tail g las)).run st = .ok ((), stF) := by
          simpa [StateT.run, bind, StateT.bind, pure, StateT.pure, Except.pure, Except.bind] using hcode
        obtain ⟨las, st1, hops, hcl⟩ := run_bind hcode'
        rw [close_run] at hcl
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcl
        subst hcl
        cases hvs : Own.evalArgs fr.env as with
        | none => simp [hvs] at hs
        | some vs =>
          simp only [hvs, Sem.Step.next.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          obtain ⟨hg1, hl1, ho1⟩ := SafeM.operandsAtRepsBig_safe fr.fn (cert.funCert fr.fn) as
            (cert.funCert g).params sc bc hops hl ho
          have hC1 : Ext C st1 := (grows_close ho1 (.tail g las)).ext hC
          obtain ⟨⟨hcompatA, hwordA, hpromA⟩, hretC⟩ := hokB
          have hvarsA : ∀ a ∈ as, ∀ y, a = .var y → ¬ FusedRepBig (tables P) (cert.funCert fr.fn) fd y := by
            intro a ha y hy hD
            exact term_live hblk (fun z hz => by
              simp only [otherUses, List.mem_append, Cfg.Check.termVars, hterm]
              right; exact argVars_of_mem hz) a ha y hy hD.toFused
          have hvsWord : ∀ i a va, as[i]? = some a → vs[i]? = some va →
              (cert.funCert g).params.getD i .tobj = .word →
              (∃ n, va = .lit (.nat n) ∧ n < 2 ^ 64) ∨
              (va = .erased ∧ (a = .erased ∨ ∃ y, a = .var y ∧ (cert.funCert fr.fn).varRep y = .word)) := by
            intro i a va ha hva hw
            exact hwordA i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hw
          have hvsProm : ∀ i a va, as[i]? = some a → vs[i]? = some va →
              ((cert.funCert g).params.getD i .tobj = .tobj ∨ (cert.funCert g).params.getD i .tobj = .obj) →
              ∀ y, a = .var y → (cert.funCert fr.fn).varRep y = .word → ∃ n, va = .lit (.nat n) := by
            intro i a va ha hva hto y hy hyw
            exact hpromA i a va ha (by rw [← evalArgs_getElem? hvs ha]; exact hva) hto y hy hyw
          rcases operandsAtRepsBig_full_sim (rest := lrest) ht.env hF hH hops hC1 hl ho hsup
              hheap.bumpAt hρ hvs hcompatA hvarsA hvsWord hvsProm with
            ⟨cOp, ρl', mem', b', ws, hstar, hext, hb', hble, hlas, -, hwlen, hrelWs, _⟩ | hfail
          · obtain ⟨b'', hheap', -⟩ := hheap.of_ext hext
            have hbeq : b'' = b' := hheap'.bumpAt.unique_bump hb'; subst hbeq
            obtain ⟨lb, hlb, hsz, htermL⟩ := closedAt_of hH (Grows.refl _) hC
              (lt := .tail g las) (by simp [resolveTerm, pure, Except.pure])
            left
            refine ⟨cOp, Lir.atState mem' ctx fr.fn (off + st1.cur) st1.acc.length ρl' lrest,
              by rw [hs₂, hctx]; exact hstar, by simp, rfl, Pw, b'', hheap', ws, lrest,
              hwlen, hrelWs,
              (hstk.mono hheap.bumpAt hb' hext hble (List.prefix_refl Pw)).weaken hretC,
              fun callee henter => Lir.step_tail (p := lp) (mem := mem') (ctx := ctx) (rest := lrest)
                (fr := { fn := fr.fn, label := off + st1.cur, pos := st1.acc.length, env := ρl' })
                hF hlb hsz.symm htermL hlas henter⟩
          · exact Or.inr (by rw [hs₂, hctx]; exact hfail)
      | trap =>
        rw [hterm] at hs; cases hs
  · rw [hfr] at hrest2; cases hrest2

/-- **A Cfg trap is Lir's trap.** -/
theorem final_trap_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {lp : Lir.Program}
    {rootRet : Fir.Rep} {ctx lim : Word} {fr : Cfg.Frame} {stk : List (Cfg.Frame × Nat)}
    {H : Own.Heap} {s₂ : Lir.State}
    (hrel : RelRepBig P procs cert sc bc rc lp rootRet ctx lim (.run fr stk H) s₂)
    (hfr : fr.rest = []) (hs : Cfg.step .immortal P (.run fr stk H) = .trap) :
    Lir.step lp s₂ = .trap := by
  obtain ⟨hctx, Pw, b, hheap, lfr, lrest, hst, ⟨hd, fd, blk, hmode⟩, _⟩ := hrel
  rcases hmode with ⟨hpos, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hrest2, _⟩
  · obtain ⟨F, starts, off, C, st, stF, hfd, hblk, hF, _, _, hH, hrun, hC, _, _, _, -, hfn, hlab, hposn⟩ := hpos
    rw [hfr] at hrun
    have htrap : blk.term = .trap := by
      simp only [Cfg.step, hfr, hfd, Cfg.Fun.block?, hblk] at hs
      cases ht' : blk.term with
      | jump e =>
        rw [ht'] at hs; dsimp only at hs
        simp only [Cfg.takeEdge] at hs
        split at hs <;> (try split at hs) <;> (try split at hs) <;> cases hs
      | switch x alts d =>
        rw [ht'] at hs; dsimp only at hs
        cases h1 : fr.env.get? x with
        | none => simp [h1] at hs
        | some v =>
          simp only [h1] at hs
          cases h2 : v.asCtor P.known H with
          | none => simp [h2] at hs
          | some cfs =>
            simp only [h2] at hs
            cases h3 : Cfg.selectEdge cfs.1 alts d with
            | none => simp [h3] at hs
            | some e =>
              simp only [h3, Cfg.takeEdge] at hs
              split at hs <;> (try split at hs) <;> (try split at hs) <;> cases hs
      | ret a =>
        rw [ht'] at hs; dsimp only at hs
        split at hs <;> cases hs
      | tcall g as =>
        rw [ht'] at hs; dsimp only at hs
        split at hs <;> cases hs
      | trap => rfl
    have hnf : fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk = none := by
      cases hf : fusableRepBig (tables P) (cert.funCert fr.fn) (useCounts fd) blk with
      | none => rfl
      | some p =>
        obtain ⟨_, _, _, _, -, -, hsw, -⟩ := fusable_some (fusableRepBig_some hf).1
        rw [htrap] at hsw; cases hsw
    have hcode := restActRepBig_nil hrun
    simp only [hnf, htrap, termRepBig] at hcode
    rw [close_run] at hcode
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hcode
    subst hcode
    obtain ⟨lb, hlb, hsz, htermL⟩ := closedAt_of hH (Grows.refl _) hC
      (lt := .trap) (by simp [resolveTerm, pure, Except.pure])
    have hs₂ := state_eq hst hd
    rw [hfn, hlab, hposn] at hs₂
    rw [hs₂]
    exact Lir.trap_at hF hlb hsz.symm htermL
  · rw [hfr] at hrest2; cases hrest2

/-- **The zero-`natOverflow` forward diagram for `lowerRepBig` (unpruned stage)**:
every Cfg step is matched by Lir steps spending at least its charge (or `FailsNoOvf`),
and every non-stuck final Cfg step is matched by a related final Lir step (or `FailsNoOvf`). -/
theorem diagram_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} {tWord fWord : Word}
    {lp : Lir.Program} {rootRet : Fir.Rep} {ctx lim : Word}
    (ht : TargetRepBig P procs cert sc bc rc tWord fWord lp ctx)
    (hfp : ∀ {f : Nat} {fd : Cfg.Fun} {b0 : Cfg.Block}, P.fun? f = some fd → fd.blocks[0]? = some b0 →
      (cert.funCert f).params = b0.params.map (fun p => (cert.funCert f).varRep p.1))
    (s₀ : Cfg.State)
    (hsafe : ∀ s, Reach P s₀ s → StateRepOk P cert s) :
    ForwardNoOvf (Cfg.step .immortal P) lp (ResRepBig (tables P) cert rootRet ctx lim)
      (fun s₁ s₂ => RelRepBig P procs cert sc bc rc lp rootRet ctx lim s₁ s₂ ∧ Reach P s₀ s₁) where
  next := by
    intro s₁ s₁' s₂ bb ⟨hrel, c₀, hreach⟩ hs
    have hreach' : Reach P s₀ s₁' := ⟨c₀ + bb.toNat, hreach.trans (.single hs)⟩
    have hok := hsafe s₁ ⟨c₀, hreach⟩
    match s₁, hrel, hs with
    | .call g vs stk H, hrel, hs =>
      have hbb : bb = true := by
        simp only [Cfg.step] at hs
        split at hs
        · split at hs
          · split at hs
            · simp only [Sem.Step.next.injEq] at hs; exact hs.2.symm
            · cases hs
          · cases hs
        · cases hs
      subst hbb
      obtain ⟨c, s₂', hst, hc, hrel'⟩ := step_enter_repBig ht hfp hrel hs
      exact .inl ⟨c, s₂', hst, hc, hrel', hreach'⟩
    | .ret v [] H, _, hs => simp [Cfg.step] at hs
    | .ret v ((fr, x) :: stk) H, hrel, hs =>
      simp only [Cfg.step, Sem.Step.next.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      exact (step_return_repBig ht hrel hok).imp
        (fun ⟨c, s₂', hst, hrel'⟩ => ⟨c, s₂', hst, Nat.zero_le _, hrel', hreach'⟩) id
    | .run fr stk H, hrel, hs =>
      cases hfr : fr.rest with
      | nil =>
        exact (step_term_repBig ht hrel hok hfr hs).imp
          (fun ⟨c, s₂', hst, hc, hrel'⟩ => ⟨c, s₂', hst, hc, hrel', hreach'⟩) id
      | cons i is =>
        obtain ⟨x, r⟩ := i
        by_cases hcall : ∃ g as, r = .fir (.call g as)
        · obtain ⟨g, as, rfl⟩ := hcall
          simp only [Cfg.step, hfr] at hs
          cases hvs : Own.evalArgs fr.env as with
          | none => simp [hvs] at hs
          | some vs =>
            simp only [hvs, Sem.Step.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact (step_call_instr_repBig ht hrel hok hfr hvs).imp
              (fun ⟨c, s₂', hst, hrel'⟩ => ⟨c, s₂', hst, Nat.zero_le _, hrel', hreach'⟩) id
        · have hnc : ∀ g as, r ≠ .fir (.call g as) := fun g as h => hcall ⟨g, as, h⟩
          rw [step_bind hfr hnc] at hs
          cases hev : Own.evalRhs .immortal P.tables fr.env H r with
          | ok p =>
            obtain ⟨v, H'⟩ := p
            simp only [hev, Sem.Step.next.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact (step_instr_repBig ht hrel hok hfr hnc hev).imp
              (fun ⟨c, s₂', hst, hrel'⟩ => ⟨c, s₂', hst, Nat.zero_le _, hrel', hreach'⟩) id
          | _ => simp [hev] at hs
  final := by
    intro s₁ s₂ r ⟨hrel, _⟩ hf hr
    match s₁, hrel, hf with
    | .call g vs stk H, _, hf =>
      exfalso
      simp only [Cfg.step] at hf
      split at hf
      · split at hf
        · split at hf
          · cases hf
          · cases hf; exact hr rfl
        · cases hf; exact hr rfl
      · cases hf; exact hr rfl
    | .ret v [] H, hrel, hf =>
      simp only [Cfg.step] at hf
      cases hf
      obtain ⟨w, h₁, hres⟩ := final_return_repBig hrel
      exact .inl ⟨0, s₂, .ok ([w], s₂.mem), .refl _, by rw [Lir.semStep, h₁]; exact .done, .ok hres⟩
    | .ret v ((fr, x) :: stk) H, _, hf => simp only [Cfg.step] at hf; cases hf
    | .run fr stk H, hrel, hf =>
      cases hfr : fr.rest with
      | nil =>
        cases hst : Cfg.step .immortal P (.run fr stk H) with
        | trap =>
          rw [hst] at hf; cases hf
          exact .inl ⟨0, s₂, .trap, .refl _,
            by rw [Lir.semStep, final_trap_repBig hrel hfr hst]; exact .trap, .trap⟩
        | stuck => rw [hst] at hf; cases hf; exact absurd rfl hr
        | next _ _ => rw [hst] at hf; cases hf
        | done _ =>
          exfalso
          simp only [Cfg.step, hfr] at hst
          split at hst
          · split at hst
            · split at hst
              · simp [Cfg.takeEdge] at hst; split at hst <;> (try split at hst) <;> cases hst
              · split at hst
                · split at hst
                  · split at hst
                    · simp [Cfg.takeEdge] at hst; split at hst <;> (try split at hst) <;> cases hst
                    · cases hst
                  · cases hst
                · cases hst
              · split at hst <;> cases hst
              · split at hst <;> cases hst
              · cases hst
            · cases hst
          · cases hst
        | fail _ =>
          exfalso
          simp only [Cfg.step, hfr] at hst
          split at hst
          · split at hst
            · split at hst
              · simp [Cfg.takeEdge] at hst; split at hst <;> (try split at hst) <;> cases hst
              · split at hst
                · split at hst
                  · split at hst
                    · simp [Cfg.takeEdge] at hst; split at hst <;> (try split at hst) <;> cases hst
                    · cases hst
                  · cases hst
                · cases hst
              · split at hst <;> cases hst
              · split at hst <;> cases hst
              · cases hst
            · cases hst
          · cases hst
      | cons i is =>
        obtain ⟨x, rhs⟩ := i
        by_cases hcall : ∃ g as, rhs = .fir (.call g as)
        · obtain ⟨g, as, rfl⟩ := hcall
          exfalso
          simp only [Cfg.step, hfr] at hf
          cases hvs : Own.evalArgs fr.env as with
          | none => simp [hvs] at hf; cases hf; exact hr rfl
          | some _ => simp [hvs] at hf; cases hf
        · have hnc : ∀ g as, rhs ≠ .fir (.call g as) := fun g as h => hcall ⟨g, as, h⟩
          rw [step_bind hfr hnc] at hf
          exfalso
          rcases evalRhs_ok_or_stuck (T := P.tables) (ρ := fr.env) (H := H) rhs with ⟨p, hp⟩ | hp
          · rw [hp] at hf; cases hf
          · rw [hp] at hf; cases hf; exact hr rfl

/-! ## Section 7: Stage Composition & End-to-End `lowerRepBig_sound` -/

/-- No tail-loop compaction rewrites any user function in `P`. -/
def NoCompaction (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert) : Prop :=
  ∀ {f : FunId} {fd : Cfg.Fun}, P.fun? f = some fd →
    ∀ b0 params entry body, fd.blocks[0]? = some b0 →
      NoCompactionFun procs (cert.funCert f) f b0 params (entry ++ body)

theorem functionRepBig_spec {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {f : FunId} {fd : Cfg.Fun} {conv : Lir.Conv} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    (hrc : rc.enabled = false) {F : Lir.Func}
    (h : functionRepBig T procs cert f fd conv sc bc rc = .ok F) :
    ∃ params raw, functionRawRepBig T procs cert f fd sc bc rc = .ok (params, raw) ∧
      reachClosed raw (reachable raw) = true ∧
      F = Lir.Func.splitCriticalEdges
        { name := s!"f{f}", params, results := 1, blocks := (pruneWith (reachable raw) raw).toArray, conv } := by
  unfold functionRepBig at h
  simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h
  cases hr : functionRawRepBig T procs cert f fd sc bc rc with
  | error e => simp [hr, bind, Except.bind] at h
  | ok p =>
    obtain ⟨params, raw⟩ := p
    simp only [hr, bind, Except.bind] at h
    by_cases hc : reachClosed raw (reachable raw) = true
    · simp only [hc, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨params, raw, rfl, hc, h.symm⟩
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

theorem functionsRepBig_spec {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {P : Cfg.Program} {roots : List (FunId × String)} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx} :
    ∀ {fs : List Nat} {funcs : List Lir.Func},
      functionsRepBig T procs cert P roots fs sc bc rc = .ok funcs →
      funcs.length = fs.length ∧ ∀ {i f : Nat}, fs[i]? = some f →
        ∃ fd F, P.fun? f = some fd ∧
          functionRepBig T procs cert f fd (convOf roots f) sc bc rc = .ok F ∧ funcs[i]? = some F
  | [], funcs, h => by
    simp only [functionsRepBig, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, fun hi => by simp at hi⟩
  | f :: fs, funcs, h => by
    simp only [functionsRepBig, bind, Except.bind] at h
    cases hfd : P.fun? f with
    | none => simp [hfd, throw, throwThe, MonadExceptOf.throw] at h
    | some fd =>
      simp only [hfd] at h
      split at h
      · cases h
      · rename_i F hF
        split at h
        · cases h
        · rename_i rest hrest
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨hlen, hget⟩ := functionsRepBig_spec hrest
          refine ⟨by simp [hlen], fun {i g} hi => ?_⟩
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
            subst hi
            exact ⟨fd, F, hfd, hF, rfl⟩
          | succ i =>
            simp only [List.getElem?_cons_succ] at hi ⊢
            exact hget hi

private theorem chunksRepBig_noNatOverflow_local (f : FunId) (T : Tables) (procs : BigNatProcs)
    (cert : Fir.Rep.Cert) (fc : Fir.Rep.FunCert) (blockReps : NatMap (List Fir.Rep))
    (uses : NatMap Nat) (merged : Bool) (sc : StrCtx) (bc : BigNatLitCtx) (rc : RcCtx) :
    ∀ (bs : List (Cfg.Block × Nat)) (fr : VReg) (cs : List (List PBlock)) (fr' : VReg),
      chunksRepBig f T procs cert fc blockReps uses merged bs fr sc bc rc = .ok (cs, fr') →
      ∀ c ∈ cs, ∀ pb ∈ c, PBlockNoOvf pb
  | [], fr, cs, fr', h => by
    simp only [chunksRepBig, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro _ hc; cases hc
  | (b, i) :: bs, fr, cs, fr', h => by
    simp only [chunksRepBig, bind, Except.bind] at h
    cases hb : (blockRepBig f T procs cert fc blockReps uses i (merged && i == 0) b sc bc rc).run { fresh := fr } with
    | error e => rw [hb] at h; cases h
    | ok p1 =>
      obtain ⟨_, st1⟩ := p1
      rw [hb] at h; dsimp only at h
      cases hcb : chunkBlocks f st1 with
      | error e => rw [hcb] at h; cases h
      | ok blks =>
        rw [hcb] at h; dsimp only at h
        cases hrest : chunksRepBig f T procs cert fc blockReps uses merged bs st1.fresh sc bc rc with
        | error e => rw [hrest] at h; cases h
        | ok p2 =>
          obtain ⟨rest, fr''⟩ := p2
          rw [hrest] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hst1 : StNoOvf st1 :=
            (blockRepBig_noNatOverflow f T procs cert fc blockReps uses i (merged && i == 0) b sc bc rc).run
              { fresh := fr } () st1 (fun _ _ h0 => by simp [NatMap.get?] at h0) hb
          have hblks : ∀ pb ∈ blks, PBlockNoOvf pb := chunkBlocks_noNatOverflow hst1 hcb
          have ih := chunksRepBig_noNatOverflow_local f T procs cert fc blockReps uses merged sc bc rc
            bs st1.fresh rest fr'' hrest
          intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc'
          · exact hblks
          · exact ih c hc'

theorem functionRawRepBig_noNatOverflow {T : Tables} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {f : FunId} {fd : Cfg.Fun} {sc : StrCtx} {bc : BigNatLitCtx} {rc : RcCtx}
    {params : List VReg} {raw : List Lir.Block}
    (h : functionRawRepBig T procs cert f fd sc bc rc = .ok (params, raw)) :
    ∀ lb ∈ raw, LirBlockNoOvf lb := by
  unfold functionRawRepBig at h
  cases hb0 : fd.blocks.head? with
  | none => simp [hb0, throw, throwThe, MonadExceptOf.throw] at h
  | some b0 =>
    simp only [hb0] at h
    cases hmis : misordered fd with
    | some _ => simp [hmis, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    | none =>
      simp only [hmis, bind, Except.bind] at h
      cases hcs : chunksRepBig f T procs cert (cert.funCert f)
          (NatMap.ofDense (fd.blocks.map fun b => b.params.map fun x => (cert.funCert f).varRep x.1))
          (useCounts fd) (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0)
          fd.blocks.zipIdx
          (if (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = true
           then (b0.params.map (·.1), max fd.vars (maxVar fd + 1))
           else ((List.range b0.params.length).map (max fd.vars (maxVar fd + 1) + ·),
                 max fd.vars (maxVar fd + 1) + b0.params.length)).2
          sc bc (if (!rc.enabled) = true then rc else { rc with tainted := computeTainted fd rc.paramMut, liveIn := computeLiveIn fd, blockParams := NatMap.ofDense (fd.blocks.map fun b => b.params.map (·.1)) }) with
      | error e => rw [hcs] at h; cases h
      | ok pcs =>
        rw [hcs] at h; dsimp only at h
        cases hres : resolveChunks f (chunkStarts (if (!fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = true then 0 else 1) pcs.1).1 pcs.1.zipIdx with
        | error e => rw [hres] at h; cases h
        | ok body =>
          rw [hres] at h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hbody : ∀ lb ∈ body, LirBlockNoOvf lb :=
            resolveChunks_noNatOverflow (fun c hc =>
              chunksRepBig_noNatOverflow_local _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcs c.1 (by
                have haux : ∀ (ys : List (List PBlock)) (k : Nat), c ∈ ys.zipIdx k → c.1 ∈ ys := by
                  intro ys; induction ys with
                  | nil => intro _ hm; cases hm
                  | cons y ys ih =>
                    intro k hm
                    simp only [List.zipIdx_cons, List.mem_cons] at hm
                    rcases hm with rfl | hm'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (ih (k + 1) hm')
                exact haux pcs.1 0 hc)) hres
          intro lb hlb
          split at hlb
          · exact addTailLoopCompaction_noNatOverflow _ _ _ _
              (fun x hx => by
                rcases List.mem_append.mp hx with hentry | hbdy
                · split at hentry
                  · cases hentry
                  · cases hentry with
                    | head => trivial
                    | tail _ hm' => cases hm'
                · exact hbody x hbdy) lb hlb
          · rcases List.mem_append.mp hlb with hentry | hbdy
            · split at hentry
              · cases hentry
              · cases hentry with
                | head => trivial
                | tail _ hm' => cases hm'
            · exact hbody lb hbdy

theorem buildLiteralContexts_rodataAddrs_nil {cfg : Config} {strs : List String} {nats : List Nat}
    {litBase : FunId} (h : cfg.rodataBase = none) :
    (buildLiteralContexts cfg strs nats litBase).2.1.rodataAddrs = [] := by
  unfold buildLiteralContexts
  split
  · rfl
  · simp [h]

/-- Extracted stage components of a successful `lowerRepBig` invocation (when `cert.hasArrays = false`). -/
theorem lowerRepBig_spec {cfg : Config} {lib : CompiledBigNatLib} {cert : Fir.Rep.Cert}
    {P : Cfg.Program} {lo : Lowered}
    (hnoArr : cert.hasArrays = false)
    (h : lowerRepBig cfg lib cert P = .ok lo) :
    ∃ sc bc procs litProcs wrappers slowPowId slowGcdId funcs,
      let extra := [Procs.cxInit, Procs.natPowBig slowPowId, Procs.natGcdBig slowGcdId] ++
        litProcs ++ lib.relocate (P.size + 3 + litProcs.length) ++ wrappers
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).1 = sc ∧
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).2.1 = bc ∧
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).2.2.1 = litProcs ∧
      buildCoreWrappers lib (P.size + 3 + litProcs.length)
        (P.size + 3 + litProcs.length + (lib.relocate (P.size + 3 + litProcs.length)).length)
        (P.size + 1) (P.size + 2) (tables P).bools = .ok (wrappers, procs, slowPowId, slowGcdId) ∧
      functionsRepBig (tables P) procs cert P lo.roots (List.range P.size) sc bc {} = .ok funcs ∧
      lo.program.funcs = (funcs ++ extra).toArray ∧
      (∀ {f : Nat} {fd : Cfg.Fun}, P.fun? f = some fd → f < P.size) := by
  unfold lowerRepBig at h
  cases hmain : P.exports.head? with
  | none => simp [hmain, throw, throwThe, MonadExceptOf.throw] at h
  | some main =>
    simp only [hmain, bind, Except.bind] at h
    cases hrange : P.funs.toList.find? (P.size ≤ ·.1) with
    | some _ => simp [hrange, throw, throwThe, MonadExceptOf.throw] at h
    | none =>
      simp only [hrange, hnoArr, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] at h
      let lc := buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)
      cases hwrap : buildCoreWrappers lib (P.size + 3 + lc.2.2.1.length)
          (P.size + 3 + lc.2.2.1.length + (lib.relocate (P.size + 3 + lc.2.2.1.length)).length)
          (P.size + 1) (P.size + 2) (tables P).bools with
      | error e => simp [lc, hwrap] at h
      | ok wres =>
        obtain ⟨wrappers, procs, slowPowId, slowGcdId⟩ := wres
        simp only [lc, hwrap] at h
        cases hfs : functionsRepBig (tables P) procs cert P
            ((P.exports.zipIdx.map fun (f, i) => (f, symbolOf ((cfg.names[i]?).getD s!"root{i}"))).map
              fun (f, s) => (f, ((P.exports.zipIdx.map fun (f, i) => (f, symbolOf ((cfg.names[i]?).getD s!"root{i}"))).lookup f).getD s))
            (List.range P.size) lc.1 lc.2.1 {} with
        | error e => rw [hfs] at h; cases h
        | ok funcs =>
          rw [hfs] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine ⟨lc.1, lc.2.1, procs, lc.2.2.1, wrappers, slowPowId, slowGcdId, funcs,
            rfl, rfl, rfl, hwrap, hfs, by simp only [lc, List.nil_append, List.append_assoc], fun {f fd} hf => ?_⟩
          have hmem := NatMap.mem_toList hf
          have := List.find?_eq_none.1 hrange (f, fd) hmem
          simpa using this

/-- Unpruned function `f` lowered by `functionRawRepBig`. -/
def rawOfRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (roots : List (FunId × String)) (sc : StrCtx) (bc : BigNatLitCtx) (f : Nat) : Lir.Func :=
  match P.fun? f with
  | some fd =>
    match functionRawRepBig (tables P) procs cert f fd sc bc {} with
    | .ok (params, raw) => { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := convOf roots f }
    | .error _ => default
  | none => default

/-- Pruned function `f` before `splitCriticalEdges`. -/
def prunedOfRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (roots : List (FunId × String)) (sc : StrCtx) (bc : BigNatLitCtx) (f : Nat) : Lir.Func :=
  match P.fun? f with
  | some fd =>
    match functionRawRepBig (tables P) procs cert f fd sc bc {} with
    | .ok (params, raw) =>
      { name := s!"f{f}", params, results := 1, blocks := (pruneWith (reachable raw) raw).toArray,
        conv := convOf roots f }
    | .error _ => default
  | none => default

/-- Stage program combining `0 ..< P.size` user functions with trailing runtime `extra`. -/
def stageProgRepBig (P : Cfg.Program) (extra : List Lir.Func) (fs : Nat → Lir.Func) (g : Nat) :
    Lir.Program :=
  { funcs := ((List.range P.size).map fs ++ extra).toArray, main := g }

theorem stageProgRepBig_get (P : Cfg.Program) (extra : List Lir.Func) (fs : Nat → Lir.Func) (g f : Nat) :
    (stageProgRepBig P extra fs g).funcs[f]? =
      if f < P.size then some (fs f) else extra[f - P.size]? := by
  simp only [stageProgRepBig, List.getElem?_toArray]
  split
  · rename_i hf
    rw [List.getElem?_append_left (by simpa using hf)]
    simp [hf]
  · rename_i hf
    rw [List.getElem?_append_right (by simp; omega)]
    simp

/-- Label relation for pruning in `lowerRepBig`. -/
def pruneRelRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) (f : Nat) : Label → Label → Prop :=
  match P.fun? f with
  | some fd =>
    match functionRawRepBig (tables P) procs cert f fd sc bc {} with
    | .ok (_, raw) => Kept raw (reachable raw)
    | .error _ => Eq
  | none => Eq

/-- Label relation for critical-edge splitting in `lowerRepBig`. -/
def splitRelRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (roots : List (FunId × String)) (sc : StrCtx) (bc : BigNatLitCtx) (f : Nat) :
    Label → Label → Prop :=
  if f < P.size then Lir.splitRel (prunedOfRepBig P procs cert roots sc bc f) else Eq

/-- Per-function lowering witness for `lowerRepBig`. -/
structure LowersRepBig (P : Cfg.Program) (procs : BigNatProcs) (cert : Fir.Rep.Cert)
    (sc : StrCtx) (bc : BigNatLitCtx) : Prop where
  dense : ∀ {f : Nat} {fd : Cfg.Fun}, P.fun? f = some fd → f < P.size
  fn : ∀ {f : Nat}, f < P.size → ∃ fd params raw, P.fun? f = some fd ∧
    functionRawRepBig (tables P) procs cert f fd sc bc {} = .ok (params, raw) ∧
    reachClosed raw (reachable raw) = true

private theorem rawRepBig_ne_nil {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx} {f : FunId} {fd : Cfg.Fun}
    {params : List VReg} {raw : List Lir.Block}
    (hnoc : ∀ b0 entry body, fd.blocks[0]? = some b0 →
      NoCompactionFun procs (cert.funCert f) f b0 params (entry ++ body))
    (hraw : functionRawRepBig (tables P) procs cert f fd sc bc {} = .ok (params, raw)) :
    raw ≠ [] := by
  obtain ⟨starts, hL⟩ := functionRawRepBig_lowered (rc := {}) rfl hraw hnoc "" .internal
  have hb0 : ∃ b0, fd.blocks[0]? = some b0 := by
    unfold functionRawRepBig at hraw
    cases hb : fd.blocks.head? with
    | none => simp [hb, throw, throwThe, MonadExceptOf.throw] at hraw
    | some b0 =>
      refine ⟨b0, ?_⟩
      cases hbl : fd.blocks with
      | nil => simp [hbl] at hb
      | cons c l => simp only [hbl, List.head?_cons, Option.some.injEq] at hb; simp [hb]
  obtain ⟨b0, hb0⟩ := hb0
  obtain ⟨o0, ho0, -⟩ := hL.entry hb0
  obtain ⟨tb, htb, -⟩ := hL.head hb0 ho0
  intro hnil; subst hnil; simp at htb

/-- **Cfg's ordering invariant holds on any successfully `lowerRepBig`-lowered program.** -/
theorem lowerRepBig_ordered {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {sc : StrCtx} {bc : BigNatLitCtx}
    (hl : LowersRepBig P procs cert sc bc) (hnoc : NoCompaction P procs cert) :
    Cfg.Ordered P where
  forward := by
    intro f fd b blk e hfd hb he hback
    obtain ⟨fd', params, raw, hfd', hraw, -⟩ := hl.fn (hl.dense hfd)
    rw [hfd] at hfd'; cases hfd'
    obtain ⟨starts, hL⟩ := functionRawRepBig_lowered (rc := {}) rfl hraw
      (fun b0 entry body hb0 => hnoc hfd b0 params entry body hb0) "" .internal
    have := hL.edges (by simpa [Cfg.Fun.block?] using hb) he
    rw [hback] at this
    exact Nat.lt_of_not_le (of_decide_eq_false this.symm)
  dense := hl.dense

/-- **Pruning preserves exact Lir semantics, program-wide, for `lowerRepBig`.** -/
theorem raw_pruned_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {roots : List (FunId × String)} {sc : StrCtx} {bc : BigNatLitCtx}
    {extra : List Lir.Func} (hl : LowersRepBig P procs cert sc bc) (hnoc : NoCompaction P procs cert)
    (g : Nat) :
    Lir.ProgSim
      (stageProgRepBig P extra (rawOfRepBig P procs cert roots sc bc) g)
      (stageProgRepBig P extra (prunedOfRepBig P procs cert roots sc bc) g)
      (pruneRelRepBig P procs cert sc bc) where
  main := rfl
  funcs := by
    intro f F hF
    rw [stageProgRepBig_get] at hF
    split at hF
    · rename_i hf
      simp only [Option.some.injEq] at hF; subst hF
      obtain ⟨fd, params, raw, hfd, hraw, hc⟩ := hl.fn hf
      refine ⟨prunedOfRepBig P procs cert roots sc bc f,
        by rw [stageProgRepBig_get, ite_eq_left hf], ?_⟩
      have h1 : (rawOfRepBig P procs cert roots sc bc f).blocks = raw.toArray := by
        simp [rawOfRepBig, hfd, hraw]
      have h2 : prunedOfRepBig P procs cert roots sc bc f =
          { rawOfRepBig P procs cert roots sc bc f with blocks := (pruneWith (reachable raw) raw).toArray } := by
        simp [prunedOfRepBig, rawOfRepBig, hfd, hraw]
      have h3 : pruneRelRepBig P procs cert sc bc f = Kept raw (reachable raw) := by
        simp [pruneRelRepBig, hfd, hraw]
      rw [h2, h3]
      exact prune_sim h1 hc (reachable_zero raw)
        (rawRepBig_ne_nil (fun b0 entry body hb0 => hnoc hfd b0 params entry body hb0) hraw)
    · rename_i hf
      refine ⟨F, by rw [stageProgRepBig_get, ite_eq_right hf]; exact hF, ?_⟩
      have h3 : pruneRelRepBig P procs cert sc bc f = Eq := by
        unfold pruneRelRepBig
        cases hfd : P.fun? f with
        | none => rfl
        | some fd => exact absurd (hl.dense hfd) hf
      rw [h3]
      exact Lir.funcSim_refl F

/-- **Critical-edge splitting preserves exact Lir semantics, program-wide, for `lowerRepBig`.** -/
theorem pruned_split_repBig {P : Cfg.Program} {procs : BigNatProcs} {cert : Fir.Rep.Cert}
    {roots : List (FunId × String)} {sc : StrCtx} {bc : BigNatLitCtx}
    {extra funcs : List Lir.Func} {lo : Lowered}
    (hlen : funcs.length = P.size)
    (hprog : lo.program.funcs = (funcs ++ extra).toArray)
    (hget : ∀ {f : Nat}, f < P.size →
      funcs[f]? = some (prunedOfRepBig P procs cert roots sc bc f).splitCriticalEdges)
    (g : Nat) :
    Lir.ProgSim
      (stageProgRepBig P extra (prunedOfRepBig P procs cert roots sc bc) g)
      { lo.program with main := g }
      (splitRelRepBig P procs cert roots sc bc) where
  main := rfl
  funcs := by
    intro f F hF
    rw [stageProgRepBig_get] at hF
    split at hF
    · rename_i hf
      simp only [Option.some.injEq] at hF; subst hF
      refine ⟨(prunedOfRepBig P procs cert roots sc bc f).splitCriticalEdges, ?_, ?_⟩
      · show lo.program.funcs[f]? = some _
        rw [hprog, List.getElem?_toArray, List.getElem?_append_left (by omega)]
        exact hget hf
      · have : splitRelRepBig P procs cert roots sc bc f =
            Lir.splitRel (prunedOfRepBig P procs cert roots sc bc f) := by
          simp [splitRelRepBig, hf]
        rw [this]
        exact Lir.split_sim _
    · rename_i hf
      refine ⟨F, ?_, ?_⟩
      · show lo.program.funcs[f]? = some F
        rw [hprog, List.getElem?_toArray, List.getElem?_append_right (by omega), hlen]
        exact hF
      · have : splitRelRepBig P procs cert roots sc bc f = Eq := by simp [splitRelRepBig, hf]
        rw [this]
        exact Lir.funcSim_refl F

/-- **Program-Level Soundness of `lowerRepBig` (`lowerRepBig_sound`)**:
End-to-end clocked forward simulation from Cfg's immortal arbitrary-precision `Nat` + `UInt64`
semantics (`Cfg.run .immortal P`) to the final lowered Lir program (`Lir.eval { lo.program with main := g }`),
bridging unpruned code generation, dead-block pruning, and critical-edge splitting with zero `.natOverflow`. -/
theorem lowerRepBig_sound {cfg : Config} {lib : CompiledBigNatLib} {cert : Fir.Rep.Cert}
    {P : Cfg.Program} {lo : Lowered} {tWord fWord : Word}
    (h : lowerRepBig cfg lib cert P = .ok lo)
    (hcert : CertProgOk P cert tWord fWord)
    (hnoRodata : cfg.rodataBase = none)
    (hlibNoOvf : ∀ f ∈ lib.funcs, LirFuncNoOvf f)
    (hclosed : FuncsClosedAbove P.size lo.program)
    {g : Nat} {args : List Own.RVal} {H : Own.Heap} {ws : List Word}
    {mem : Memory} {ctx b lim : Word} {Pw : List Word}
    (hwlen : ws.length = args.length)
    (hargs : ∀ i v w, args[i]? = some v → ws[i]? = some w →
      RepValBig (tables P) Pw ctx b lim mem ((cert.funCert g).params.getD i .tobj) v w)
    (hheap : BigHeapAt (tables P) cert Pw H ctx mem b lim)
    (hctxRuntime : ∀ sc bc procs litProcs wrappers slowPowId slowGcdId,
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).1 = sc →
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).2.1 = bc →
      (buildLiteralContexts cfg (LowerStr.collectStrings P) (collectBigNats P) (P.size + 3)).2.2.1 = litProcs →
      buildCoreWrappers lib (P.size + 3 + litProcs.length)
        (P.size + 3 + litProcs.length + (lib.relocate (P.size + 3 + litProcs.length)).length)
        (P.size + 1) (P.size + 2) (tables P).bools = .ok (wrappers, procs, slowPowId, slowGcdId) →
      NoCompaction P procs cert ∧
      RuntimeAbove P.size procs sc bc ∧
      BigNatRuntimeEnv lo.program ctx procs sc bc tWord fWord)
    (hsafe : ∀ s, Reach P (.call g args [] H) s → StateRepOk P cert s) :
    Sem.Sim (ResRepBig (tables P) cert (cert.funCert g).ret ctx lim) (· + 1)
      (fun k => Cfg.run .immortal P k g args H)
      (fun k => Lir.eval { lo.program with main := g } k ws mem ctx) := by
  obtain ⟨sc, bc, procs, litProcs, wrappers, slowPowId, slowGcdId, funcs,
    hsc, hbc, hlp, hwrap, hfs, hprog, hdense⟩ := lowerRepBig_spec hcert.noArrays h
  obtain ⟨hnoc, hrab, henvFinal⟩ := hctxRuntime sc bc procs litProcs wrappers slowPowId slowGcdId hsc hbc hlp hwrap
  obtain ⟨hflen, hfget⟩ := functionsRepBig_spec hfs
  have hflen' : funcs.length = P.size := by simpa using hflen
  have hone : ∀ {f : Nat}, f < P.size →
      ∃ fd params raw F, P.fun? f = some fd ∧
        functionRawRepBig (tables P) procs cert f fd sc bc {} = .ok (params, raw) ∧
        reachClosed raw (reachable raw) = true ∧
        funcs[f]? = some F ∧
        F = (prunedOfRepBig P procs cert lo.roots sc bc f).splitCriticalEdges := by
    intro f hf
    obtain ⟨fd, F, hfd, hF, hfF⟩ := hfget (i := f) (f := f) (by simp [hf])
    obtain ⟨params, raw, hraw, hrc, rfl⟩ := functionRepBig_spec rfl hF
    exact ⟨fd, params, raw, _, hfd, hraw, hrc, hfF, by simp [prunedOfRepBig, hfd, hraw]⟩
  have hl : LowersRepBig P procs cert sc bc := {
    dense := hdense
    fn := fun hf => by
      obtain ⟨fd, params, raw, -, h1, h2, h3, -⟩ := hone hf
      exact ⟨fd, params, raw, h1, h2, h3⟩
  }
  have hord : Cfg.Ordered P := lowerRepBig_ordered hl hnoc
  have hruns₁ := Cfg.runs_run .immortal hord g args H
  rcases call_step_cases (P := P) (g := g) (args := args) (H := H) with hst | ⟨fd, b0, hfd, hb0, hlen, hst⟩
  · have hstuck : ∀ k, Cfg.run .immortal P k g args H = .stuck := fun k =>
      (hruns₁ k).inv_final (hst ▸ .stuck)
    exact { forward := fun k _ => ⟨0, by rw [hstuck k]; exact .stuck⟩
            timeout := fun k hk => by rw [hstuck] at hk; cases hk }
  · let extra := [Procs.cxInit, Procs.natPowBig slowPowId, Procs.natGcdBig slowGcdId] ++
      litProcs ++ lib.relocate (P.size + 3 + litProcs.length) ++ wrappers
    let rawProg := stageProgRepBig P extra (rawOfRepBig P procs cert lo.roots sc bc) g
    have hloNoOvf : LirProgramNoOvf lo.program := lowerRepBig_noNatOverflow h hlibNoOvf
    have hagree : ∀ f, P.size ≤ f → rawProg.funcs[f]? = lo.program.funcs[f]? := by
      intro f hf
      have h1 : rawProg.funcs[f]? = extra[f - P.size]? := by
        rw [stageProgRepBig_get, ite_eq_right (by omega)]
      have h2 : lo.program.funcs[f]? = extra[f - P.size]? := by
        rw [hprog, List.getElem?_toArray, List.getElem?_append_right (by rw [hflen']; omega), hflen']
      rw [h1, h2]
    have hrawNoOvf : LirProgramNoOvf rawProg := by
      intro F hFmem
      obtain ⟨f, hfl, rfl⟩ := List.getElem_of_mem hFmem
      have hfget' : rawProg.funcs[f]? = some rawProg.funcs.toList[f] := by
        simp [Array.getElem?_eq_getElem (i := f) (by simpa using hfl)]
      by_cases hlt : f < P.size
      · rw [stageProgRepBig_get, ite_eq_left hlt] at hfget'
        simp only [Option.some.injEq] at hfget'
        rw [← hfget']
        obtain ⟨fd', params', raw', hfd', hraw', -⟩ := hl.fn hlt
        simp only [rawOfRepBig, hfd', hraw']
        intro lb hlb
        exact functionRawRepBig_noNatOverflow hraw' lb hlb
      · rw [hagree f (Nat.le_of_not_lt hlt)] at hfget'
        exact hloNoOvf _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfget'))
    have hbcNil : bc.rodataAddrs = [] := by
      rw [← hbc]; exact buildLiteralContexts_rodataAddrs_nil hnoRodata
    have henvRaw : BigNatRuntimeEnv rawProg ctx procs sc bc tWord fWord :=
      henvFinal.transport_above hagree hclosed hrab
    have ht : TargetRepBig P procs cert sc bc {} tWord fWord rawProg ctx := {
      noOvf := hrawNoOvf
      rcOff := rfl
      ctorCert := hcert.ctorCert
      bools := hcert.bools
      boolWords := hcert.boolWords
      noRodata := hbcNil
      env := henvRaw
      fn := by
        intro f fd' hfd'
        have hf := hl.dense hfd'
        obtain ⟨fd'', params', raw', hfd'', hraw', -⟩ := hl.fn hf
        rw [hfd'] at hfd''; cases hfd''
        obtain ⟨starts, hL⟩ := functionRawRepBig_lowered (rc := {}) rfl hraw'
          (fun b0' entry body hb0' => hnoc hfd' b0' params' entry body hb0')
          s!"f{f}" (convOf lo.roots f)
        refine ⟨_, starts, ?_, hL⟩
        rw [stageProgRepBig_get, ite_eq_left hf]
        simp [rawOfRepBig, hfd', hraw']
    }
    have hpsim1 := raw_pruned_repBig (roots := lo.roots) (extra := extra) hl hnoc g
    have hpsim2 := pruned_split_repBig (P := P) (procs := procs) (cert := cert)
      (roots := lo.roots) (sc := sc) (bc := bc) (extra := extra) (funcs := funcs) (lo := lo)
      hflen' hprog (fun hf => by obtain ⟨_, _, _, _, -, -, -, hF, rfl⟩ := hone hf; exact hF) g
    have hlock := hpsim1.lockStep.comp hpsim2.lockStep
    have hreach₁ : Reach P (.call g args [] H) (.run (entryFrame g b0 args) [] H) :=
      ⟨1, by simpa using Sem.Star.single hst⟩
    obtain ⟨callee₀, he₀, s₂', hst₀, hrel⟩ :=
      entry_rel_repBig (rootRet := (cert.funCert g).ret) (lim := lim) ht hcert.fnParams
        hfd hb0 hlen hwlen hargs hheap (.nil (.refl _))
    obtain ⟨callee₁, he₁, hcr₁⟩ := hpsim1.enter he₀
    obtain ⟨callee₂, he₂, hcr₂⟩ := hpsim2.enter he₁
    have hinit₂ : Lir.State.initial { lo.program with main := g } ws mem ctx =
        some { mem, ctx, stack := [callee₂] } := by
      simp [Lir.State.initial, he₂]
    have hruns₂ := Lir.runs_eval hinit₂
    have hm : ∃ u, Lir.StateRel (pruneRelRepBig P procs cert sc bc) { mem, ctx, stack := [callee₀] } u ∧
        Lir.StateRel (splitRelRepBig P procs cert lo.roots sc bc) u { mem, ctx, stack := [callee₂] } :=
      ⟨{ mem, ctx, stack := [callee₁] }, ⟨rfl, rfl, .cons hcr₁ .nil⟩, ⟨rfl, rfl, .cons hcr₂ .nil⟩⟩
    have hd := (diagram_repBig (rootRet := (cert.funCert g).ret) (lim := lim) ht hcert.fnParams
      (.call g args [] H) hsafe).toForward
    have hrel' : RelRepBig P procs cert sc bc {} rawProg (cert.funCert g).ret ctx lim
        (.run (entryFrame g b0 args) [] H) s₂' := by
      simpa [entryFrame] using hrel
    have hcarry : ∀ {k : Nat} {r : Sem.Result (List Word × Memory)}, r ≠ .stuck →
        Sem.Reaches (Lir.semStep rawProg) s₂' k r →
        Lir.eval { lo.program with main := g } k ws mem ctx = r := by
      intro k r hr h₀
      have h₁ : Sem.Reaches (Lir.semStep rawProg) { mem, ctx, stack := [callee₀] } (k + 0) r :=
        h₀.star hst₀
      exact hruns₂.eq (hlock.reaches h₁ hr hm)
    refine { forward := fun k hk => ?_, timeout := fun k hk => ?_ }
    · by_cases hstuck : Cfg.run .immortal P k g args H = .stuck
      · exact ⟨0, by rw [hstuck]; exact .stuck⟩
      · have hreach := hruns₁ k
        cases k with
        | zero => exact absurd (hreach.inv_charge_zero hst) hk
        | succ k =>
          have h₁ := hreach.inv_charge hst
          obtain ⟨k', r₂, hr₂, href⟩ := hd.forward h₁ hk hstuck ⟨hrel', hreach₁⟩
          have hr₂s : r₂ ≠ .stuck := fun e => hstuck (by subst e; exact Sem.Result.Refines.of_stuck href)
          exact ⟨k', by rw [hcarry hr₂s hr₂]; exact href⟩
    · have hreach : Sem.Reaches (Cfg.step .immortal P) (.call g args [] H) (k + 1) .timeout := by
        have := hruns₁ (k + 1)
        simp only at this hk
        rw [hk] at this
        exact this
      have h₁ := hreach.inv_charge hst
      rcases hd.timeout h₁ ⟨hrel', hreach₁⟩ with h₂ | ⟨failure, h₂⟩
      · exact .inl (hcarry (by simp) h₂)
      · exact .inr ⟨failure, hcarry (by simp) h₂⟩

/-- **Zero-`natOverflow` Runtime Guarantee for `lowerRepBig`**:
evaluating any function `g` in a `lowerRepBig`-lowered program at any clock `k` never fails
with `.resource .natOverflow`. -/
theorem lowerRepBig_eval_ne_natOverflow {cfg : Config} {lib : CompiledBigNatLib}
    {cert : Fir.Rep.Cert} {P : Cfg.Program} {lo : Lowered}
    (h : lowerRepBig cfg lib cert P = .ok lo)
    (hlibNoOvf : ∀ f ∈ lib.funcs, LirFuncNoOvf f)
    (g k : Nat) (ws : List Word) (mem : Memory) (ctx : Word) :
    Lir.eval { lo.program with main := g } k ws mem ctx ≠ .resource .natOverflow := by
  have hno : LirProgramNoOvf { lo.program with main := g } := lowerRepBig_noNatOverflow h hlibNoOvf
  exact lirEval_ne_natOverflow hno k ws mem ctx

end IxCC.Rt.BigNat
