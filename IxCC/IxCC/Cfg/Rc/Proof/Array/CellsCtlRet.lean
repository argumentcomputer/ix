import IxCC.Cfg.Rc.Proof.Array.CellsCtlEdge

/-! # Returns and tail calls of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The control transfers of `Rt.NatCells.termRaw` that leave the function:

* `CellsCursor.ret`: a `ret` terminator coerces its argument to the function's return position
  (a big literal becoming a static cell) and reaches a `ret` with that word;
* `CellsCursor.tail_step`: a `tcall` terminator coerces its arguments to the callee's parameter
  positions and either tail-calls (the caller and callee return alike, raw or tagged), or calls
  and coerces the callee's result to the caller's return position before returning.

Neither stops but for heap exhaustion while coercing. The wrapped tail call's result coercion
cannot fail on a result that fits the caller's return position (`untagW` below `2^64`) or, at a raw
64-bit callee returning to a tagged caller, a result below `2^63`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

theorem evalArgs_length_cells : ∀ {ρ : Lir.Env} {las : List Lir.Arg} {wds : List Word},
    Lir.evalArgs ρ las = some wds → las.length = wds.length
  | _, [], _, h => by simp at h; subst h; rfl
  | ρ, la :: las, wds, h => by
    simp only [Lir.evalArgs_cons] at h
    cases ha : la.eval ρ with
    | none => simp [ha] at h
    | some w =>
      cases hs : Lir.evalArgs ρ las with
      | none => simp [ha, hs] at h
      | some ws =>
        simp only [ha, hs, Option.bind_eq_bind, Option.bind_some, Lir.option_pure,
          Option.some.injEq] at h
        subst h
        simp [evalArgs_length_cells hs]

/-- A `ret` in the callee returning `retW` to a caller waiting in register `dst`: one step, no
clock, binding `dst`. -/
theorem retAt_return_cells {lp : Lir.Program} {afterCallee caller : Lir.Frame}
    {mem : Memory} {ctx retW : Word} {rest : List Lir.Frame} {dst : Nat}
    (hret : RetAt lp afterCallee retW) (hdsts : caller.dsts = [dst]) :
    Lir.step lp { mem, ctx, stack := afterCallee :: caller :: rest } =
      .next { mem, ctx,
              stack := { caller with env := caller.env.insert dst retW, dsts := [] } :: rest }
        false := by
  obtain ⟨_, F, lb, la, hF, hlb, hpos, hterm, hla⟩ := hret
  exact Lir.step_ret_caller (vals := [retW]) hF hlb hpos hterm
    (by simp [Lir.evalArgs_cons, Lir.evalArgs_nil, hla])
    (by simp [hdsts, Lir.bindParams])

/-- **`CellsCursor.ret`**: a `ret` terminator coerces its argument to the function's return
position (a big literal becoming a static cell) and reaches a `ret` of a word in that position;
or it stops with heap exhaustion. -/
theorem CellsCursor.ret {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = []) {a : Fir.Arg} (hterm : block.term = .ret a)
    {alloc : Nat} {ok : Own.Body → Prop} (hlit : NatLitSpec lp alloc ok)
    (halloc : R.leafAlloc = some alloc)
    {W : WordDefs.WordDefs} {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    (supply : bound ≤ supOf fd)
    {v : Own.RVal} (hval : Own.evalArg source.env a = some v)
    (hfit : ArgsFit R source.fn [R.retWidth source.fn] [a] [v])
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists S)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost after word mem' bump' slots' lists' S',
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context, stack := after :: callers } ∧
      CellSlot addresses S' (R.retWidth source.fn) v word ∧ RetAt lp after word ∧
      SlowStep ok H addresses mem S H addresses mem' ext context base bump' limit regionBytes
        slots' lists' S') ∨
    FailsHeap lp { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened,
    fresh, _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restCells_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [Rt.NatCells.termRaw] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hpure
  obtain ⟨-, rfl⟩ := hpure
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ x' ∈ [a], LiveArg (Fused R.base fd) x' := by
    intro x' hx'; simp only [List.mem_singleton] at hx'; rw [hx']
    exact fused_term_live blockLookup (args := [a]) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a (by simp)
  have himm : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u :=
    fun y u h hu => env.imm y u (by rw [← himmT]; exact h) hu
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
        callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  have hvs : Own.evalArgs source.env [a] = some [v] := by simp [Own.evalArgs, hval]
  rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
  · obtain ⟨-, -, ho1⟩ := mono_coerceArgs_cells source.fn R _ [a] hco labeled opened
    have hC1 : Ext chunk st₁ := by
      split at hk
      · rw [close_run] at hk
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk
        exact (grows_close ho1 _).ext extension
      · simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
          Prod.mk.injEq, true_and] at hk
        subst hk
        exact extension
    rcases coerceCtl_star (rest := callers) targetLookup held hlit halloc himm hco hC1 labeled
        opened hsup env.words env.raws hlive hvs hfit inv with
      ⟨c, ρ1, m1, b1, sl1, li1, S1, wds, hstar, -, hev, hslots, -, hstep⟩ | hfail
    · cases hslots with
      | cons hslot tail =>
        cases tail
        rename_i word
        obtain ⟨la, rfl⟩ : ∃ la, las = [la] := by
          have hlen := evalArgs_length_cells hev
          match las, hlen with
          | [la], _ => exact ⟨la, rfl⟩
        simp only [close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk
        have hla : la.eval ρ1 = some word := by
          simp only [Lir.evalArgs_cons, Lir.evalArgs_nil] at hev
          cases he : la.eval ρ1 with
          | none => simp [he] at hev
          | some w0 =>
            simp only [he, Option.bind_eq_bind, Option.bind_some, Lir.option_pure,
              Option.some.injEq, List.cons.injEq, and_true] at hev
            subst hev; rfl
        obtain ⟨lb, hlb, hsize, htermL⟩ : ClosedAt function off st₁ (.ret [la]) :=
          closedAt_of held (Grows.refl _) extension (by simp [resolveTerm, pure, Except.pure])
        let after : Lir.Frame :=
          { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length, env := ρ1 }
        exact .inl ⟨c, after, word, m1, b1, sl1, li1, S1, hstar, by simpa using hslot,
          ⟨rfl, function, lb, la, targetLookup, hlb, hsize.symm, htermL, hla⟩, hstep⟩
    · exact .inr hfail
  · exact absurd (coerceCtl_some halloc hco hvs hfit) (by simp)

/-- **`CellsCursor.tail_step`**: a `tcall` terminator coerces its arguments to the callee's
parameter positions (big literals becoming static cells), then enters the callee. When the caller
and callee return alike (both raw or both tagged) it is a tail call; otherwise it calls the
callee and, once the callee returns, coerces the result to the caller's return position and
returns it. A result coerced from tagged to raw must fit the caller's return width (with its
natural representation `NatRep`); one coerced from raw 64 bits to tagged must be below `2^63`.
The only stop is heap exhaustion while coercing the arguments. -/
theorem CellsCursor.tail_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = []) {g : Nat} {as : List Fir.Arg} (hterm : block.term = .tcall g as)
    {alloc : Nat} {ok : Own.Body → Prop} (hlit : NatLitSpec lp alloc ok)
    (halloc : R.leafAlloc = some alloc)
    {W : WordDefs.WordDefs} {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env as = some vs)
    (hfit : ArgsFit R source.fn (R.paramWidths g 0) as vs)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists S)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost wds mem' bump' slots' lists' S',
      CellSlots addresses S' (R.paramWidths g 0) vs wds ∧
      SlowStep ok H addresses mem S H addresses mem' ext context base bump' limit regionBytes
        slots' lists' S' ∧
      ∀ {callee : Lir.Frame}, Lir.enter lp g wds = some callee →
        ((R.retWidth source.fn).isSome = (R.retWidth g).isSome ∧
          Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers }
            (cost + 1) { mem := mem', ctx := context, stack := callee :: callers }) ∨
        (∃ callerFrame : Lir.Frame,
          Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers }
            (cost + 1) { mem := mem', ctx := context, stack := callee :: callerFrame :: callers } ∧
          ∀ {addresses' : AddressMap} {S'' : StaticSet} {mem'' : Memory} {res : Own.RVal}
              {retW : Word} {afterCallee : Lir.Frame},
            RetAt lp afterCallee retW →
            CellSlot addresses' S'' (R.retWidth g) res retW →
            (∀ w, R.retWidth source.fn = some w → R.retWidth g = none →
              ∃ n, res = .lit (.nat n) ∧ n < w.size ∧ NatRep mem'' n retW) →
            (R.retWidth source.fn = none → R.retWidth g = some .w64 →
              ∀ n, res = .lit (.nat n) → n < 2 ^ 63) →
            ∃ finalFrame finalW,
              Sem.Star (Lir.semStep lp)
                { mem := mem'', ctx := context, stack := afterCallee :: callerFrame :: callers } 0
                { mem := mem'', ctx := context, stack := finalFrame :: callers } ∧
              RetAt lp finalFrame finalW ∧
              CellSlot addresses' S'' (R.retWidth source.fn) res finalW)) ∨
    FailsHeap lp { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, _, _, held, lowering, extension, labeled, opened, fresh,
    _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restCells_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [Rt.NatCells.termRaw] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hpure
  obtain ⟨-, hfin⟩ := hpure
  subst stMid
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := as) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have himm : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u :=
    fun y u h hu => env.imm y u (by rw [← himmT]; exact h) hu
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
        callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
  · obtain ⟨-, hl1, ho1⟩ := mono_coerceArgs_cells source.fn R (R.paramWidths g 0) as hco
      labeled opened
    have hgTail : Grows st₁ final := by
      split at hk
      · rw [close_run] at hk; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk; exact grows_close ho1 _
      · rw [close_run] at hk; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk; exact grows_close ho1 _
      · obtain ⟨t, sA, hA, hB⟩ := run_bind hk
        obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
        obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
        obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
        obtain ⟨u, sC, hC1, hC2⟩ := run_bind hB2
        obtain ⟨hgC, _, hoC⟩ := mono_untagWCells _ t hC1 hlB hoB
        rw [close_run] at hC2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hC2
        subst hC2
        exact ((hgA.trans hgB).trans hgC).trans (grows_close hoC _)
      · obtain ⟨t, sA, hA, hB⟩ := run_bind hk
        obtain ⟨hgA, hlA, hoA⟩ := Mono.freshReg' hA hl1 ho1
        obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
        obtain ⟨hgB, hlB, hoB⟩ := Mono.emit' _ hB1 hlA hoA
        obtain ⟨r, sC, hC1, hC2⟩ := run_bind hB2
        obtain ⟨hgC, hlC, hoC⟩ := Mono.freshReg' hC1 hlB hoB
        obtain ⟨_, sD, hD1, hD2⟩ := run_bind hC2
        obtain ⟨hgD, _, hoD⟩ := mono_deliverRaw r none _ (.v t) hD1 hlC hoC
        rw [close_run] at hD2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hD2
        subst hD2
        exact (((hgA.trans hgB).trans hgC).trans hgD).trans (grows_close hoD _)
    have hC1 : Ext chunk st₁ := hgTail.ext extension
    rcases coerceCtl_star (rest := callers) targetLookup held hlit halloc himm hco hC1 labeled
        opened hsup env.words env.raws hlive hvs hfit inv with
      ⟨c, ρl₁, m1, b1, sl1, li1, S1, wds, hstarCo, -, hlas, hslots, -, hstep⟩ | hfail
    · refine .inl ⟨c, wds, m1, b1, sl1, li1, S1, hslots, hstep, fun {callee} henter => ?_⟩
      cases hrf : R.retWidth source.fn with
      | none =>
        cases hrg : R.retWidth g with
        | none =>
          simp only [hrf, hrg, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨lb, hlb, hsize, htermL⟩ :=
            closedAt_of held (Grows.refl _) extension (t := .tail g las) rfl
          have hstep := Lir.step_tail (p := lp) (mem := m1) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length,
                     env := ρl₁ })
            targetLookup hlb hsize.symm htermL hlas henter
          exact .inl ⟨rfl, hstarCo.trans (Lir.star_of_step hstep)⟩
        | some wg =>
          simp only [hrf, hrg] at hk
          obtain ⟨t, sA, hA, hB⟩ := run_bind hk
          have hfrA : freshReg.run st₁ =
              .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
          rw [hfrA] at hA; simp only [Except.ok.injEq, Prod.mk.injEq] at hA
          obtain ⟨rfl, rfl⟩ := hA
          obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
          simp only [emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hB1
          subst hB1
          obtain ⟨r, sC, hC1, hC2⟩ := run_bind hB2
          let sCall : Lir.Stmt := .call [st₁.fresh] g las
          let stCall0 : St :=
            { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 1 }
          let stCall : St :=
            { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 2 }
          have hfrC : freshReg.run stCall0 = .ok (st₁.fresh + 1, stCall) := rfl
          change freshReg.run stCall0 = .ok (r, sC) at hC1
          rw [hfrC] at hC1; simp only [Except.ok.injEq, Prod.mk.injEq] at hC1
          obtain ⟨rfl, rfl⟩ := hC1
          obtain ⟨_, sD, hD1, hD2⟩ := run_bind hC2
          rw [close_run] at hD2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hD2
          subst hD2
          have hlC : Labels stCall := labels_acc [sCall] _ hl1
          have hoC : Open stCall := open_acc [sCall] _ ho1
          obtain ⟨hgD, -, hoD⟩ :=
            mono_deliverRaw (st₁.fresh + 1) none wg (.v st₁.fresh) hD1 hlC hoC
          have hCCall : Ext chunk stCall := (hgD.trans (grows_close hoD _)).ext extension
          have hCD : Ext chunk sD := (grows_close hoD _).ext extension
          obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
            holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 2) hCCall ho1
          have hpos : st₁.acc.length < output.body.size := by
            rw [← Array.length_toList, hstmts]; simp
          have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
            rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hcallStep := Lir.step_call (p := lp) (mem := m1) (ctx := context)
            (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length,
                     env := ρl₁ })
            targetLookup hblk hpos hstmt hlas henter
          let callerFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁, dsts := [st₁.fresh] }
          refine .inr ⟨callerFrame, hstarCo.trans (Lir.star_of_step hcallStep), ?_⟩
          intro addresses' S'' mem'' res retW afterCallee hretC hslotG _ hfit64
          obtain ⟨n, rfl, hlt, hto⟩ := RawValW.lit hslotG
          have hretStep := retAt_return_cells hretC (mem := mem'') (ctx := context)
            (caller := callerFrame) (rest := callers) (dst := st₁.fresh) rfl
          let postFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert st₁.fresh retW, dsts := [] }
          have hstPost : Lir.atState mem'' context source.fn (off + stCall.cur)
              stCall.acc.length (ρl₁.insert st₁.fresh retW) callers =
              { mem := mem'', ctx := context, stack := postFrame :: callers } := by
            simp [Lir.atState, stCall, postFrame]
          have htoNat : retW.toNat = n := by
            rw [hto, UInt64.toNat_ofNat',
              Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt (width_size_le_u64 wg))]
          rcases deliverRaw_run (addresses := addresses') (ρl := ρl₁.insert st₁.fresh retW)
              (mem := mem'') (ctx := context) (rest := callers)
              targetLookup held hD1 hCD hlC hoC (by simp) htoNat hlt
              (fun _ h => by cases h) with
            ⟨ρlD, wOut, hstarD, hρr, hslotOut, _⟩ | ⟨_, hsw, hge, _⟩
          · obtain ⟨lb, hlb, hsize, htermL⟩ : ClosedAt function off sD
                (.ret [.v (st₁.fresh + 1)]) :=
              closedAt_of held (Grows.refl _) extension
                (by simp [resolveTerm, pure, Except.pure])
            let finalFrame : Lir.Frame :=
              { fn := source.fn, label := off + sD.cur, pos := sD.acc.length, env := ρlD }
            refine ⟨finalFrame, wOut, ?_,
              ⟨rfl, function, lb, .v (st₁.fresh + 1), targetLookup, hlb, hsize.symm, htermL,
                hρr⟩, CellWord.of_valueWord hslotOut⟩
            have h1 := Lir.star_of_step hretStep
            rw [← hstPost] at h1
            exact h1.trans hstarD
          · subst hsw
            exact absurd (hfit64 rfl rfl n rfl) (Nat.not_lt.mpr hge)
      | some wf =>
        cases hrg : R.retWidth g with
        | some wg =>
          simp only [hrf, hrg, close_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hk
          subst hk
          obtain ⟨lb, hlb, hsize, htermL⟩ :=
            closedAt_of held (Grows.refl _) extension (t := .tail g las) rfl
          have hstep := Lir.step_tail (p := lp) (mem := m1) (ctx := context) (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length,
                     env := ρl₁ })
            targetLookup hlb hsize.symm htermL hlas henter
          exact .inl ⟨rfl, hstarCo.trans (Lir.star_of_step hstep)⟩
        | none =>
          simp only [hrf, hrg] at hk
          obtain ⟨t, sA, hA, hB⟩ := run_bind hk
          have hfrA : freshReg.run st₁ =
              .ok (st₁.fresh, { st₁ with fresh := st₁.fresh + 1 }) := rfl
          rw [hfrA] at hA; simp only [Except.ok.injEq, Prod.mk.injEq] at hA
          obtain ⟨rfl, rfl⟩ := hA
          obtain ⟨_, sB, hB1, hB2⟩ := run_bind hB
          simp only [emit_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hB1
          subst hB1
          obtain ⟨u, sC, hC1, hC2⟩ := run_bind hB2
          let sCall : Lir.Stmt := .call [st₁.fresh] g las
          let stCall : St :=
            { st₁ with acc := [sCall].reverse ++ st₁.acc, fresh := st₁.fresh + 1 }
          change (Rt.NatCells.untagW wf st₁.fresh (coldBlock (.fail .natOverflow))).run stCall =
            .ok (u, sC) at hC1
          rw [close_run] at hC2; simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hC2
          subst hC2
          have hlC : Labels stCall := labels_acc [sCall] _ hl1
          have hoC : Open stCall := open_acc [sCall] _ ho1
          obtain ⟨hgU, -, hoU⟩ := mono_untagWCells wf st₁.fresh hC1 hlC hoC
          have hCU : Ext chunk sC := (grows_close hoU _).ext extension
          have hCCall : Ext chunk stCall := (hgU.trans (grows_close hoU _)).ext extension
          obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
            holds_open held [Lir.Stmt.call [st₁.fresh] g las] (st₁.fresh + 1) hCCall ho1
          have hpos : st₁.acc.length < output.body.size := by
            rw [← Array.length_toList, hstmts]; simp
          have hstmt : output.body[st₁.acc.length] = .call [st₁.fresh] g las := by
            rw [← Array.getElem_toList (h := hpos)]; simp only [hstmts]
            rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
          have hcallStep := Lir.step_call (p := lp) (mem := m1) (ctx := context)
            (rest := callers)
            (fr := { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length,
                     env := ρl₁ })
            targetLookup hblk hpos hstmt hlas henter
          let callerFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁, dsts := [st₁.fresh] }
          refine .inr ⟨callerFrame, hstarCo.trans (Lir.star_of_step hcallStep), ?_⟩
          intro addresses' S'' mem'' res retW afterCallee hretC _ hfitR _
          obtain ⟨n, rfl, hlt, hrep⟩ := hfitR wf rfl rfl
          have hretStep := retAt_return_cells hretC (mem := mem'') (ctx := context)
            (caller := callerFrame) (rest := callers) (dst := st₁.fresh) rfl
          let postFrame : Lir.Frame :=
            { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
              env := ρl₁.insert st₁.fresh retW, dsts := [] }
          have hstPost : Lir.atState mem'' context source.fn (off + stCall.cur)
              stCall.acc.length (ρl₁.insert st₁.fresh retW) callers =
              { mem := mem'', ctx := context, stack := postFrame :: callers } := by
            simp [Lir.atState, stCall, postFrame]
          have ht : (ρl₁.insert st₁.fresh retW)[st₁.fresh]? = some retW :=
            Lir.env_insert_self ..
          obtain ⟨ρlU, w', hstarU, -, hu, hutoNat, -⟩ :
              ∃ ρl' w',
                Sem.Star (Lir.semStep lp)
                  (Lir.atState mem'' context source.fn (off + stCall.cur) stCall.acc.length
                    (ρl₁.insert st₁.fresh retW) callers) 0
                  (Lir.atState mem'' context source.fn (off + sC.cur) sC.acc.length ρl'
                    callers) ∧
                (∀ y, y < stCall.fresh → ρl'[y]? = (ρl₁.insert st₁.fresh retW)[y]?) ∧
                u.eval ρl' = some w' ∧ w'.toNat = n ∧ ArgReads sC.fresh u := by
            by_cases hw : wf = .w64
            · subst hw
              exact (untagW_w64_star targetLookup held hC1 hCU hlC (Nat.lt_succ_self _) ht
                hrep).1 (Nat.lt_of_lt_of_le hlt (width_size_le_u64 _))
            · exact untagW_narrow_star targetLookup held hw hC1 hCU hoC ht hrep hlt
          obtain ⟨lb, hlb, hsize, htermL⟩ : ClosedAt function off sC (.ret [u]) :=
            closedAt_of held (Grows.refl _) extension (by simp [resolveTerm, pure, Except.pure])
          refine ⟨{ fn := source.fn, label := off + sC.cur, pos := sC.acc.length, env := ρlU },
            w', ?_, ⟨rfl, function, lb, u, targetLookup, hlb, hsize.symm, htermL, hu⟩,
            RawValW.of_toNat hutoNat hlt⟩
          have h1 := Lir.star_of_step hretStep
          rw [← hstPost] at h1
          exact h1.trans hstarU
    · exact .inr hfail
  · exact absurd (coerceCtl_some halloc hco hvs hfit) (by simp)

end IxCC.Cfg.Rc.Proof.Array.Cells
