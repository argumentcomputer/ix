import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Physical.Bridge.FusedOperands
import IxCC.Rt.Proof.StepTerm

/-! # Jumps, edges and traps of the cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

The control transfers of `Rt.NatCells.termRaw` that stay in the function, and the edges of
`Rt.NatCells.edgeRaw` that switches take:

* `coercedJump_star`: the code `withCoercedArgs … (close (.jump ⟨.blk t, las⟩))`, the body of
  a `jump` terminator and of an edge trampoline, reaches the head of the target block with its
  parameters bound (`CellsCursor`, `CellWords`, `RawWordsW`), or stops with heap exhaustion;
* `CellsCursor.jump_step`: a `jump` terminator, ending in `CellsEnvRel` of the target block;
* `edgeCells_star`: an edge lowered by `edgeRaw`, direct or through a trampoline, from the point a
  branch takes it;
* `CellsCursor.trap`: a `trap` terminator traps.

The heap is unchanged throughout (`SlowStep … H … H …`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Binding block parameters -/

theorem CellWords.ctlBind {addresses : AddressMap} {D : Nat → Prop} {bound : Nat}
    {source : Own.Env} {target : Lir.Env} (related : CellWords addresses D bound source target)
    {x : Nat} {value : Own.RVal} {actual : Word} (real : x < bound)
    (represented : CellWord addresses value actual) :
    CellWords addresses D bound (source.insert x value) (target.insert x actual) := by
  constructor
  · intro y v lookup
    rw [Src.NatMap.get?_insert] at lookup
    split at lookup
    · omega
    · exact related.dom lookup
  · intro y v lookup live
    by_cases equal : y = x
    · subst y
      rw [Src.NatMap.get?_insert_self] at lookup
      cases lookup
      exact ⟨actual, represented, Lir.env_insert_self ..⟩
    · rw [Src.NatMap.get?_insert_ne _ _ equal] at lookup
      obtain ⟨w, hw, hreg⟩ := related.word lookup live
      exact ⟨w, hw, by rw [Lir.env_insert_ne _ _ (Ne.symm equal)]; exact hreg⟩

theorem CellWords.ctlBindOmitted {addresses : AddressMap} {D : Nat → Prop}
    {bound : Nat} {source : Own.Env} {target : Lir.Env}
    (related : CellWords addresses D bound source target) {x : Nat} (real : x < bound)
    (omitted : D x) (value : Own.RVal) (word : Word) :
    CellWords addresses D bound (source.insert x value) (target.insert x word) := by
  constructor
  · intro y v lookup
    rw [Src.NatMap.get?_insert] at lookup
    split at lookup
    · omega
    · exact related.dom lookup
  · intro y v lookup live
    by_cases equal : y = x
    · subst y
      exact False.elim (live omitted)
    · rw [Src.NatMap.get?_insert_ne _ _ equal] at lookup
      obtain ⟨w, hw, hreg⟩ := related.word lookup live
      exact ⟨w, hw, by rw [Lir.env_insert_ne _ _ (Ne.symm equal)]; exact hreg⟩

/-- **Binding parameters at their width-indexed positions** keeps `CellWords` and `RawWordsW`. -/
theorem cellSlots_bindParams {addresses : AddressMap}
    {W : Nat → Option Src.Width} {Fp : Nat → Prop} {bound : Nat} :
    ∀ {params : List Nat} {values : List Own.RVal} {words : List Word}
      {source : Own.Env} {target : Lir.Env},
      CellWords addresses (OmitW W Fp) bound source target →
      RawWordsW W source target →
      CellSlots addresses (params.map W) values words →
      params.length = values.length → (∀ x ∈ params, x < bound) →
      ∃ after, Lir.bindParams target params words = some after ∧
        CellWords addresses (OmitW W Fp) bound (Own.bindAll source params values) after ∧
        RawWordsW W (Own.bindAll source params values) after
  | [], [], [], _, _, related, raws, _, _, _ => ⟨_, rfl, related, raws⟩
  | x :: params, value :: values, word :: words, source, target, related, raws, .cons hv tail,
      length, real => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at length
    have hx : x < bound := real x (by simp)
    simp only [List.map_cons, List.headD_cons] at hv
    have same : ∀ y, y < bound → y ≠ x → (target.insert x word)[y]? = target[y]? :=
      fun y _ ne => Lir.env_insert_ne _ _ (Ne.symm ne)
    have step : CellWords addresses (OmitW W Fp) bound (source.insert x value)
        (target.insert x word) ∧ RawWordsW W (source.insert x value) (target.insert x word) := by
      cases hw : W x with
      | none =>
        rw [hw] at hv
        exact ⟨related.ctlBind hx hv, raws.insert_tagged related.dom hw value same⟩
      | some sw =>
        rw [hw] at hv
        exact ⟨related.ctlBindOmitted hx (omitW_of_raw hw) value word,
          raws.insert_raw_of related.dom hw hv (Lir.env_insert_self ..) same⟩
    obtain ⟨after, binding, words', raws'⟩ := cellSlots_bindParams step.1 step.2
      (by simpa using tail) length (fun y member => real y (by simp [member]))
    exact ⟨after, binding, words', raws'⟩
  | [], _ :: _, _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, [], _, _, _, _, _, _, length, _ => by simp at length
  | _ :: _, _ :: _, [], _, _, _, _, hrel, _, _ => by cases hrel

/-! ## Layout facts -/

private theorem bindParams_get_notin :
    ∀ {ρ ρ' : Lir.Env} {ps : List VReg} {ws : List Word} {y : VReg},
      y ∉ ps → Lir.bindParams ρ ps ws = some ρ' → ρ'[y]? = ρ[y]?
  | _, _, [], [], _, _, h => by simp only [Lir.bindParams, Option.some.injEq] at h; subst h; rfl
  | _, _, _ :: _, [], _, _, h => by simp [Lir.bindParams] at h
  | _, _, [], _ :: _, _, _, h => by simp [Lir.bindParams] at h
  | _, _, p :: ps, _ :: _, y, hnm, h => by
    simp only [Lir.bindParams] at h
    have hne : y ≠ p := fun heq => hnm (by simp [heq])
    have hnm' : y ∉ ps := fun hm => hnm (by simp [hm])
    rw [bindParams_get_notin hnm' h, Lir.env_insert_ne _ _ (Ne.symm hne)]

private theorem bindParams_get_of_nodup :
    ∀ {ρ ρ' : Lir.Env} {ps : List VReg} {ws : List Word},
      ps.Nodup → Lir.bindParams ρ ps ws = some ρ' →
      ∀ {i : Nat} {p : VReg} {w : Word},
        ps[i]? = some p → ws[i]? = some w → ρ'[p]? = some w
  | _, _, [], [], _, _, _, _, _, hp, _ => by simp at hp
  | _, _, _ :: _, [], _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | _, _, [], _ :: _, _, hb, _, _, _, _, _ => by simp [Lir.bindParams] at hb
  | _, _, p0 :: ps, w0 :: ws, hnd, hb, i, p, w, hp, hw => by
    simp only [Lir.bindParams] at hb
    obtain ⟨hnm, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hw
      subst hp hw
      rw [bindParams_get_notin hnm hb, Lir.env_insert_self]
    | succ i => exact bindParams_get_of_nodup hnd' hb hp hw

/-- A block with an incoming edge is not merged into the function's entry. -/
theorem mergedOf_false_of_edge {fd : Cfg.Fun} {i : Nat} {b : Cfg.Block} {e : Cfg.Edge}
    (hb : fd.blocks[i]? = some b) (he : e ∈ b.term.edges) (h0 : e.target = 0) :
    mergedOf fd = false := by
  unfold mergedOf
  have hany : (fd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = true :=
    List.any_eq_true.mpr ⟨b, List.mem_of_getElem? hb, List.any_eq_true.mpr ⟨e, he, by simp [h0]⟩⟩
  simp [hany]

/-- What remains of a block's cell lowering when its body is done and its terminator is not a
switch: the terminator's lowering. -/
theorem restCells_nil_nonSwitch {f : Fir.FunId} {R : Rt.NatCells.CellTables} {uses : NatMap Nat}
    {src : Nat} {b : Cfg.Block} {st stF : St}
    (h : (restActCells f R uses src b []).run st = .ok ((), stF))
    (hnotSwitch : ∀ x alts d, b.term ≠ .switch x alts d) :
    (Rt.NatCells.termRaw f R src b.term).run st = .ok ((), stF) := by
  have hnf : fusable R.base uses b = none := by
    cases hf : fusable R.base uses b with
    | none => rfl
    | some p =>
      obtain ⟨init, c, a, a'⟩ := p
      obtain ⟨_, _, alts, d, _, _, hterm, _, _⟩ := fusable_some hf
      exact absurd hterm (hnotSwitch _ alts d)
  unfold restActCells at h
  simp only [hnf, Rt.NatCells.instrsRaw, StateT.run, bind, StateT.bind, pure, StateT.pure,
    Except.bind, Except.pure, ↓reduceIte] at h
  exact h

/-! ## The coerced jump -/

/-- **A coerced jump to a block**: from an open position `stT`, the code
`withCoercedArgs … (close (.jump ⟨.blk t, las⟩))` coerces the edge's arguments and
jumps to the head of `t` with its parameters bound, paying at least
the edge's back bit; or it stops with heap exhaustion. -/
theorem coercedJump_star {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {fn : Nat} {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat} {off : Nat}
    {C : List PBlock} {src : Nat} {e : Cfg.Edge} {tb : Cfg.Block}
    (sourceLookup : P.fun? fn = some fd) (targetLookup : lp.funcs[fn]? = some function)
    (layout : LoweredCells R fn fd function starts) (held : Holds fn function off starts C)
    (start : ∃ eoff, starts.get? src = some eoff ∧ eoff ≤ off)
    (hback : e.back = decide (e.target ≤ src))
    (hentry : e.target = 0 → mergedOf fd = false)
    (targetBlockLookup : fd.blocks[e.target]? = some tb)
    {ok : Own.Body → Prop}
    {stT stE : St} {b : Bool}
    (hwca : (Rt.NatCells.withCoercedArgs fn R (R.paramWidths fn e.target) e.args
      fun las => close (.jump ⟨.blk e.target, las⟩)).run stT = .ok (b, stE))
    (hC : Ext C stE) (hl : Labels stT) (ho : Open stT) {bound : Nat}
    (hboundSup : bound ≤ supOf fd) (hsup : bound ≤ stT.fresh)
    {addresses : AddressMap} {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses (OmitW (R.varWidth fn) (Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth fn) ρ ρl)
    (hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a)
    (himm : ∀ y u, R.immVar fn y = true → ρ.get? y = some u → ImmVal u)
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ e.args = some vs)
    (hfit : ArgsFit R fn (R.paramWidths fn e.target) e.args vs)
    (hpw : R.paramWidths fn e.target = (tb.params.map Prod.fst).map (R.varWidth fn))
    (hlen : tb.params.length = vs.length) (hps : ∀ p ∈ tb.params, p.1 < bound)
    (hloopGuard : e.target = 0 → LoopGuardAt fd function tb starts →
      ∀ (pfx : Nat) (wds : List Word),
        CellSlots addresses ((tb.params.map Prod.fst).map (R.varWidth fn)) vs wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word} {rest : List Lir.Frame}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists) :
    (∃ c ot env' mem' bump' slots' lists',
      e.back.toNat ≤ c ∧
      Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + stT.cur) stT.acc.length ρl rest) c
        (Lir.atState mem' ctx fn ot 0 env' rest) ∧
      (∀ env : Own.Env, CellsCursor R P lp { fn, blk := e.target, rest := tb.body, env }
        { fn, label := ot, pos := 0, env := env' }) ∧
      CellWords addresses (OmitW (R.varWidth fn) (Fused R.base fd)) bound
        (Own.bindAll ρ (tb.params.map Prod.fst) vs) env' ∧
      RawWordsW (R.varWidth fn) (Own.bindAll ρ (tb.params.map Prod.fst) vs) env' ∧
      SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists') ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + stT.cur) stT.acc.length ρl rest) := by
  obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
  rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
  · rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    obtain ⟨-, -, ho1⟩ := mono_coerceArgs_cells fn R _ e.args hco hl ho
    have hC1 : Ext C st₁ := (grows_close ho1 _).ext hC
    rcases coerceCtl_star (rest := rest) targetLookup held himm hco hC1 hl ho hsup
        words raws hlive hvs hfit inv with
      ⟨c, ρ1, m1, b1, sl1, li1, wds, hstar, hkeep, hev, hslots, -, hstep⟩ | hfail
    · have words1 := words.agree fun y hy => hkeep y (Nat.lt_of_lt_of_le hy hsup)
      have raws1 : RawWordsW (R.varWidth fn) ρ ρ1 :=
        raws.agree fun lookup _ => hkeep _ (Nat.lt_of_lt_of_le (words.dom lookup) hsup)
      rw [hpw] at hslots
      have hclosed : ClosedAt function off st₁ (.jump ⟨ot, las⟩) :=
        closedAt_of held (Grows.refl _) hC
          (by simp [resolveTerm, resolveEdge, resolveTgt, hot, bind, Except.bind, pure,
            Except.pure])
      obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
      rcases layout.head targetBlockLookup hot with ⟨tlb, htb, htp⟩ | ⟨h0, hot1, hlg, tlb3, htb3, htp3⟩
      · have hnoLoop : e.target = 0 → ¬ LoopGuardAt fd function tb starts := by
          intro h0 hlg
          have h01 : ot = 1 := by
            have h1 := hlg.2.1
            rw [h0] at hot
            rw [hot] at h1
            exact Option.some.inj h1
          subst h01
          exact not_loopGuardAt_of_head1 (h0 ▸ targetBlockLookup) htb (h0 ▸ htp) hlg
        have hparamsEq : tlb.params = tb.params.map Prod.fst := by
          rw [htp]
          unfold headParams
          by_cases h0 : e.target = 0
          · simp [hentry h0]
          · simp [h0]
        obtain ⟨ρt, hbind, wordsT, rawsT⟩ :=
          cellSlots_bindParams words1 raws1 hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        have hjmp := Lir.jump_at (p := lp) (mem := m1) (ctx := ctx) (rest := rest)
          targetLookup hlb hsize.symm htermL hev htb (hparamsEq ▸ hbind)
        refine .inl ⟨c + (decide (ot ≤ off + st₁.cur)).toNat, ot, ρt, m1, b1, sl1, li1,
          ?_, hstar.trans (Lir.star_of_step hjmp),
          fun env => CellsCursor.head sourceLookup targetLookup layout targetBlockLookup hot hnoLoop
            env ρt,
          wordsT, rawsT, hstep⟩
        cases hb : e.back with
        | false => simp
        | true =>
          rw [hb] at hback
          have hle : e.target ≤ src := of_decide_eq_true hback.symm
          obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
          have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
          rw [decide_eq_true (by omega)]
          simp
      · have ⟨hmerged, _, _, _, _, _, pfx, gp, ga, gb, hgpNd, hgpSup, _, hgpLen, hgpPfx,
            hga, hgb, hblk1⟩ := hlg
        subst hot1
        have hlenW : wds.length = pfx + 2 := by
          have := hslots.length_eq
          omega
        obtain ⟨wa, wb, hwa, hwb, hne⟩ := hloopGuard h0 hlg pfx wds hslots hlenW
        obtain ⟨ρg, hbindG⟩ := bindParams_some ρ1 (ps := gp) (ws := wds) (by omega)
        have hkeepG : ∀ y < bound, ρg[y]? = ρ1[y]? := fun y hy =>
          bindParams_get_notin (fun hmem => by
            have := hgpSup y hmem
            omega) hbindG
        have wordsG := words1.agree hkeepG
        have rawsG : RawWordsW (R.varWidth fn) ρ ρg :=
          raws1.agree fun lookup _ => hkeepG _ (words1.dom lookup)
        obtain ⟨ρt, hbindT, wordsT, rawsT⟩ :=
          cellSlots_bindParams wordsG rawsG hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        have hjmp := Lir.jump_at (p := lp) (mem := m1) (ctx := ctx) (rest := rest)
          targetLookup hlb hsize.symm htermL hev hblk1 hbindG
        have hgaEnv : ρg[ga]? = some wa := bindParams_get_of_nodup hgpNd hbindG hga hwa
        have hgbEnv : ρg[gb]? = some wb := bindParams_get_of_nodup hgpNd hbindG hgb hwb
        have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
          simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
        have hparams3 : tlb3.params = tb.params.map Prod.fst := by
          rw [htp3]; simp [headParams, hmerged]
        have hbr := Lir.br_at (p := lp) (mem := m1) (ctx := ctx) (rest := rest)
          (fn := fn) (L := 1) (pos := 0) (ρ := ρg) (c := .eq) (w := .w64)
          (a := .v ga) (b := .v gb) (t := ⟨2, []⟩) (f := ⟨3, gp.map .v⟩) (e := ⟨3, gp.map .v⟩)
          (va := wa) (vb := wb) (vals := wds) (ρ' := ρt)
          targetLookup hblk1 rfl rfl (by simp [Lir.Arg.eval, hgaEnv]) (by simp [Lir.Arg.eval, hgbEnv])
          (by simp [hcond]) (evalArgs_bindParams hgpNd hbindG) htb3 (hparams3 ▸ hbindT)
        have hfwd : decide (3 ≤ 1) = false := rfl
        rw [hfwd] at hbr
        have hstar13 : Sem.Star (Lir.semStep lp) (Lir.atState m1 ctx fn 1 0 ρg rest) 0
            (Lir.atState m1 ctx fn 3 0 ρt rest) := by
          simpa using Lir.star_of_step hbr
        have htot := hstar.trans ((Lir.star_of_step hjmp).trans hstar13)
        refine .inl ⟨c + ((decide (1 ≤ off + st₁.cur)).toNat + 0), 3, ρt, m1, b1, sl1, li1,
          ?_, htot,
          fun env => by
            rw [h0]
            exact CellsCursor.head_loop sourceLookup targetLookup layout (h0 ▸ targetBlockLookup) hlg env ρt,
          wordsT, rawsT, hstep⟩
        cases hb : e.back with
        | false => simp
        | true =>
          rw [hb] at hback
          have hle : e.target ≤ src := of_decide_eq_true hback.symm
          obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
          have hotLe : 1 ≤ eoff := layout.mono hot hsrcStart hle
          rw [decide_eq_true (by omega)]
          simp
    · exact .inr hfail
  · exact absurd (coerceCtl_some hco hvs hfit) (by simp)

/-! ## Terminators -/

/-- **`CellsCursor.trap`**: a `trap` terminator traps. -/
theorem CellsCursor.trap {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = []) (hterm : block.term = .trap)
    (running : target.dsts = []) (mem : Memory) (context : Word) (callers : List Lir.Frame) :
    Lir.step lp { mem, ctx := context, stack := target :: callers } = .trap := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, _, _, held, lowering, extension, _, _, _, _, fn, label,
    pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [empty] at lowering
  have htermRun := restCells_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [Rt.NatCells.termRaw, close_run, Except.ok.injEq, Prod.mk.injEq,
    true_and] at htermRun
  subst htermRun
  obtain ⟨lb, hlb, hsize, htermL⟩ := closedAt_of held (Grows.refl _) extension (t := .trap) rfl
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
        callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  exact Lir.trap_at targetLookup hlb hsize.symm htermL

/-- **`CellsCursor.jump_step`**: a `jump` terminator coerces its arguments to the target block's
parameter positions and enters the target block, paying at
least the edge's back bit, with the register relation of the target block's frame; or it stops
with heap exhaustion. The source-side facts of the new frame (`imm'`, `wl'`) are the model's. -/
theorem CellsCursor.jump_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun} {block targetBlock : Cfg.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = []) {e : Cfg.Edge} (hterm : block.term = .jump e)
    (targetBlockLookup : fd.blocks[e.target]? = some targetBlock)
    {ok : Own.Body → Prop}
    {W : WordDefs.WordDefs} {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env e.args = some vs)
    (hfit : ArgsFit R source.fn (R.paramWidths source.fn e.target) e.args vs)
    (hpw : R.paramWidths source.fn e.target =
      (targetBlock.params.map Prod.fst).map (R.varWidth source.fn))
    (hlen : targetBlock.params.length = vs.length)
    (hps : ∀ p ∈ targetBlock.params, p.1 < bound)
    (imm' : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId)
      (Own.bindAll source.env (targetBlock.params.map Prod.fst) vs))
    (wl' : NatCells.WordLits.FrameWL W
      { fn := source.fn, blk := e.target, rest := targetBlock.body,
        env := Own.bindAll source.env (targetBlock.params.map Prod.fst) vs })
    (hloopGuard : ∀ function starts,
      lp.funcs[source.fn]? = some function →
      LoweredCells R source.fn fd function starts →
      e.target = 0 → LoopGuardAt fd function targetBlock starts →
      ∀ (pfx : Nat) (wds : List Word),
        CellSlots addresses ((targetBlock.params.map Prod.fst).map (R.varWidth source.fn)) vs wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost offset env' mem' bump' slots' lists',
      e.back.toNat ≤ cost ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        (Lir.atState mem' context source.fn offset 0 env' callers) ∧
      CellsCursor R P lp
        { fn := source.fn, blk := e.target, rest := targetBlock.body,
          env := Own.bindAll source.env (targetBlock.params.map Prod.fst) vs }
        { fn := source.fn, label := offset, pos := 0, env := env' } ∧
      CellsEnvRel R W fd addresses bound
        { fn := source.fn, blk := e.target, rest := targetBlock.body,
          env := Own.bindAll source.env (targetBlock.params.map Prod.fst) vs } env' ∧
      SlowStep ok H addresses mem H addresses mem' ext context base bump' limit regionBytes
        slots' lists') ∨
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
  have hedge : e ∈ block.term.edges := by rw [hterm]; simp [Cfg.Term.edges]
  have hback : e.back = decide (e.target ≤ source.blk) := layout.edges blockLookup hedge
  have hbeq : (e.back == decide (e.target ≤ source.blk)) = true := by simp [hback]
  simp only [hbeq, ↓reduceIte] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hpure
  obtain ⟨-, rfl⟩ := hpure
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := e.args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have himm : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u :=
    fun y u h hu => env.imm y u (by rw [← himmT]; exact h) hu
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
        callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rcases coercedJump_star (rest := callers) lookup targetLookup layout held start hback
      (mergedOf_false_of_edge blockLookup hedge) targetBlockLookup hwca extension
      labeled opened supply hsup env.words env.raws hlive himm hvs hfit hpw hlen hps
      (hloopGuard function starts targetLookup layout) inv with
    ⟨c, ot, env', m', b', sl', li', hcost, hstar, hcur, hwords, hraws, hstep⟩ | hfail
  · exact .inl ⟨c, ot, env', m', b', sl', li', hcost, hstar, hcur _,
      ⟨hwords, hraws, imm', wl'⟩, hstep⟩
  · exact .inr hfail

/-- **Coercing and jumping into the loop-header guard (Block `1`)** on a self-tail backedge
(`e.target = 0`) of a loop-guarded `PtrEq` function: runs `coerceCtl_star` and jumps into Block `1`
binding `b1.params ↦ wds` while paying at least 1 backedge step, or stops with heap exhaustion. -/
theorem CellsCursor.jump_to_loop_guard {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} {block targetBlock : Cfg.Block} {fnLir : Lir.Func} {b1 : Lir.Block}
    (lookup : P.fun? source.fn = some fd) (blockLookup : fd.blocks[source.blk]? = some block)
    (targetBlockLookup : fd.blocks[0]? = some targetBlock)
    (fnLookup : lp.funcs[source.fn]? = some fnLir)
    (hblk0 : fnLir.blocks[0]? = some { term := .jump ⟨1, fnLir.params.map .v⟩ })
    (hblk1 : fnLir.blocks[1]? = some b1)
    (cursor : CellsCursor R P lp source target)
    (empty : source.rest = []) {e : Cfg.Edge} (hterm : block.term = .jump e)
    (he0 : e.target = 0) (hb1len : b1.params.length = targetBlock.params.length)
    {ok : Own.Body → Prop} {W : WordDefs.WordDefs} {addresses : AddressMap} {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd R.wrapSizeId).contains y)
    (supply : bound ≤ supOf fd)
    {vs : List Own.RVal} (hvs : Own.evalArgs source.env e.args = some vs)
    (hfit : ArgsFit R source.fn (R.paramWidths source.fn 0) e.args vs)
    (hlen : targetBlock.params.length = vs.length)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {context base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext context base bump limit regionBytes slots lists)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ cost wds ρ1 ρg mem' bump' slots' lists',
      1 ≤ cost ∧
      CellSlots addresses (R.paramWidths source.fn 0) vs wds ∧
      Lir.bindParams ρ1 b1.params wds = some ρg ∧
      Sem.Star (Lir.semStep lp) { mem, ctx := context, stack := target :: callers } cost
        { mem := mem', ctx := context,
          stack := { fn := source.fn, label := 1, pos := 0, env := ρg } :: callers } ∧
      SlowStep ok H addresses mem H addresses mem' ext context base bump' limit regionBytes
        slots' lists') ∨
    FailsHeap lp { mem, ctx := context, stack := target :: callers } := by
  obtain ⟨otherFd, otherBlock, function, starts, off, chunk, state, final, sourceLookup,
    otherBlockLookup, targetLookup, layout, start, held, lowering, extension, labeled, opened,
    fresh, _, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [blockLookup] at otherBlockLookup; cases otherBlockLookup
  rw [fnLookup] at targetLookup; cases targetLookup
  rw [empty] at lowering
  have htermRun := restCells_nil_nonSwitch lowering (by rw [hterm]; intro _ _ _ h; cases h)
  rw [hterm] at htermRun
  simp only [Rt.NatCells.termRaw] at htermRun
  have hedge : e ∈ block.term.edges := by rw [hterm]; simp [Cfg.Term.edges]
  have hback : e.back = decide (e.target ≤ source.blk) := layout.edges blockLookup hedge
  have hbeq : (e.back == decide (e.target ≤ source.blk)) = true := by simp [hback]
  simp only [hbeq, ↓reduceIte] at htermRun
  obtain ⟨_, stMid, hwca, hpure⟩ := run_bind htermRun
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
    Prod.mk.injEq] at hpure
  obtain ⟨-, rfl⟩ := hpure
  have hmf : mergedOf fd = false := mergedOf_false_of_edge blockLookup hedge he0
  have hstart0 : starts.get? 0 = some 1 := by
    obtain ⟨o0, ho0, h1 | h2 | ⟨_, _, hbr, _⟩ | h5⟩ := layout.entry targetBlockLookup
    · rw [hmf] at h1; cases h1.1
    · have hj0 := h2.2.1
      rw [hblk0, Option.some.injEq] at hj0
      have ht := congrArg Lir.Block.term hj0
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      rw [ht.1]; exact ho0
    · rw [hblk0] at hbr; cases hbr
    · exact h5.2.1
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a := fun a ha =>
    fused_term_live blockLookup (args := e.args) (fun y hy => by
      simp only [otherUses, List.mem_append]; right
      rw [hterm]; simpa [Cfg.Check.termVars] using argVars_of_mem hy) a ha
  have himm : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u :=
    fun y u h hu => env.imm y u (by rw [← himmT]; exact h) hu
  have hstEq : ({ mem, ctx := context, stack := target :: callers } : Lir.State) =
      Lir.atState mem context source.fn (off + state.cur) state.acc.length target.env
        callers := by
    cases target; simp_all [Lir.atState]
  rw [hstEq]
  rw [he0] at hwca
  rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
  · rw [close_run] at hk
    simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
    subst hk
    obtain ⟨-, -, ho1⟩ := mono_coerceArgs_cells source.fn R _ e.args hco labeled opened
    have hC1 : Ext chunk st₁ := (grows_close ho1 _).ext extension
    rcases coerceCtl_star (rest := callers) fnLookup held himm hco hC1 labeled opened hsup
        env.words env.raws hlive hvs hfit inv with
      ⟨c, ρ1, m1, b1', sl1, li1, wds, hstar, _, hev, hslots, -, hstep⟩ | hfail
    · obtain ⟨ρg, hbindG⟩ := bindParams_some ρ1 (ps := b1.params) (ws := wds)
        (by rw [hb1len, hlen, hslots.length_eq])
      have hclosed : ClosedAt fnLir off st₁ (.jump ⟨1, las⟩) :=
        closedAt_of held (Grows.refl _) extension
          (by simp [resolveTerm, resolveEdge, resolveTgt, hstart0, bind, Except.bind, pure,
            Except.pure])
      obtain ⟨lb, hlb, hsize, htermL⟩ := hclosed
      have hjmp := Lir.jump_at (p := lp) (mem := m1) (ctx := context) (rest := callers)
        fnLookup hlb hsize.symm htermL hev hblk1 hbindG
      obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
      have h1le : 1 ≤ eoff := layout.mono hstart0 hsrcStart (Nat.zero_le _)
      have hback1 : decide (1 ≤ off + st₁.cur) = true := decide_eq_true (by omega)
      rw [hback1] at hjmp
      refine .inl ⟨c + 1, wds, ρ1, ρg, m1, b1', sl1, li1, by omega, hslots, hbindG, ?_, hstep⟩
      simpa [Lir.atState] using hstar.trans (Lir.star_of_step hjmp)
    · exact .inr hfail
  · exact absurd (coerceCtl_some hco hvs hfit) (by simp)

/-! ## Edges -/

/-- **Operands of a direct edge**: when no argument crosses raw ↔ tagged and no tagged position
receives a big literal, `Lower.operandsAt` gives every operand, each evaluating to its value's word
at its position. -/
theorem directCells_slots {addresses : AddressMap} {R : Rt.NatCells.CellTables}
    {f : Fir.FunId} {Fp : Nat → Prop} {bound : Nat} {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses (OmitW (R.varWidth f) Fp) bound ρ ρl)
    (raws : RawWordsW (R.varWidth f) ρ ρl) :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} {o : Option (List Lir.Arg)},
      LowerRaw.edgeNeedsCoerce R.toRawTables f ws as = false →
      Rt.NatCells.bigLitTagged ws as = false →
      Lower.operandsAt f (ws.map Option.isSome) as = .ok o →
      (∀ a ∈ as, LiveArg Fp a) →
      ∀ {vs : List Own.RVal}, Own.evalArgs ρ as = some vs → ArgsFit R f ws as vs →
      ∃ las wds, o = some las ∧ Lir.evalArgs ρl las = some wds ∧
        CellSlots addresses ws vs wds ∧ ∀ la ∈ las, ArgReads bound la
  | ws, [], o, _, _, hop, _, vs, heval, _ => by
    simp only [Lower.operandsAt, pure, Except.pure, Except.ok.injEq] at hop
    subst hop
    simp only [Own.evalArgs, Option.some.injEq] at heval
    subst heval
    exact ⟨[], [], rfl, rfl, .nil ws, by simp⟩
  | ws, a :: as, o, hnc, hbig, hop, hlive, vs, heval, hfit => by
    simp only [LowerRaw.edgeNeedsCoerce, Bool.or_eq_false_iff] at hnc
    simp only [Rt.NatCells.bigLitTagged, Bool.or_eq_false_iff] at hbig
    rw [Lower.operandsAt.eq_2] at hop
    have hhead : (ws.map Option.isSome).headD false = (ws.headD none).isSome := by
      cases ws <;> rfl
    have htail : (ws.map Option.isSome).tail = ws.tail.map Option.isSome := by
      cases ws <;> rfl
    rw [hhead, htail] at hop
    generalize h1 : Lower.operandAt f (ws.headD none).isSome a = r1 at hop
    generalize h2 : Lower.operandsAt f (ws.tail.map Option.isSome) as = r2 at hop
    simp only [bind, Except.bind] at hop
    cases r1 with
    | error err => cases hop
    | ok oa =>
      cases r2 with
      | error err => cases hop
      | ok oas =>
        simp only [pure, Except.pure, Except.ok.injEq] at hop
        simp only [Own.evalArgs] at heval
        cases hva : Own.evalArg ρ a with
        | none => simp [hva] at heval
        | some v =>
          cases hvas : Own.evalArgs ρ as with
          | none => simp [hva, hvas] at heval
          | some vs' =>
            simp only [hva, hvas, Option.some.injEq] at heval
            subst heval
            cases hfit with
            | cons hf1 hf2 =>
              obtain ⟨la, w, rfl, hlw, hslot, hread⟩ : ∃ la w, oa = some la ∧
                  la.eval ρl = some w ∧ CellSlot addresses (ws.headD none) v w ∧
                  ArgReads bound la := by
                cases hw0 : ws.headD none with
                | none =>
                  rw [hw0] at h1 hnc hbig
                  cases a with
                  | var y =>
                    simp only [Lower.operandAt, pure, Except.pure, Except.ok.injEq] at h1
                    subst h1
                    have hny : R.varWidth f y = none := by
                      cases hvy : R.varWidth f y with
                      | none => rfl
                      | some _ =>
                        have := hnc.1
                        simp [hvy] at this
                    have hnot : ¬ OmitW (R.varWidth f) Fp y := by
                      rintro (hf | hr)
                      · exact hlive (.var y) (by simp) y rfl hf
                      · simp [hny] at hr
                    obtain ⟨w, hcw, hreg⟩ := words.word hva hnot
                    refine ⟨.v y, w, rfl, hreg, hcw, ?_⟩
                    intro z eq; cases eq; exact words.dom hva
                  | lit l =>
                    cases l with
                    | nat n =>
                      simp only [Own.evalArg, Option.some.injEq] at hva
                      subst hva
                      have hsome := hbig.1
                      cases hn : natWord n with
                      | none => simp [hn] at hsome
                      | some w =>
                        simp only [Lower.operandAt, Option.isSome_none, Bool.false_eq_true,
                          ↓reduceIte, Lower.operand, hn, Option.map_some, pure, Except.pure,
                          Except.ok.injEq] at h1
                        subst h1
                        exact ⟨.imm w, w, rfl, rfl, hn, ArgReads.imm _ _⟩
                    | str s =>
                      simp [Lower.operandAt, Lower.operand, throw, throwThe,
                        MonadExceptOf.throw] at h1
                  | erased =>
                    simp only [Own.evalArg, Option.some.injEq] at hva
                    subst hva
                    simp only [Lower.operandAt, Option.isSome_none, Bool.false_eq_true,
                      ↓reduceIte, Lower.operand, pure, Except.pure, Except.ok.injEq] at h1
                    subst h1
                    exact ⟨_, _, rfl, rfl,
                      (show valueWord addresses .erased = some 1 by simp [valueWord]),
                      ArgReads.imm _ _⟩
                | some sw =>
                  rw [hw0] at h1 hnc hf1
                  obtain ⟨n, rfl, hlt⟩ : ∃ n, v = .lit (.nat n) ∧ n < sw.size := hf1
                  cases a with
                  | var y =>
                    simp only [Lower.operandAt, pure, Except.pure, Except.ok.injEq] at h1
                    subst h1
                    cases hvy : R.varWidth f y with
                    | none =>
                      have := hnc.1
                      simp [hvy] at this
                    | some sw' =>
                      obtain ⟨word, hreg, hraw⟩ := raws.word hva hvy
                      obtain ⟨-, rfl⟩ := hraw
                      refine ⟨.v y, UInt64.ofNat n, rfl, hreg, ⟨hlt, rfl⟩, ?_⟩
                      intro z eq; cases eq; exact words.dom hva
                  | lit l =>
                    cases l with
                    | nat m =>
                      simp only [Own.evalArg, Option.some.injEq, Own.RVal.lit.injEq,
                        Lam.Lit.nat.injEq] at hva
                      subst hva
                      have hlt64 : m < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (width_size_le_u64 sw)
                      simp only [Option.isSome_some, Lower.operandAt, Lower.rawOperand, hlt64,
                        ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h1
                      subst h1
                      exact ⟨_, _, rfl, rfl, ⟨hlt, rfl⟩, ArgReads.imm _ _⟩
                    | str s => simp [Own.evalArg] at hva
                  | erased => simp [Own.evalArg] at hva
              obtain ⟨las', wds', rfl, hev', hsl', hrd'⟩ :=
                directCells_slots words raws hnc.2 hbig.2 h2
                  (fun a' ha' => hlive a' (List.mem_cons_of_mem _ ha')) hvas hf2
              refine ⟨la :: las', w :: wds', hop.symm, by simp [Lir.evalArgs_cons, hlw, hev'],
                .cons hslot hsl', ?_⟩
              intro la' hla'
              rcases List.mem_cons.mp hla' with rfl | hla'
              · exact hread
              · exact hrd' la' hla'

/-- **An edge of the cell lowering, taken by a branch** (`Rt.NatCells.edgeRaw`, lowered from the
open or closed state `st` of block `src`): its resolved Lir edge `le` binds the branch's target
block, from which the run reaches the head of the Cfg target block with its parameters bound, the
back bit paid by the branch's step from any label at or after the source chunk and the run's
clock; or it stops with heap exhaustion. A direct edge binds the target block itself; a
trampoline coerces the arguments and jumps. -/
theorem edgeCells_star {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {fn : Nat} {fd : Cfg.Fun} {function : Lir.Func} {starts : NatMap Nat} {off : Nat}
    {C : List PBlock} {src : Nat} {sb tb : Cfg.Block} {e : Cfg.Edge}
    (sourceLookup : P.fun? fn = some fd) (targetLookup : lp.funcs[fn]? = some function)
    (layout : LoweredCells R fn fd function starts) (held : Holds fn function off starts C)
    (start : ∃ eoff, starts.get? src = some eoff ∧ eoff ≤ off)
    (srcLookup : fd.blocks[src]? = some sb) (hedge : e ∈ sb.term.edges)
    (targetBlockLookup : fd.blocks[e.target]? = some tb)
    {ok : Own.Body → Prop}
    {st st1 stF : St} {pe : PEdge}
    (hrun : (Rt.NatCells.edgeRaw fn R src e).run st = .ok (pe, st1)) (hl : Labels st)
    (hg : Grows st1 stF) (hC : Ext C stF) {bound : Nat}
    (hboundSup : bound ≤ supOf fd) (hsup : bound ≤ st.fresh)
    {addresses : AddressMap} {ρ : Own.Env} {ρl : Lir.Env}
    (words : CellWords addresses (OmitW (R.varWidth fn) (Fused R.base fd)) bound ρ ρl)
    (raws : RawWordsW (R.varWidth fn) ρ ρl)
    (hlive : ∀ a ∈ e.args, LiveArg (Fused R.base fd) a)
    (himm : ∀ y u, R.immVar fn y = true → ρ.get? y = some u → ImmVal u)
    {vs : List Own.RVal} (hvs : Own.evalArgs ρ e.args = some vs)
    (hfit : ArgsFit R fn (R.paramWidths fn e.target) e.args vs)
    (hpw : R.paramWidths fn e.target = (tb.params.map Prod.fst).map (R.varWidth fn))
    (hlen : tb.params.length = vs.length) (hps : ∀ p ∈ tb.params, p.1 < bound)
    (hloopGuard : e.target = 0 → LoopGuardAt fd function tb starts →
      ∀ (pfx : Nat) (wds : List Word),
        CellSlots addresses ((tb.params.map Prod.fst).map (R.varWidth fn)) vs wds →
        wds.length = pfx + 2 →
        ∃ wa wb, wds[pfx]? = some wa ∧ wds[pfx + 1]? = some wb ∧ wa ≠ wb)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word} {rest : List Lir.Frame}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists) :
    ∃ le, resolveEdge fn off starts pe = .ok le ∧ ∃ wds tlb ρ1,
      Lir.evalArgs ρl le.args = some wds ∧ function.blocks[le.target]? = some tlb ∧
      Lir.bindParams ρl tlb.params wds = some ρ1 ∧
      ((∃ c ot env' mem' bump' slots' lists',
        (∀ L, off ≤ L → e.back.toNat ≤ (decide (le.target ≤ L)).toNat + c) ∧
        Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn le.target 0 ρ1 rest) c
          (Lir.atState mem' ctx fn ot 0 env' rest) ∧
        (∀ env : Own.Env, CellsCursor R P lp { fn, blk := e.target, rest := tb.body, env }
          { fn, label := ot, pos := 0, env := env' }) ∧
        CellWords addresses (OmitW (R.varWidth fn) (Fused R.base fd)) bound
          (Own.bindAll ρ (tb.params.map Prod.fst) vs) env' ∧
        RawWordsW (R.varWidth fn) (Own.bindAll ρ (tb.params.map Prod.fst) vs) env' ∧
        SlowStep ok H addresses mem H addresses mem' ext ctx base bump' limit regionBytes
          slots' lists') ∨
       FailsHeap lp (Lir.atState mem ctx fn le.target 0 ρ1 rest)) := by
  have hback : e.back = decide (e.target ≤ src) := layout.edges srcLookup hedge
  have hentry : e.target = 0 → mergedOf fd = false := mergedOf_false_of_edge srcLookup hedge
  have hbeq : (e.back == decide (e.target ≤ src)) = true := by simp [hback]
  by_cases hdir : (!LowerRaw.edgeNeedsCoerce R.toRawTables fn (R.paramWidths fn e.target) e.args &&
      !Rt.NatCells.bigLitTagged (R.paramWidths fn e.target) e.args) = true
  · have h' : (LowerRaw.edgeDirect fn R.toRawTables src e).run st = .ok (pe, st1) := by
      unfold Rt.NatCells.edgeRaw at hrun
      simp only [hbeq, ↓reduceIte, hdir] at hrun
      exact hrun
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdir
    obtain ⟨hnc, hbig⟩ := hdir
    obtain ⟨_, _, _, _, ⟨ot, hot, _, _⟩, _, _, _, _, _, _⟩ := layout.chunk targetBlockLookup
    unfold LowerRaw.edgeDirect at h'
    simp only [hbeq, ↓reduceIte] at h'
    cases hop : Lower.operandsAt fn ((R.paramWidths fn e.target).map Option.isSome) e.args with
    | error err =>
      simp [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
        StateT.lift, Except.bind] at h'
    | ok o =>
      obtain ⟨las, wds, rfl, hev, hslots, -⟩ :=
        directCells_slots words raws hnc hbig hop hlive hvs hfit
      simp only [hop, bind, StateT.bind, StateT.run, MonadLift.monadLift, liftM, monadLift,
        StateT.lift, Except.bind, pure, StateT.pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rw [hpw] at hslots
      rcases layout.head targetBlockLookup hot with ⟨tlb, htb, htp⟩ | ⟨h0, hot1, hlg, tlb3, htb3, htp3⟩
      · have hnoLoop : e.target = 0 → ¬ LoopGuardAt fd function tb starts := by
          intro h0 hlg
          have h01 : ot = 1 := by
            have h1 := hlg.2.1
            rw [h0] at hot
            rw [hot] at h1
            exact Option.some.inj h1
          subst h01
          exact not_loopGuardAt_of_head1 (h0 ▸ targetBlockLookup) htb (h0 ▸ htp) hlg
        have hparamsEq : tlb.params = tb.params.map Prod.fst := by
          rw [htp]
          unfold headParams
          by_cases h0 : e.target = 0
          · simp [hentry h0]
          · simp [h0]
        obtain ⟨ρt, hbind, wordsT, rawsT⟩ :=
          cellSlots_bindParams words raws hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        refine ⟨⟨ot, las⟩, by simp [resolveEdge, resolveTgt, hot, bind, Except.bind, pure,
          Except.pure], wds, tlb, ρt, hev, htb, hparamsEq ▸ hbind,
          .inl ⟨0, ot, ρt, mem, bump, slots, lists, ?_, .refl _,
            fun env => CellsCursor.head sourceLookup targetLookup layout targetBlockLookup hot
              hnoLoop env ρt,
            wordsT, rawsT, SlowStep.refl inv⟩⟩
        intro L hL
        cases hb : e.back with
        | false => simp
        | true =>
          rw [hb] at hback
          have hle : e.target ≤ src := of_decide_eq_true hback.symm
          obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
          have hotLe : ot ≤ eoff := layout.mono hot hsrcStart hle
          show 1 ≤ (decide (ot ≤ L)).toNat + 0
          rw [decide_eq_true (by omega)]
          simp
      · have ⟨hmerged, _, _, _, _, _, pfx, gp, ga, gb, hgpNd, hgpSup, _, hgpLen, hgpPfx,
            hga, hgb, hblk1⟩ := hlg
        subst hot1
        have hlenW : wds.length = pfx + 2 := by
          have := hslots.length_eq
          omega
        obtain ⟨wa, wb, hwa, hwb, hne⟩ := hloopGuard h0 hlg pfx wds hslots hlenW
        obtain ⟨ρg, hbindG⟩ := bindParams_some ρl (ps := gp) (ws := wds) (by omega)
        have hkeepG : ∀ y < bound, ρg[y]? = ρl[y]? := fun y hy =>
          bindParams_get_notin (fun hmem => by
            have := hgpSup y hmem
            omega) hbindG
        have wordsG := words.agree hkeepG
        have rawsG : RawWordsW (R.varWidth fn) ρ ρg :=
          raws.agree fun lookup _ => hkeepG _ (words.dom lookup)
        obtain ⟨ρt, hbindT, wordsT, rawsT⟩ :=
          cellSlots_bindParams wordsG rawsG hslots (by simpa using hlen)
            (fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact hps p hp)
        have hgaEnv : ρg[ga]? = some wa := bindParams_get_of_nodup hgpNd hbindG hga hwa
        have hgbEnv : ρg[gb]? = some wb := bindParams_get_of_nodup hgpNd hbindG hgb hwb
        have hcond : Lir.Cond.holds .eq .w64 wa wb = false := by
          simp only [Lir.Cond.holds, X86.Encode.truncate64, beq_eq_false_iff_ne]; exact hne
        have hparams3 : tlb3.params = tb.params.map Prod.fst := by
          rw [htp3]; simp [headParams, hmerged]
        have hbr := Lir.br_at (p := lp) (mem := mem) (ctx := ctx) (rest := rest)
          (fn := fn) (L := 1) (pos := 0) (ρ := ρg) (c := .eq) (w := .w64)
          (a := .v ga) (b := .v gb) (t := ⟨2, []⟩) (f := ⟨3, gp.map .v⟩) (e := ⟨3, gp.map .v⟩)
          (va := wa) (vb := wb) (vals := wds) (ρ' := ρt)
          targetLookup hblk1 rfl rfl (by simp [Lir.Arg.eval, hgaEnv]) (by simp [Lir.Arg.eval, hgbEnv])
          (by simp [hcond]) (evalArgs_bindParams hgpNd hbindG) htb3 (hparams3 ▸ hbindT)
        have hfwd : decide (3 ≤ 1) = false := rfl
        rw [hfwd] at hbr
        have hstar13 : Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn 1 0 ρg rest) 0
            (Lir.atState mem ctx fn 3 0 ρt rest) := by
          simpa using Lir.star_of_step hbr
        refine ⟨⟨1, las⟩, by simp [resolveEdge, resolveTgt, hot, bind, Except.bind, pure,
          Except.pure], wds, _, ρg, hev, hblk1, hbindG,
          .inl ⟨0, 3, ρt, mem, bump, slots, lists, ?_, hstar13,
            fun env => by
              rw [h0]
              exact CellsCursor.head_loop sourceLookup targetLookup layout (h0 ▸ targetBlockLookup) hlg
                env ρt,
            wordsT, rawsT, SlowStep.refl inv⟩⟩
        intro L hL
        cases hb : e.back with
        | false => simp
        | true =>
          rw [hb] at hback
          have hle : e.target ≤ src := of_decide_eq_true hback.symm
          obtain ⟨eoff, hsrcStart, heoffLe⟩ := start
          have hotLe : 1 ≤ eoff := layout.mono hot hsrcStart hle
          show 1 ≤ (decide (1 ≤ L)).toNat + 0
          rw [decide_eq_true (by omega)]
          simp
  · let stT : St :=
      { done := st.done, cur := st.next, params := [], acc := [],
        next := st.next + 1, fresh := st.fresh }
    have hstT : (Rt.NatCells.edgeRaw fn R src e).run st =
        (do
          let ok ← Rt.NatCells.withCoercedArgs fn R (R.paramWidths fn e.target) e.args
            fun las => close (.jump ⟨.blk e.target, las⟩)
          let _ := ok
          modify fun s => { s with cur := st.cur, params := st.params, acc := st.acc }
          pure (loc st.next) : M PEdge).run stT := by
      unfold Rt.NatCells.edgeRaw
      simp only [hbeq, ↓reduceIte, hdir, Bool.false_eq_true]
      rfl
    rw [hstT] at hrun
    obtain ⟨okb, stE, hwca, hrest⟩ := run_bind hrun
    simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, modify, modifyGet,
      MonadStateOf.modifyGet, StateT.modifyGet, MonadState.modifyGet, Except.bind, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrest
    obtain ⟨rfl, rfl⟩ := hrest
    have hlT : Labels stT := {
      cur := Nat.lt_succ_self st.next
      done := fun hj => Nat.lt_succ_of_lt (hl.done hj)
    }
    have hoT : Open stT := by
      simp only [Open, stT]
      cases hq : st.done.get? st.next with
      | none => rfl
      | some b => exact absurd (hl.done hq) (Nat.lt_irrefl _)
    have hgTE : Grows stT stE ∧ ¬ Open stE := by
      rcases withCoercedArgs_runCells hwca with ⟨las, st₁, hco, -, hk⟩ | ⟨st₁, hco, -, -⟩
      · rw [close_run] at hk
        simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at hk
        subst hk
        obtain ⟨hg1, -, ho1⟩ := mono_coerceArgs_cells fn R _ e.args hco hlT hoT
        refine ⟨hg1.trans (grows_close ho1 _), ?_⟩
        simp [Open, Src.NatMap.get?_insert_self]
      · exact absurd (coerceCtl_some hco hvs hfit) (by simp)
    obtain ⟨hgT, hnotOpenE⟩ := hgTE
    have hgERes : Grows stE { stE with cur := st.cur, params := st.params, acc := st.acc } := {
      next := Nat.le_refl _
      fresh := Nat.le_refl _
      done := id
      cur := fun h => absurd h hnotOpenE
    }
    have hCE : Ext C stE := (hgERes.trans hg).ext hC
    have hCT : Ext C stT := hgT.ext hCE
    obtain ⟨tlbT, post, hblkT, hparT, -⟩ := holds_open held [] stT.fresh (by exact hCT) hoT
    refine ⟨⟨off + st.next, []⟩, by simp [resolveEdge, resolveTgt, loc, bind, Except.bind, pure,
      Except.pure], [], tlbT, ρl, rfl, hblkT, by simp [hparT, stT, Lir.bindParams], ?_⟩
    rcases coercedJump_star (rest := rest) sourceLookup targetLookup layout held start hback
        hentry targetBlockLookup hwca hCE hlT hoT hboundSup hsup words raws hlive himm hvs
        hfit hpw hlen hps hloopGuard inv with
      ⟨c, ot, env', m', b', sl', li', hcost, hstar, hcur, hwords, hraws, hstep⟩ | hfail
    · exact .inl ⟨c, ot, env', m', b', sl', li',
        fun _ _ => Nat.le_trans hcost (Nat.le_add_left _ _), hstar, hcur, hwords, hraws, hstep⟩
    · exact .inr hfail

end IxCC.Cfg.Rc.Proof.Array.Cells
