import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsInstrTagged
import IxCC.Cfg.Rc.Proof.Array.CellsLowered

/-! # A copy `x := a` on the cells route (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.instrRaw` lowers `.bind x (.fir (.arg a))` to the coercion of `a` to the position of
`x` (`withCoercedArgs` at the width `R.varWidth f x`), then the move `x := la`. On the model side
`Own.Plain.evalRhs` of `.arg a` is the operand's value with the heap unchanged: a copy moves no
reference count (counts change only at the explicit `inc`/`dec` markers).

* `CellsCursor.step_arg`: from `CellsEnvRel` and a `SlowHeap` state, the code reaches the next
  instruction's cursor with `x` bound to the value's word at its position (`CellSlot`), the
  model heap unchanged and a `SlowStep` of the machine heap (a big literal at a tagged `x` adds
  its static leaf cell to the static set: `S' = S.insert w n`); or it stops with `.heap`. The
  coercion never gives up under `ArgFit` and a leaf allocator (`coerceAtCtl_some`), so the
  `fail natOverflow` of `withCoercedArgs` is never reached.
* What `x` holds, by operand (`cellSlot_small`, `cellSlot_big`, `cellSlot_raw`): a small literal
  its immediate `2n + 1`; a literal from `2^63` on a static cell of the static set; a raw `x`
  the untagged value.
* `CellsCursor.step_arg_copy`: a tagged register copied into a tagged `x` is one move of the
  same word, with no heap premise and no cost.
* `CellsCursor.step_arg_zero`: `x := 0`, the dummy that `ArrayNative.consume` leaves for an
  elided reference-count marker, is one move of `1` (tagged `x`) or `0` (raw `x`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The model -/

/-- **A copy at `Heap true`** is the operand's value, with the heap unchanged. -/
theorem plain_evalRhs_arg {T : Own.Tables} {ρ : Own.Env} {H H' : Own.Heap true} {a : Fir.Arg}
    {v : Own.RVal} (h : Own.Plain.evalRhs T ρ H (.arg a) = .ok (v, H')) :
    H' = H ∧ Own.evalArg ρ a = some v := by
  cases ha : Own.evalArg ρ a with
  | none => simp [Own.Plain.evalRhs, Own.evalRhs, ha] at h
  | some u =>
    simp only [Own.Plain.evalRhs, Own.evalRhs, ha] at h
    cases h
    exact ⟨rfl, rfl⟩

/-! ## The code -/

theorem instrCells_arg_eq (f : Fir.FunId) (R : Rt.NatCells.CellTables) (x : VReg) (a : Fir.Arg) :
    Rt.NatCells.instrRaw f R (.bind x (.fir (.arg a))) =
      Rt.NatCells.withCoercedArgs f R [R.varWidth f x] [a] fun
        | [la] => assign x (.arg la)
        | _ => pure () := rfl

/-- A run of `withCoercedArgs` that reports failure had an operand with no coercion. -/
theorem withCoercedArgsCells_false {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {as : List Fir.Arg} {k : List Lir.Arg → M Unit}
    {st st' : St}
    (h : (Rt.NatCells.withCoercedArgs f R ws as k).run st = .ok (false, st')) :
    ∃ st₁, (Rt.NatCells.coerceArgs f R ws as).run st = .ok (none, st₁) := by
  unfold Rt.NatCells.withCoercedArgs at h
  obtain ⟨o, st₁, hco, hrest⟩ := run_bind h
  cases o with
  | none => exact ⟨st₁, hco⟩
  | some las =>
    obtain ⟨⟨⟩, st₂, _, hpure⟩ := run_bind hrest
    simp [StateT.run, pure, StateT.pure, Except.pure] at hpure

/-- `coerceArgs` of one operand is `coerceAt` of it. -/
theorem coerceArgs_single {f : Fir.FunId} {R : Rt.NatCells.CellTables}
    {ws : List (Option Src.Width)} {a : Fir.Arg} {o : Option (List Lir.Arg)} {st st' : St}
    (h : (Rt.NatCells.coerceArgs f R ws [a]).run st = .ok (o, st')) :
    ∃ o₁, (Rt.NatCells.coerceAt f R (ws.headD none) a).run st = .ok (o₁, st') ∧
      o = o₁.map fun la => [la] := by
  simp only [Rt.NatCells.coerceArgs] at h
  obtain ⟨oa, s1, h1, h2⟩ := run_bind h
  cases oa with
  | none =>
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨none, h1, rfl⟩
  | some la =>
    obtain ⟨ob, s2, h3, h4⟩ := run_bind h2
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h3
    obtain ⟨rfl, rfl⟩ := h3
    simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h4
    obtain ⟨rfl, rfl⟩ := h4
    exact ⟨some la, h1, rfl⟩

theorem mono_assign (x : VReg) (r : Lir.Rhs) : Mono (assign x r) := by
  unfold assign
  exact Mono.emit' _

/-! ## The lowering position of a copy -/

/-- **The code of a copy at a cell-lowering position**: the coercion of `a` runs from the cursor's
state to `st₁`, the move `x := la` follows in the open block, and after it the cursor is at the
next instruction, for any environments. The coercion must give an operand (`hsome`); otherwise
the code is the `fail natOverflow` of `withCoercedArgs`. -/
theorem CellsCursor.arg_parts {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x : Nat} {a : Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg a)) :: tail)
    (hsome : ∀ {st : St} {o : Option Lir.Arg} {st' : St},
      (Rt.NatCells.coerceAt source.fn R (R.varWidth source.fn x) a).run st = .ok (o, st') →
      o.isSome = true) :
    ∃ (block : Cfg.Block) (function : Lir.Func) (starts : NatMap Nat) (off : Nat)
      (chunk : List PBlock) (state st₁ : St) (la : Lir.Arg),
      fd.blocks[source.blk]? = some block ∧ Cfg.Instr.bind x (.fir (.arg a)) ∈ block.body ∧
      lp.funcs[source.fn]? = some function ∧ Holds source.fn function off starts chunk ∧
      (Rt.NatCells.coerceAt source.fn R (R.varWidth source.fn x) a).run state =
        .ok (some la, st₁) ∧
      Ext chunk { st₁ with acc := .assign x (.arg la) :: st₁.acc } ∧
      Labels state ∧ Open state ∧ supOf fd ≤ state.fresh ∧ LiveArg (Fused R.base fd) a ∧
      target.fn = source.fn ∧ target.label = off + state.cur ∧ target.pos = state.acc.length ∧
      ∀ (env : Own.Env) (ρl : Lir.Env) (dsts : List Nat),
        CellsCursor R P lp { source with rest := tail, env }
          { fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1, env := ρl,
            dsts } := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hlive : ∀ arg ∈ [a], LiveArg (Fused R.base fd) arg :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, st₂, hi, hk⟩ := restCells_cons lowering unfused
  rw [instrCells_arg_eq] at hi
  cases b₁ with
  | false =>
    exfalso
    obtain ⟨st₁, hnone⟩ := withCoercedArgsCells_false hi
    obtain ⟨o₁, hco, ho₁⟩ := coerceArgs_single hnone
    have := hsome hco
    cases o₁ with
    | none => cases this
    | some _ => cases ho₁
  | true =>
    obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
    have lowered : (Rt.NatCells.instrRaw source.fn R (.bind x (.fir (.arg a)))).run state =
        .ok (true, st₂) := by rw [instrCells_arg_eq]; exact hi
    obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
    have nextExt := (restCells_grows rest labeled' opened').ext extension
    obtain ⟨las, st₁, hco, hkr⟩ := withCoercedArgsCells_true hi
    obtain ⟨o₁, hco1, ho₁⟩ := coerceArgs_single hco
    cases o₁ with
    | none => cases ho₁
    | some la =>
      simp only [Option.map_some, Option.some.injEq] at ho₁
      subst ho₁
      simp only [assign_run, Except.ok.injEq, Prod.mk.injEq, true_and] at hkr
      subst hkr
      refine ⟨block, function, starts, off, chunk, state, st₁, la, blockLookup, ?_,
        targetLookup, held, hco1, nextExt, labeled, opened, fresh,
        hlive a List.mem_cons_self, fn, label, pos, fun env ρl dsts => ?_⟩
      · rw [← body]; simp
      · exact ⟨fd, block, function, starts, off, chunk,
          { st₁ with acc := .assign x (.arg la) :: st₁.acc }, final, lookup, blockLookup,
          targetLookup, layout, start, held, rest, extension, labeled', opened',
          Nat.le_trans fresh grows.fresh, ⟨pre ++ [.bind x (.fir (.arg a))], by simpa using body⟩,
          rfl, rfl, by simp⟩

/-- The move `x := la` in the open block: one statement, no clock. -/
theorem assign_arg_star {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts C) {st : St} {x : VReg} {la : Lir.Arg}
    (hC : Ext C { st with acc := .assign x (.arg la) :: st.acc }) (ho : Open st)
    {ctx : Word} {mem : Memory} {ρl : Lir.Env} {rest : List Lir.Frame} {w : Word}
    (hla : la.eval ρl = some w) :
    Sem.Star (Lir.semStep lp) (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) 0
      (Lir.atState mem ctx fn (off + st.cur) (st.acc.length + 1) (ρl.insert x w) rest) := by
  have hx : Lir.execList ρl mem ctx [.assign x (.arg la)] = some (ρl.insert x w, mem) := by
    simp [lir_eval, hla]
  have := straight_star (f' := st.fresh) (rest := rest) hF hH hC ho
    (by simp [Lir.Stmt.isCall]) hx
  simpa using this

/-! ## The register relation after the copy -/

/-- **Binding `x` to the copied value** keeps `CellsEnvRel`, given the value's word in `x` at
its position (`CellSlot`), the other registers below `bound` kept and the static set growing. -/
theorem CellsEnvRel.bind_arg {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs} {fd : Cfg.Fun}
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    {addresses : AddressMap} {S S' : StaticSet} {bound : Nat} {fr : Cfg.Frame}
    {ρl ρl' : Lir.Env} (h : CellsEnvRel R W fd addresses S bound fr ρl)
    (hfun : NatCells.WordLits.FunOk Q lay L W fr.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup) {b : Cfg.Block}
    (hb : b ∈ fd.blocks) {x : Nat} {a : Fir.Arg}
    (hi : Cfg.Instr.bind x (.fir (.arg a)) ∈ b.body) (H : Own.Heap true) {v : Own.RVal}
    (hva : Own.evalArg fr.env a = some v) (hx : x < bound) {w : Word}
    (hxw : ρl'[x]? = some w) (hslot : CellSlot addresses S' (R.varWidth fr.fn x) v w)
    (hkeep : ∀ y, y < bound → y ≠ x → ρl'[y]? = ρl[y]?)
    (hS : ∀ a n, S a n → S' a n) (rest : List Cfg.Instr) :
    CellsEnvRel R W fd addresses S' bound { fr with rest, env := fr.env.insert x v } ρl' := by
  have he : Own.evalRhs .rc (ownTables R.base) fr.env H (.fir (.arg a)) = .ok (v, H) := by
    simp [Own.evalRhs, hva]
  refine h.bind_of (T := ownTables R.base) (H := H) hdefs hb hi hva hx ?_ ?_ hkeep
    (fun _ _ _ => rfl) hS (FunOk.isWord_of_bind hfun h.wl hb hi he) rest
  · intro hD
    cases hw : R.varWidth fr.fn x with
    | none =>
      rw [hw] at hslot
      exact ⟨w, hslot, hxw⟩
    | some sw => exact (hD (omitW_of_raw hw)).elim
  · intro sw hw
    rw [hw] at hslot
    exact ⟨w, hxw, hslot⟩


/-! ## The copy -/

/-- **`x := a` on the cells route.** From the register relation and a `SlowHeap` state, the
coercion of `a` to the position of `x` followed by the move `x := la` reaches the next
instruction's cursor with:
* the model heap unchanged (`H' = H`: a copy moves no reference count);
* `x` holding the value's word at its position (`CellSlot`: a cell word at a tagged `x`, the
  untagged value at a raw `x`), and the register relation of the frame with `x` bound;
* the other registers below `bound` unchanged;
* a `SlowStep` of the machine heap from `H` to `H` at the same addresses, the static set growing;
* for a tagged register copied into a tagged `x`, the same word as the source register;
* for a literal `n ≥ 2^63` at a tagged `x`, the static set grown by exactly `x`'s cell of `n`.

Or the code stops with heap exhaustion (`FailsHeap`). The code's `fail natOverflow` is excluded
by `ArgFit` and the leaf allocator. -/
theorem CellsCursor.step_arg {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x : Nat} {a : Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg a)) :: tail)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    (himmT : ∀ y, R.immVar source.fn y =
      (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd).contains y)
    {alloc : Nat} (halloc : R.leafAlloc = some alloc)
    {ok : Own.Body → Prop} (hlit : NatLitSpec lp alloc ok)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (supply : bound ≤ supOf fd) (real : x < bound)
    {H H' : Own.Heap true} {v : Own.RVal}
    (effect : Own.Plain.evalRhs (ownTables R.base) source.env H (.arg a) = .ok (v, H'))
    (hfit : ArgFit R source.fn (R.varWidth source.fn x) a v)
    {mem : Memory} {ctx : Word} {ext : Nat → Nat} {base bump limit : Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Word}
    (inv : SlowHeap ok H addresses mem ext ctx base bump limit regionBytes slots lists S)
    (callers : List Lir.Frame) :
    H' = H ∧
    ((∃ (after : Lir.Frame) (c : Nat) (mem' : Memory) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (S' : StaticSet) (w : Word),
      after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) c
        (Lir.atState mem' ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      CellsEnvRel R W fd addresses S' bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      SlowStep ok H addresses mem S H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists' S' ∧
      after.env[x]? = some w ∧ CellSlot addresses S' (R.varWidth source.fn x) v w ∧
      (∀ y, y < bound → y ≠ x → after.env[y]? = target.env[y]?) ∧
      (∀ y, a = .var y → R.varWidth source.fn y = none → R.varWidth source.fn x = none →
        target.env[y]? = some w) ∧
      (∀ n, a = .lit (.nat n) → R.varWidth source.fn x = none → 2 ^ 63 ≤ n →
        ∀ b m, S' b m ↔ S.insert w n b m)) ∨
    FailsHeap lp (Lir.atState mem ctx target.fn target.label target.pos target.env callers)) := by
  obtain ⟨hH, hva⟩ := plain_evalRhs_arg effect
  refine ⟨hH, ?_⟩
  subst H'
  have himm : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u :=
    fun y u hy hu => env.imm y u (by rw [← himmT]; exact hy) hu
  obtain ⟨block, function, starts, off, chunk, state, st₁, la, blockLookup, hi, targetLookup,
    held, hco, hC, labeled, opened, fresh, hlive, fn, label, pos, next⟩ :=
    CellsCursor.arg_parts lookup cursor head fun hrun => coerceAtCtl_some hrun hva hfit halloc
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  obtain ⟨-, labeled₁, opened₁⟩ := mono_coerceAt_cells source.fn R _ a hco labeled opened
  have hC₁ : Ext chunk st₁ :=
    (mono_assign x (.arg la) (assign_run st₁ x (.arg la)) labeled₁ opened₁).1.ext hC
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  rw [fn, label, pos]
  have outcome : (∃ (c : Nat) (ρl₁ : Lir.Env) (mem' : Memory) (bump' : Word)
      (slots' : List Slot) (lists' : Nat → List Word) (S' : StaticSet) (w : Word),
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) c
        (Lir.atState mem' ctx source.fn (off + st₁.cur) st₁.acc.length ρl₁ callers) ∧
      (∀ y, y < state.fresh → ρl₁[y]? = target.env[y]?) ∧ la.eval ρl₁ = some w ∧
      CellSlot addresses S' (R.varWidth source.fn x) v w ∧
      SlowStep ok H addresses mem S H addresses mem' ext ctx base bump' limit regionBytes slots'
        lists' S' ∧
      (∀ n, a = .lit (.nat n) → R.varWidth source.fn x = none → 2 ^ 63 ≤ n →
        ∀ b m, S' b m ↔ S.insert w n b m)) ∨
      FailsHeap lp
        (Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers) := by
    by_cases hbig : R.varWidth source.fn x = none ∧ ∃ n, a = .lit (.nat n) ∧ 2 ^ 63 ≤ n
    · obtain ⟨hwx, n, rfl, hn⟩ := hbig
      have hrun' : (Rt.NatCells.natLitCells (some alloc) n).run state = .ok (some la, st₁) := by
        rw [← halloc]
        rw [hwx] at hco
        exact hco
      rcases hlit targetLookup held hrun' hC₁ labeled opened hn inv (ρl := target.env)
          (rest := callers) with
        ⟨c, ρl₁, mem', bump', slots', lists', w, hstar, hkeep, hla, -, hstep⟩ | hfail
      · refine .inl ⟨c, ρl₁, mem', bump', slots', lists', S.insert w n, w, hstar, hkeep, hla,
          ?_, hstep, ?_⟩
        · rw [hwx]
          have hv : v = .lit (.nat n) := by
            simp only [Own.evalArg, Option.some.injEq] at hva
            exact hva.symm
          exact .inr ⟨n, hv, by unfold Own.natCellMin; omega, .inl ⟨rfl, rfl⟩⟩
        · intro m hm _ _ b k
          simp only [Fir.Arg.lit.injEq, Lam.Lit.nat.injEq] at hm
          subst hm
          exact Iff.rfl
      · exact .inr hfail
    · rcases coerceAtCtl_star (rest := callers) targetLookup held hlit halloc hco hC₁ labeled
          opened hsup env.words env.raws hlive himm hva hfit inv with
        ⟨c, ρl₁, mem', bump', slots', lists', S', w, hstar, hkeep, hla, hslot, -, hstep⟩ | hfail
      · refine .inl ⟨c, ρl₁, mem', bump', slots', lists', S', w, hstar, hkeep, hla, hslot,
          hstep, ?_⟩
        intro n hn hwx hge
        exact absurd ⟨hwx, n, hn, hge⟩ hbig
      · exact .inr hfail
  rcases outcome with
    ⟨c, ρl₁, mem', bump', slots', lists', S', w, hstar, hkeep, hla, hslot, hstep, hbig⟩ | hfail
  · have hkeepB : ∀ y, y < bound → y ≠ x → (ρl₁.insert x w)[y]? = target.env[y]? :=
      fun y hy hne => by
        rw [Lir.env_insert_ne _ _ (Ne.symm hne)]
        exact hkeep y (Nat.lt_of_lt_of_le hy hsup)
    refine .inl ⟨{ fn := source.fn, label := off + st₁.cur, pos := st₁.acc.length + 1,
                   env := ρl₁.insert x w, dsts := [] },
      c, mem', bump', slots', lists', S', w, rfl,
      hstar.trans (assign_arg_star targetLookup held hC opened₁ hla), next _ _ _,
      env.bind_arg hfun hdefs hb hi H hva real (Lir.env_insert_self ..) hslot hkeepB
        hstep.statics tail,
      hstep, Lir.env_insert_self .., hslot, hkeepB, ?_, hbig⟩
    intro y hy hwy hwx
    subst hy
    rw [hwx] at hco
    have hrun : (Rt.NatCells.coerceAt source.fn R none (.var y)).run state =
        .ok (some (.v y), state) := by
      change (LowerRaw.toTagged source.fn R.toRawTables (.var y)).run state = _
      simp only [LowerRaw.toTagged]
      rw [show R.toRawTables.varWidth source.fn y = R.varWidth source.fn y from rfl, hwy]
      rfl
    rw [hrun] at hco
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hco
    obtain ⟨rfl, rfl⟩ := hco
    have hyl : y < state.fresh := Nat.lt_of_lt_of_le (env.words.dom hva) hsup
    rw [← hkeep y hyl]
    simpa [lir_eval] using hla
  · exact .inr hfail


/-! ## What `x` holds -/

/-- A literal below `2^63` at a tagged position is its immediate `2n + 1`. -/
theorem cellSlot_small {addresses : AddressMap} {S : StaticSet} {n : Nat} {w : Word}
    (h : CellSlot addresses S none (.lit (.nat n)) w) (hn : n < 2 ^ 63) :
    w = UInt64.ofNat (2 * n + 1) := by
  rcases h with h | ⟨k, hk, hge, -⟩
  · have h' : natWord n = some w := h
    rw [natWord_of_lt hn, Option.some.injEq] at h'
    exact h'.symm
  · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hk
    subst hk
    unfold Own.natCellMin at hge
    omega

/-- A literal from `2^63` on at a tagged position is the address of a static cell of it. -/
theorem cellSlot_big {addresses : AddressMap} {S : StaticSet} {n : Nat} {w : Word}
    (h : CellSlot addresses S none (.lit (.nat n)) w) (hn : 2 ^ 63 ≤ n) : S w n := by
  rcases h with h | ⟨k, hk, -, hs⟩
  · have h' : natWord n = some w := h
    have := natWord_lt h'
    omega
  · simp only [Own.RVal.lit.injEq, Lam.Lit.nat.injEq] at hk
    subst hk
    exact hs

/-- A value at a raw position of width `sw` is its untagged word. -/
theorem cellSlot_raw {addresses : AddressMap} {S : StaticSet} {sw : Src.Width} {v : Own.RVal}
    {w : Word} (h : CellSlot addresses S (some sw) v w) : RawValW sw v w := h

/-! ## Copies with no coercion code -/

/-- **A tagged register copied into a tagged `x`**: the single move `x := y`, in no clock step and
with no heap change, `x` holding the word of `y`. -/
theorem CellsCursor.step_arg_copy {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target) {x y : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg (.var y))) :: tail)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env) (real : x < bound)
    (hxw : R.varWidth source.fn x = none) (hyw : R.varWidth source.fn y = none)
    {H H' : Own.Heap true} {v : Own.RVal}
    (effect : Own.Plain.evalRhs (ownTables R.base) source.env H (.arg (.var y)) = .ok (v, H'))
    (mem : Memory) (ctx : Word) (callers : List Lir.Frame) :
    H' = H ∧ ∃ (after : Lir.Frame) (w : Word), after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      CellsEnvRel R W fd addresses S bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      target.env[y]? = some w ∧ after.env = target.env.insert x w := by
  obtain ⟨hH, hva⟩ := plain_evalRhs_arg effect
  refine ⟨hH, ?_⟩
  have hrun : ∀ st : St,
      (Rt.NatCells.coerceAt source.fn R (R.varWidth source.fn x) (.var y)).run st =
        .ok (some (.v y), st) := by
    intro st
    rw [hxw]
    change (LowerRaw.toTagged source.fn R.toRawTables (.var y)).run st = _
    simp only [LowerRaw.toTagged]
    rw [show R.toRawTables.varWidth source.fn y = R.varWidth source.fn y from rfl, hyw]
    rfl
  obtain ⟨block, function, starts, off, chunk, state, st₁, la, blockLookup, hi, targetLookup,
    held, hco, hC, labeled, opened, fresh, hlive, fn, label, pos, next⟩ :=
    CellsCursor.arg_parts lookup cursor head fun h => by
      rw [hrun] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
  rw [hrun] at hco
  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hnot : ¬ OmitW (R.varWidth source.fn) (Fused R.base fd) y := by
    rintro (hf | hr)
    · exact hlive y rfl hf
    · simp [hyw] at hr
  obtain ⟨w, hcw, hreg⟩ := env.words.word hva hnot
  have hkeepB : ∀ z, z < bound → z ≠ x → (target.env.insert x w)[z]? = target.env[z]? :=
    fun z _ hne => Lir.env_insert_ne _ _ (Ne.symm hne)
  refine ⟨{ fn := source.fn, label := off + state.cur, pos := state.acc.length + 1,
            env := target.env.insert x w, dsts := [] }, w, rfl, ?_, next _ _ _,
    env.bind_arg hfun hdefs hb hi H hva real (Lir.env_insert_self ..) (by rw [hxw]; exact hcw)
      hkeepB (fun _ _ h => h) tail, hreg, rfl⟩
  rw [fn, label, pos]
  exact assign_arg_star targetLookup held hC opened (by simpa [lir_eval] using hreg)

/-- The word of `0` at the position of `x`: the immediate `1` when tagged, `0` when raw. -/
def zeroWord (want : Option Src.Width) : Word :=
  if want.isSome then 0 else 1

theorem width_size_pos (sw : Src.Width) : 0 < sw.size := by
  cases sw <;> decide

/-- **`x := 0`**, the dummy of an elided reference-count marker (`ArrayNative.consume`): the
single move of `zeroWord` into `x`, in no clock step, with no heap change and the static set
unchanged. -/
theorem CellsCursor.step_arg_zero {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame}
    {fd : Cfg.Fun} (lookup : P.fun? source.fn = some fd)
    (cursor : CellsCursor R P lp source target) {x : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.arg (.lit (.nat 0)))) :: tail)
    {Q : Cfg.Program} {lay : Native.Layout} {L : Raw.ArrLayout}
    (hfun : NatCells.WordLits.FunOk Q lay L W source.fn fd)
    (hdefs : (fd.blocks.flatMap Cfg.Check.instrDefs).Nodup)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env) (real : x < bound)
    {H H' : Own.Heap true} {v : Own.RVal}
    (effect : Own.Plain.evalRhs (ownTables R.base) source.env H (.arg (.lit (.nat 0))) =
      .ok (v, H'))
    (mem : Memory) (ctx : Word) (callers : List Lir.Frame) :
    H' = H ∧ v = .lit (.nat 0) ∧ ∃ after : Lir.Frame, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      CellsEnvRel R W fd addresses S bound
        { source with rest := tail, env := source.env.insert x v } after.env ∧
      after.env = target.env.insert x (zeroWord (R.varWidth source.fn x)) := by
  obtain ⟨hH, hva⟩ := plain_evalRhs_arg effect
  have hv : v = .lit (.nat 0) := by
    simp only [Own.evalArg, Option.some.injEq] at hva
    exact hva.symm
  refine ⟨hH, hv, ?_⟩
  subst hv
  have hrun : ∀ st : St,
      (Rt.NatCells.coerceAt source.fn R (R.varWidth source.fn x) (.lit (.nat 0))).run st =
        .ok (some (.imm (zeroWord (R.varWidth source.fn x))), st) := by
    intro st
    cases R.varWidth source.fn x with
    | none =>
      simp only [Rt.NatCells.coerceAt, Rt.NatCells.toTagged, Rt.NatCells.natLitCells,
        natWord_of_lt (show 0 < 2 ^ 63 by decide)]
      rfl
    | some sw =>
      simp only [Rt.NatCells.coerceAt, Rt.NatCells.toRaw, LowerRaw.toRaw]
      rfl
  have hslot : CellSlot addresses S (R.varWidth source.fn x) (.lit (.nat 0))
      (zeroWord (R.varWidth source.fn x)) := by
    cases R.varWidth source.fn x with
    | none =>
      left
      show natWord 0 = some 1
      rw [natWord_of_lt (show 0 < 2 ^ 63 by decide)]
      rfl
    | some sw => exact ⟨width_size_pos sw, rfl⟩
  obtain ⟨block, function, starts, off, chunk, state, st₁, la, blockLookup, hi, targetLookup,
    held, hco, hC, labeled, opened, fresh, hlive, fn, label, pos, next⟩ :=
    CellsCursor.arg_parts lookup cursor head fun h => by
      rw [hrun] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      rfl
  rw [hrun] at hco
  simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  have hb : block ∈ fd.blocks := List.mem_of_getElem? blockLookup
  have hkeepB : ∀ z, z < bound → z ≠ x →
      (target.env.insert x (zeroWord (R.varWidth source.fn x)))[z]? = target.env[z]? :=
    fun z _ hne => Lir.env_insert_ne _ _ (Ne.symm hne)
  refine ⟨{ fn := source.fn, label := off + state.cur, pos := state.acc.length + 1,
            env := target.env.insert x (zeroWord (R.varWidth source.fn x)), dsts := [] },
    rfl, ?_, next _ _ _,
    env.bind_arg hfun hdefs hb hi H hva real (Lir.env_insert_self ..) hslot hkeepB
      (fun _ _ h => h) tail, rfl⟩
  rw [fn, label, pos]
  exact assign_arg_star targetLookup held hC opened rfl

end IxCC.Cfg.Rc.Proof.Array.Cells
