import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel
import IxCC.Cfg.Rc.Proof.Array.CellsSlow
import IxCC.Rt.Rc.Array.Proof.DecArr
import IxCC.Rt.Rc.Array.Proof.FreeLeaf
import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.BasicSteps

/-! # Reference-count markers at `Heap true`: `inc` and `dec` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

On the cells route the cursor runs over the consumed program, where a counted `inc x` marker is
the call `.bind d (.fir (.call incWrapper [.var x, .lit (.nat 1)]))` and a counted release
`dec x` is `.bind d (.fir (.call decWrapper [.var x]))` (`ArrayNative.consume`). Their operands
reach the call as they are (a tagged register, a literal below `2^63`), so the cell lowering emits
the one statement `.call [d] g las` (`instrCells_tagCall`, `CellsCursor.step_tagCall`).

* `cells_inc_step`: the increment wrapper over `Procs.inc`. A counted cell's count goes up by one;
  an immediate is left alone, as `Own.Rc.inc` leaves a literal. The run stops otherwise only with
  `.heap` (a saturated count).
* `cells_dec_step`: the release wrapper over `Gen.decArr`. A counted value is released
  (`Own.Rc.dropAll`; a natural's counted leaf cell like any other cell), an immediate is left
  alone.

The register relation `CellsEnvRel` carries over: the marker binds no source register, and the
dummy `d` is absent from the source environment. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady ArrKindsPreserved IncStep Returns0 Returns1
  decArrEnv)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## Failures -/

/-- A run that reaches the resource stop `.heap` is a `FailsHeap` run. -/
theorem failsHeap_of_reaches {lp : Lir.Program} {s : Lir.State} {clock : Nat}
    (h : Sem.Reaches (Lir.semStep lp) s clock (.resource .heap)) : FailsHeap lp s := by
  obtain ⟨cost, terminal, trace, _, final⟩ :=
    (Sem.Reaches.iff_final (by simp : (Sem.Result.resource Sem.Resource.heap :
      Sem.Result (List Lir.Word × X86.Memory)) ≠ .timeout)).mp h
  refine ⟨cost, terminal, trace, ?_⟩
  generalize outcome : Lir.semStep lp terminal = result at final
  cases final
  rfl

/-! ## Operands that need no coercion -/

/-- An operand that reaches a tagged position as it is: a tagged register or a literal below
`2^63`. -/
def TagArg (R : Rt.NatCells.CellTables) (f : Fir.FunId) : Fir.Arg → Prop
  | .var y => R.varWidth f y = none
  | .lit (.nat k) => k < 2 ^ 63
  | _ => False

/-- The operand of a `TagArg`: the register, or the literal's immediate `2k + 1`. -/
def tagArg : Fir.Arg → Lir.Arg
  | .var y => .v y
  | .lit (.nat k) => .imm (UInt64.ofNat (2 * k + 1))
  | _ => .imm 1

theorem toTagged_tagArg {f : Fir.FunId} {R : Rt.NatCells.CellTables} {a : Fir.Arg} (st : St)
    (h : TagArg R f a) :
    (Rt.NatCells.toTagged f R a).run st = .ok (some (tagArg a), st) := by
  cases a with
  | var y =>
    change (LowerRaw.toTagged f R.toRawTables (.var y)).run st = _
    simp only [TagArg] at h
    simp only [LowerRaw.toTagged]
    rw [show R.toRawTables.varWidth f y = R.varWidth f y from rfl, h]
    rfl
  | lit l =>
    cases l with
    | nat k =>
      simp only [TagArg] at h
      simp only [Rt.NatCells.toTagged, Rt.NatCells.natLitCells, natWord_of_lt h, tagArg]
      rfl
    | str s => exact h.elim
  | erased => exact h.elim

/-- **Tagged operands emit no code**: `coerceArgs` at tagged positions returns their registers and
immediates and leaves the lowering state as it is. -/
theorem coerceArgs_tagArgs {f : Fir.FunId} {R : Rt.NatCells.CellTables} :
    ∀ {ws : List (Option Src.Width)} {as : List Fir.Arg} (st : St),
      (∀ w ∈ ws, w = none) → (∀ a ∈ as, TagArg R f a) →
      (Rt.NatCells.coerceArgs f R ws as).run st = .ok (some (as.map tagArg), st)
  | _, [], _, _, _ => rfl
  | ws, a :: as, st, hws, has => by
    have hhead : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws => exact hws w List.mem_cons_self
    have hws' : ∀ w ∈ ws.tail, w = none := by
      cases ws with
      | nil => intro w h; cases h
      | cons w ws => exact fun w' h => hws w' (List.mem_cons_of_mem _ h)
    simp only [Rt.NatCells.coerceArgs]
    refine run_bind_of (x := some (tagArg a)) (s₁ := st) ?_ ?_
    · rw [hhead]
      exact toTagged_tagArg st (has a List.mem_cons_self)
    · refine run_bind_of (coerceArgs_tagArgs st hws' fun b hb => has b (List.mem_cons_of_mem _ hb))
        ?_
      rfl

/-- An immediate value contributes no heap references. -/
theorem ImmVal.refsIn_eq_zero {v : Own.RVal} (hv : ImmVal v) (k : Nat) :
    Own.Rc.refsIn k [v] = 0 := by
  rcases hv with ⟨n, _, rfl⟩ | ⟨c, rfl⟩ <;> simp [Own.Rc.refsIn]

/-- Incrementing an immediate value leaves the heap unchanged. -/
theorem ImmVal.inc_eq {H : Own.Heap true} {v : Own.RVal} (hv : ImmVal v) :
    Own.Rc.inc H v 1 = some H := by
  rcases hv with ⟨n, _, rfl⟩ | ⟨c, rfl⟩ <;> simp [Own.Rc.inc, Own.Rc.changeCount]

/-- Releasing an immediate value leaves the heap unchanged. -/
theorem ImmVal.dropAll_eq {H : Own.Heap true} {v : Own.RVal} (hv : ImmVal v) :
    Own.Rc.dropAll H [v] = some H := by
  rcases hv with ⟨n, _, rfl⟩ | ⟨c, rfl⟩ <;>
    (rw [Own.Rc.dropAll]; simp only [Own.Rc.releaseOne]; rw [Own.Rc.dropAll])

/-- **An elided RC marker at a cell-lowering position**: `instrRaw` emits zero LIR statements, so
the cursor advances past the source marker while the target frame stays unchanged. -/
theorem CellsCursor.step_elidedRcCall {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g as)) :: tail)
    (helide : Rt.NatCells.isElidedRcCall R source.fn g as = true) :
    CellsCursor R P lp { source with rest := tail } target := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  have lowered : (Rt.NatCells.instrRaw source.fn R (.bind d (.fir (.call g as)))).run state =
      .ok (true, state) := by
    simp only [Rt.NatCells.instrRaw, helide, ↓reduceIte]
    rfl
  obtain ⟨b₁, st₁, hi, hk⟩ := restCells_cons lowering unfused
  rw [lowered] at hi
  simp only [Except.ok.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  exact ⟨fd, block, function, starts, off, chunk, state, final,
    lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
    labeled, opened, fresh,
    ⟨pre ++ [.bind d (.fir (.call g as))], by simpa using body⟩, fn, label, pos⟩

/-- **The cell lowering of a call on tagged operands** with a tagged destination and a tagged
result: the one statement `.call [d] g las`. -/
theorem instrCells_tagCall {f : Fir.FunId} {R : Rt.NatCells.CellTables} {d g : Nat}
    {as : List Fir.Arg} (st : St)
    (hnoElide : Rt.NatCells.isElidedRcCall R f g as = false)
    (hws : ∀ w ∈ R.paramWidths g 0, w = none) (has : ∀ a ∈ as, TagArg R f a)
    (hd : R.varWidth f d = none) (hg : R.retWidth g = none) :
    (Rt.NatCells.instrRaw f R (.bind d (.fir (.call g as)))).run st =
      .ok (true, { st with acc := .call [d] g (as.map tagArg) :: st.acc }) := by
  simp only [Rt.NatCells.instrRaw, hnoElide, Bool.false_eq_true, ↓reduceIte,
    withCoercedArgsSat_all_none _ _ _ _ _ _ hws, Rt.NatCells.withCoercedArgs]
  refine run_bind_of (coerceArgs_tagArgs st hws has) ?_
  simp only [hd, hg]
  rfl

/-- **A call on tagged operands at a cell-lowering position**: the target block holds the call
`.call [d] g las` at the cursor, the operands are live, and after the call the cursor is at the
next instruction, for any registers. -/
theorem CellsCursor.step_tagCall {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d g : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g as)) :: tail)
    (hnoElide : Rt.NatCells.isElidedRcCall R source.fn g as = false)
    (hws : ∀ w ∈ R.paramWidths g 0, w = none) (has : ∀ a ∈ as, TagArg R source.fn a)
    (hd : R.varWidth source.fn d = none) (hg : R.retWidth g = none) :
    ∃ (function : Lir.Func) (blk : Lir.Block) (hpos : target.pos < blk.body.size),
      lp.funcs[target.fn]? = some function ∧ function.blocks[target.label]? = some blk ∧
      blk.body[target.pos] = .call [d] g (as.map tagArg) ∧
      (∀ a ∈ as, LiveArg (Fused R.base fd) a) ∧
      ∀ (env : Lir.Env) (dsts : List Nat), CellsCursor R P lp { source with rest := tail }
        { fn := target.fn, label := target.label, pos := target.pos + 1, env, dsts } := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  have lowered := instrCells_tagCall (f := source.fn) state hnoElide hws has hd hg
  obtain ⟨b₁, st₁, hi, hk⟩ := restCells_cons lowering unfused
  rw [lowered] at hi
  simp only [Except.ok.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
  have nextExt := (restCells_grows rest labeled' opened').ext extension
  obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
    holds_open held [Lir.Stmt.call [d] g (as.map tagArg)] state.fresh nextExt opened
  have hposN : state.acc.length < output.body.size := by
    rw [← Array.length_toList, hstmts]; simp
  have hstmt : output.body[state.acc.length] = .call [d] g (as.map tagArg) := by
    rw [← Array.getElem_toList (h := hposN)]; simp only [hstmts]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
  rw [fn, label, pos]
  refine ⟨function, output, hposN, targetLookup, hblk, hstmt, hlive, fun env dsts => ?_⟩
  exact ⟨fd, block, function, starts, off, chunk,
    { state with acc := .call [d] g (as.map tagArg) :: state.acc }, final,
    lookup, blockLookup, targetLookup, layout, start, held, rest, extension,
    labeled', opened', Nat.le_trans fresh grows.fresh,
    ⟨pre ++ [.bind d (.fir (.call g as))], by simpa using body⟩, rfl, rfl, by simp⟩

/-! ## The register relation across a marker -/

/-- **A marker keeps the register relation**: it binds no source register, and its dummy result
lands in a register absent from the source environment. -/
theorem CellsEnvRel.insert_absent {R : Rt.NatCells.CellTables} {W : WordDefs.WordDefs}
    {fd : Cfg.Fun} {addresses : AddressMap} {bound : Nat} {fr : Cfg.Frame}
    {target : Lir.Env} (h : CellsEnvRel R W fd addresses bound fr target) {d : Nat}
    (absent : fr.env.get? d = none) (w : Word) (tail : List Cfg.Instr) :
    CellsEnvRel R W fd addresses bound { fr with rest := tail } (target.insert d w) := by
  have hne : ∀ {x v}, fr.env.get? x = some v → d ≠ x := fun hx heq => by
    subst heq; rw [absent] at hx; cases hx
  exact
    { words := ⟨h.words.dom, fun hx hD =>
        let ⟨a, hw, ht⟩ := h.words.word hx hD
        ⟨a, hw, by rw [Lir.env_insert_ne _ _ (hne hx)]; exact ht⟩⟩
      raws := h.raws.agree fun hx _ => Lir.env_insert_ne _ _ (hne hx)
      imm := h.imm
      wl := h.wl }

/-! ## The runtime ABI of the cell tables -/

theorem cellsTablesOf_paramWidths_ge (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g b : Nat}
    (hg : P.base.size ≤ g) :
    (cellsTablesOf F P pairs slow).paramWidths g b =
      (arrRawTablesOf F P pairs).paramWidths g b := by
  rw [arrRawTablesOf_paramWidths_ge F P pairs hg]
  have hnot : ¬ g < (layoutOf P).sourceCount := by simp [layoutOf]; omega
  rw [cellsTablesOf_eq]
  simp [NatCells.cellTables, ArrayNative.rawTables, hnot]

theorem cellsTablesOf_retWidth_ge (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) {g : Nat}
    (hg : P.base.size ≤ g) :
    (cellsTablesOf F P pairs slow).retWidth g = (arrRawTablesOf F P pairs).retWidth g := by
  rw [arrRawTablesOf_retWidth_ge F P pairs hg]
  have hnot : ¬ g < (layoutOf P).sourceCount := by simp [layoutOf]; omega
  rw [cellsTablesOf_eq]
  simp [NatCells.cellTables, ArrayNative.rawTables, hnot]

/-- The increment wrapper's call takes and returns tagged words. -/
theorem cellsTablesOf_inc_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths P.base.size 0, w = none) ∧
    (cellsTablesOf F P pairs slow).retWidth P.base.size = none := by
  rw [cellsTablesOf_paramWidths_ge F P pairs slow (Nat.le_refl _),
    cellsTablesOf_retWidth_ge F P pairs slow (Nat.le_refl _), (arrRawTablesOf_inc_abi F P pairs).1,
    (arrRawTablesOf_inc_abi F P pairs).2]
  exact ⟨(fun _ h => nomatch h), rfl⟩

/-- The release wrapper's call takes and returns tagged words. -/
theorem cellsTablesOf_dec_abi (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths (P.base.size + 1) 0, w = none) ∧
    (cellsTablesOf F P pairs slow).retWidth (P.base.size + 1) = none := by
  have hge : P.base.size ≤ P.base.size + 1 := by omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hge, cellsTablesOf_retWidth_ge F P pairs slow hge,
    (arrRawTablesOf_dec_abi F P pairs).1, (arrRawTablesOf_dec_abi F P pairs).2]
  exact ⟨(fun _ h => nomatch h), rfl⟩

/-! ## `inc` -/

/-- **The counted increment of a register at `Heap true`.** The call
`.bind d (.fir (.call g [.var x, .lit (.nat 1)]))` of the increment wrapper `g` over `Procs.inc`
increments the value of `x`: the owned heap moves to `Own.Rc.inc H value 1` under the allocator
invariant, the external counts gaining the value's reference, and the cursor and the register
relation move past the marker. Otherwise the run stops with `.heap` (a saturated count). -/
theorem cells_inc_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d x g p : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g [.var x, .lit (.nat 1)])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dummy : R.varWidth source.fn d = none)
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.Native.incrementWrapper p))
    (hproc : lp.funcs[p]? = some Rt.Rc.Procs.inc)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (himm : R.slow.inc = some g →
      (R.immVar source.fn x = true ∨ R.below63 source.fn x = true) → ImmVal value)
    (permission : Own.Rc.CanDup H value) (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem ext ctx base bump limit slots lists)
    {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ H' mem' cost after, after.dsts = [] ∧ Own.Rc.inc H value 1 = some H' ∧
      UnifiedAllocatorReady H' addresses mem' (fun k => ext k + Own.Rc.refsIn k [value]) ctx base
        bump limit slots lists ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧
      LiveBack H H' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail } after ∧
      CellsEnvRel R W fd addresses bound { source with rest := tail } after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  cases hel : Rt.NatCells.isElidedRcCall R source.fn g [.var x, .lit (.nat 1)] with
  | true =>
    have hel' := hel
    simp only [Rt.NatCells.isElidedRcCall, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hel'
    have hv : ImmVal value := himm hel'.1 hel'.2
    exact .inl ⟨H, mem, 0, target, running, hv.inc_eq,
      ready.congr_external (funext fun k => by rw [hv.refsIn_eq_zero, Nat.add_zero]),
      ArrKindsPreserved.refl H addresses mem, LiveBack.refl H, .refl _,
      CellsCursor.step_elidedRcCall lookup cursor head hel,
      ⟨env.words, env.raws, env.imm, env.wl⟩⟩
  | false =>
  have has : ∀ a ∈ [Fir.Arg.var x, .lit (.nat 1)], TagArg R source.fn a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact tagged
    · show (1 : Nat) < 2 ^ 63
      decide
  obtain ⟨function, blk, hpos, hF, hb, hst, hlive, hcur⟩ :=
    CellsCursor.step_tagCall lookup cursor head hel hparams has dummy hret
  have hst' : blk.body[target.pos] = .call [d] g [.v x, .imm 3] := by rw [hst]; rfl
  have hnotOm : ¬ RawW.OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
    rintro (hf | hr)
    · exact hlive (.var x) List.mem_cons_self x rfl hf
    · simp [tagged] at hr
  obtain ⟨w, hcw, hx⟩ := env.words.word frameLookup hnotOm
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  simp only at hF hb hpos hst' hcur hx env
  have ha1 : Lir.evalArgs tenv [.v x, .imm 3] = some [w, 3] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hb1 : Lir.bindParams {} (Cfg.Rc.Native.incrementWrapper p).params [w, 3] =
      some ((({} : Lir.Env).insert 0 w).insert 1 3) := by
    simp [Cfg.Rc.Native.incrementWrapper, Lir.bindParams]
  have cont : ∀ (H1 : Own.Heap true) (mem1 : Memory), IncStep mem w mem1 →
      Own.Rc.inc H value 1 = some H1 →
      UnifiedAllocatorReady H1 addresses mem1 (fun k => ext k + Own.Rc.refsIn k [value]) ctx base
        bump limit slots lists →
      ArrKindsPreserved H H1 addresses addresses mem mem1 →
      ∃ (H' : Own.Heap true) (mem' : Memory) (cost : Nat) (after : Lir.Frame),
        after.dsts = [] ∧ Own.Rc.inc H value 1 = some H' ∧
        UnifiedAllocatorReady H' addresses mem' (fun k => ext k + Own.Rc.refsIn k [value]) ctx
          base bump limit slots lists ∧
        ArrKindsPreserved H H' addresses addresses mem mem' ∧
        LiveBack H H' ∧
        Sem.Star (Lir.semStep lp)
          { mem, ctx, stack := { fn := tfn, label := tlabel, pos := tpos, env := tenv } :: callers }
          cost { mem := mem', ctx, stack := after :: callers } ∧
        CellsCursor R P lp { source with rest := tail } after ∧
        CellsEnvRel R W fd addresses bound { source with rest := tail } after.env := by
    intro H1 mem1 hstep hinc ready1 kinds1
    refine ⟨H1, mem1, 1 + 0 + 1,
      { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert d 1 }, rfl, hinc, ready1,
      kinds1, LiveBack.of_inc hinc, ?_, hcur _ [], env.insert_absent absent 1 tail⟩
    exact Rt.Rc.Array.star_call1 hF hb hpos hst' ha1 hwrap hb1
      (incWrapper_returns hwrap hproc hstep) (.refl _)
  rcases ready.inc_or_fails hproc hcw permission with
      ⟨H1, mem1, hinc, hstep, ready1, _, _⟩ | hfail
  · exact .inl (cont H1 mem1 hstep hinc ready1
      (inc_arrKinds ready hcw (fun l hl => canDup_live (hl ▸ permission)) hinc hstep))
  · exact .inr (failsHeap_of_reaches (Sem.Reaches.star
      (incCall_enter hF hb hwrap hproc hpos hst' hx mem ctx callers) (hfail _ 0)))

/-! ## `dec` -/

/-- The release wrapper (`decrementWrapper p`) over a return of `Gen.decArr`: the result `1`, one
more charge. -/
theorem decWrapper_returns {lp : Lir.Program} {g p : Nat}
    (hg : lp.funcs[g]? = some (Cfg.Rc.Native.decrementWrapper p))
    (hp : lp.funcs[p]? = some Rt.Rc.Gen.decArr) {mem mem' : Memory} {ctx x : Word} {c : Nat}
    (h : Returns0 lp p (decArrEnv x) mem ctx c mem') :
    Returns1 lp g (({} : Lir.Env).insert 0 x) mem ctx (c + 0 + 1) 1 mem' := by
  have hargs : Lir.evalArgs (({} : Lir.Env).insert 0 x) [.v 0] = some [x] := by
    eval_args
  have hbind : Lir.bindParams {} Rt.Rc.Gen.decArr.params [x] = some (decArrEnv x) := by
    first | rfl | simp [Rt.Rc.Gen.decArr, Lir.bindParams, decArrEnv]
  refine Rt.Rc.Array.returns1_of_star
    (blk := { body := #[.call [] p [.v 0]], term := .ret [.imm 1] })
    (lbl := 0) (a := .imm 1) (env' := ({} : Lir.Env).insert 0 x) hg rfl rfl rfl (fun rest => ?_)
  exact Rt.Rc.Array.star_call0 (c' := 0) hg rfl (by simp [Cfg.Rc.Native.decrementWrapper]) rfl
    hargs hp hbind h (.refl _)

/-- **The counted release of a register at `Heap true`.** The call
`.bind d (.fir (.call g [.var x]))` of the release wrapper `g` over `Gen.decArr` releases the value
of `x`: the owned heap moves to `Own.Rc.dropAll H [value]` under the allocator invariant, the
external counts giving up the value's reference. A counted cell, a natural's leaf cell among
them, is released; an immediate is left alone. The release cannot fail. -/
theorem cells_dec_step {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d x g p : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g [.var x])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dummy : R.varWidth source.fn d = none)
    (hwrap : lp.funcs[g]? = some (Cfg.Rc.Native.decrementWrapper p))
    (hproc : lp.funcs[p]? = some Rt.Rc.Gen.decArr)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (himm : (R.slow.dec = some g ∨ R.slow.freeLeaf = some g) →
      (R.immVar source.fn x = true ∨ R.below63 source.fn x = true) → ImmVal value)
    (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ H' mem' slots' lists' cost after, after.dsts = [] ∧ Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' ext ctx base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧ LiveBack H H' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail } after ∧
      CellsEnvRel R W fd addresses bound { source with rest := tail } after.env := by
  cases hel : Rt.NatCells.isElidedRcCall R source.fn g [.var x] with
  | true =>
    have hel' := hel
    simp only [Rt.NatCells.isElidedRcCall, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hel'
    have hv : ImmVal value := himm hel'.1 hel'.2
    exact ⟨H, mem, slots, lists, 0, target, running, hv.dropAll_eq,
      ready.congr_external (funext fun k => by rw [hv.refsIn_eq_zero, Nat.add_zero]),
      ArrKindsPreserved.refl H addresses mem, LiveBack.refl H, .refl _,
      CellsCursor.step_elidedRcCall lookup cursor head hel,
      ⟨env.words, env.raws, env.imm, env.wl⟩⟩
  | false =>
  have has : ∀ a ∈ [Fir.Arg.var x], TagArg R source.fn a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact tagged
  obtain ⟨function, blk, hpos, hF, hb, hst, hlive, hcur⟩ :=
    CellsCursor.step_tagCall lookup cursor head hel hparams has dummy hret
  have hst' : blk.body[target.pos] = .call [d] g [.v x] := by rw [hst]; rfl
  have hnotOm : ¬ RawW.OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
    rintro (hf | hr)
    · exact hlive (.var x) List.mem_cons_self x rfl hf
    · simp [tagged] at hr
  obtain ⟨w, hcw, hx⟩ := env.words.word frameLookup hnotOm
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  simp only at hF hb hpos hst' hcur hx env
  have ha1 : Lir.evalArgs tenv [.v x] = some [w] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hb1 : Lir.bindParams {} (Cfg.Rc.Native.decrementWrapper p).params [w] =
      some (({} : Lir.Env).insert 0 w) := by
    simp [Cfg.Rc.Native.decrementWrapper, Lir.bindParams]
  obtain ⟨H', mem', slots', lists', charges, -, hdrop, ready', _, htag, hret0⟩ :=
    Rt.Rc.Array.decArr_release_unified_tags_kept hproc ready hcw
  refine ⟨H', mem', slots', lists', (charges + 0 + 1) + 0 + 1,
    { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert d 1 }, rfl, hdrop, ready',
    Rt.Rc.Array.TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag,
    LiveBack.of_dropAll H [value] hdrop, ?_, hcur _ [], env.insert_absent absent 1 tail⟩
  exact Rt.Rc.Array.star_call1 (c := charges + 0 + 1) (c' := 0) hF hb hpos hst' ha1 hwrap hb1
    (decWrapper_returns hwrap hproc hret0) (.refl _)

/-! ## The static drop -/

/-- The static drop's call takes and returns tagged words. -/
theorem cellsTablesOf_freeLeaf_abi (F : Fir.Program) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (slow : Rt.NatCells.NatSlow) :
    (∀ w ∈ (cellsTablesOf F P pairs slow).paramWidths (ArrayNative.freeLeafId (layoutOf P)) 0,
      w = none) ∧
    (cellsTablesOf F P pairs slow).retWidth (ArrayNative.freeLeafId (layoutOf P)) = none := by
  have hge : P.base.size ≤ ArrayNative.freeLeafId (layoutOf P) := by
    simp [ArrayNative.freeLeafId, ArrayNative.arrBase, Layout.init, Layout.incProc, layoutOf]
    omega
  rw [cellsTablesOf_paramWidths_ge F P pairs slow hge, cellsTablesOf_retWidth_ge F P pairs slow hge,
    (arrRawTablesOf_freeLeaf_abi F P pairs).1, (arrRawTablesOf_freeLeaf_abi F P pairs).2]
  exact ⟨(fun _ h => nomatch h), rfl⟩

/-- **A static drop at `Heap true`.** The call `.bind d (.fir (.call g [.var x]))` of
`Gen.freeLeaf` releases the value of `x`, which is an immediate or the only reference to a cell
without references (`hleaf`, as in `arr_free_marker_step`). The release cannot fail. -/
theorem cells_free_step {R : Rt.NatCells.CellTables}
    {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {d x g : Nat} {tail : List Cfg.Instr}
    (head : source.rest = .bind d (.fir (.call g [.var x])) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (tagged : R.varWidth source.fn x = none) (dummy : R.varWidth source.fn d = none)
    (hproc : lp.funcs[g]? = some Rt.Rc.Gen.freeLeaf)
    {H : Own.Heap true} {value : Own.RVal} (frameLookup : source.env.get? x = some value)
    (himm : (R.slow.dec = some g ∨ R.slow.freeLeaf = some g) →
      (R.immVar source.fn x = true ∨ R.below63 source.fn x = true) → ImmVal value)
    (hleaf : ∀ l, value = .loc l → ∃ body, H.cell? l = some (.live 1 .dyn body) ∧
      ∀ k, Own.Rc.refsIn k body.fields = 0)
    (absent : source.env.get? d = none)
    {addresses : AddressMap} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {slots : List Slot} {lists : Nat → List Word}
    (ready : UnifiedAllocatorReady H addresses mem (fun k => ext k + Own.Rc.refsIn k [value]) ctx
      base bump limit slots lists)
    {bound : Nat}
    (env : CellsEnvRel R W fd addresses bound source target.env)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    ∃ H' mem' slots' lists' cost after, after.dsts = [] ∧ Own.Rc.dropAll H [value] = some H' ∧
      UnifiedAllocatorReady H' addresses mem' ext ctx base bump limit slots' lists' ∧
      ArrKindsPreserved H H' addresses addresses mem mem' ∧ LiveBack H H' ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      CellsCursor R P lp { source with rest := tail } after ∧
      CellsEnvRel R W fd addresses bound { source with rest := tail } after.env := by
  cases hel : Rt.NatCells.isElidedRcCall R source.fn g [.var x] with
  | true =>
    have hel' := hel
    simp only [Rt.NatCells.isElidedRcCall, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hel'
    have hv : ImmVal value := himm hel'.1 hel'.2
    exact ⟨H, mem, slots, lists, 0, target, running, hv.dropAll_eq,
      ready.congr_external (funext fun k => by rw [hv.refsIn_eq_zero, Nat.add_zero]),
      ArrKindsPreserved.refl H addresses mem, LiveBack.refl H, .refl _,
      CellsCursor.step_elidedRcCall lookup cursor head hel,
      ⟨env.words, env.raws, env.imm, env.wl⟩⟩
  | false =>
  have has : ∀ a ∈ [Fir.Arg.var x], TagArg R source.fn a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    exact tagged
  obtain ⟨function, blk, hpos, hF, hb, hst, hlive, hcur⟩ :=
    CellsCursor.step_tagCall lookup cursor head hel hparams has dummy hret
  have hst' : blk.body[target.pos] = .call [d] g [.v x] := by rw [hst]; rfl
  have hnotOm : ¬ RawW.OmitW (R.varWidth source.fn) (Fused R.base fd) x := by
    rintro (hf | hr)
    · exact hlive (.var x) List.mem_cons_self x rfl hf
    · simp [tagged] at hr
  obtain ⟨w, hcw, hx⟩ := env.words.word frameLookup hnotOm
  obtain ⟨tfn, tlabel, tpos, tenv, tdsts⟩ := target
  simp only at running
  subst running
  simp only at hF hb hpos hst' hcur hx env
  have ha1 : Lir.evalArgs tenv [.v x] = some [w] := by
    simp [Lir.evalArgs, Lir.Arg.eval, hx]
  have hb1 : Lir.bindParams {} Rt.Rc.Gen.freeLeaf.params [w] = some (decArrEnv w) := by
    first | rfl | simp [Rt.Rc.Gen.freeLeaf, Lir.bindParams, decArrEnv]
  obtain ⟨H', mem', slots', lists', -, -, hdrop, ready', -, htag, hret1⟩ :=
    Rt.Rc.Array.freeLeaf_release_unified_kept hproc ready hcw hleaf
  refine ⟨H', mem', slots', lists', 0 + 0 + 1,
    { fn := tfn, label := tlabel, pos := tpos + 1, env := tenv.insert d 1 }, rfl, hdrop, ready',
    Rt.Rc.Array.TagPreserved.to_arrKindsPreserved (fun _ _ => rfl) htag,
    LiveBack.of_dropAll H [value] hdrop, ?_, hcur _ [], env.insert_absent absent 1 tail⟩
  exact Rt.Rc.Array.star_call1 (c := 0) (c' := 0) hF hb hpos hst' ha1 hproc hb1 hret1 (.refl _)

end IxCC.Cfg.Rc.Proof.Array.Cells
