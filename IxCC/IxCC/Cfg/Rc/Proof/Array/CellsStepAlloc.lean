import IxCC.Cfg.Rc.Proof.Array.CellsRcIncDec
import IxCC.Cfg.Rc.Proof.Array.CellsCtlCoerce
import IxCC.Cfg.Rc.Proof.Array.CellsEnvInsert
import IxCC.Cfg.Rc.Proof.Array.CellsHeapSteps
import IxCC.Cfg.Rc.Proof.Array.CellsSlowTrans
import IxCC.Cfg.Rc.Proof.Array.CellsStored

/-! # Constructor allocation at `Heap true` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

On the cells route the cursor runs over the consumed program. A field-less constructor stays the
instruction `.bind x (.alloc c [] kind)`, which the cell lowering turns into the one statement
`x := ctor0Word c.tag` (`CellsCursor.step_alloc`). A constructor with fields has become the call
`.bind x (.fir (.call g as))` of its allocation wrapper `g` (`ArrayNative.consume`), whose
parameters are tagged: the cell lowering coerces the operands to tagged words
(`Rt.NatCells.coerceArgs`) and emits `.call [x] g las` (`cells_alloc_step`).

* `cells_alloc_wrapper_step`: the wrapper's run at `Heap true` keeps every static leaf cell and its
  reserved slot.
* `cellSlots_stored`: an operand at a tagged position whose value is not a big literal
  (`StoredNotBigLit`) carries the value's `valueWord`, which is what the new cell's fields must
  hold.
* `cells_alloc_step`: the coercion, the call and the wrapper together: the owned heap moves to
  `H.alloc .rc { ctor, fields }` as a `SlowStep`, and the cursor and the register relation move past
  the binding; or the run stops with heap exhaustion. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (UnifiedAllocatorReady ArrKindsPreserved placeAddr)
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The allocation wrapper -/

/-- **The constructor allocation wrapper at `Heap true`**: `arr_alloc_ctor_wrapper_step'`, and the
allocation, which writes only the allocator's bytes and the fresh cell and keeps every reserved
slot, keeps the static leaf cells of `S` and their slots. -/
theorem cells_alloc_wrapper_step
    {lp : Lir.Program} {wrapper procedure destination : Nat} {env : Lir.Env}
    {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} {external : Nat → Nat}
    {ctor : Fir.CtorInfo} {fields : List Own.RVal} {words : Nat → Word}
    {context base bump limit : Word} {slots : List Slot} {lists : Nat → List Word}
    (hHok : Own.Rc.HeapOk H)
    (hready : UnifiedAllocatorReady H addresses mem (fun k => external k + Own.Rc.refsIn k fields)
      context base bump limit slots lists)
    (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields) (htag : ctor.tag ≤ Rt.maxTag)
    (hneArr : ctor.key ≠ .arr) (hlen : fields.length = ctor.arity)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[wrapper]? = some (allocationWrapper procedure ctor.arity))
    (hproc : lp.funcs[procedure]? =
      some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)))
    (henv : ∀ i < ctor.arity, env[i]? = some (words i))
    (hvals : ∀ j v, fields[j]? = some v → valueWord addresses v = some (words j))
    {S : StaticSet} (statics : StaticNatCells mem S) (home : StaticHome slots S)
    (caller : Lir.Frame) (callers : List Lir.Frame) (hdest : caller.dsts = [destination]) :
    (∃ address bump' mem' slots' lists',
      UnifiedAllocatorReady (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
        mem' (fun k => external k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields }).1])
        context base bump' limit slots' lists' ∧
      ArrKindsPreserved H (H.alloc .rc { ctor, fields }).2 addresses
        (placeAddr addresses H.size address) mem mem' ∧
      StaticNatCells mem' S ∧ StaticHome slots' S ∧
      Sem.Star (Lir.semStep lp)
        { mem, ctx := context,
          stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers } 1
        { mem := mem', ctx := context,
          stack := { caller with env := caller.env.insert destination address, dsts := [] } ::
            callers }) ∨
    Sem.Reaches (Lir.semStep lp)
      { mem, ctx := context,
        stack := { fn := wrapper, label := 0, pos := 0, env } :: caller :: callers }
      1 (.resource .heap) := by
  rcases arr_alloc_ctor_wrapper_step' hHok hready hpos hsmall htag hneArr hlen hnobj hnsc hshared
      hwrap hproc henv hvals caller callers hdest with
    ⟨address, bump', mem', slots', lists', _, hstep, hfr, hkept, hready', hak, hstar⟩ | hfail
  · exact .inl ⟨address, bump', mem', slots', lists', hready', hak,
      StaticNatCells.of_alloc hready.idle hready.toArrayAllocator statics home hstep hfr,
      home.mono hkept, hstar⟩
  · exact .inr hfail

/-! ## Stored operands -/

/-- **Words of stored values**: at tagged positions, the word of a value that is not a big literal
is its `valueWord`. -/
theorem cellSlots_stored {addresses : AddressMap} {S : StaticSet}
    {ws : List (Option Src.Width)} {vs : List Own.RVal} {wds : List Word}
    (h : CellSlots addresses S ws vs wds) (hws : ∀ w ∈ ws, w = none)
    (stored : StoredNotBigLit addresses vs) :
    ∀ j v, vs[j]? = some v → valueWord addresses v = some (wds.getD j 0) := by
  revert hws stored
  induction h with
  | nil => intro _ _ j v hj; simp at hj
  | @cons ws v0 vs w0 wds hhd _ ih =>
    intro hws stored j v hj
    have hhead : ws.headD none = none := by
      cases ws with
      | nil => rfl
      | cons w ws => exact hws w List.mem_cons_self
    have hws' : ∀ w ∈ ws.tail, w = none := by
      cases ws with
      | nil => intro w h; cases h
      | cons w ws => exact fun w' h => hws w' (List.mem_cons_of_mem _ h)
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      rw [← hj]
      have hcw : CellWord addresses S v0 w0 := by
        have h' := hhd
        rw [hhead] at h'
        exact h'
      obtain ⟨w', hw'⟩ := stored v0 List.mem_cons_self
      rcases hcw with hvw | ⟨n, rfl, hge, -⟩
      · simpa using hvw
      · exfalso
        have hlt := natWord_lt (show natWord n = some w' from hw')
        unfold Own.natCellMin at hge
        omega
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      simpa using ih hws' (fun u hu => stored u (List.mem_cons_of_mem _ hu)) j v hj

/-! ## A field-less constructor -/

/-- **A field-less constructor at a cell-lowering position**: the binding
`.bind x (.alloc c as kind)` with `c.fieldless` evaluates to `.ctor0 c` without touching the heap,
and its code is the one statement `x := ctor0Word c.tag`; the cursor and the register relation
move past it. -/
theorem CellsCursor.step_alloc {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {addresses : AddressMap} {S : StaticSet} {bound : Nat}
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    {x : Nat} {c : Fir.CtorInfo} {as : List Fir.Arg} {kind : Own.Kind} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.alloc c as kind) :: tail)
    (hfl : c.fieldless = true) (hxTagged : R.varWidth source.fn x = none) (real : x < bound)
    {pol : Own.AllocPol} {T : Own.Tables} {H H' : Own.Heap true} {v : Own.RVal}
    (effect : Own.evalRhs pol T source.env H (.alloc c as kind) = .ok (v, H'))
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd) (source.env.insert x v))
    (hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord v)
    (mem : Memory) (ctx : Word) (callers : List Lir.Frame) :
    H' = H ∧ v = .ctor0 c ∧ ∃ after : Lir.Frame, after.dsts = [] ∧
      Sem.Star (Lir.semStep lp)
        (Lir.atState mem ctx target.fn target.label target.pos target.env callers) 0
        (Lir.atState mem ctx after.fn after.label after.pos after.env callers) ∧
      CellsCursor R P lp { source with rest := tail, env := source.env.insert x v } after ∧
      CellsEnvRel R W fd addresses S bound { source with rest := tail, env := source.env.insert x v }
        after.env := by
  have harity : c.arity = 0 := by simpa [Fir.CtorInfo.fieldless] using hfl
  obtain ⟨rfl, rfl, rfl⟩ : v = .ctor0 c ∧ H' = H ∧ as = [] := by
    cases hvs : Own.evalArgs source.env as with
    | none => simp [Own.evalRhs, hvs] at effect
    | some vs =>
      simp only [Own.evalRhs, hvs] at effect
      by_cases hlen : vs.length = c.arity
      · simp only [hlen, hfl, ↓reduceIte] at effect
        cases effect
        refine ⟨rfl, rfl, List.eq_nil_of_length_eq_zero ?_⟩
        have := Own.evalArgs_length source.env hvs
        omega
      · simp [hlen] at effect
  refine ⟨rfl, rfl, ?_⟩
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
  obtain ⟨b₁, st₁, hi, hk⟩ := restCells_cons lowering unfused
  have hi' := hi
  simp only [Rt.NatCells.instrRaw, Rt.NatCells.withCoercedArgs] at hi'
  obtain ⟨o, stA, hco, hrest⟩ := run_bind hi'
  simp only [Rt.NatCells.coerceArgs, StateT.run, pure,
    StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hco
  obtain ⟨rfl, rfl⟩ := hco
  dsimp only at hrest
  obtain ⟨u, stB, hal, hpure⟩ := run_bind hrest
  simp only [StateT.run, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpure
  obtain ⟨rfl, rfl⟩ := hpure
  obtain ⟨_, _, _, _, htag, hflCases⟩ := alloc_run hal
  let nextSt : St :=
    { state with
      acc := [.assign x (.arg (.imm (ctor0Word c.tag)))].reverse ++ state.acc,
      fresh := state.fresh }
  obtain rfl : stB = nextSt := by
    rcases hflCases with h1 | ⟨hnotfl, _⟩
    · exact h1.2
    · simp [hfl] at hnotfl
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells hi labeled opened
  have nextExt := (restCells_grows rest labeled' opened').ext extension
  have hvw : valueWord addresses (.ctor0 c) = some (ctor0Word c.tag) := by
    simp [valueWord, harity, htag]
  have hxSt : Lir.execList target.env mem ctx [.assign x (.arg (.imm (ctor0Word c.tag)))] =
      some (target.env.insert x (ctor0Word c.tag), mem) := by
    simp [lir_eval]
  have hstarA := straight_star (rest := callers) targetLookup held nextExt opened
    (by simp [Lir.Stmt.isCall]) hxSt
  let afterFrame : Lir.Frame :=
    { fn := source.fn, label := off + state.cur,
      pos := ([Lir.Stmt.assign x (.arg (.imm (ctor0Word c.tag)))].reverse ++ state.acc).length,
      env := target.env.insert x (ctor0Word c.tag) }
  refine ⟨afterFrame, rfl, ?_, ?_, ?_⟩
  · rw [fn, label, pos]; exact hstarA
  · exact ⟨fd, block, function, starts, off, chunk, nextSt, final, lookup, blockLookup,
      targetLookup, layout, start, held, rest, extension, labeled', opened',
      Nat.le_trans fresh grows.fresh, ⟨pre ++ [.bind x (.alloc c [] kind)], by simpa using body⟩,
      rfl, rfl, rfl⟩
  · exact env.insert_of real (fun _ => ⟨_, .of_valueWord hvw, by simp⟩)
      (fun w hw => by rw [hxTagged] at hw; cases hw)
      (fun y _ hne => Lir.env_insert_ne _ _ (Ne.symm hne))
      (fun _ _ _ => rfl) (fun _ _ h => h) himm hwl tail

/-! ## A constructor with fields -/

/-- **A constructor allocation at `Heap true`.** The call `.bind x (.fir (.call g as))` of the
allocation wrapper `g` (over `Gen.alloc` at the constructor's layout), whose parameters and result
are tagged, with operands evaluating to `fields`: the operands are coerced to tagged words (a raw
register retagged, a literal from `2^63` on placed in a static leaf cell), then the wrapper
allocates the cell `{ ctor, fields }`. The heap moves to `H.alloc .rc { ctor, fields }` as a
`SlowStep` (the fields' references move from outside the heap into the new cell), and the cursor and
the register relation move past the binding with `x` holding the new cell's address. Otherwise the
run stops with heap exhaustion.

`fit` excludes the `fail natOverflow` the lowering emits when a coercion gives up, `hlit` is what a
big literal's code does, and `stored` that no field value is a big literal: a big literal's operand
is a static leaf cell, which is not a word the live-cell invariant admits in a field
(`Rt.Rc.Procs.LiveCell.fields`). -/
theorem cells_alloc_step {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {W : WordDefs.WordDefs} {source : Cfg.Frame} {target : Lir.Frame} {fd : Cfg.Fun}
    (lookup : P.fun? source.fn = some fd) (cursor : CellsCursor R P lp source target)
    {x g p : Nat} {as : List Fir.Arg} {tail : List Cfg.Instr}
    (head : source.rest = .bind x (.fir (.call g as)) :: tail)
    (hparams : ∀ w ∈ R.paramWidths g 0, w = none) (hret : R.retWidth g = none)
    (hxTagged : R.varWidth source.fn x = none)
    {ctor : Fir.CtorInfo} (hpos : 0 < ctor.arity) (hsmall : ctor.arity ≤ Rt.maxFields)
    (htag : ctor.tag ≤ Rt.maxTag) (hneArr : ctor.key ≠ .arr)
    (hnobj : ctor.nobj = ctor.arity) (hnsc : ctor.nscalar = 0)
    (hshared : ctor.fieldKinds = List.replicate ctor.arity .shared)
    (hwrap : lp.funcs[g]? = some (allocationWrapper p ctor.arity))
    (hproc : lp.funcs[p]? = some (Rt.Rc.Gen.alloc (Rt.Rc.CellLayout.ofFields ctor.arity ctor.tag)))
    {alloc : Nat} {ok : Own.Body → Prop} (hlit : NatLitSpec lp alloc ok)
    (halloc : R.leafAlloc = some alloc)
    {fields : List Own.RVal} (hargs : Own.evalArgs source.env as = some fields)
    (hlen : fields.length = ctor.arity)
    (fit : ArgsFit R source.fn (R.paramWidths g 0) as fields)
    {addresses : AddressMap} (stored : StoredNotBigLit addresses fields)
    (okNew : ok { ctor, fields })
    (immOk : ∀ y u, R.immVar source.fn y = true → source.env.get? y = some u → ImmVal u)
    {H : Own.Heap true} {mem : Memory} {ext : Nat → Nat} {ctx base bump limit : Word}
    {regionBytes : Nat} {slots : List Slot} {lists : Nat → List Word} {S : StaticSet}
    (heap : SlowHeap ok H addresses mem (fun k => ext k + Own.Rc.refsIn k fields) ctx base bump
      limit regionBytes slots lists S)
    (bounded : Own.Plain.EnvBounded H.size source.env)
    {bound : Nat} (supply : bound ≤ supOf fd) (real : x < bound)
    (env : CellsEnvRel R W fd addresses S bound source target.env)
    (himm : ImmEnv (Rt.NatCells.immVarsOf (R.varWidth source.fn) fd)
      (source.env.insert x (H.alloc .rc { ctor, fields }).1))
    (hwl : W.mem source.fn x = true → NatCells.WordLits.IsWord (H.alloc .rc { ctor, fields }).1)
    (running : target.dsts = []) (callers : List Lir.Frame) :
    (∃ (cost : Nat) (mem' : Memory) (addresses' : AddressMap) (bump' : Word) (slots' : List Slot)
        (lists' : Nat → List Word) (S' : StaticSet) (after : Lir.Frame), after.dsts = [] ∧
      Sem.Star (Lir.semStep lp) { mem, ctx, stack := target :: callers } cost
        { mem := mem', ctx, stack := after :: callers } ∧
      SlowStep ok H addresses mem S (H.alloc .rc { ctor, fields }).2 addresses' mem'
        (fun k => ext k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields }).1]) ctx base bump' limit
        regionBytes slots' lists' S' ∧
      CellsCursor R P lp { source with rest := tail } after ∧
      CellsEnvRel R W fd addresses' S' bound
        { source with rest := tail, env := source.env.insert x (H.alloc .rc { ctor, fields }).1 }
        after.env) ∨
    FailsHeap lp { mem, ctx, stack := target :: callers } := by
  obtain ⟨otherFd, block, function, starts, off, chunk, state, final, sourceLookup, blockLookup,
    targetLookup, layout, start, held, lowering, extension, labeled, opened, fresh,
    ⟨pre, body⟩, fn, label, pos⟩ := cursor
  have hstart : ({ mem, ctx, stack := target :: callers } : Lir.State) =
      Lir.atState mem ctx source.fn (off + state.cur) state.acc.length target.env callers := by
    rw [arr_state_eq running, fn, label, pos]
  rw [hstart]
  rw [lookup] at sourceLookup; cases sourceLookup
  rw [head] at lowering body
  have hsup : bound ≤ state.fresh := Nat.le_trans supply fresh
  have hlive : ∀ a ∈ as, LiveArg (Fused R.base fd) a :=
    liveArgs_of (instr_live (T := R.base) blockLookup body)
  have unfused : (fusable R.base (useCounts fd) block).isSome = true → tail ≠ [] := by
    intro someFused empty; subst tail
    obtain ⟨⟨init, cond, left, right⟩, fused⟩ := Option.isSome_iff_exists.1 someFused
    obtain ⟨_, _, _, _, equal, _⟩ := fused_last fused body
    simp only [Cfg.Instr.bind.injEq] at equal
    cases equal.2
  obtain ⟨b₁, st₁, hi, hk⟩ := restCells_cons lowering unfused
  have hi' := hi
  simp only [Rt.NatCells.instrRaw, Rt.NatCells.withCoercedArgs] at hi'
  obtain ⟨o, stA, hco, -⟩ := run_bind hi'
  cases o with
  | none => exact absurd (coerceCtl_some halloc hco hargs fit) (by simp)
  | some las =>
  have lowered : (Rt.NatCells.instrRaw source.fn R (.bind x (.fir (.call g as)))).run state =
      .ok (true, { stA with acc := .call [x] g las :: stA.acc }) := by
    simp only [Rt.NatCells.instrRaw, Rt.NatCells.withCoercedArgs]
    refine run_bind_of hco ?_
    simp only [hxTagged, hret]
    rfl
  rw [lowered] at hi
  simp only [Except.ok.injEq, Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨_, rest⟩ := hk.resolve_right fun ⟨h, _⟩ => Bool.noConfusion h
  obtain ⟨grows, labeled', opened'⟩ := mono_instrCells lowered labeled opened
  have nextExt := (restCells_grows rest labeled' opened').ext extension
  obtain ⟨_, _, openedA⟩ := mono_coerceArgsCells source.fn R _ _ hco labeled opened
  have extA : Ext chunk stA :=
    (grows_acc [Lir.Stmt.call [x] g las] stA.fresh (Nat.le_refl _)).ext nextExt
  rcases coerceCtl_star (rest := callers) targetLookup held hlit halloc immOk hco extA labeled
      opened hsup env.words env.raws hlive hargs fit heap with
    ⟨c1, ρl', mem', bump', slots', lists', S', wds, hstar1, hkeep1, hevw, hslots, _, hss⟩ |
      hfail
  rotate_left
  · exact .inr hfail
  have hvalsW := cellSlots_stored hslots hparams stored
  have hlenW : wds.length = ctor.arity := hslots.length_eq.symm.trans hlen
  obtain ⟨wEnv, hbindW, henvW⟩ := arr_bindParams_range ctor.arity wds hlenW
  have henterW : Lir.enter lp g wds = some { fn := g, label := 0, pos := 0, env := wEnv } := by
    simp [Lir.enter, hwrap, allocationWrapper, hbindW]
  obtain ⟨output, suffix, hblk, _, hstmts⟩ :=
    holds_open held [Lir.Stmt.call [x] g las] stA.fresh nextExt openedA
  have hposN : stA.acc.length < output.body.size := by
    rw [← Array.length_toList, hstmts]; simp
  have hstmt : output.body[stA.acc.length] = .call [x] g las := by
    rw [← Array.getElem_toList (h := hposN)]; simp only [hstmts]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]; simp
  have hcall1 : Lir.step lp (Lir.atState mem' ctx source.fn (off + stA.cur) stA.acc.length ρl'
      callers) =
      .next
        { mem := mem', ctx,
          stack := { fn := g, label := 0, pos := 0, env := wEnv } ::
            { fn := source.fn, label := off + stA.cur, pos := stA.acc.length + 1, env := ρl',
              dsts := [x] } :: callers }
        true :=
    Lir.step_call (mem := mem') (ctx := ctx) (rest := callers) targetLookup hblk hposN hstmt hevw
      henterW
  have henvFn : ∀ i < ctor.arity, wEnv[i]? = some (wds.getD i 0) := fun i hi => by
    have hgi := henvW i hi
    have hlt : i < wds.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, hgi]
  rcases cells_alloc_wrapper_step heap.ordered hss.inv.ready hpos hsmall htag hneArr hlen hnobj
      hnsc hshared hwrap hproc henvFn hvalsW hss.inv.statics hss.inv.home
      { fn := source.fn, label := off + stA.cur, pos := stA.acc.length + 1, env := ρl',
        dsts := [x] } callers rfl with
    ⟨address, bump'', mem'', slots'', lists'', hready'', hak, hstatics'', hhome'', hwrapStar⟩ |
      hfailW
  rotate_left
  · exact .inr (failsHeap_of_reaches (Sem.Reaches.star
      (hstar1.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))) hfailW))
  have hfieldsLt : ∀ k, Own.RVal.loc k ∈ fields → k < H.size := by
    intro k hk
    have hposR := Own.Rc.refsIn_pos hk
    have hb := heap.balance k
    have hdy : 0 < Own.Rc.dynCount H k := by omega
    unfold Own.Rc.dynCount at hdy
    split at hdy
    · rename_i hc
      exact Own.Proof.cell?_some hc
    · omega
  have hbodyOk : Own.Rc.BodyOk H.size { ctor, fields } := ⟨hlen, hpos, hfieldsLt⟩
  have hnew : NatCells.PackedLits.NewBodies H (H.alloc .rc { ctor, fields }).2
      (({ ctor, fields } : Own.Body) = ·) := .alloc _ rfl .rc
  have hnotArr : ({ ctor, fields } : Own.Body).ctor ≠
      Fir.arrInfo ({ ctor, fields } : Own.Body).fields.length := fun h =>
    hneArr (by rw [show ctor = _ from h]; rfl)
  have hinv : SlowHeap ok (H.alloc .rc { ctor, fields }).2 (placeAddr addresses H.size address)
      mem'' (fun k => ext k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields }).1]) ctx base bump''
      limit regionBytes slots'' lists'' S' :=
    { ready := hready''
      ordered := Own.Rc.heapOk_alloc heap.ordered hbodyOk
      balance := balance_of_ready hready''
      bodies := fun l rc m b hc => by
        rcases hnew l rc m b hc with ⟨rc0, m0, h0⟩ | rfl
        · exact heap.bodies l rc0 m0 b h0
        · exact okNew
      extent := heap.extent
      statics := hstatics''
      home := hhome''
      packed := hss.inv.packed.of_newBodies hss.inv.ready hnew hak
        (fun _ _ _ _ _ _ harr _ _ hq => by subst hq; exact absurd harr hnotArr) }
  have hstep2 : SlowStep ok H addresses mem' S' (H.alloc .rc { ctor, fields }).2
      (placeAddr addresses H.size address) mem''
      (fun k => ext k + Own.Rc.refsIn k [(H.alloc .rc { ctor, fields }).1]) ctx base bump'' limit
      regionBytes slots'' lists'' S' :=
    { inv := hinv
      addrs := fun l _ _ _ hc => by
        have hl : l < H.size := Own.Proof.cell?_some hc
        simp [placeAddr, Nat.ne_of_lt hl]
      kinds := hak
      statics := fun _ _ h => h }
  have hstepAll := hss.trans_same hstep2 (fun l rc m b hl hc =>
    ⟨rc, m, b, by rwa [(Own.Proof.Ext.alloc .rc H _).2 l hl] at hc⟩)
  refine .inl ⟨c1 + 1 + 1, mem'', placeAddr addresses H.size address, bump'', slots'', lists'', S',
    { fn := source.fn, label := off + stA.cur, pos := stA.acc.length + 1,
      env := ρl'.insert x address }, rfl, ?_, hstepAll, ?_, ?_⟩
  · exact (hstar1.trans (Sem.Star.single (Lir.semStep_next.mpr hcall1))).trans hwrapStar
  · exact ⟨fd, block, function, starts, off, chunk,
      { stA with acc := .call [x] g las :: stA.acc }, final, lookup, blockLookup, targetLookup,
      layout, start, held, rest, extension, labeled', opened', Nat.le_trans fresh grows.fresh,
      ⟨pre ++ [.bind x (.fir (.call g as))], by simpa using body⟩, rfl, rfl, by simp⟩
  · rw [Own.Proof.alloc_fst] at himm hwl ⊢
    have hvw : valueWord (placeAddr addresses H.size address) (.loc H.size) = some address := by
      simp [valueWord, placeAddr]
    exact env.insert_of real (fun _ => ⟨_, .of_valueWord hvw, by simp⟩)
      (fun w hw => by rw [hxTagged] at hw; cases hw)
      (fun y hy hne => by
        rw [Lir.env_insert_ne _ _ (Ne.symm hne)]
        exact hkeep1 y (Nat.lt_of_lt_of_le hy hsup))
      (fun y l hy => by
        have hb := bounded y _ hy
        simp only [Own.Plain.Bounded] at hb
        simp [placeAddr, Nat.ne_of_lt hb])
      hss.statics himm hwl tail

end IxCC.Cfg.Rc.Proof.Array.Cells
