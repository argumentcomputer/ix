import IxCC.Xv.Stacking.Proof.CallRun

/-!
# Unframed invariant for multi-block prefix early-return shrink-wrapping

When a function `f` with non-empty frame layout `l` satisfies
`shrinkWrap? f l f.facts = some sw`, its entry at `pl.start` executes its
frame-free `.jcc` prefix (`sw.pfx`, starting at `0`) and early-return `.ret`
blocks (`sw.fastRets`) **before** any stack check or prologue (`rsp` remains
at `ret.returnSlot`, no callee-saved register has been modified, and no frame
cells exist).

`UnframedMatch` tracks this unframed header execution; `SimMatch` is the
disjoint union of framed (`Match`) and unframed (`UnframedMatch`) states.
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-! ## `idxOf?` helpers -/

theorem idxOf?_some : ∀ {xs : List Lir.Label} {lbl : Lir.Label} {i : Nat},
    idxOf? xs lbl = some i → xs[i]? = some lbl ∧ i < xs.length
  | [], _, _, h => by simp [idxOf?] at h
  | x :: xs, lbl, i, h => by
      unfold idxOf? at h
      by_cases hx : (x == lbl) = true
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact ⟨by simp [beq_iff_eq.1 hx], Nat.zero_lt_succ _⟩
      · rw [ite_eq_right hx] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨j, hj, rfl⟩ := h
        obtain ⟨hg, hlt⟩ := idxOf?_some hj
        exact ⟨by simpa using hg, Nat.succ_lt_succ hlt⟩

theorem idxOf?_none : ∀ {xs : List Lir.Label} {lbl : Lir.Label},
    idxOf? xs lbl = none → lbl ∉ xs
  | [], _, _ => by simp
  | x :: xs, lbl, h => by
      unfold idxOf? at h
      by_cases hx : (x == lbl) = true
      · simp [hx] at h
      · rw [ite_eq_right hx] at h
        simp only [Option.map_eq_none_iff] at h
        intro hm
        rcases List.mem_cons.1 hm with rfl | hm
        · exact hx (beq_self_eq_true _)
        · exact idxOf?_none h hm

/-- `emptyLayout` has no stack cells, so `FrameCells` holds vacuously for any
context built on `emptyLayout` with `inArgs = 0`. -/
theorem emptyLayout_cell_err {start labels exit : Nat} {funcs : NatMap (Nat × Nat)}
    {ext : Nat → Option (Nat × X86.ExternBlob)} {x : Loc} {m : MemAddr}
    (h : (FnCtx.mk emptyLayout 0 start labels funcs exit ext).cell x = .ok m) : False := by
  cases x with
  | slot i => simp [FnCtx.cell, emptyLayout, throw, throwThe, MonadExceptOf.throw] at h
  | outArg i => simp [FnCtx.cell, emptyLayout, throw, throwThe, MonadExceptOf.throw] at h
  | inArg i => simp [FnCtx.cell, throw, throwThe, MonadExceptOf.throw] at h
  | reg r => simp [FnCtx.cell, throw, throwThe, MonadExceptOf.throw] at h

theorem swCtx_frameCells (placed : List Placed) (pl : Placed) (mem : Memory) (core : Core) :
    FrameCells (swCtxOf placed pl) mem core :=
  ⟨fun _ _ hm => False.elim (emptyLayout_cell_err hm),
   fun _ _ _ _ hm => False.elim (emptyLayout_cell_err hm)⟩

/-- An unframed execution position inside a shrink-wrapped function's header:
either a prefix `.jcc` block `sw.pfx[i]` (at `pl.start + i`, emitted from
`swEntryBlock b sw`) or an early-return `.ret` block `sw.fastRets[j]` (at
`pl.start + sw.pfx.length + j`, emitted from `b`). -/
structure UnframedPos (S : Stk) (fr : Xl.Frame) (f : Func Loc) (l : FrameLayout) (pl : Placed)
    (sw : ShrinkWrap) (b bEmit : Block Loc) (codes : List (List Instr)) (post : List Instr)
    (t : X86.Terminator) (mblk : Nat) : Prop where
  block : f.blocks[fr.label]? = some b
  case_lbl : (∃ i, sw.pfx[i]? = some fr.label ∧ bEmit = swEntryBlock b sw ∧ mblk = pl.start + i) ∨
             (∃ j, sw.fastRets[j]? = some fr.label ∧ bEmit = b ∧ mblk = pl.start + sw.pfx.length + j)
  body_eq : bEmit.body = b.body
  found : S.st.program.blocks[mblk]? =
    some { instructions := (codes.flatten ++ post).toArray, terminator := t }
  len : codes.length = b.body.size
  insts : ∀ (i : Nat) (x : Inst Loc), b.body[i]? = some x →
    ∃ code, codes[i]? = some code ∧ (swCtxOf S.placed pl).inst x = .ok code
  term : (swCtxOf S.placed pl).term bEmit.term = .ok (post, t)
  pos : fr.pos ≤ b.body.size

/-- Running activation while in the unframed header of a shrink-wrapped
function: `rsp` is at `ret.returnSlot`, no callee-saved register or non-allowed
register has changed from `a.entry`, and no frame cells exist yet. -/
structure UnframedTop (S : Stk) (W : Wrap) (s : Xl.State) (m : Machine) (holes : Holes)
    (fr : Xl.Frame) (a : Act) (ret : ReturnFrame) (f : Func Loc) (l : FrameLayout)
    (pl : Placed) (plan : ShrinkWrap) : Prop where
  fn : FnAt S fr.fn f l pl
  sw : shrinkWrap? f l f.facts = some plan
  code : ∃ b bEmit codes post t mblk, UnframedPos S fr f l pl plan b bEmit codes post t mblk ∧
    m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take fr.pos).flatten.length⟩
  agree : Agree (swCtxOf S.placed pl) s.regs fr s.mem W.ctx m.core
  xmmsEmpty : s.xmms = X86.Xmms.empty
  rsp : m.core.readReg .rsp = ret.returnSlot
  kept : ∀ r, r ∉ a.allow → r ≠ .rsp → m.core.readReg r = a.entry r
  noCells : ∀ x, x.isCell = true → Xl.read s.regs fr x = none
  noInArgs : fr.inArgs.size = 0
  allowed : ∀ r ∈ allowedChanges S.env fr.fn f, r ∈ a.allow
  slot : ret.returnSlot = a.sp + UInt64.ofNat l.size
  sp_eq : a.sp = ret.returnSlot - UInt64.ofNat l.size
  ret_low : l.size ≤ ret.returnSlot.toNat
  retAddr : m.core.memory.read64 ret.returnSlot = ret.continuation.encode
  snapshot : ret.calleeSaved = SysV.calleeSaved.map a.entry
  align : (a.sp.toNat + l.size) % 16 = 8
  high : a.sp.toNat + l.size + 8 ≤ W.entrySp.toNat
  room_ret : W.limit.toNat + slack ≤ ret.returnSlot.toNat + 8
  noR11 : fr.label ∈ plan.pfx → FrameLayout.checked f.facts l = true → s.regs.get .r11 = none

/-- A running Xl state in the unframed early-return header of a shrink-wrapped
function, sharing `Chain` and `Global` verbatim with `Match`. -/
structure UnframedMatch (S : Stk) (W : Wrap) (s : Xl.State) (m : Machine) (holes : Holes)
    (fr : Xl.Frame) (a : Act) (ret : ReturnFrame) (below : List (Xl.Frame × Act × ReturnFrame)) : Prop where
  running : m.status = .running
  kernel : m.kernel = none := by rfl
  stack : s.stack = fr :: below.map (·.1)
  returns : m.returns = ret :: below.map (·.2.2)
  ctx : s.ctx = W.ctx
  top : ∃ f l pl sw, UnframedTop S W s m holes fr a ret f l pl sw
  chain : Chain S W m.core.memory holes fr a ret below
  global : Global W s.mem m holes

/-- Simulation invariant: either framed (`Match`) or executing a shrink-wrapped
function's unframed early-return header (`UnframedMatch`). -/
inductive SimMatch (S : Stk) (W : Wrap) (s : Xl.State) (m : Machine) (holes : Holes)
    (fr : Xl.Frame) (a : Act) (ret : ReturnFrame) (below : List (Xl.Frame × Act × ReturnFrame)) : Prop where
  | framed (h : Match S W s m holes fr a ret below)
  | unframed (h : UnframedMatch S W s m holes fr a ret below)

theorem SimMatch.running {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (h : SimMatch S W s m holes fr a ret below) : m.status = .running := by
  cases h with
  | framed hm => exact hm.running
  | unframed hu => exact hu.running

/-- Structural facts extracted from `shrinkWrap? f l a = some sw`. -/
structure ShrinkWrapFacts (f : Func Loc) (l : FrameLayout) (a : Facts) (sw : ShrinkWrap) : Prop where
  size_ne : l.size ≠ 0
  inArgs_zero : a.inArgs = 0
  checked_eq : sw.checked = FrameLayout.checked a l
  pfx0 : sw.pfx[0]? = some 0
  pfx_disjoint_fast : ∀ x ∈ sw.pfx, x ∉ sw.fastRets
  pfx_ok : ∀ lbl ∈ sw.pfx,
    ∃ b p pargs defs cond eT eF,
      f.blocks[lbl]? = some b ∧
      blockBodyFrameFree (swEntryForbidden l a) b = true ∧
      b.term = .jcc p pargs defs cond eT eF ∧
      eT.args = [] ∧ eF.args = [] ∧
      eT.target < f.blocks.size ∧ eF.target < f.blocks.size ∧
      (∀ y ∈ defs, y.isCell = false) ∧
      (∀ r, Loc.reg r ∈ defs → r ∉ swEntryForbidden l a) ∧
      (eT.target ∈ sw.pfx ∨ eT.target ∈ sw.fastRets ∨ eT.target ∈ sw.slows) ∧
      (eF.target ∈ sw.pfx ∨ eF.target ∈ sw.fastRets ∨ eF.target ∈ sw.slows)
  fast_ok : ∀ lbl ∈ sw.fastRets,
    ∃ bf vs, f.blocks[lbl]? = some bf ∧ blockBodyFrameFree l.saved bf = true ∧ bf.term = .ret vs
  slow_ok : ∀ lbl ∈ sw.slows, lbl < f.blocks.size ∧ lbl ≠ 0

theorem shrinkWrap_valid_of_some {f : Func Loc} {l : FrameLayout} {a : Facts} {sw : ShrinkWrap}
    (h : shrinkWrap? f l a = some sw) : shrinkWrapValid f l a sw = true := by
  unfold shrinkWrap? at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hv; simp only [Option.some.injEq] at h; subst h; exact hv
      · cases h

theorem shrinkWrap_facts {f : Func Loc} {l : FrameLayout} {a : Facts} {sw : ShrinkWrap}
    (h : shrinkWrap? f l a = some sw) : ShrinkWrapFacts f l a sw := by
  have hv := shrinkWrap_valid_of_some h
  unfold shrinkWrapValid at hv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true',
    List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsz, hin⟩, hchk⟩, hpfx0⟩, _⟩, _⟩, hdisj⟩, hpfx⟩, hfast⟩, hslow⟩ := hv
  refine ⟨hsz, hin, hchk, hpfx0, ?_, ?_, ?_, ?_⟩
  · intro x hx hxf
    have := hdisj x hx
    rw [List.contains_iff_mem.2 hxf] at this; cases this
  · intro lbl hlbl
    obtain ⟨hisp, hmem⟩ := hpfx lbl hlbl
    unfold isPfxBlock at hisp
    cases hb : f.blocks[lbl]? with
    | none => simp [hb] at hisp
    | some b =>
        simp only [hb, Bool.and_eq_true] at hisp hmem
        cases ht : b.term with
        | jcc p pargs defs cond eT eF =>
            simp only [ht, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq,
              List.all_eq_true, Bool.not_eq_true'] at hisp hmem
            obtain ⟨hff, ⟨⟨⟨⟨⟨heT0, heF0⟩, heTlt⟩, heFlt⟩, hnc⟩, hns⟩⟩ := hisp
            refine ⟨b, p, pargs, defs, cond, eT, eF, rfl, hff, ht, heT0, heF0, heTlt, heFlt, ?_, ?_, ?_, ?_⟩
            · intro y hy
              exact hnc y (List.mem_append_right _ (by simp [Term.defs, hy]))
            · intro r hr hm
              have := hns (.reg r) (by simp [Term.defs, hr])
              simp only [Bool.not_eq_true'] at this
              rw [List.contains_iff_mem.2 hm] at this; cases this
            · simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
              rcases hmem.1 with (h1 | h2) | h3
              · exact .inl h1
              · exact .inr (.inl h2)
              · exact .inr (.inr h3)
            · simp only [Bool.or_eq_true, List.contains_iff_mem] at hmem
              rcases hmem.2 with (h1 | h2) | h3
              · exact .inl h1
              · exact .inr (.inl h2)
              · exact .inr (.inr h3)
        | _ => simp [ht] at hisp
  · intro lbl hlbl
    have hf := hfast lbl hlbl
    unfold isFastRetBlock at hf
    cases hb : f.blocks[lbl]? with
    | none => simp [hb] at hf
    | some bf =>
        simp only [hb, Bool.and_eq_true] at hf
        cases ht : bf.term with
        | ret vs => exact ⟨bf, vs, rfl, hf.1, ht⟩
        | _ => simp [ht] at hf
  · intro lbl hlbl
    exact hslow lbl hlbl

/-- `Xl.entryRegs` only populates `Lir.Conv.argRegs`, which does not contain `r11`. -/
theorem entryRegs_r11_none (vals : List Word) : (Xl.entryRegs vals).get .r11 = none := by
  cases h : (Xl.entryRegs vals).get .r11 with
  | none => rfl
  | some v =>
      obtain ⟨i, hri, -⟩ := entryRegs_get h
      have hm : GPR.r11 ∈ Lir.Conv.argRegs := List.mem_of_getElem? hri
      simp [Lir.Conv.argRegs] at hm

/-- When `fr` has empty `slots`, `outArgs`, and `inArgs`, no cell is readable in `fr`. -/
theorem read_cell_none {regs : Xl.Regs} {fr : Xl.Frame}
    (h1 : fr.slots = {}) (h2 : fr.outArgs = {}) (h3 : fr.inArgs = #[])
    {x : Loc} (hx : x.isCell = true) : Xl.read regs fr x = none := by
  cases x with
  | reg r => simp [Loc.isCell] at hx
  | slot i => simp [Xl.read, h1]
  | outArg i => simp [Xl.read, h2]
  | inArg i => simp [Xl.read, h3]

/-- Prefix block position at `pl.start + i` for `sw.pfx[i]? = some fr.label`. -/
theorem unframedPos_pfx {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (hf : FnAt S fr.fn f l pl) (hsw : shrinkWrap? f l f.facts = some sw)
    {i : Nat} (hi : sw.pfx[i]? = some fr.label) (hpos : fr.pos = 0) :
    ∃ b codes post t, UnframedPos S fr f l pl sw b (swEntryBlock b sw) codes post t (pl.start + i) := by
  obtain ⟨pl', b, blk, hpl', -, -, -, -, hb, hblk, hfound⟩ :=
    sw_at_pfx S hf.func hf.layout hsw hi
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst e
  obtain ⟨-, codes, post, t, hlen, hinsts, hterm, rfl⟩ := block_ok hblk
  have hbeq : (swEntryBlock b sw).body = b.body := rfl
  have hffB : blockBodyFrameFree (swEntryForbidden l f.facts) b = true := by
    have hswf := shrinkWrap_facts hsw
    obtain ⟨b', _, _, _, _, _, _, hb', hff', -⟩ := hswf.pfx_ok fr.label (List.mem_of_getElem? hi)
    rw [hb] at hb'; cases hb'; exact hff'
  rw [term_externBlocks_indep (m2 := fun _ => none)] at hterm
  refine ⟨b, codes, post, t, hb, .inl ⟨i, hi, rfl, rfl⟩, hbeq, by simpa using hfound,
    by simpa [hbeq] using hlen, fun k x hx => ?_,
    hterm, by rw [hpos]; exact Nat.zero_le _⟩
  obtain ⟨code, hc, hok⟩ := hinsts k x (by simpa [hbeq] using hx)
  have hnot : ∀ id a r, x ≠ .externCall id a r := by
    intro id a r heq; subst heq
    simp only [blockBodyFrameFree, Bool.and_eq_true, List.all_eq_true] at hffB
    have := hffB.2 (.externCall id a r) (List.mem_of_getElem? (by simpa using hx))
    simp [instFrameFree] at this
  exact ⟨code, hc, by rwa [inst_externBlocks_indep (m2 := fun _ => none) hnot] at hok⟩

/-- Entry position at `pl.start` for a shrink-wrapped function (`i = 0`, `fr.label = 0`). -/
theorem unframedPos_entry {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (hf : FnAt S fr.fn f l pl) (hsw : shrinkWrap? f l f.facts = some sw)
    (hlbl : fr.label = 0) (hpos : fr.pos = 0) :
    ∃ b0 codes post t, UnframedPos S fr f l pl sw b0 (swEntryBlock b0 sw) codes post t pl.start := by
  have hswf := shrinkWrap_facts hsw
  have hi : sw.pfx[0]? = some fr.label := by rw [hlbl]; exact hswf.pfx0
  obtain ⟨b0, codes, post, t, hup⟩ := unframedPos_pfx hf hsw hi hpos
  exact ⟨b0, codes, post, t, by simpa using hup⟩

/-- Fast-return block position at `pl.start + sw.pfx.length + j` for `sw.fastRets[j]? = some fr.label`. -/
theorem unframedPos_fast {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (hf : FnAt S fr.fn f l pl) (hsw : shrinkWrap? f l f.facts = some sw)
    {j : Nat} (hj : sw.fastRets[j]? = some fr.label) (hpos : fr.pos = 0) :
    ∃ bFast codes post t, UnframedPos S fr f l pl sw bFast bFast codes post t (pl.start + sw.pfx.length + j) := by
  obtain ⟨pl', bFast, blkF, hpl', -, -, -, -, hbf, hblkF, hfoundF⟩ :=
    sw_at_fast S hf.func hf.layout hsw hj
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst e
  obtain ⟨-, codes, post, t, hlen, hinsts, hterm, rfl⟩ := block_ok hblkF
  have hffB : blockBodyFrameFree l.saved bFast = true := by
    have hswf := shrinkWrap_facts hsw
    obtain ⟨bf', _, hbf', hff', -⟩ := hswf.fast_ok fr.label (List.mem_of_getElem? hj)
    rw [hbf] at hbf'; cases hbf'; exact hff'
  rw [term_externBlocks_indep (m2 := fun _ => none)] at hterm
  refine ⟨bFast, codes, post, t, hbf, .inr ⟨j, hj, rfl, rfl⟩, rfl,
    by simpa using hfoundF, hlen, fun k x hx => ?_, hterm, by rw [hpos]; exact Nat.zero_le _⟩
  obtain ⟨code, hc, hok⟩ := hinsts k x hx
  have hnot : ∀ id a r, x ≠ .externCall id a r := by
    intro id a r heq; subst heq
    simp only [blockBodyFrameFree, Bool.and_eq_true, List.all_eq_true] at hffB
    have := hffB.2 (.externCall id a r) (List.mem_of_getElem? (by simpa using hx))
    simp [instFrameFree] at this
  exact ⟨code, hc, by rwa [inst_externBlocks_indep (m2 := fun _ => none) hnot] at hok⟩

/-- Every placed function's entry block `pl.start` is a valid block of the
stacked program (whether checked, unchecked, or shrink-wrapped). -/
theorem entry_hasBlock {S : Stk} {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    (hf : FnAt S k f l pl) : S.cs.program.hasBlock (UInt32.ofNat pl.start) = true := by
  cases hsw : shrinkWrap? f l f.facts with
  | some sw =>
      have hswf := shrinkWrap_facts hsw
      obtain ⟨pl', b0, blk0, hpl', -, -, -, -, -, -, hfound⟩ :=
        sw_at_pfx S hf.func hf.layout hsw hswf.pfx0
      have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
      subst pl'
      rw [Nat.add_zero] at hfound
      exact hasBlock_of hfound
  | none =>
      by_cases hc : FrameLayout.checked f.facts l = true
      · obtain ⟨pl', hpl', -, -, -, hblk⟩ := check_at S hf.func hf.layout hc hsw
        have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
        subst e
        exact hasBlock_of hblk
      · obtain ⟨pl', blks, -, -, -, -, -, hemit, -⟩ := func_at S.ok hf.func hf.layout
        obtain ⟨hne, -⟩ := emitFunc_ok hemit
        obtain ⟨b0, hb0⟩ : ∃ b0, f.blocks[0]? = some b0 := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
        obtain ⟨pl'', blk, hpl'', -, -, -, -, -, hfound⟩ := block_at S hf.func hf.layout hb0
        have e : pl'' = pl := Option.some.inj (hpl''.symm.trans hf.placed)
        subst pl''
        have hsh : (ctxOf S.placed pl).labelBase + 0 = pl.start := by
          simp [ctxOf, shiftOf, headerBlocks, hf.pfunc, hf.play, hf.pfacts, hc, hsw]
        rw [hsh] at hfound
        exact hasBlock_of hfound

end IxCC.Xv.Stacking.Proof
