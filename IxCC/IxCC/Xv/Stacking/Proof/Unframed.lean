import IxCC.Xv.Stacking.Proof.CallRun

/-!
# Unframed invariant for early-return shrink-wrapping

When a function `f` with non-empty frame layout `l` satisfies
`shrinkWrap? f l f.facts = some sw`, its entry at `pl.start` executes block `0`
and early-return block `sw.fastLbl` **before** any stack check or prologue
(`rsp` remains at `ret.returnSlot`, no callee-saved register has been modified,
and no frame cells exist).

`UnframedMatch` tracks this unframed header execution; `SimMatch` is the
disjoint union of framed (`Match`) and unframed (`UnframedMatch`) states.
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-- `emptyLayout` has no stack cells, so `FrameCells` holds vacuously for any
context built on `emptyLayout` with `inArgs = 0`. -/
theorem emptyLayout_cell_err {start labels exit : Nat} {funcs : NatMap (Nat × Nat)}
    {x : Loc} {m : MemAddr}
    (h : (FnCtx.mk emptyLayout 0 start labels funcs exit).cell x = .ok m) : False := by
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
either entry block `0` (at machine block `pl.start`, emitted from
`swEntryBlock b sw`) or early-return block `sw.fastLbl` (at machine block
`pl.start + 1`, emitted from `b`). -/
structure UnframedPos (S : Stk) (fr : Xl.Frame) (f : Func Loc) (l : FrameLayout) (pl : Placed)
    (sw : ShrinkWrap) (b bEmit : Block Loc) (codes : List (List Instr)) (post : List Instr)
    (t : X86.Terminator) (mblk : Nat) : Prop where
  block : f.blocks[fr.label]? = some b
  case_lbl : (fr.label = 0 ∧ bEmit = swEntryBlock b sw ∧ mblk = pl.start) ∨
             (fr.label = sw.fastLbl ∧ bEmit = b ∧ mblk = pl.start + 1)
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
  noR11 : fr.label = 0 → FrameLayout.checked f.facts l = true → s.regs.get .r11 = none

/-- A running Xl state in the unframed early-return header of a shrink-wrapped
function, sharing `Chain` and `Global` verbatim with `Match`. -/
structure UnframedMatch (S : Stk) (W : Wrap) (s : Xl.State) (m : Machine) (holes : Holes)
    (fr : Xl.Frame) (a : Act) (ret : ReturnFrame) (below : List (Xl.Frame × Act × ReturnFrame)) : Prop where
  running : m.status = .running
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
structure ShrinkWrapFacts (f : Func Loc) (l : FrameLayout) (a : Facts) (sw : ShrinkWrap) where
  size_ne : l.size ≠ 0
  inArgs_zero : a.inArgs = 0
  b0 : Block Loc
  bFast : Block Loc
  hb0 : f.blocks[0]? = some b0
  hbf : f.blocks[sw.fastLbl]? = some bFast
  ff0 : blockBodyFrameFree (swEntryForbidden l a) b0 = true
  ffFast : blockBodyFrameFree l.saved bFast = true
  p : Op
  pargs : List (XArg Loc)
  defs : List Loc
  cond : Condition
  eT : Edge Loc
  eF : Edge Loc
  hterm0 : b0.term = .jcc p pargs defs cond eT eF
  eT_empty : eT.args = []
  eF_empty : eF.args = []
  targets_ne : eT.target ≠ eF.target
  eT_lt : eT.target < f.blocks.size
  eF_lt : eF.target < f.blocks.size
  term0_nocell : ∀ y ∈ defs, y.isCell = false
  term0_nosave : ∀ r, Loc.reg r ∈ defs → r ∉ swEntryForbidden l a
  lbls : (sw.fastOnTrue = true ∧ sw.fastLbl = eT.target ∧ sw.slowLbl = eF.target) ∨
         (sw.fastOnTrue = false ∧ sw.fastLbl = eF.target ∧ sw.slowLbl = eT.target)
  vs : List Loc
  htermFast : bFast.term = .ret vs

def shrinkWrap_facts {f : Func Loc} {l : FrameLayout} {a : Facts} {sw : ShrinkWrap}
    (h : shrinkWrap? f l a = some sw) : ShrinkWrapFacts f l a sw := by
  unfold shrinkWrap? at h
  split at h
  · cases h
  · rename_i hcond
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hcond
    cases hb0 : f.blocks[0]? with
    | none => simp [hb0] at h
    | some b0 =>
        simp only [hb0] at h
        split at h
        · cases h
        · rename_i hff0
          have hff0' : blockBodyFrameFree (swEntryForbidden l a) b0 = true := by simpa using hff0
          cases ht0 : b0.term with
          | jcc p pargs defs cond eT eF =>
              simp only [ht0] at h
              split at h
              · cases h
              · rename_i hok
                simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
                  beq_iff_eq, not_or] at hok
                obtain ⟨⟨⟨⟨⟨⟨heT0, heF0⟩, hne⟩, heTlt⟩, heFlt⟩, hnc⟩, hns⟩ := hok
                have heT0' : eT.args = [] := by simpa using heT0
                have heF0' : eF.args = [] := by simpa using heF0
                have hne' : eT.target ≠ eF.target := hne
                have heTlt' : eT.target < f.blocks.size := by
                  cases hq : decide (eT.target < f.blocks.size)
                  · exact absurd (by rw [hq]; decide) heTlt
                  · exact of_decide_eq_true hq
                have heFlt' : eF.target < f.blocks.size := by
                  cases hq : decide (eF.target < f.blocks.size)
                  · exact absurd (by rw [hq]; decide) heFlt
                  · exact of_decide_eq_true hq
                have hnc' : ∀ y ∈ defs, y.isCell = false := by
                  intro y hy
                  cases hc : y.isCell
                  · rfl
                  · exfalso; apply hnc; intro he
                    have := List.all_eq_true.1 he y (List.mem_append_right _ (by simp [Term.defs, hy]))
                    simp [hc] at this
                have hns' : ∀ r, Loc.reg r ∈ defs → r ∉ swEntryForbidden l a := by
                  intro r hr hmem
                  apply hns; intro he
                  have := List.all_eq_true.1 he (.reg r) (by simp [Term.defs, hr])
                  simp [hmem] at this
                have handleF :
                    (if (match f.blocks[eF.target]? with
                        | some bf => blockBodyFrameFree l.saved bf &&
                            match bf.term with | .ret _ => true | _ => false
                        | none => false) = true
                     then some { fastLbl := eF.target, slowLbl := eT.target, fastOnTrue := false }
                     else none) = some sw → ShrinkWrapFacts f l a sw := by
                  intro hF
                  cases hbfF : f.blocks[eF.target]? with
                  | none => simp [hbfF] at hF
                  | some bfF =>
                      cases hffF : blockBodyFrameFree l.saved bfF with
                      | false => simp [hbfF, hffF] at hF
                      | true =>
                          cases htfF : bfF.term with
                          | ret vs =>
                              simp only [hbfF, hffF, htfF, Bool.and_self, ↓reduceIte, Option.some.injEq] at hF
                              subst hF
                              exact ⟨hcond.1, hcond.2, b0, bfF, hb0, hbfF, hff0', hffF,
                                p, pargs, defs, cond, eT, eF, ht0, heT0', heF0', hne', heTlt', heFlt',
                                hnc', hns', .inr ⟨rfl, rfl, rfl⟩, vs, htfF⟩
                          | _ => simp [hbfF, hffF, htfF] at hF
                cases hbfT : f.blocks[eT.target]? with
                | none =>
                    simp only [hbfT, Bool.false_eq_true, ↓reduceIte] at h
                    exact handleF h
                | some bfT =>
                    cases hffT : blockBodyFrameFree l.saved bfT with
                    | false =>
                        simp only [hbfT, hffT, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
                        exact handleF h
                    | true =>
                        cases htfT : bfT.term with
                        | ret vs =>
                            simp only [hbfT, hffT, htfT, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
                            subst h
                            exact ⟨hcond.1, hcond.2, b0, bfT, hb0, hbfT, hff0', hffT,
                              p, pargs, defs, cond, eT, eF, ht0, heT0', heF0', hne', heTlt', heFlt',
                              hnc', hns', .inl ⟨rfl, rfl, rfl⟩, vs, htfT⟩
                        | _ =>
                            simp only [hbfT, hffT, htfT, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
                            exact handleF h
          | _ => simp [ht0] at h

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

/-- Entry position at `pl.start` for a shrink-wrapped function. -/
theorem unframedPos_entry {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (hf : FnAt S fr.fn f l pl) (hsw : shrinkWrap? f l f.facts = some sw)
    (hlbl : fr.label = 0) (hpos : fr.pos = 0) :
    ∃ b0 codes post t, UnframedPos S fr f l pl sw b0 (swEntryBlock b0 sw) codes post t pl.start := by
  obtain ⟨pl', b0, bFast, blk0, blkFast, hpl', -, -, -, -, hb0, -, hblk0, -, hfound0, -, -⟩ :=
    sw_at S hf.func hf.layout hsw
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst e
  obtain ⟨-, codes, post, t, hlen, hinsts, hterm, rfl⟩ := block_ok hblk0
  refine ⟨b0, codes, post, t, ?_⟩
  have hbeq : (swEntryBlock b0 sw).body = b0.body := rfl
  refine ⟨by rw [hlbl]; exact hb0, .inl ⟨hlbl, rfl, rfl⟩, hbeq, by simpa using hfound0,
    by simpa [hbeq] using hlen, fun i x hx => hinsts i x (by simpa [hbeq] using hx),
    hterm, by rw [hpos]; exact Nat.zero_le _⟩

/-- Fast-return block position at `pl.start + 1` for a shrink-wrapped function. -/
theorem unframedPos_fast {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (hf : FnAt S fr.fn f l pl) (hsw : shrinkWrap? f l f.facts = some sw)
    (hlbl : fr.label = sw.fastLbl) (hpos : fr.pos = 0) :
    ∃ bFast codes post t, UnframedPos S fr f l pl sw bFast bFast codes post t (pl.start + 1) := by
  obtain ⟨pl', b0, bFast, blk0, blkFast, hpl', -, -, -, -, -, hbf, -, hblkF, -, hfoundF, -⟩ :=
    sw_at S hf.func hf.layout hsw
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst e
  obtain ⟨-, codes, post, t, hlen, hinsts, hterm, rfl⟩ := block_ok hblkF
  refine ⟨bFast, codes, post, t, by rw [hlbl]; exact hbf, .inr ⟨hlbl, rfl, rfl⟩, rfl,
    by simpa using hfoundF, hlen, hinsts, hterm, by rw [hpos]; exact Nat.zero_le _⟩

/-- Every placed function's entry block `pl.start` is a valid block of the
stacked program (whether checked, unchecked, or shrink-wrapped). -/
theorem entry_hasBlock {S : Stk} {k : Lir.FunId} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    (hf : FnAt S k f l pl) : S.cs.program.hasBlock (UInt32.ofNat pl.start) = true := by
  cases hsw : shrinkWrap? f l f.facts with
  | some sw =>
      obtain ⟨pl', b0, bFast, blk0, blkFast, hpl', -, -, -, -, -, -, -, -, hfound, -, -⟩ :=
        sw_at S hf.func hf.layout hsw
      have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
      subst pl'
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
