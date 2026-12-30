import IxCC.Xv.Stacking.Proof.WrapperExit

/-!
# Simulation for early-return shrink-wrapping

When a function `f` with non-empty frame layout `l` satisfies
`shrinkWrap? f l f.facts = some sw`, execution starts in `UnframedMatch` at
machine block `pl.start` (`b0`) with `rsp = ret.returnSlot` (no stack check,
no prologue).

`step_sim_unframed` proves every Xl step from `UnframedMatch`:
* Frame-free body instructions (`op`, `fused`, `move`, `zero`) stay in
  `UnframedMatch` with `rsp`, callee-saved registers, stack, and context cells
  preserved.
* The entry branch in `b0` either:
  - takes the fast branch to `pl.start + 1` (`sw.fastLbl`), staying in
    `UnframedMatch`; or
  - takes the slow branch to `pl.start + 2`, executes the deferred stack check
    (exiting with status 2 on overflow) and `prologue l`, jumps to
    `labelBase + sw.slowLbl`, and transitions to framed `Match`.
* The early return in `bFast` (`pl.start + 1`) executes a single `ret` with
  zero epilogue instructions, either exiting through `success_exit` (`below = []`)
  or resuming its framed caller (`Match`).
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-! ## Unframed positions, return slots, and footprints -/

theorem UnframedPos.segment {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr}
    {t : X86.Terminator} {mblk : Nat} (hp : UnframedPos S fr f l pl sw b bEmit codes post t mblk)
    {i : Nat} {code : List Instr} (hc : codes[i]? = some code) :
    Straight.Segment S.cs (UInt32.ofNat mblk) (codes.take i).flatten.length code ∧
      (codes.take i).flatten.length + code.length < 2 ^ 32 := by
  obtain ⟨hk, hsz⟩ := block_fits (cs := S.cs) hp.found
  have hfound : S.cs.program.blocks[(UInt32.ofNat mblk).toNat]? =
      some { instructions := (codes.flatten ++ post).toArray, terminator := t } := by
    rw [UInt32.toNat_ofNat_of_lt' hk]; exact hp.found
  have hlist : ({ instructions := (codes.flatten ++ post).toArray, terminator := t } : X86.Block).instructions.toList =
      (codes.take i).flatten ++ code ++ ((codes.drop (i + 1)).flatten ++ post) := by
    simp only [flatten_split hc, List.append_assoc]
  refine ⟨Straight.Segment.of_block hfound hlist, ?_⟩
  simp only [List.size_toArray, flatten_split hc, List.length_append] at hsz
  omega

theorem UnframedPos.blockCode {S : Stk} {fr : Xl.Frame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr}
    {t : X86.Terminator} {mblk : Nat} (hp : UnframedPos S fr f l pl sw b bEmit codes post t mblk) :
    BlockCode S.cs (UInt32.ofNat mblk) (codes.flatten ++ post) t := by
  obtain ⟨hk, hsz⟩ := block_fits (cs := S.cs) hp.found
  have hfound : S.cs.program.blocks[(UInt32.ofNat mblk).toNat]? =
      some { instructions := (codes.flatten ++ post).toArray, terminator := t } := by
    rw [UInt32.toNat_ofNat_of_lt' hk]; exact hp.found
  exact ⟨hfound, by simpa using hsz⟩

theorem take_succ_flatten_len {codes : List (List Instr)} {pos : Nat} {code : List Instr}
    (hc : codes[pos]? = some code) :
    (codes.take (pos + 1)).flatten.length = (codes.take pos).flatten.length + code.length := by
  simp only [List.take_add_one, hc, Option.toList_some, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_append]

theorem unframed_machine_at {m : Machine} (hr : m.status = .running) (hk : m.kernel = none) {mblk off : Nat}
    (hpc : m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat off⟩) :
    m = inFrame m.core (UInt32.ofNat mblk) off m.returns := by
  obtain ⟨core, pc, returns, status, kernel⟩ := m
  simp only at hr hk hpc
  subst hr hk hpc
  rfl

theorem unframed_machine_next {m : Machine} (hr : m.status = .running) (hk : m.kernel = none)
    {mblk off : Nat} {core : Core} :
    { m with core, pc := ⟨UInt32.ofNat mblk, UInt32.ofNat off⟩ } =
      inFrame core (UInt32.ofNat mblk) off m.returns := by
  obtain ⟨core₀, pc, returns, status, kernel⟩ := m
  simp only at hr hk
  subst hr hk
  rfl

theorem UnframedTop.retSlot_toNat {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {f : Func Loc} {l : FrameLayout} {pl : Placed}
    {sw : ShrinkWrap} (htop : UnframedTop S W s m holes fr a ret f l pl sw) :
    ret.returnSlot.toNat = a.sp.toNat + l.size := by
  have hlow := htop.ret_low
  have hsp : a.sp.toNat = ret.returnSlot.toNat - l.size := by
    rw [htop.sp_eq, sub_ofNat_toNat hlow]
  omega

/-- Every live return slot byte in an `UnframedMatch` lies inside `W.InStack`. -/
theorem UnframedMatch.slot {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {frm : ReturnFrame} (hfrm : frm ∈ m.returns) (i : Nat) (hi : i < 8) :
    W.InStack (frm.returnSlot + UInt64.ofNat i) := by
  have hg := hu.global
  have hretN := htop.retSlot_toNat
  have hhigh := htop.high
  have hroom := htop.room_ret
  have htopW := hg.top
  rw [hu.returns] at hfrm
  rcases List.mem_cons.1 hfrm with heq | hfrm
  · subst frm
    have hadd : (ret.returnSlot + UInt64.ofNat i).toNat = ret.returnSlot.toNat + i :=
      addr_toNat (by omega)
    simp only [Wrap.InStack, slack] at hroom ⊢
    omega
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hfrm
    have hswf := shrinkWrap_facts htop.sw
    refine (Chain.slots htopW ⟨f, l, pl, htop.fn⟩ hu.chain (B := a.sp.toNat + l.size + 8) ?_ x hx i hi).1
    intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
    have hc := hu.chain
    rw [e] at hc
    obtain ⟨-, hlink, -⟩ := hc
    have hrm := (hlink f l pl htop.fn f₁ l₁ pl₁ hf₁).1.room
    rw [hswf.inArgs_zero] at hrm
    omega

/-- In an unframed header block (`emptyLayout`), every footprint access is
Xl-visible memory (never a stack cell), so it reads no hole and writes no
live return slot. -/
theorem Foot.safe_unframed {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {o : Op} {xs : List Arg} {core : Core} {U D : List Loc}
    (hfoot : Foot (swCtxOf S.placed pl) o xs s.mem core U D) :
    OperationSafe holes m.returns (.op o xs) core := by
  have hg := hu.global
  refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
  · rcases hfoot.reads acc hacc with hmem | ⟨_, _, _, _, mm, hmm, _⟩
    · intro i hi hx
      have hne := (hg.holesFree _ hx).1
      rw [hmem i hi] at hne
      cases hne
    · exact False.elim (emptyLayout_cell_err hmm)
  · intro frm hfrm i hi j hj he
    have hin := hu.slot htop hfrm i hi
    rcases hfoot.writes acc hacc with hmem | ⟨_, _, _, mm, hmm, _⟩
    · have hne := (hg.stack _ hin).2.1
      rw [he, hmem j hj] at hne
      cases hne
    · exact False.elim (emptyLayout_cell_err hmm)

/-! ## Preserving `UnframedMatch` across frame-free instructions -/

theorem saved_sub_forbid {l : FrameLayout} {a : Facts} {r : GPR} (h : r ∈ l.saved) :
    r ∈ swEntryForbidden l a := by
  unfold swEntryForbidden
  split <;> simp [h]

theorem r11_mem_forbid {l : FrameLayout} {a : Facts} (hc : FrameLayout.checked a l = true) :
    GPR.r11 ∈ swEntryForbidden l a := by
  simp [swEntryForbidden, hc]

theorem UnframedMatch.update {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {D : List Loc}
    (hwrites : ∀ r, Loc.reg r ∈ D → r ∈ f.facts.writes)
    (hnosave : ∀ r, Loc.reg r ∈ D → r ∉ l.saved)
    (hnocell : ∀ y ∈ D, y.isCell = false)
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory} {core' : Core} {holes' : Holes}
    (hafter : After (swCtxOf S.placed pl) D s.regs fr s.mem m.core regs' fr'' mem' W.ctx core')
    (hholes : ∀ y, holes' y → holes y)
    {L p mblk' : Nat} {b' bEmit' : Block Loc} {codes' : List (List Instr)} {post' : List Instr}
    {t' : X86.Terminator}
    (hpos' : UnframedPos S { fr'' with label := L, pos := p } f l pl sw b' bEmit' codes' post' t' mblk')
    (hnoR11 : L ∈ sw.pfx → FrameLayout.checked f.facts l = true → Loc.reg .r11 ∉ D ∧ fr.label ∈ sw.pfx) :
    UnframedMatch S W
      { s with mem := mem', regs := regs', stack := { fr'' with label := L, pos := p } :: below.map (·.1) }
      { m with core := core', pc := ⟨UInt32.ofNat mblk', UInt32.ofNat (codes'.take p).flatten.length⟩ }
      holes' { fr'' with label := L, pos := p } a ret below := by
  have hg := hu.global
  have hf := htop.fn
  have hctl := hafter.ctl
  have hswf := shrinkWrap_facts htop.sw
  have hkeepNonXl : ∀ z, s.mem.writable z = false → core'.memory.bytes z = m.core.memory.bytes z :=
    fun z hz => hafter.bytes z hz (fun _ _ _ _ hmm => False.elim (emptyLayout_cell_err hmm))
  have hkeepStack : ∀ z, W.InStack z → core'.memory.bytes z = m.core.memory.bytes z :=
    fun z hz => hkeepNonXl z (hg.stack z hz).2.1
  have hkeepCtx : ∀ i < 16, core'.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
      m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) :=
    fun i hi => hkeepNonXl _ (hg.ctxCells i hi).2.1
  have hrsp' : core'.readReg .rsp = ret.returnSlot := by rw [hafter.rsp, htop.rsp]
  have hperm₁ : mem'.readable = s.mem.readable := hafter.readable₁
  have hperm₂ : mem'.writable = s.mem.writable := hafter.writable₁
  have hperm₃ : core'.memory.readable = m.core.memory.readable := hafter.readable₂
  have hperm₄ : core'.memory.writable = m.core.memory.writable := hafter.writable₂
  have hnoCells' : ∀ x, x.isCell = true → Xl.read regs' { fr'' with label := L, pos := p } x = none := by
    intro x hx
    have hnotD : x ∉ D := fun hd => by have := hnocell x hd; rw [hx] at this; cases this
    have hreadEq : Xl.read regs' { fr'' with label := L, pos := p } x = Xl.read regs' fr'' x := by
      cases x <;> rfl
    rw [hreadEq, hafter.locs x hnotD]
    exact htop.noCells x hx
  have hretKeep : core'.memory.read64 ret.returnSlot = ret.continuation.encode := by
    rw [← htop.retAddr]
    exact read64_keep fun j hj =>
      hkeepStack _ (hu.slot htop (by rw [hu.returns]; exact List.mem_cons_self) j hj)
  refine ⟨hu.running, hu.kernel, rfl, hu.returns, hu.ctx, ⟨f, l, pl, sw, ?_⟩, ?_, ?_⟩
  · refine ⟨by simpa [hctl.fn] using hf, htop.sw,
      ⟨b', bEmit', codes', post', t', mblk', hpos', rfl⟩,
      ?_, htop.xmmsEmpty, hrsp', ?_, hnoCells', by simpa [hctl.inArgs] using htop.noInArgs,
      by simpa [hctl.fn] using htop.allowed,
      htop.slot, htop.sp_eq, htop.ret_low, hretKeep, htop.snapshot,
      htop.align, htop.high, htop.room_ret, ?_⟩
    · have ha := hafter.agree
      refine ⟨ha.size, ha.regsRel, ha.ctxReg, ha.inside,
        (fun y hy v hv => by rw [hnoCells' y hy] at hv; cases hv),
        swCtx_frameCells _ _ _ _⟩
    · intro r hr hrsp
      by_cases hd : Loc.reg r ∈ D
      · rcases write_allowed hf (hwrites r hd) with hsv | hal
        · exact absurd hsv (hnosave r hd)
        · exact absurd (htop.allowed r hal) hr
      · rw [hafter.regsKept r hd]
        exact htop.kept r hr hrsp
    · intro hL0 hc
      obtain ⟨hnot11, hfr0⟩ := hnoR11 hL0 hc
      have hloc := hafter.locs (.reg .r11) hnot11
      simp only [Xl.read, Xl.reserved] at hloc
      exact hloc.trans (htop.noR11 hfr0 hc)
  · refine Chain.mono (B := a.sp.toNat + l.size + 8) hg.top
      (fun z h₁ h₂ => hkeepStack z ⟨by have := htop.retSlot_toNat; have := htop.room_ret; simp only [slack] at this; omega, by omega⟩)
      (fun z hz => .inl (hholes z hz))
      (Chain.retop (by simp [hctl.fn]) hu.chain) ?_
    intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
    have hc := hu.chain
    rw [e] at hc
    obtain ⟨-, hlink, -⟩ := hc
    have hrm := (hlink f l pl hf f₁ l₁ pl₁ hf₁).1.room
    rw [hswf.inArgs_zero] at hrm
    omega
  · refine ⟨fun z hz => ?_, fun i hi => ?_, hg.apart, fun z hz => ?_, ?_, ?_, ?_, hg.top, hg.low, hg.room⟩
    · rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.stack z hz
    · rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.ctxCells i hi
    · rw [hperm₁, hperm₂]; exact hg.holesFree z (hholes z hz)
    · have he := hg.entry
      have hctx8 : ∀ i < 8, core'.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
          m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) := fun i hi => hkeepCtx i (by omega)
      refine ⟨?_, fun i hi hh => he.cellData i hi (hholes _ hh), he.outer, fun i hi => ?_,
        fun i hi j hj hh => he.savesData i hi j hj (hholes _ hh), ?_, he.rsp0⟩
      · rw [← he.cell]; exact read64?_keep hperm₃ (by simpa using hctx8)
      · rw [← he.saves i hi]
        refine read64?_keep hperm₃ fun j hj => hkeepStack _ ?_
        have htopW := hg.top
        have hroomW := hg.room
        have h1 : (W.entrySp + UInt64.ofNat (8 + 8 * i)).toNat = W.entrySp.toNat + (8 + 8 * i) :=
          addr_toNat (by omega)
        have h2 : (W.entrySp + UInt64.ofNat (8 + 8 * i) + UInt64.ofNat j).toNat =
            W.entrySp.toNat + (8 + 8 * i) + j := by
          rw [addr_toNat (by rw [h1]; omega), h1]
        simp only [Wrap.InStack, slack] at hroomW ⊢; omega
      · show core'.readReg .r15 = W.ctx; exact hafter.agree.ctxReg
    · rw [← hg.limit]
      exact read64_keep fun j hj => by
        have e : W.ctx - 56 + UInt64.ofNat j = W.ctx - 64 + UInt64.ofNat (8 + j) := by
          rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
        rw [e]; exact hkeepCtx (8 + j) (by omega)
    · exact fun i hi hh => hg.limitData i hi (hholes _ hh)

/-! ## Unframed body instructions -/

private theorem instFrameFree_props {saved : List GPR} {x : Inst Loc}
    (h : instFrameFree saved x = true) :
    (∀ y ∈ x.defs, y.isCell = false) ∧ (∀ r, Loc.reg r ∈ x.defs → r ∉ saved) := by
  have hparts : (x.uses ++ x.defs).all (!·.isCell) = true ∧
      x.defs.all (fun | .reg r => !saved.contains r | _ => true) = true := by
    cases x with
    | call _ _ _ | externCall _ _ _ | chain _ | vec16 _ _ _ _ | vec _ => simp [instFrameFree] at h
    | op _ _ _ | fused _ _ _ _ _ | move _ _ | zero _ =>
        simp only [instFrameFree, Bool.and_eq_true] at h; exact h
  refine ⟨fun y hy => ?_, fun r hr => ?_⟩
  · have := List.all_eq_true.1 hparts.1 y (List.mem_append_right _ hy)
    simpa using this
  · have := List.all_eq_true.1 hparts.2 (.reg r) hr
    simpa [List.contains_iff_mem] using this

private theorem unframed_step_row {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator} {mblk : Nat}
    (hpos : UnframedPos S fr f l pl sw b bEmit codes post t mblk)
    (hpc : m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take fr.pos).flatten.length⟩)
    {x : Inst Loc} (hx : b.body[fr.pos]? = some x)
    (hff : instFrameFree (if sw.pfx.contains fr.label then swEntryForbidden l f.facts else l.saved) x = true)
    {o : Op} {xs : List Arg} (hcode : codes[fr.pos]? = some [.op o xs])
    {core' : Core} {fl : ByteEval.Flags} (hex : o.exec xs m.core {} = .ok (core', fl))
    {U D : List Loc} (hfoot : Foot (swCtxOf S.placed pl) o xs s.mem m.core U D)
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory}
    (hafter : After (swCtxOf S.placed pl) x.defs s.regs fr s.mem m.core regs' fr'' mem' W.ctx core') :
    ∃ holes' m', SafeSteps Runtime.rejecting S.cs 1 holes m holes' m' ∧
      UnframedMatch S W
        { s with mem := mem', regs := regs', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  have hsafe := hfoot.safe_unframed hu htop
  have hstep := hseg.safe_op (by simpa using hfits) Runtime.rejecting hsafe hex
  rw [← unframed_machine_at hu.running hu.kernel hpc] at hstep
  obtain ⟨hnocell, hnoforb⟩ := instFrameFree_props hff
  have hnosave : ∀ r, Loc.reg r ∈ x.defs → r ∉ l.saved := fun r hr hs => by
    have := hnoforb r hr
    by_cases h0 : sw.pfx.contains fr.label = true
    · simp only [h0, ↓reduceIte] at this
      exact this (saved_sub_forbid hs)
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at this
      exact this hs
  have hlt : fr.pos < b.body.size := (List.getElem?_eq_some_iff.1 (by simpa using hx)).1
  have hpos' : UnframedPos S { fr'' with label := fr.label, pos := fr.pos + 1 } f l pl sw b bEmit codes post t mblk :=
    ⟨hpos.block, hpos.case_lbl, hpos.body_eq, hpos.found, hpos.len, hpos.insts, hpos.term,
      by show fr.pos + 1 ≤ b.body.size; omega⟩
  have hup := hu.update htop
    (fun r hr => facts_inst (List.mem_of_getElem? (by simpa using hpos.block))
      (List.mem_of_getElem? (by simpa using hx)) hr)
    hnosave hnocell hafter (holes' := nextHoles holes (.op o xs) m.core)
    (fun y hy => nextHoles_op_sub y hy) hpos'
    (fun hL hc => ⟨fun h11 => by
      have := hnoforb .r11 h11
      have hct : sw.pfx.contains fr.label = true := List.contains_iff_mem.2 hL
      simp only [hct, ↓reduceIte] at this
      exact this (r11_mem_forbid hc), hL⟩)
  have hlblEq : fr''.label = fr.label := hafter.ctl.label
  have hfrEq : ({ fr'' with label := fr.label, pos := fr.pos + 1 } : Xl.Frame) = { fr'' with pos := fr.pos + 1 } := by
    cases fr''; simp only at hlblEq; subst hlblEq; rfl
  rw [hfrEq] at hup
  rw [unframed_machine_next hu.running hu.kernel, take_succ_flatten_len hcode] at hup
  exact ⟨_, _, hstep, hup⟩

/-! ## Slow-path transition: deferred stack check + prologue + jump to framed `slowLbl` -/

/-- After a prefix block's branch takes a slow edge `sw.slows[k]? = some slowLbl`
to `slowStart`, execute the optional deferred stack check and `prologue l`, then
jump to `labelBase + slowLbl` into framed `Match` (or exit with status 2 on stack
overflow). -/
private theorem slow_path_enter {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {b0 : Block Loc} {p : Op} {pargs : List (XArg Loc)} {defs : List Loc} {cond : Condition}
    {eT eF : Edge Loc}
    (hlPfx : fr.label ∈ sw.pfx)
    (hb0 : f.blocks[fr.label]? = some b0) (hterm0 : b0.term = .jcc p pargs defs cond eT eF)
    (hnc : ∀ y ∈ defs, y.isCell = false)
    (hns : ∀ r, Loc.reg r ∈ defs → r ∉ swEntryForbidden l f.facts)
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory} {core₁ : Core} {holes₁ : Holes}
    (hafter : After (swCtxOf S.placed pl) defs s.regs fr s.mem m.core regs' fr'' mem' W.ctx core₁)
    (hholes : ∀ y, holes₁ y → holes y)
    {k : Nat} {slowLbl : Lir.Label} (hsk : sw.slows[k]? = some slowLbl)
    {tb : Block Loc} (htb : f.blocks[slowLbl]? = some tb) (hslowNe : slowLbl ≠ 0) :
    let slowStart := pl.start + sw.pfx.length + sw.fastRets.length + k * sw.slowStride
    (∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes₁
        (inFrame core₁ (UInt32.ofNat slowStart) 0 m.returns) holes' after ∧
      Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
    (∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes₁
        (inFrame core₁ (UInt32.ofNat slowStart) 0 m.returns) holes' m' ∧
      Match S W
        { s with mem := mem', regs := regs', stack := { fr'' with label := slowLbl, pos := 0 } :: below.map (·.1) }
        m' holes' { fr'' with label := slowLbl, pos := 0 } a ret below) := by
  intro slowStart
  have hg := hu.global
  have hf := htop.fn
  have gs := hf.checks.1
  have hbd := gs.bounded
  have hswf := shrinkWrap_facts htop.sw
  have hctl := hafter.ctl
  have hretN := htop.retSlot_toNat
  have htopW := hg.top
  have hlowW := hg.low
  have hhigh := htop.high
  have hroomRet := htop.room_ret
  have hkeepNonXl : ∀ z, s.mem.writable z = false → core₁.memory.bytes z = m.core.memory.bytes z :=
    fun z hz => hafter.bytes z hz (fun _ _ _ _ hmm => False.elim (emptyLayout_cell_err hmm))
  have hkeepStack : ∀ z, W.InStack z → core₁.memory.bytes z = m.core.memory.bytes z :=
    fun z hz => hkeepNonXl z (hg.stack z hz).2.1
  have hkeepCtx : ∀ i < 16, core₁.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
      m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) :=
    fun i hi => hkeepNonXl _ (hg.ctxCells i hi).2.1
  have hperm₁ : mem'.readable = s.mem.readable := hafter.readable₁
  have hperm₂ : mem'.writable = s.mem.writable := hafter.writable₁
  have hperm₃ : core₁.memory.readable = m.core.memory.readable := hafter.readable₂
  have hperm₄ : core₁.memory.writable = m.core.memory.writable := hafter.writable₂
  have hrsp₁ : core₁.readReg .rsp = ret.returnSlot := by rw [hafter.rsp, htop.rsp]
  have hr15₁ : core₁.readReg .r15 = W.ctx := hafter.agree.ctxReg
  have hnoCells₁ : ∀ x, x.isCell = true → Xl.read regs' { fr'' with label := slowLbl, pos := 0 } x = none := by
    intro x hx
    have hnotD : x ∉ defs := by
      intro hd
      have := hnc x hd
      rw [hx] at this; cases this
    have hreadEq : Xl.read regs' { fr'' with label := slowLbl, pos := 0 } x = Xl.read regs' fr'' x := by
      cases x <;> rfl
    rw [hreadEq, hafter.locs x hnotD]
    exact htop.noCells x hx
  have hkept₁ : ∀ r, r ∉ a.allow → r ≠ .rsp → core₁.readReg r = a.entry r := by
    intro r hr hrsp
    by_cases hd : Loc.reg r ∈ defs
    · have hw : r ∈ f.facts.writes :=
        facts_term (List.mem_of_getElem? (by simpa using hb0)) (by rw [hterm0]; exact hd)
      rcases write_allowed hf hw with hsv | hal
      · exact absurd (saved_sub_forbid hsv) (hns r hd)
      · exact absurd (htop.allowed r hal) hr
    · rw [hafter.regsKept r hd]
      exact htop.kept r hr hrsp
  have hretAddr₁ : core₁.memory.read64 ret.returnSlot = ret.continuation.encode := by
    rw [← htop.retAddr]
    exact read64_keep fun j hj =>
      hkeepStack _ (hu.slot htop (by rw [hu.returns]; exact List.mem_cons_self) j hj)
  have hG₁ : Global W mem' (inFrame core₁ (UInt32.ofNat slowStart) 0 m.returns) holes₁ := by
    refine ⟨fun z hz => ?_, fun i hi => ?_, hg.apart, fun z hz => ?_, ?_, ?_, ?_, hg.top, hg.low, hg.room⟩
    · show mem'.readable z = false ∧ mem'.writable z = false ∧ core₁.memory.readable z = true ∧ core₁.memory.writable z = true
      rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.stack z hz
    · show mem'.readable _ = false ∧ mem'.writable _ = false ∧ core₁.memory.readable _ = true ∧ core₁.memory.writable _ = true
      rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.ctxCells i hi
    · rw [hperm₁, hperm₂]; exact hg.holesFree z (hholes z hz)
    · have he := hg.entry
      have hctx8 : ∀ i < 8, core₁.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
          m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) := fun i hi => hkeepCtx i (by omega)
      refine ⟨?_, fun i hi hh => he.cellData i hi (hholes _ hh), he.outer, fun i hi => ?_,
        fun i hi j hj hh => he.savesData i hi j hj (hholes _ hh), hr15₁, he.rsp0⟩
      · show core₁.memory.read64? (W.ctx - 64) = .ok W.entrySp
        rw [← he.cell]; exact read64?_keep hperm₃ (by simpa using hctx8)
      · show core₁.memory.read64? (W.entrySp + UInt64.ofNat (8 + 8 * i)) = .ok (saveWord W.core₀ W.retAddr i)
        rw [← he.saves i hi]
        refine read64?_keep hperm₃ fun j hj => hkeepStack _ ?_
        have hroomW := hg.room
        have h1 : (W.entrySp + UInt64.ofNat (8 + 8 * i)).toNat = W.entrySp.toNat + (8 + 8 * i) :=
          addr_toNat (by omega)
        have h2 : (W.entrySp + UInt64.ofNat (8 + 8 * i) + UInt64.ofNat j).toNat =
            W.entrySp.toNat + (8 + 8 * i) + j := by
          rw [addr_toNat (by rw [h1]; omega), h1]
        simp only [Wrap.InStack, slack] at hroomW ⊢; omega
    · show core₁.memory.read64 (W.ctx - 56) = W.limit
      rw [← hg.limit]
      exact read64_keep fun j hj => by
        have e : W.ctx - 56 + UInt64.ofNat j = W.ctx - 64 + UInt64.ofNat (8 + j) := by
          rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
        rw [e]; exact hkeepCtx (8 + j) (by omega)
    · exact fun i hi hh => hg.limitData i hi (hholes _ hh)
  have hchain₁ : Chain S W core₁.memory holes₁ { fr'' with label := slowLbl, pos := 0 } a ret below := by
    refine Chain.mono (B := a.sp.toNat + l.size + 8) htopW
      (fun z h₁ h₂ => hkeepStack z ⟨by simp only [slack] at hroomRet; omega, by omega⟩)
      (fun z hz => .inl (hholes z hz))
      (Chain.retop (by simp [hctl.fn]) hu.chain) ?_
    intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
    have hc := hu.chain
    rw [e] at hc
    obtain ⟨-, hlink, -⟩ := hc
    have hrm := (hlink f l pl hf f₁ l₁ pl₁ hf₁).1.room
    rw [hswf.inArgs_zero] at hrm
    omega
  -- Common prologue + jump helper once stack room `hlow` and `hroom` are established.
  have finishPrologue :
      ∀ {pblk : Nat} {coreP : Core}
        (hpblk : S.st.program.blocks[pblk]? =
          some { instructions := (prologue l).toArray,
                 terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl)) })
        (hp_rsp : coreP.readReg .rsp = ret.returnSlot)
        (hp_regs : ∀ r, r ≠ .r11 → coreP.readReg r = core₁.readReg r)
        (hp_r11 : coreP.readReg .r11 ≠ core₁.readReg .r11 → GPR.r11 ∈ allowedChanges S.env fr.fn f)
        (hp_r11_undef : coreP.readReg .r11 ≠ core₁.readReg .r11 → regs'.get .r11 = none)
        (hp_mem : coreP.memory = core₁.memory)
        (hlow : W.limit.toNat ≤ a.sp.toNat)
        (hroom : f.facts.calls = true → W.limit.toNat + slack ≤ a.sp.toNat),
      ∃ holes' m', SafeSteps Runtime.rejecting S.cs ((prologue l).length + 1) holes₁
          (inFrame coreP (UInt32.ofNat pblk) 0 m.returns) holes' m' ∧
        Match S W
          { s with mem := mem', regs := regs', stack := { fr'' with label := slowLbl, pos := 0 } :: below.map (·.1) }
          m' holes' { fr'' with label := slowLbl, pos := 0 } a ret below := by
    intro pblk coreP hpblk hp_rsp hp_regs hp_r11 hp_r11_undef hp_mem hlow hroom
    obtain ⟨hpk, hpsz⟩ := block_fits (cs := S.cs) hpblk
    have hpfound : S.cs.program.blocks[(UInt32.ofNat pblk).toNat]? =
        some { instructions := (prologue l).toArray,
               terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl)) } := by
      rw [UInt32.toNat_ofNat_of_lt' hpk]; exact hpblk
    have hbcP : BlockCode S.cs (UInt32.ofNat pblk) (prologue l)
        (.jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl))) :=
      ⟨hpfound, by simpa using hpsz⟩
    have hsegP : Straight.Segment S.cs (UInt32.ofNat pblk) 0 (prologue l) :=
      Straight.Segment.of_block hpfound (pre := []) (post := []) (by simp)
    have hfitsP : (prologue l).length < UInt32.size := by simpa [UInt32.size] using hpsz
    have hwP : ∀ x, (ret.returnSlot - UInt64.ofNat l.size).toNat ≤ x.toNat → x.toNat < ret.returnSlot.toNat →
        coreP.memory.writable x = true := fun x h₁ h₂ => by
      rw [hp_mem]
      rw [← htop.sp_eq] at h₁
      exact (hG₁.stack x ⟨by omega, by omega⟩).2.2.2
    have hdisP : ∀ frm ∈ m.returns, ∀ i < 8,
        ret.returnSlot.toNat ≤ (frm.returnSlot + UInt64.ofNat i).toNat := by
      intro frm hfrm i hi
      rw [hu.returns] at hfrm
      rcases List.mem_cons.1 hfrm with rfl | hfrm
      · rw [addr_toNat (by omega)]; omega
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hfrm
        have := (Chain.slots htopW ⟨f, l, pl, hf⟩ hu.chain (B := a.sp.toNat + l.size + 8)
          (fun fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁ => by
            have hc := hu.chain; rw [e] at hc; obtain ⟨-, hlink, -⟩ := hc
            have hrm := (hlink f l pl hf f₁ l₁ pl₁ hf₁).1.room
            rw [hswf.inArgs_zero] at hrm; omega) x hx i hi).2
        omega
    obtain ⟨memP, holes', hpro, hrP, hwP', hbP, hvP, hhP, hdP⟩ :=
      prologue_steps (returns := m.returns) (holes := holes₁) gs hsegP hfitsP hp_rsp
        (by simp only [maxFrame, slack] at hlowW hbd; omega) hwP hdisP
    let coreF : Core := { coreP.setReg .rsp (ret.returnSlot - UInt64.ofNat l.size) with memory := memP }
    have hfn'' : FnAt S fr''.fn f l pl := by rw [hctl.fn]; exact hf
    obtain ⟨-, codesS, postS, tS, hposS⟩ := xlPos_start hfn'' htb
    have hvalidS : S.cs.program.hasBlock (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl)) = true :=
      (hposS.blockCode.1).hasBlock
    have hjump := hbcP.safe_jump hvalidS Runtime.rejecting coreF m.returns holes'
    have hsteps := hpro.append hjump
    have hrspF : coreF.readReg .rsp = a.sp := by
      show (coreP.setReg .rsp (ret.returnSlot - UInt64.ofNat l.size)).readReg .rsp = a.sp
      rw [Validate.readReg_setReg, ite_eq_left rfl, ← htop.sp_eq]
    have hregF : ∀ r, r ≠ .rsp → coreF.readReg r = coreP.readReg r := fun r hr => by
      show (coreP.setReg .rsp _).readReg r = coreP.readReg r
      rw [Validate.readReg_setReg, ite_eq_right hr]
    have hr15F : coreF.readReg .r15 = W.ctx := by
      rw [hregF .r15 (by decide), hp_regs .r15 (by decide), hr15₁]
    have hInFrame : ∀ x, a.sp.toNat ≤ x.toNat → x.toNat < ret.returnSlot.toNat → W.InStack x := fun x h₁ h₂ =>
      ⟨by omega, by omega⟩
    have hbF : ∀ x, ¬W.InStack x ∨ ret.returnSlot.toNat ≤ x.toNat →
        memP.bytes x = core₁.memory.bytes x := fun x hx => by
      rw [← hp_mem]
      refine hbP x fun ⟨h₁, h₂⟩ => ?_
      rw [← htop.sp_eq] at h₁
      rcases hx with hns | hge
      · exact hns (hInFrame x h₁ h₂)
      · omega
    have hG_F : Global W mem'
        (inFrame coreF (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl)) 0 m.returns) holes' := by
      refine Global.mono hG₁ (by show memP.readable = core₁.memory.readable; rw [hrP, hp_mem])
        (by show memP.writable = core₁.memory.writable; rw [hwP', hp_mem])
        (fun x hx => hbF x (hx.imp_right fun h => by omega))
        (fun x hx => .inl (hhP x hx)) hr15F hG₁.entry.outer
    have hchainF : Chain S W memP holes' { fr'' with label := slowLbl, pos := 0 } a ret below := by
      refine Chain.mono (B := a.sp.toNat + l.size + 8) htopW
        (fun x h₁ _ => hbF x (.inr (by omega))) (fun x hx => .inl (hhP x hx)) hchain₁ ?_
      · intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
        have hc := hchain₁; rw [e] at hc; obtain ⟨-, hlink, -⟩ := hc
        have hrm := (hlink f l pl hfn'' f₁ l₁ pl₁ hf₁).1.room
        rw [hswf.inArgs_zero] at hrm; omega
    have hactF : ActFacts S W memP holes' { fr'' with label := slowLbl, pos := 0 } a ret f l := by
      refine ⟨fun r o hro => ?_, fun r o hro => ?_, by simpa [hctl.fn] using htop.allowed,
        htop.slot, ?_, htop.snapshot, htop.align, hlow, by rw [hswf.inArgs_zero]; omega,
        by rw [hswf.inArgs_zero]; simp⟩
      · show memP.read64 (a.sp + UInt64.ofNat o) = a.entry r
        rw [htop.sp_eq, hvP r o hro]
        have hrspNe : r ≠ .rsp := saved_ne_rsp gs (saveOff_mem hro)
        have hr11Ne : r ≠ .r11 := by
          intro e; subst e
          have := (gs.savesExact _).1 (saveOff_mem hro)
          simp [saves, calleeSaved] at this
        have hnotAllow : r ∉ a.allow := by
          intro ha
          obtain ⟨g₀, gf₀, hgf₀, hallow₀⟩ := hu.chain.allow hf
          obtain ⟨_, _, hfg₀⟩ := fnAt_of S hgf₀
          rw [hallow₀] at ha
          have hcs := (gs.savesExact _).1 (saveOff_mem hro)
          have hcs' : r ∈ SysV.calleeSaved.toList := by
            simp only [saves, calleeSaved, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hcs
            rcases hcs.1 with rfl | rfl | rfl | rfl | rfl <;> decide
          exact calleeSaved_not_callerSaved hcs' (allowed_callerSaved hfg₀ ha)
        rw [hp_regs r hr11Ne, hkept₁ r hnotAllow hrspNe]
      · show ReadableData holes' (a.sp + UInt64.ofNat o) 8
        rw [htop.sp_eq]; exact hdP r o hro
      · show memP.read64 ret.returnSlot = ret.continuation.encode
        rw [← hretAddr₁]
        exact read64_keep fun j hj => hbF _ (.inr (by rw [addr_toNat (by omega)]; omega))
    have hspanF := hactF.span htopW
    have hoffS : offsetOf l slowLbl 0 codesS = 0 := by simp [offsetOf, preOf, hslowNe]
    have hpcS : (inFrame coreF (UInt32.ofNat ((ctxOf S.placed pl).labelBase + slowLbl)) 0 m.returns).pc =
        pcOf S pl slowLbl (offsetOf l slowLbl 0 codesS) := by
      simp [inFrame, pcOf, hoffS]
    refine ⟨holes', _, hsteps, rfl, rfl, rfl, hu.returns, hu.ctx, ⟨f, l, pl, ?_⟩, hchainF, hG_F⟩
    refine ⟨hfn'', ⟨tb, codesS, postS, tS, hposS, hpcS⟩, ?_, hrspF, ?_, hactF,
      (fun x hx v hv => by rw [hnoCells₁ x hx] at hv; cases hv),
      hroom, by rw [hswf.inArgs_zero]; simpa [hctl.inArgs] using htop.noInArgs,
      by rw [htop.xmmsEmpty]; exact X86.Xmms.size_empty,
      fun _ _ hv => by simp [htop.xmmsEmpty, X86.Xmms.get_empty] at hv⟩
    · refine ⟨hafter.agree.size, ?_, hr15F, ?_,
        (fun x hx v hv => by rw [hnoCells₁ x hx] at hv; cases hv),
        frameCells_of hG_F gs hspanF hfn''.play hfn''.pfacts hrspF⟩
      · intro r hr v hv
        have hrspNe : r ≠ .rsp := by intro e; subst e; simp [Xl.reserved] at hr
        show coreF.readReg r = v
        rw [hregF r hrspNe]
        by_cases h11 : r = .r11
        · subst h11
          by_cases hch : coreP.readReg .r11 = core₁.readReg .r11
          · rw [hch]; exact hafter.agree.regsRel .r11 hr v hv
          · rw [hp_r11_undef hch] at hv; cases hv
        · rw [hp_regs r h11]; exact hafter.agree.regsRel r hr v hv
      · have hin := hafter.agree.inside
        refine ⟨fun x hx => by show memP.readable x = true; rw [hrP, hp_mem]; exact hin.readable x hx,
          fun x hx => by show memP.writable x = true; rw [hwP', hp_mem]; exact hin.writable x hx,
          fun x hx => ?_⟩
        show memP.bytes x = mem'.bytes x
        rw [hbF x (.inl fun hst => by
          rcases hx with hx | hx
          · rw [(hG₁.stack x hst).1] at hx; cases hx
          · rw [(hG₁.stack x hst).2.1] at hx; cases hx)]
        exact hin.bytes x hx
    · intro r hr hrspNe
      right
      show coreF.readReg r = a.entry r
      rw [hregF r hrspNe]
      by_cases h11 : r = .r11
      · subst h11
        by_cases hch : coreP.readReg .r11 = core₁.readReg .r11
        · rw [hch]; exact hkept₁ .r11 hr hrspNe
        · exact absurd (htop.allowed .r11 (hp_r11 hch)) hr
      · rw [hp_regs r h11]; exact hkept₁ r hr hrspNe
  -- Dispatch on whether `f` has a deferred stack check at `slowStart`.
  obtain ⟨pl', hpl', -, -, -, -, hslow⟩ :=
    sw_at_slow S hf.func hf.layout htop.sw hsk
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst pl'
  have hctxB : ∀ j < 8, W.ctx - 56 + UInt64.ofNat j = W.ctx - 64 + UInt64.ofNat (8 + j) := by
    intro j _; rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
  by_cases hc : FrameLayout.checked f.facts l = true
  · -- Deferred stack check at `slowStart`, prologue+jump at `slowStart + 1`.
    have hswChk : sw.checked = true := hswf.checked_eq.trans hc
    rw [ite_eq_left hswChk] at hslow
    obtain ⟨hchkBlk, hproBlk⟩ := hslow
    obtain ⟨hk2, -⟩ := block_fits (cs := S.cs) hchkBlk
    have hbc : BlockCode S.cs (UInt32.ofNat slowStart) [Instr.lea .r11 (rspBelow (l.size + slack))]
        (.branch cmpRM [.reg .r11, .mem stackLimitCell] .unsignedLt 1 (UInt32.ofNat (slowStart + 1))) :=
      ⟨by rw [UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hk2)]; exact hchkBlk, by simp [UInt32.size]⟩
    have hexit : ExitGroupAt S.cs := fun j hj => exit_at S.ok hj
    have h2 : S.cs.program.hasBlock 1 = true := (hexit.fail (k := 2) (by decide) (by decide)).hasBlock
    have h3 : S.cs.program.hasBlock (UInt32.ofNat (slowStart + 1)) = true := hasBlock_of hproBlk
    have hlimOk : core₁.memory.read64? (core₁.readReg .r15 - 56) = .ok W.limit := by
      rw [hr15₁]
      have h := (rangeAllowed_iff core₁.memory.readable (W.ctx - 56) 8).2 fun j hj => by
        rw [hctxB j hj]; exact (hG₁.ctxCells (8 + j) (by omega)).2.2.1
      have hlim : core₁.memory.read64 (W.ctx - 56) = W.limit := hG₁.limit
      simp [Memory.read64?, Memory.read?, w64_bytes, h, ← hlim, Memory.read64]
    have hdata : ReadableData holes₁ (core₁.readReg .r15 - 56) 8 := by
      rw [hr15₁]; exact hG₁.limitData
    have hchk := check_steps (returns := m.returns) hbc
      (by simp only [maxFrame, slack] at hbd ⊢; omega) h2 h3 hlimOk hdata
    rw [hrsp₁] at hchk
    by_cases hX : (ret.returnSlot - UInt64.ofNat (l.size + slack)).toNat < W.limit.toNat
    · -- Stack check fails: exit with status 2
      left
      rw [ite_eq_left hX] at hchk
      have hef : EntryFrame W.ctx W.entrySp W.core₀ W.retAddr
          (inFrame (core₁.setReg .r11 (ret.returnSlot - UInt64.ofNat (l.size + slack))) 1 0 m.returns) holes₁ :=
        ⟨hG₁.entry.cell, hG₁.entry.cellData, hG₁.entry.outer, hG₁.entry.saves, hG₁.entry.savesData,
          by show (core₁.setReg .r11 _).readReg .r15 = W.ctx; rw [Validate.readReg_setReg, ite_eq_right (by decide), hr15₁],
          hG₁.entry.rsp0⟩
      obtain ⟨n, after, -, hsafe, hexitE⟩ := Wrapper.fail_safe hexit Runtime.rejecting (k := 2) (by decide)
        (by decide) hef rfl rfl
      refine ⟨2 + n, holes₁, after, hchk.append hsafe, hexitE, ?_⟩
      rw [hexitE.rsp, hef.rsp0]
      have := hef.savesData 6 (by decide)
      simpa using this
    · -- Stack check passes: run prologue + jump at `slowStart + 1`
      right
      rw [ite_eq_right hX] at hchk
      have hXn : (ret.returnSlot - UInt64.ofNat (l.size + slack)).toNat = ret.returnSlot.toNat - (l.size + slack) :=
        sub_ofNat_toNat (by simp only [maxFrame, slack] at hlowW hbd hroomRet ⊢; omega)
      have hspOk : W.limit.toNat + slack ≤ a.sp.toNat := by
        rw [hXn] at hX
        simp only [maxFrame, slack] at hX hlowW hbd hroomRet ⊢
        omega
      have hr11_none : regs'.get .r11 = none := by
        have hnot11 : Loc.reg .r11 ∉ defs := fun hd =>
          hns .r11 hd (r11_mem_forbid hc)
        have hloc := hafter.locs (.reg .r11) hnot11
        simp only [Xl.read, Xl.reserved] at hloc
        exact hloc.trans (htop.noR11 hlPfx hc)
      obtain ⟨holes', m', hpro, hm'⟩ := finishPrologue
        (coreP := core₁.setReg .r11 (ret.returnSlot - UInt64.ofNat (l.size + slack))) hproBlk
        (by rw [Validate.readReg_setReg, ite_eq_right (by decide), hrsp₁])
        (fun r hr => by rw [Validate.readReg_setReg, ite_eq_right hr])
        (fun _ => r11_allowed hf hc) (fun _ => hr11_none) rfl
        (by simp only [slack] at hspOk; omega) (fun _ => hspOk)
      exact ⟨2 + ((prologue l).length + 1), holes', m', hchk.append hpro, hm'⟩
  · -- No stack check: run prologue + jump directly at `slowStart`.
    right
    have hswChk : sw.checked = false := by
      rw [hswf.checked_eq]; cases h : FrameLayout.checked f.facts l <;> simp_all
    rw [ite_eq_right (by simp [hswChk])] at hslow
    obtain ⟨hsl, hnc⟩ := unchecked_slack gs hc
    obtain ⟨holes', m', hpro, hm'⟩ := finishPrologue (coreP := core₁) hslow hrsp₁ (fun _ _ => rfl)
      (fun h => absurd rfl h) (fun h => absurd rfl h) rfl
      (by simp only [slack] at hsl hroomRet; omega)
      (fun h => by rw [hnc] at h; cases h)
    exact ⟨(prologue l).length + 1, holes', m', hpro, hm'⟩

/-! ## Fast-path early return (`pl.start + 1`, zero epilogue) -/

/-- One-step `ret` from the unframed early-return block `bFast` (`pl.start + 1`)
with zero epilogue instructions. -/
private theorem unframed_ret_step {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator} {mblk : Nat}
    (hpos : UnframedPos S fr f l pl sw b bEmit codes post t mblk)
    (hpc : m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take fr.pos).flatten.length⟩)
    (hend : fr.pos = b.body.size) {vs : List Loc} (hterm : bEmit.term = .ret vs) :
    SafeSteps Runtime.rejecting S.cs 1 holes m holes
      { core := m.core.setReg .rsp (ret.returnSlot + 8), pc := ret.continuation,
        returns := below.map (·.2.2), status := .running } := by
  have hg := hu.global
  have hf := htop.fn
  have hterm' := hpos.term
  rw [hterm] at hterm'
  have hpt : post = [] ∧ t = .ret := by
    by_cases hcr : Xl.conventionResults vs = true
    · have := hterm'
      simp only [FnCtx.term, hcr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq,
        swCtxOf, epilogue, emptyLayout, List.map_nil, List.append_nil,
        beq_self_eq_true, ↓reduceIte] at this
      exact ⟨this.1.symm, this.2.symm⟩
    · simp [FnCtx.term, hcr, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hterm'
  obtain ⟨rfl, rfl⟩ := hpt
  have hcode := hpos.blockCode
  have hlen : (codes.take fr.pos).flatten.length = (codes.flatten ++ []).length := by
    simp [hend, ← hpos.len, List.take_length]
  rw [hlen] at hpc
  obtain ⟨g, gf, hgf, hallow⟩ := hu.chain.allow hf
  obtain ⟨gl, gpl, hfg⟩ := fnAt_of S hgf
  have hcs : ∀ r ∈ SysV.calleeSaved.toList, m.core.readReg r = a.entry r := by
    intro r hr
    refine htop.kept r (fun ha => ?_) (rsp_not_calleeSaved (by simpa using hr))
    rw [hallow] at ha
    exact calleeSaved_not_callerSaved hr (allowed_callerSaved hfg ha)
  have hreadable : m.core.memory.read64? ret.returnSlot = .ok ret.continuation.encode := by
    rw [← htop.retAddr]
    have h := (rangeAllowed_iff m.core.memory.readable ret.returnSlot 8).2 fun i hi =>
      (hg.stack _ (hu.slot htop (by rw [hu.returns]; exact List.mem_cons_self) i hi)).2.2.1
    simp [Memory.read64?, Memory.read?, w64_bytes, h, Memory.read64]
  have hret := hcode.safe_ret Runtime.rejecting m.core ret (below.map (·.2.2)) holes
    htop.rsp hreadable (by rw [htop.snapshot]; exact calleeSavedMatch_of hcs)
  rw [← hu.returns, ← unframed_machine_at hu.running hu.kernel hpc] at hret
  exact hret

/-- Early return from the outermost activation (`below = []`): 1-step `ret` into
the export wrapper, then `success_exit`. -/
private theorem unframed_step_done {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} (hu : UnframedMatch S W s m holes fr a ret [])
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator} {mblk : Nat}
    (hpos : UnframedPos S fr f l pl sw b bEmit codes post t mblk)
    (hpc : m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take fr.pos).flatten.length⟩)
    (hend : fr.pos = b.body.size) {vs : List Loc} (hterm : b.term = .ret vs) (hbe : bEmit = b)
    (hcr : Xl.conventionResults vs = true) {vals : List Word} (hread : Xl.readAll s.regs fr vs = some vals)
    (hone : f.results = 1) (hwc : WrapCont S W) :
    ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      ∃ val, Exit W.core₀ W.retAddr 0 val after ∧ Final (vals, s.mem) val after.core.memory holes' ∧
        ReadableData holes' (after.core.readReg .rsp) 8 := by
  have hst := unframed_ret_step hu htop hpos hpc hend (by rw [hbe]; exact hterm)
  have hg := hu.global
  have hf := htop.fn
  obtain ⟨hframe, -, -, -, -⟩ := hu.chain f l pl hf
  obtain ⟨blk, pre, hcode, hcont⟩ := hwc
  have hreturns : m.returns = [ret] := by simpa using hu.returns
  have hsp : ret.returnSlot + 8 = W.entrySp := by
    rcases hg.entry.outer with h | ⟨inner, f₁, h, h₁, -⟩
    · rw [hreturns] at h; cases h
    · rw [hreturns] at h
      cases inner with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, and_true] at h
        rw [h]; exact h₁
      | cons _ _ => simp at h
  let core₂ := m.core.setReg .rsp (ret.returnSlot + 8)
  simp only [List.map_nil] at hst
  have hM : ({ core := core₂, pc := ret.continuation, returns := [], status := .running } : Machine) =
      inFrame core₂ blk pre.length [] := by
    rw [hframe, hcont]; rfl
  rw [hM] at hst
  have hglob : Global W s.mem (inFrame core₂ blk pre.length []) holes := by
    refine Global.mono hg rfl rfl (fun _ _ => rfl) (fun _ hx => .inl hx) ?_ (.inl rfl)
    show core₂.readReg .r15 = W.ctx
    rw [Validate.readReg_setReg, ite_eq_right (by decide)]
    exact htop.agree.ctxReg
  have hrsp₂ : core₂.readReg .rsp = W.entrySp := by
    rw [Validate.readReg_setReg, ite_eq_left rfl, hsp]
  obtain ⟨after, hex, hexit, hmem, hdata⟩ := success_exit hcode hglob.entry rfl hrsp₂
  refine ⟨_, holes, after, hst.append hex, core₂.readReg .rax, hexit, ⟨?_, ?_, fun x hx => hg.holesFree x hx⟩, hdata⟩
  · obtain ⟨hlenV, hgetV⟩ := readAll_get hread
    have hbmem : b ∈ f.blocks.toList := List.mem_of_getElem? (by simpa using hpos.block)
    have hvs : vs.length = 1 := by rw [(hf.arities hbmem).2.1 vs hterm, hone]
    obtain ⟨r, hr, hvs0⟩ := conventionResults_get hcr (i := 0) (by omega)
    simp only [Lir.Conv.resultRegs, List.getElem?_cons_zero, Option.some.injEq] at hr
    subst hr
    obtain ⟨v, hv, hrd⟩ := hgetV 0 _ hvs0
    have hreg : core₂.readReg .rax = v := by
      rw [Validate.readReg_setReg, ite_eq_right (by decide)]
      exact htop.agree.regsRel .rax rfl v (by simpa [Xl.read, Xl.reserved] using hrd)
    obtain ⟨v', rfl⟩ := List.length_eq_one_iff.1 (hlenV.trans hvs)
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
    simp [hv, hreg]
  · show Inside s.mem after.core.memory
    rw [hmem]
    exact htop.agree.inside

/-- Early return to a suspended (framed) caller: 1-step `ret`, resuming the
caller in framed `Match`. -/
private theorem unframed_step_ret {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {fr₁ : Xl.Frame} {a₁ : Act} {ret₁ : ReturnFrame}
    {rest : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret ((fr₁, a₁, ret₁) :: rest))
    {f : Func Loc} {l : FrameLayout} {pl : Placed} {sw : ShrinkWrap}
    (htop : UnframedTop S W s m holes fr a ret f l pl sw)
    {b bEmit : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator} {mblk : Nat}
    (hpos : UnframedPos S fr f l pl sw b bEmit codes post t mblk)
    (hpc : m.pc = ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take fr.pos).flatten.length⟩)
    (hend : fr.pos = b.body.size) {vs : List Loc} (hterm : b.term = .ret vs) (hbe : bEmit = b)
    (hcr : Xl.conventionResults vs = true) {vals : List Word} (hread : Xl.readAll s.regs fr vs = some vals)
    (hres : fr₁.results = vals.length) :
    ∃ n m', SafeSteps Runtime.rejecting S.cs n holes m holes m' ∧
      Match S W { s with regs := Xl.returnRegs fr₁.saved fr₁.clobber vals, xmms := X86.Xmms.empty, stack := resumed fr₁ :: rest.map (·.1) }
        m' holes (resumed fr₁) a₁ ret₁ rest := by
  have hst := unframed_ret_step hu htop hpos hpc hend (by rw [hbe]; exact hterm)
  have hg := hu.global
  have hf := htop.fn
  obtain ⟨⟨f₁, l₁, pl₁, hf₁⟩, hlink, hrest⟩ := hu.chain
  obtain ⟨⟨⟨b₁, codes₁, post₁, t₁, hpos₁, hcont⟩, hsp, hentry, ⟨b₁', g, args, rets, gf, hb₁', hcall, hgf, hallow⟩,
    -⟩, hact₁, hsusp⟩ := hlink f l pl hf f₁ l₁ pl₁ hf₁
  obtain ⟨⟨b₁'', g', args', rets', hb₁'', hpos0, hcall', hclob, hres'⟩, -, hsize₁, hregs₁, h15₁, -, hkept₁,
    hcells₁, hin₁, hroom₁⟩ := hsusp
  have e₁ : b₁'' = b₁' := Option.some.inj (hb₁''.symm.trans hb₁')
  subst e₁
  rw [hcall'] at hcall
  simp only [Option.some.injEq, Inst.call.injEq] at hcall
  obtain ⟨e₁, e₂, e₃⟩ := hcall
  subst g' args' rets'
  have hs₁ := hf₁.checks.1
  have hbmem₁ : b₁'' ∈ f₁.blocks.toList := List.mem_of_getElem? (by simpa using hb₁'')
  have himem₁ : Inst.call g args rets ∈ b₁''.body.toList := List.mem_of_getElem? (by simpa using hcall')
  have harity := call_arity hf₁ hbmem₁ himem₁ hgf
  obtain ⟨hlenV, hgetV⟩ := readAll_get hread
  have hretN := htop.retSlot_toNat
  have hhigh := htop.high
  have htopW := hg.top
  have hspNew : (m.core.setReg .rsp (ret.returnSlot + 8)).readReg .rsp = a₁.sp := by
    rw [Validate.readReg_setReg, ite_eq_left rfl]
    apply word_eq
    rw [show (8 : Word) = UInt64.ofNat 8 from rfl, addr_toNat (by omega), hretN, hsp]
  have hregNew : ∀ r, r ≠ .rsp → (m.core.setReg .rsp (ret.returnSlot + 8)).readReg r = m.core.readReg r :=
    fun r hr => by rw [Validate.readReg_setReg, ite_eq_right hr]
  have hcallerReg : ∀ r, r ∉ a.allow → r ≠ .rsp → (m.core.setReg .rsp (ret.returnSlot + 8)).readReg r = a₁.regs r :=
    fun r hr hsp' => by rw [hregNew r hsp', htop.kept r hr hsp', hentry r hsp']
  have hallowSub : ∀ r, r ∉ a₁.allow → r ∉ a.allow := by
    intro r hr ha
    rw [hallow] at ha
    simp only [allowedChanges, List.mem_append] at ha
    rcases ha with ha | ha
    · exact hr (hact₁.allowed r (clobbers_allowed hf₁ hbmem₁ himem₁ ha))
    · have hrR : r ∈ Lir.Conv.resultRegs := List.mem_of_mem_take ha
      have hlt : ∃ i, i < rets.length ∧ Lir.Conv.resultRegs[i]? = some r := by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
        rw [List.getElem?_take] at hi
        split at hi
        · exact ⟨i, by rw [← harity]; assumption, hi⟩
        · simp at hi
      obtain ⟨i, hi, hri⟩ := hlt
      have e₂ : b₁ = b₁'' := Option.some.inj (hpos₁.block.symm.trans hb₁'')
      subst e₂
      obtain ⟨code, -, hinst⟩ := hpos₁.insts (fr₁.pos - 1) _ hcall'
      obtain ⟨r', hr', hrets⟩ := conventionResults_get (inst_call_conv hinst) hi
      rw [hri] at hr'
      cases hr'
      rcases results_allowed hf₁ hbmem₁ himem₁ (List.mem_of_getElem? hrets) with h | h
      · exact resultReg_not_saved hs₁ hrR h
      · exact hr (hact₁.allowed r h)
  have hcs : ∀ r, r ∈ SysV.calleeSaved.toList → r ∉ a.allow := fun r hr ha => by
    obtain ⟨g₀, gf₀, hgf₀, hallow₀⟩ := hu.chain.allow hf
    obtain ⟨_, _, hfg₀⟩ := fnAt_of S hgf₀
    rw [hallow₀] at ha
    exact calleeSaved_not_callerSaved hr (allowed_callerSaved hfg₀ ha)
  have h15 : (m.core.setReg .rsp (ret.returnSlot + 8)).readReg .r15 = W.ctx := by
    rw [hcallerReg _ (hcs _ (by decide)) (by decide), h15₁]
  obtain ⟨hsizeR, hgetR⟩ := returnRegs_spec hsize₁ fr₁.clobber vals
  have hglob : Global W s.mem
      { core := m.core.setReg .rsp (ret.returnSlot + 8), pc := ret.continuation,
        returns := ((fr₁, a₁, ret₁) :: rest).map (·.2.2), status := .running } holes := by
    refine Global.mono hg rfl rfl (fun _ _ => rfl) (fun _ hx => .inl hx) h15 ?_
    rcases hg.entry.outer with h | ⟨inner, f₀, h, h₁, h₂⟩
    · rw [hu.returns] at h; cases h
    · rw [hu.returns] at h
      cases inner with
      | nil => simp at h
      | cons x inner' =>
        simp only [List.cons_append, List.cons.injEq] at h
        refine .inr ⟨inner', f₀, by simp only [List.map_cons]; exact h.2, h₁,
          fun g hg' => h₂ g (List.mem_cons_of_mem _ hg')⟩
  have span₁ := hact₁.span htopW
  have hchain := Chain.retop (fr := fr₁) (fr' := resumed fr₁) rfl hrest
  refine ⟨1, _, hst, rfl, rfl, rfl, by simp, hu.ctx, ⟨f₁, l₁, pl₁, ⟨hf₁,
    ⟨b₁, codes₁, post₁, t₁, ⟨hpos₁.block, hpos₁.found, hpos₁.len, hpos₁.instsRaw, hpos₁.term, hpos₁.pos⟩, hcont⟩,
    ⟨hsizeR, ?_, h15, ?_, ?_, ?_⟩, hspNew, ?_, ?_, ?_, fun _ => hroom₁, hin₁,
    X86.Xmms.size_empty, fun _ _ hv => by simp [X86.Xmms.get_empty] at hv⟩⟩, hchain, hglob⟩
  · intro r hr v hv
    rcases hgetR r v hv with ⟨i, hri, hvi⟩ | ⟨hnr, hncl, hsv⟩
    · have hiv : i < vs.length := by rw [← hlenV]; exact (List.getElem?_eq_some_iff.1 hvi).1
      obtain ⟨r', hr', hvsi⟩ := conventionResults_get hcr hiv
      rw [hri] at hr'
      cases hr'
      obtain ⟨v', hv', hrd⟩ := hgetV i _ hvsi
      have e : v' = v := Option.some.inj (hv'.symm.trans hvi)
      subst e
      rw [Xl.read_reg hr] at hrd
      have hrR : r ∈ Lir.Conv.resultRegs := List.mem_of_getElem? hri
      have hrsp : r ≠ .rsp := by intro e; subst e; simp [Lir.Conv.resultRegs] at hrR
      show (m.core.setReg .rsp (ret.returnSlot + 8)).readReg r = v'
      rw [hregNew r hrsp]
      exact htop.agree.regsRel r hr v' hrd
    · have hrsp : r ≠ .rsp := by intro e; subst e; simp [Xl.reserved] at hr
      have hna : r ∉ a.allow := by
        rw [hallow]
        simp only [allowedChanges, List.mem_append, not_or]
        refine ⟨fun hc => ?_, fun ht => hnr ?_⟩
        · rw [← hclob] at hc; simp at hncl; exact hncl hc
        · rw [harity, ← hres', hres] at ht; exact mem_take_zip_fst ht
      show (m.core.setReg .rsp (ret.returnSlot + 8)).readReg r = v
      rw [hcallerReg r hna hrsp]
      exact hregs₁ r hr v hsv
  · exact htop.agree.inside
  · intro x hx v hv
    have hv' : Xl.read Xl.Regs.empty fr₁ x = some v := by
      cases x with
      | reg r => simp [Loc.isCell] at hx
      | _ => simpa [Xl.read, resumed] using hv
    obtain ⟨mm, hmm, hmv, -⟩ := hcells₁ x hx v hv'
    refine ⟨mm, hmm, ?_⟩
    rw [cell_rsp hmm (c₂ := atSp a₁.sp) (by rw [hspNew]; rfl)]
    exact hmv
  · exact frameCells_of hglob hs₁ span₁ hf₁.play hf₁.pfacts hspNew
  · intro r hr hsp'
    rcases hkept₁ r hr hsp' with h | h
    · exact .inl h
    · exact .inr (by rw [hcallerReg r (hallowSub r hr) hsp', h])
  · exact ⟨hact₁.saves, hact₁.savesData, hact₁.allowed, hact₁.slot, hact₁.retAddr, hact₁.snapshot, hact₁.align,
      hact₁.low, hact₁.high, hact₁.inBound⟩
  · intro x hx v hv mm hmm
    have hv' : Xl.read Xl.Regs.empty fr₁ x = some v := by
      cases x with
      | reg r => simp [Loc.isCell] at hx
      | _ => simpa [Xl.read, resumed] using hv
    obtain ⟨mm', hmm', -, hdata⟩ := hcells₁ x hx v hv'
    rw [hmm] at hmm'; cases hmm'
    rw [cell_rsp hmm (c₂ := atSp a₁.sp) (by rw [hspNew]; rfl)]
    exact hdata

/-! ## One Xl step from `UnframedMatch` -/

/-- What one Xl step's outcome needs of the machine (polymorphic over framed
`Match` and unframed `UnframedMatch`). -/
def StepOk (S : Stk) (W : Wrap) (m : Machine) (holes : Holes) : Xl.LStep → Prop
  | .next s' c =>
      (∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
        Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
      ∃ n holes' m' fr' a' ret' below', c.toNat ≤ n ∧ SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
        SimMatch S W s' m' holes' fr' a' ret' below'
  | .done v => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      ∃ val, Exit W.core₀ W.retAddr 0 val after ∧ Final v val after.core.memory holes' ∧
        ReadableData holes' (after.core.readReg .rsp) 8
  | .fail failure => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr (UInt64.ofNat (statusOf failure)) 0 after ∧
        ReadableData holes' (after.core.readReg .rsp) 8
  | .trap => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr 4 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8
  | .stuck => True

/-- One Xl step from an unframed early-return header state (`UnframedMatch`). -/
theorem step_sim_unframed {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)}
    (hu : UnframedMatch S W s m holes fr a ret below) (hwc : WrapCont S W) :
    StepOk S W m holes (Xl.step S.p S.env s) := by
  obtain ⟨f, l, pl, sw, htop⟩ := hu.top
  obtain ⟨b, bEmit, codes, post, t, mblk, hpos, hpc⟩ := htop.code
  have hswf := shrinkWrap_facts htop.sw
  have hfunc := htop.fn.func
  have hblock := hpos.block
  have hffB : blockBodyFrameFree (if sw.pfx.contains fr.label then swEntryForbidden l f.facts else l.saved) b = true := by
    rcases hpos.case_lbl with ⟨i, hi, -, -⟩ | ⟨j, hj, -, -⟩
    · have hmem : fr.label ∈ sw.pfx := List.mem_of_getElem? hi
      obtain ⟨b', _, _, _, _, _, _, hb', hff', -⟩ := hswf.pfx_ok fr.label hmem
      have e : b = b' := Option.some.inj (hblock.symm.trans hb')
      subst e; rw [List.contains_iff_mem.2 hmem]; exact hff'
    · have hmem : fr.label ∈ sw.fastRets := List.mem_of_getElem? hj
      have hnotPfx : fr.label ∉ sw.pfx := fun hp => hswf.pfx_disjoint_fast fr.label hp hmem
      have hct : sw.pfx.contains fr.label = false := by
        cases h : sw.pfx.contains fr.label
        · rfl
        · exact absurd (List.contains_iff_mem.1 h) hnotPfx
      obtain ⟨bf, _, hbf, hffF, -⟩ := hswf.fast_ok fr.label hmem
      have e : b = bf := Option.some.inj (hblock.symm.trans hbf)
      subst e; rw [hct]; exact hffF
  obtain ⟨smem, sctx, sregs, sxmms, sstack⟩ := s
  have hstk : sstack = fr :: below.map (·.1) := hu.stack
  subst hstk
  have hctx : sctx = W.ctx := hu.ctx
  unfold Xl.step
  simp only [hfunc, hblock]
  split
  · -- Body instruction in prefix or fast-return block
    rename_i hlt
    obtain ⟨x, hx⟩ : ∃ x, b.body[fr.pos]? = some x := ⟨_, Array.getElem?_eq_getElem hlt⟩
    have hxe : b.body[fr.pos] = x := by
      rw [Array.getElem?_eq_getElem hlt] at hx; exact Option.some.inj hx
    rw [hxe]
    have hffX : instFrameFree (if sw.pfx.contains fr.label then swEntryForbidden l f.facts else l.saved) x = true := by
      simp only [blockBodyFrameFree, Bool.and_eq_true, List.all_eq_true] at hffB
      exact hffB.2 x (List.mem_of_getElem? (by simpa using hx))
    cases x with
    | call _ _ _ => simp [instFrameFree] at hffX
    | externCall _ _ _ => simp [instFrameFree] at hffX
    | chain _ => simp [instFrameFree] at hffX
    | vec16 _ _ _ _ => simp [instFrameFree] at hffX
    | vec _ => simp [instFrameFree] at hffX
    | op o defs args =>
      dsimp only
      split
      · rename_i regs' fr'' xmms' mem' hexec
        simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
        obtain ⟨bs, hbs, ⟨regs₁, fr₁, mem₁, fl⟩, hrun, he⟩ := hexec
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        rw [hctx] at hrun
        obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
        simp only [FnCtx.inst, FnCtx.bind, hbs, bind, Except.bind, pure, Except.pure] at hinst
        have key : ∃ xs, (swCtxOf S.placed pl).rowArgs bs = .ok xs ∧ rowShape o bs xs false = true ∧
            code = [.op o xs] := by
          split at hinst
          · simp at hinst
          rename_i xs hxs
          split at hinst
          · rename_i hcond
            simp only [Except.ok.injEq] at hinst
            simp only [Bool.and_eq_true] at hcond
            exact ⟨xs, hxs, hcond.2, hinst.symm⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hinst
        obtain ⟨xs, hxs, hshape, rfl⟩ := key
        obtain ⟨core', hex, hafter, hfoot, -⟩ := op_sim hbs hxs hshape htop.agree hrun
        rw [(bindRow_regs hbs).2] at hafter
        obtain ⟨holes', m', hst, hu'⟩ := unframed_step_row hu htop hpos hpc hx hffX hcode hex hfoot hafter
        exact .inr ⟨1, holes', m', _, a, ret, below, by simp, hst, .unframed hu'⟩
      · trivial
    | fused p pargs q defs cargs =>
      dsimp only
      split
      · rename_i regs' fr'' xmms' mem' hexec
        simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
        obtain ⟨pb, hpb, qb, hqb, ⟨regs₁, fr₁, mem₁, fl⟩, hrun, he⟩ := hexec
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        rw [hctx] at hrun
        obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
        simp only [FnCtx.inst, FnCtx.bind, hpb, hqb, bind, Except.bind, pure, Except.pure] at hinst
        have key : ∃ (pxs qxs : List Arg) (zs : List GPR), (swCtxOf S.placed pl).rowArgs pb = .ok pxs ∧
            (swCtxOf S.placed pl).rowArgs qb = .ok qxs ∧
            rowShape p pb pxs false = true ∧ rowShape q qb qxs true = true ∧
            (qb.filter Bound.narrowOutput).flatMap Bound.defs = zs.map Loc.reg ∧ (∀ r ∈ zs, Xl.reserved r = false) ∧
            code = zs.map zeroReg ++ [.fused p pxs q qxs] := by
          split at hinst
          · simp at hinst
          rename_i pxs hpxs
          split at hinst
          · simp at hinst
          rename_i qxs hqxs
          split at hinst
          · rename_i hcond
            split at hinst
            · simp at hinst
            rename_i zeroes hzeroes
            simp only [Except.ok.injEq] at hinst
            have hz := zeroes_regs ?_ hzeroes
            · obtain ⟨zs, hzs, rfl, hzr⟩ := hz
              simp only [Bool.and_eq_true] at hcond
              exact ⟨pxs, qxs, zs, hpxs, hqxs, hcond.1.2, hcond.2, hzs, hzr, hinst.symm⟩
            · intro loc z hz
              try simp only [throw, throwThe, MonadExceptOf.throw] at hz
              split at hz
              · simp at hz
              · split at hz
                · simp at hz
                · rename_i r hg
                  simp only [Except.ok.injEq] at hz
                  cases loc with
                  | reg r' =>
                    obtain ⟨hres, e⟩ := gpr_ok hg
                    subst e
                    exact ⟨_, rfl, hres, hz.symm⟩
                  | _ => simp [gpr, throw, throwThe, MonadExceptOf.throw] at hg
          · simp [throw, throwThe, MonadExceptOf.throw] at hinst
        obtain ⟨pxs, qxs, zs, hpx, hqx, hps, hqs, hzs, hzr, rfl⟩ := key
        have hz₁ : ∀ r ∈ zs, (zeroAll m.core zs).readReg r = 0 := fun r hr => by simp [zeroAll_readReg, hr]
        have hz₂ : ∀ r, r ∉ zs → (zeroAll m.core zs).readReg r = m.core.readReg r := fun r hr => by
          simp [zeroAll_readReg, hr]
        obtain ⟨core₁, fl₁, core', hp, hq, hafter, footP, footQ, -, -⟩ :=
          fused_sim hpb hqb hpx hqx hps hqs hzs htop.agree hz₁ hz₂ (zeroAll_memory _ _) hrun
        rw [(bindRow_regs hqb).2] at hafter
        have hpsafe := footP.safe_unframed hu htop
        have hqsafe := footQ.safe_unframed hu htop
        obtain ⟨hseg, hfits⟩ := hpos.segment hcode
        have hzero := zero_steps (returns := m.returns) (holes := holes) zs (core := m.core) hseg.left
          (by simp [UInt32.size] at hfits ⊢; omega)
        have hfused := hseg.right.safe_fused (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting hpsafe hqsafe hp hq
        rw [List.length_map] at hfused
        have hsteps := hzero.append hfused
        rw [← unframed_machine_at hu.running hu.kernel hpc] at hsteps
        obtain ⟨hnocell, hnoforb⟩ := instFrameFree_props hffX
        have hnosave : ∀ r, Loc.reg r ∈ (Inst.fused p pargs q defs cargs).defs → r ∉ l.saved := fun r hr hs => by
          have := hnoforb r hr
          by_cases h0 : sw.pfx.contains fr.label = true
          · simp only [h0, ↓reduceIte] at this; exact this (saved_sub_forbid hs)
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at this; exact this hs
        have hpos' : UnframedPos S { fr₁ with label := fr.label, pos := fr.pos + 1 } f l pl sw b bEmit codes post t mblk :=
          ⟨hpos.block, hpos.case_lbl, hpos.body_eq, hpos.found, hpos.len, hpos.insts, hpos.term,
            by show fr.pos + 1 ≤ b.body.size; omega⟩
        have hup := hu.update htop
          (fun r hr => facts_inst (List.mem_of_getElem? (by simpa using hpos.block))
            (List.mem_of_getElem? (by simpa using hx)) hr)
          hnosave hnocell hafter (holes' := nextHoles holes (.op q qxs) (zeroAll m.core zs))
          (fun y hy => nextHoles_op_sub y hy) hpos'
          (fun hL hc => ⟨fun h11 => by
            have := hnoforb .r11 h11
            have hct : sw.pfx.contains fr.label = true := List.contains_iff_mem.2 hL
            simp only [hct, ↓reduceIte] at this
            exact this (r11_mem_forbid hc), hL⟩)
        have hlblEq : fr₁.label = fr.label := hafter.ctl.label
        have hfrEq : ({ fr₁ with label := fr.label, pos := fr.pos + 1 } : Xl.Frame) = { fr₁ with pos := fr.pos + 1 } := by
          cases fr₁; simp only at hlblEq; subst hlblEq; rfl
        rw [hfrEq] at hup
        rw [unframed_machine_next hu.running hu.kernel, take_succ_flatten_len hcode] at hup
        exact .inr ⟨zs.length + 1, _, _, _, a, ret, below, by simp, hsteps,
          .unframed (by simpa [Nat.add_assoc] using hup)⟩
      · trivial
    | move dst src =>
      dsimp only
      split
      · rename_i regs' fr'' xmms' mem' hexec
        simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
        obtain ⟨v, hv, ⟨regs₁, fr₁⟩, hw, he⟩ := hexec
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
        simp only [FnCtx.inst] at hinst
        rcases move_sim hinst htop.agree hv hw with ⟨rfl, hafter⟩ | ⟨o, xs, core', fl, rfl, hex, -, hfoot, hafter⟩
        · obtain ⟨hnocell, hnoforb⟩ := instFrameFree_props hffX
          have hnosave : ∀ r, Loc.reg r ∈ (Inst.move dst src).defs → r ∉ l.saved := fun r hr hs => by
            have := hnoforb r hr
            by_cases h0 : sw.pfx.contains fr.label = true
            · simp only [h0, ↓reduceIte] at this; exact this (saved_sub_forbid hs)
            · simp only [h0, Bool.false_eq_true, ↓reduceIte] at this; exact this hs
          have hpos' : UnframedPos S { fr₁ with label := fr.label, pos := fr.pos + 1 } f l pl sw b bEmit codes post t mblk :=
            ⟨hpos.block, hpos.case_lbl, hpos.body_eq, hpos.found, hpos.len, hpos.insts, hpos.term,
              by show fr.pos + 1 ≤ b.body.size; omega⟩
          have hup := hu.update htop
            (fun r hr => facts_inst (List.mem_of_getElem? (by simpa using hpos.block))
              (List.mem_of_getElem? (by simpa using hx)) hr)
            hnosave hnocell hafter (fun _ h => h) hpos'
            (fun hL hc => ⟨fun h11 => by
              have := hnoforb .r11 h11
              have hct : sw.pfx.contains fr.label = true := List.contains_iff_mem.2 hL
              simp only [hct, ↓reduceIte] at this
              exact this (r11_mem_forbid hc), hL⟩)
          have hlblEq : fr₁.label = fr.label := hafter.ctl.label
          have hfrEq : ({ fr₁ with label := fr.label, pos := fr.pos + 1 } : Xl.Frame) = { fr₁ with pos := fr.pos + 1 } := by
            cases fr₁; simp only at hlblEq; subst hlblEq; rfl
          rw [hfrEq] at hup
          have hm' : { m with core := m.core, pc := ⟨UInt32.ofNat mblk, UInt32.ofNat (codes.take (fr.pos + 1)).flatten.length⟩ } = m := by
            rw [take_succ_flatten_len hcode, List.length_nil, Nat.add_zero, ← hpc]
          rw [hm'] at hup
          exact .inr ⟨0, holes, m, _, a, ret, below, by simp, .refl _ _, .unframed hup⟩
        · obtain ⟨holes', m', hst, hu'⟩ := unframed_step_row hu htop hpos hpc hx hffX hcode hex hfoot hafter
          exact .inr ⟨1, holes', m', _, a, ret, below, by simp, hst, .unframed hu'⟩
      · trivial
    | zero y =>
      dsimp only
      split
      · rename_i regs' fr'' xmms' mem' hexec
        cases y with
        | reg r =>
          obtain ⟨hr, e₁, e₂, e₃, e₄⟩ := zero_sim (ctx := sctx) hexec
          subst regs' fr'' xmms' mem'
          obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
          simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
          split at hinst
          · simp at hinst
          rename_i r' hg
          obtain ⟨-, e⟩ := gpr_ok hg
          subst r'
          simp only [Except.ok.injEq] at hinst
          subst hinst
          obtain ⟨fl, hex⟩ := zero_exec r m.core {}
          have hw : Xl.write sregs fr (.reg r) 0 = some (sregs.set r (some 0), fr) := by simp [Xl.write, hr]
          have hafter := after_reg htop.agree hw
          have hfoot : Foot (swCtxOf S.placed pl) zeroRow [.reg r, .reg r] smem m.core [] [] :=
            ⟨(fun acc h => by rw [(zero_foot r m.core).1] at h; cases h),
              (fun acc h => by rw [(zero_foot r m.core).2] at h; cases h), (fun _ h => by cases h)⟩
          obtain ⟨holes', m', hst, hu'⟩ := unframed_step_row hu htop hpos hpc hx hffX hcode hex hfoot hafter
          exact .inr ⟨1, holes', m', _, a, ret, below, by simp, hst, .unframed hu'⟩
        | _ => simp [Xl.execInst] at hexec
      · trivial
  · -- Terminator in prefix block (`pl.start + i`) or fast-return block (`pl.start + sw.pfx.length + j`)
    rename_i hge
    have hend : fr.pos = b.body.size := by have := hpos.pos; omega
    rcases hpos.case_lbl with ⟨i, hi, rfl, rfl⟩ | ⟨j, hj, hbe, rfl⟩
    · -- Prefix block `i`: `.jcc` branching to next prefix block, fast-return block, or slow trampoline
      have hmemPfx : fr.label ∈ sw.pfx := List.mem_of_getElem? hi
      obtain ⟨b0, p, pargs, defs, cond, eT, eF, hb0, -, hterm0', heT0, heF0, heTlt, heFlt, hnc, hns, hmemT, hmemF⟩ :=
        hswf.pfx_ok fr.label hmemPfx
      have eb0 : b = b0 := Option.some.inj (hblock.symm.trans hb0)
      have hterm0 : b.term = .jcc p pargs defs cond eT eF := by rw [eb0]; exact hterm0'
      rw [hterm0]
      dsimp only
      split
      · rename_i regs' fr'' mem' taken hrun
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrun
        obtain ⟨bs, hbs, ⟨regs₁, fr₁, mem₁, flags⟩, hexec, tk, htk, he⟩ := hrun
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        rw [hctx] at hexec
        have hterm' := hpos.term
        simp only [swEntryBlock, hterm0] at hterm'
        simp only [FnCtx.term, FnCtx.bind, hbs, bind, Except.bind, pure, Except.pure] at hterm'
        have key : ∃ xs y n, (swCtxOf S.placed pl).rowArgs bs = .ok xs ∧ rowShape p bs xs false = true ∧
            (swCtxOf S.placed pl).edge { target := sw.targetOffset eT.target, args := [] } = .ok y ∧
            (swCtxOf S.placed pl).edge { target := sw.targetOffset eF.target, args := [] } = .ok n ∧
            post = [] ∧ t = .branch p xs cond y n := by
          split at hterm'
          · simp at hterm'
          rename_i xs hxs
          split at hterm'
          · rename_i hcond
            split at hterm'
            · simp at hterm'
            rename_i y hy
            split at hterm'
            · simp at hterm'
            rename_i n hn
            simp only [Except.ok.injEq, Prod.mk.injEq] at hterm'
            simp only [Bool.and_eq_true] at hcond
            exact ⟨xs, y, n, hxs, hcond.2, hy, hn, hterm'.1.symm, hterm'.2.symm⟩
          · simp [throw, throwThe, MonadExceptOf.throw] at hterm'
        obtain ⟨xs, y, n, hxs, hshape, hy, hn, rfl, rfl⟩ := key
        obtain ⟨core₁, hex, hafter, hfoot, -⟩ := op_sim hbs hxs hshape htop.agree hexec
        rw [(bindRow_regs hbs).2] at hafter
        have hsafe := hfoot.safe_unframed hu htop
        have htested : flags.test cond = some tk := by rw [← jccTaken_eq]; exact htk
        have hcode := hpos.blockCode
        have hlen : (codes.take fr.pos).flatten.length = (codes.flatten ++ []).length := by
          simp [hend, ← hpos.len, List.take_length]
        rw [hlen] at hpc
        obtain ⟨-, -, ry⟩ := edge_ok hy
        obtain ⟨-, -, rn⟩ := edge_ok hn
        let tgtEdge := if tk then eT else eF
        have htgtEmpty : tgtEdge.args = [] := by cases tk <;> simp [tgtEdge, heT0, heF0]
        have htgtMem : tgtEdge.target ∈ sw.pfx ∨ tgtEdge.target ∈ sw.fastRets ∨ tgtEdge.target ∈ sw.slows := by
          cases tk <;> simp [tgtEdge, hmemT, hmemF]
        have htarget_eq : (if tk then y else n) = UInt32.ofNat (pl.start + sw.targetOffset tgtEdge.target) := by
          rw [ry, rn]
          cases tk <;> simp [swCtxOf, tgtEdge]
        have hfn₁ : FnAt S ({ fr₁ with label := tgtEdge.target, pos := 0 } : Xl.Frame).fn f l pl := by
          show FnAt S fr₁.fn f l pl; rw [hafter.ctl.fn]; exact htop.fn
        -- Dispatch on whether `tgtEdge.target` is in `sw.pfx`, `sw.fastRets`, or `sw.slows`
        cases hidxP : idxOf? sw.pfx tgtEdge.target with
        | some i' =>
            have hi' : sw.pfx[i']? = some tgtEdge.target := (idxOf?_some hidxP).1
            have hoff : sw.targetOffset tgtEdge.target = i' := by simp [ShrinkWrap.targetOffset, hidxP]
            obtain ⟨pl', b', blk', hpl', -, -, -, -, hb', -, hfound'⟩ :=
              sw_at_pfx S htop.fn.func htop.fn.layout htop.sw hi'
            have epl : pl' = pl := Option.some.inj (hpl'.symm.trans htop.fn.placed)
            subst pl'
            have hvalid : S.cs.program.hasBlock (if tk then y else n) = true := by
              rw [htarget_eq, hoff]; exact hasBlock_of hfound'
            have hbr := hcode.safe_branch Runtime.rejecting m.core m.returns holes hsafe hex htested hvalid
            rw [← unframed_machine_at hu.running hu.kernel hpc, htarget_eq, hoff] at hbr
            obtain ⟨bP, _, _, _, _, _, _, hbP, hffP, -⟩ := hswf.pfx_ok tgtEdge.target (List.mem_of_getElem? hi')
            have hparP : bP.params = [] := by
              simp only [blockBodyFrameFree, Bool.and_eq_true] at hffP; simpa using hffP.1
            have htake : Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁
                tgtEdge =
                .next { mem := mem₁, ctx := sctx, regs := regs₁, xmms := sxmms,
                        stack := { fr₁ with label := tgtEdge.target, pos := 0 } :: below.map (·.1) }
                      (decide (tgtEdge.target ≤ fr₁.label)) :=
              takeEdge_empty htgtEmpty hbP hparP
            change StepOk S W m holes (Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁ tgtEdge)
            rw [htake]
            obtain ⟨bP', codesP', postP', tP', hposP⟩ := unframedPos_pfx hfn₁ htop.sw hi' rfl
            have hup := hu.update htop
              (fun r hr => facts_term (List.mem_of_getElem? (by simpa using hpos.block)) (by rw [hterm0]; exact hr))
              (fun r hr hs => hns r hr (saved_sub_forbid hs)) hnc
              hafter (holes' := nextHoles holes (.op p xs) m.core)
              (fun y hy => nextHoles_op_sub y hy) hposP
              (fun _ hc => ⟨fun h11 => hns .r11 h11 (r11_mem_forbid hc), hmemPfx⟩)
            rw [unframed_machine_next hu.running hu.kernel, List.take_zero, List.flatten_nil, List.length_nil] at hup
            exact .inr ⟨1, _, _, _, a, ret, below, by cases decide (tgtEdge.target ≤ fr₁.label) <;> simp, hbr, .unframed hup⟩
        | none =>
            have hnotPfx : tgtEdge.target ∉ sw.pfx := idxOf?_none hidxP
            cases hidxF : idxOf? sw.fastRets tgtEdge.target with
            | some j' =>
                have hj' : sw.fastRets[j']? = some tgtEdge.target := (idxOf?_some hidxF).1
                have hoff : sw.targetOffset tgtEdge.target = sw.pfx.length + j' := by
                  simp [ShrinkWrap.targetOffset, hidxP, hidxF]
                obtain ⟨pl', b', blk', hpl', -, -, -, -, -, -, hfound'⟩ :=
                  sw_at_fast S htop.fn.func htop.fn.layout htop.sw hj'
                have epl : pl' = pl := Option.some.inj (hpl'.symm.trans htop.fn.placed)
                subst pl'
                have hvalid : S.cs.program.hasBlock (if tk then y else n) = true := by
                  rw [htarget_eq, hoff, ← Nat.add_assoc]; exact hasBlock_of hfound'
                have hbr := hcode.safe_branch Runtime.rejecting m.core m.returns holes hsafe hex htested hvalid
                rw [← unframed_machine_at hu.running hu.kernel hpc, htarget_eq, hoff, ← Nat.add_assoc] at hbr
                obtain ⟨bf, _, hbf, hffF, -⟩ := hswf.fast_ok tgtEdge.target (List.mem_of_getElem? hj')
                have hparF : bf.params = [] := by
                  simp only [blockBodyFrameFree, Bool.and_eq_true] at hffF; simpa using hffF.1
                have htake : Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁
                    tgtEdge =
                    .next { mem := mem₁, ctx := sctx, regs := regs₁, xmms := sxmms,
                            stack := { fr₁ with label := tgtEdge.target, pos := 0 } :: below.map (·.1) }
                          (decide (tgtEdge.target ≤ fr₁.label)) :=
                  takeEdge_empty htgtEmpty hbf hparF
                change StepOk S W m holes (Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁ tgtEdge)
                rw [htake]
                obtain ⟨bF', codesF', postF', tF', hposF⟩ := unframedPos_fast hfn₁ htop.sw hj' rfl
                have hup := hu.update htop
                  (fun r hr => facts_term (List.mem_of_getElem? (by simpa using hpos.block)) (by rw [hterm0]; exact hr))
                  (fun r hr hs => hns r hr (saved_sub_forbid hs)) hnc
                  hafter (holes' := nextHoles holes (.op p xs) m.core)
                  (fun y hy => nextHoles_op_sub y hy) hposF
                  (fun hL _ => False.elim (hnotPfx hL))
                rw [unframed_machine_next hu.running hu.kernel, List.take_zero, List.flatten_nil, List.length_nil] at hup
                exact .inr ⟨1, _, _, _, a, ret, below, by cases decide (tgtEdge.target ≤ fr₁.label) <;> simp, hbr, .unframed hup⟩
            | none =>
                have hnotFast : tgtEdge.target ∉ sw.fastRets := idxOf?_none hidxF
                cases hidxS : idxOf? sw.slows tgtEdge.target with
                | none =>
                    have hnotSlow : tgtEdge.target ∉ sw.slows := idxOf?_none hidxS
                    rcases htgtMem with h | h | h
                    · exact absurd h hnotPfx
                    · exact absurd h hnotFast
                    · exact absurd h hnotSlow
                | some k' =>
                    have hk' : sw.slows[k']? = some tgtEdge.target := (idxOf?_some hidxS).1
                    have hoff : sw.targetOffset tgtEdge.target = sw.pfx.length + sw.fastRets.length + k' * sw.slowStride := by
                      simp [ShrinkWrap.targetOffset, hidxP, hidxF, hidxS]
                    obtain ⟨pl', hpl', -, -, -, -, hslow⟩ :=
                      sw_at_slow S htop.fn.func htop.fn.layout htop.sw hk'
                    have epl : pl' = pl := Option.some.inj (hpl'.symm.trans htop.fn.placed)
                    subst pl'
                    have hslowStartEq : pl.start + sw.targetOffset tgtEdge.target =
                        pl.start + sw.pfx.length + sw.fastRets.length + k' * sw.slowStride := by
                      rw [hoff]; omega
                    have hvalid : S.cs.program.hasBlock (if tk then y else n) = true := by
                      rw [htarget_eq, hslowStartEq]
                      cases hc : sw.checked
                      · rw [ite_eq_right (by simp [hc])] at hslow; exact hasBlock_of hslow
                      · rw [ite_eq_left hc] at hslow; exact hasBlock_of hslow.1
                    have hbr := hcode.safe_branch Runtime.rejecting m.core m.returns holes hsafe hex htested hvalid
                    rw [← unframed_machine_at hu.running hu.kernel hpc, htarget_eq, hslowStartEq] at hbr
                    obtain ⟨hslowLt, hslowNe0⟩ := hswf.slow_ok tgtEdge.target (List.mem_of_getElem? hk')
                    obtain ⟨tb, htb⟩ : ∃ tb, f.blocks[tgtEdge.target]? = some tb := ⟨_, Array.getElem?_eq_getElem hslowLt⟩
                    obtain ⟨hparS, -⟩ := xlPos_start htop.fn htb
                    have htake : Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁
                        tgtEdge =
                        .next { mem := mem₁, ctx := sctx, regs := regs₁, xmms := sxmms,
                                stack := { fr₁ with label := tgtEdge.target, pos := 0 } :: below.map (·.1) }
                              (decide (tgtEdge.target ≤ fr₁.label)) :=
                      takeEdge_empty htgtEmpty htb hparS
                    change StepOk S W m holes (Xl.takeEdge f ⟨mem₁, sctx, sregs, sxmms, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁ tgtEdge)
                    rw [htake]
                    rcases slow_path_enter hu htop hmemPfx hblock hterm0 hnc hns hafter
                        (fun y hy => nextHoles_op_sub y hy) hk' htb hslowNe0 with
                      ⟨n, holes', after, hst, hexit, hdata⟩ | ⟨n, holes', m', hst, hm'⟩
                    · exact .inl ⟨1 + n, holes', after, hbr.append hst, hexit, hdata⟩
                    · exact .inr ⟨1 + n, holes', m', _, a, ret, below,
                        by cases decide (tgtEdge.target ≤ fr₁.label) <;> simp, hbr.append hst, .framed hm'⟩
      · trivial
    · -- Fast early-return block `j`: `.ret vs` (zero epilogue)
      subst bEmit
      obtain ⟨bf, vs, hbf, -, htermF'⟩ := hswf.fast_ok fr.label (List.mem_of_getElem? hj)
      have ebF : b = bf := Option.some.inj (hblock.symm.trans hbf)
      have htermF : b.term = .ret vs := by rw [ebF]; exact htermF'
      rw [htermF]
      dsimp only
      split
      · trivial
      · rename_i hcr
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false] at hcr
        split
        · trivial
        · rename_i vals hread
          cases below with
          | nil =>
            simp only [List.map_nil]
            have hres : f.results = 1 := (hu.chain f l pl htop.fn).results
            exact unframed_step_done hu htop hpos hpc hend htermF rfl hcr hread hres hwc
          | cons x rest =>
            obtain ⟨fr₁, a₁, ret₁⟩ := x
            simp only [List.map_cons]
            split
            · trivial
            · rename_i hres
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hres
              obtain ⟨n, m', hst, hm'⟩ := unframed_step_ret hu htop hpos hpc hend htermF rfl hcr hread hres
              exact .inr ⟨n, holes, m', _, a₁, ret₁, rest, by simp, hst, .framed hm'⟩

end IxCC.Xv.Stacking.Proof
