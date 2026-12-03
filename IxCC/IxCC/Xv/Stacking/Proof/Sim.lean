import IxCC.Xv.Stacking.Proof.WrapperExit
import IxCC.Sem.Smallstep

/-!
# The stacked program simulates Xl

`step_sim`: from a state the invariant (`Match`) relates to the machine,
every Xl step is matched by checked machine steps. A step that continues
reaches the invariant again with at least one machine step per clock charge
(a call, a tail call or a backward edge), or the program exits with status
2 when a callee's stack check fails; a run that ends leaves through the
export wrapper with the matching status, and a return from the outermost
activation with status 0 and `Final`.

`sim`: by induction over a clocked run (`Sem.Reaches`), the machine run from
a matched state ends as the Xl run does (`Outcome`): a timeout at clock `k`
is a running machine after at least `k` checked steps, and every exit's
stack pointer is readable data, which layout needs to transport it.
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

/-- How the machine ends after `n` checked steps, against Xl's outcome `r`
at clock `k`: a failed stack check (status 2), or `r`'s own exit: status 0
with `Final`, a running machine after at least `k` steps for a timeout,
the status of a resource failure or a trap. Every exit's stack pointer is
readable data. -/
def Outcome (core₀ : Core) (retAddr : Word) (k n : Nat) (holes : Holes) (after : Machine) (r : Lir.Outcome) :
    Prop :=
  (∃ val, Exit core₀ retAddr 2 val after ∧ ReadableData holes (after.core.readReg .rsp) 8) ∨
    match r with
    | .ok v => ∃ val, Exit core₀ retAddr 0 val after ∧ Final v val after.core.memory holes ∧
        ReadableData holes (after.core.readReg .rsp) 8
    | .timeout => k ≤ n ∧ after.status = .running
    | .resource failure => ∃ val, Exit core₀ retAddr (UInt64.ofNat (statusOf failure)) val after ∧
        ReadableData holes (after.core.readReg .rsp) 8
    | .trap => ∃ val, Exit core₀ retAddr 4 val after ∧ ReadableData holes (after.core.readReg .rsp) 8
    | .stuck => True

theorem Outcome.mono {core₀ : Core} {retAddr : Word} {k n n' : Nat} {holes : Holes} {after : Machine}
    {r : Lir.Outcome} (h : Outcome core₀ retAddr k n holes after r) (hn : n ≤ n') :
    Outcome core₀ retAddr k n' holes after r := by
  rcases h with h | h
  · exact .inl h
  · right
    cases r with
    | timeout => exact ⟨by have := h.1; omega, h.2⟩
    | _ => exact h

theorem Outcome.succ {core₀ : Core} {retAddr : Word} {k n : Nat} {holes : Holes} {after : Machine}
    {r : Lir.Outcome} (h : Outcome core₀ retAddr k n holes after r) :
    Outcome core₀ retAddr (k + 1) (n + 1) holes after r := by
  rcases h with h | h
  · exact .inl h
  · right
    cases r with
    | timeout => exact ⟨by have := h.1; omega, h.2⟩
    | _ => exact h

/-- What one Xl step's outcome needs of the machine. -/
def StepOk (S : Stk) (W : Wrap) (m : Machine) (holes : Holes) : Xl.LStep → Prop
  | .next s' c =>
      (∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
        Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
      ∃ n holes' m' fr' a' ret' below', c.toNat ≤ n ∧ SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
        Match S W s' m' holes' fr' a' ret' below'
  | .done v => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      ∃ val, Exit W.core₀ W.retAddr 0 val after ∧ Final v val after.core.memory holes' ∧
        ReadableData holes' (after.core.readReg .rsp) 8
  | .fail failure => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr (UInt64.ofNat (statusOf failure)) 0 after ∧
        ReadableData holes' (after.core.readReg .rsp) 8
  | .trap => ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr 4 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8
  | .stuck => True

/-- The stacked code of a failure or a trap: a jump to the exit group's
`fail_k`. -/
theorem term_fail {c : FnCtx} {r : Sem.Resource} {k : Nat} {post : List Instr} {t : X86.Terminator} {x : Term Loc}
    (hx : x = .fail r ∧ k = statusOf r ∨ x = .trap ∧ k = trapStatus) (h : c.term x = .ok (post, t)) :
    post = [] ∧ t = .jump (c.failBlock k) := by
  rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [FnCtx.term, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩
  · simp only [FnCtx.term, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

theorem statusOf_range (r : Sem.Resource) : 1 ≤ statusOf r ∧ statusOf r ≤ 4 := by
  cases r <;> simp [statusOf]

/-! ## Crossing from a shrink-wrapped pre-prologue block into the framed body -/

/-- From the prologue block of a crossing bridge (`bPro`), run `prologue l` and
jump to `(ctxOf S.placed pl).labelBase + L`, establishing `Match` in framed mode. -/
private theorem bridge_prologue_match {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} (hfr : a.framed = false)
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {plan : ShrinkPlan} (hsw : ShrinkPlan.compute f l f.facts = some plan)
    {L : Lir.Label} {tb : Block Loc} (htb : f.blocks[L]? = some tb) (hL0 : L ≠ 0)
    {D : List Loc} (hwrites : ∀ r, Loc.reg r ∈ D → r ∈ f.facts.writes)
    (hpreD : (∀ r, Loc.reg r ∈ D → r ∉ l.saved) ∧
      (FrameLayout.checked f.facts l = true → Loc.reg .r11 ∉ D) ∧ (∀ y ∈ D, y.isCell = false))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory} {core₁ : Core} {holes₁ : Holes}
    (hafter : After (preCtxOf S.placed pl plan) D s.regs fr s.mem m.core regs' fr'' mem' W.ctx core₁)
    (hholes₁ : ∀ y, holes₁ y → holes y)
    {bPro : Nat}
    (hblkPro : S.cs.program.blocks[bPro]? =
      some { instructions := (prologue l).toArray,
             terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) })
    {core₂ : Core}
    (h2_rsp : core₂.readReg .rsp = a.sp)
    (h2_regs : ∀ r, r ≠ .r11 → core₂.readReg r = core₁.readReg r)
    (h2_r11 : core₂.readReg .r11 ≠ core₁.readReg .r11 → FrameLayout.checked f.facts l = true)
    (h2_mem : core₂.memory = core₁.memory)
    (hlow : W.limit.toNat ≤ (a.sp - UInt64.ofNat l.size).toNat)
    (hroom : f.facts.calls = true → W.limit.toNat + slack ≤ (a.sp - UInt64.ofNat l.size).toNat) :
    ∃ holes' m',
      SafeSteps Runtime.rejecting S.cs ((prologue l).length + 1) holes₁
        (inFrame core₂ (UInt32.ofNat bPro) 0 m.returns) holes' m' ∧
      Match S W { s with mem := mem', regs := regs', stack := { fr'' with label := L, pos := 0 } :: below.map (·.1) }
        m' holes' { fr'' with label := L, pos := 0 } { a with sp := a.sp - UInt64.ofNat l.size, framed := true }
        ret below := by
  let a' : Act := { a with sp := a.sp - UInt64.ofNat l.size, framed := true }
  have hg := hm.global
  have hf := htop.fn
  have hs := hf.checks.1
  have hact := htop.act
  have span := hact.span hg.top
  have hctl := hafter.ctl
  have hspec := ShrinkPlan.valid_spec (ShrinkPlan.compute_valid hsw)
  have hkin : f.facts.inArgs = 0 := hspec.inArgsZero
  have hbd := hs.bounded
  have hlo := hg.low
  have hlow₀ := span.low
  have hhigh := span.high
  have htopE := hg.top
  have hEffSz0 : (effLayout a l).size = 0 := by simp [effLayout, hfr, FrameLayout.empty]
  have hslotEq : ret.returnSlot = a.sp := by simpa [hEffSz0] using hact.slot
  have hle : l.size ≤ a.sp.toNat := by simp only [maxFrame, slack] at hlo hbd; omega
  have hSp' : (a.sp - UInt64.ofNat l.size).toNat = a.sp.toNat - l.size := sub_ofNat_toNat hle
  -- Facts about `core₁` from `hafter` and `hpreD`
  have hbytes1_nw : ∀ z, s.mem.writable z = false → core₁.memory.bytes z = m.core.memory.bytes z := by
    intro z hnw
    refine hafter.bytes z hnw fun y hy hc _ _ _ _ _ => ?_
    rw [hpreD.2.2 y hy] at hc; cases hc
  have hkept1 : ∀ r, r ∉ a.allow → r ≠ .rsp → core₁.readReg r = a.entry r := by
    intro r hr hsp
    by_cases hd : Loc.reg r ∈ D
    · rcases write_allowed hf (hwrites r hd) with hsv | hal
      · exact absurd hsv (hpreD.1 r hd)
      · exact absurd (hact.allowed r hal) hr
    · rw [hafter.regsKept r hd]
      rcases htop.kept r hr hsp with hsv | h
      · simp [effLayout, hfr, FrameLayout.empty, FrameLayout.saved] at hsv
      · exact h
  obtain ⟨plan', hplan', -, hr11None, hnoCell0⟩ := htop.preOk hfr
  have hr11None' : FrameLayout.checked f.facts l = true → Xl.read regs' fr'' (.reg .r11) = none := by
    intro hchk
    have hnd : Loc.reg .r11 ∉ D := hpreD.2.1 hchk
    exact (hafter.locs (.reg .r11) hnd).trans (hr11None hchk)
  have hnoCell' : ∀ y, y.isCell = true → Xl.read regs' { fr'' with label := L, pos := 0 } y = none := by
    intro y hy
    have hnd : y ∉ D := fun hm => by rw [hpreD.2.2 y hm] at hy; cases hy
    have hreadEq : Xl.read regs' { fr'' with label := L, pos := 0 } y = Xl.read regs' fr'' y := by
      cases y <;> rfl
    rw [hreadEq, hafter.locs y hnd]
    exact hnoCell0 y hy
  -- The framed target block `L`
  have hf'' : FnAt S fr''.fn f l pl := by rw [hctl.fn]; exact hf
  obtain ⟨-, codes', post', t', hpos'⟩ := xlPos_start (a := a') rfl hf'' htb
  have hvalidT : S.cs.program.hasBlock (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) = true := by
    simpa [blockOf, a'] using (hpos'.blockCode.1).hasBlock
  -- Execute `prologue l` at `bPro`
  obtain ⟨hkPro, hszPro⟩ := block_fits (cs := S.cs) hblkPro
  have hblkPro' : S.cs.program.blocks[(UInt32.ofNat bPro).toNat]? =
      some { instructions := (prologue l).toArray,
             terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) } := by
    rw [UInt32.toNat_ofNat_of_lt' hkPro]; exact hblkPro
  have hbcPro : BlockCode S.cs (UInt32.ofNat bPro) (prologue l)
      (.jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L))) :=
    ⟨hblkPro', by simpa [UInt32.size] using hszPro⟩
  have hsegPro : Straight.Segment S.cs (UInt32.ofNat bPro) 0 (prologue l) := by
    have := Straight.Segment.of_block hblkPro' (pre := []) (post := [])
      (show ({ instructions := (prologue l).toArray,
               terminator := .jump (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) } : X86.Block).instructions.toList =
        [] ++ prologue l ++ [] by simp)
    simpa using this
  have hfitsPro : (prologue l).length < UInt32.size := by simpa [UInt32.size] using hszPro
  have hInPro : ∀ x, (a.sp - UInt64.ofNat l.size).toNat ≤ x.toNat → x.toNat < a.sp.toNat → W.InStack x :=
    fun x h₁ h₂ => ⟨by omega, by rw [hEffSz0] at hhigh; omega⟩
  have hwPro : ∀ x, (a.sp - UInt64.ofNat l.size).toNat ≤ x.toNat → x.toNat < a.sp.toNat →
      core₂.memory.writable x = true := fun x h₁ h₂ => by
    rw [h2_mem, hafter.writable₂]
    exact (hg.stack x (hInPro x h₁ h₂)).2.2.2
  have hdisPro : ∀ frame ∈ m.returns, ∀ i < 8, a.sp.toNat ≤ (frame.returnSlot + UInt64.ofNat i).toNat := by
    intro frame hfrm i hi
    obtain ⟨-, h⟩ := hm.slot htop hfrm hi
    simp only [effLayout, hfr, Bool.false_eq_true, ↓reduceIte, FrameLayout.empty] at h
    omega
  obtain ⟨memPro, holesPro, hpro, hrPro, hwPro', hbPro, hvPro, hhPro, hdPro⟩ :=
    prologue_steps (returns := m.returns) (holes := holes₁) hs hsegPro hfitsPro h2_rsp hle hwPro hdisPro
  let corePro : Core := { core₂.setReg .rsp (a.sp - UInt64.ofNat l.size) with memory := memPro }
  have hjmp := hbcPro.safe_jump hvalidT Runtime.rejecting corePro m.returns holesPro
  have hsteps := hpro.append hjmp
  refine ⟨holesPro, inFrame corePro (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) 0 m.returns, hsteps, ?_⟩
  -- Build `Match` for `a'`
  have hholes : ∀ x, holesPro x → holes x := fun x hx => hholes₁ x (hhPro x hx)
  have hperm₁ : mem'.readable = s.mem.readable := hafter.readable₁
  have hperm₂ : mem'.writable = s.mem.writable := hafter.writable₁
  have hperm₃ : memPro.readable = m.core.memory.readable := by
    rw [hrPro, h2_mem, hafter.readable₂]
  have hperm₄ : memPro.writable = m.core.memory.writable := by
    rw [hwPro', h2_mem, hafter.writable₂]
  have hkeepOut : ∀ z, ¬((a.sp - UInt64.ofNat l.size).toNat ≤ z.toNat ∧ z.toNat < a.sp.toNat) →
      s.mem.writable z = false → memPro.bytes z = m.core.memory.bytes z := fun z hout hnw => by
    rw [hbPro z hout, h2_mem, hbytes1_nw z hnw]
  have hkeepAbove : ∀ z, a.sp.toNat ≤ z.toNat → z.toNat < W.entrySp.toNat + 64 →
      memPro.bytes z = m.core.memory.bytes z := fun z h₁ h₂ =>
    hkeepOut z (fun ⟨_, hlt⟩ => by omega) (hg.stack z ⟨by have := span.low; omega, h₂⟩).2.1
  have hkeepCtx : ∀ i < 16, memPro.bytes (W.ctx - 64 + UInt64.ofNat i) =
      m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) := fun i hi =>
    hkeepOut _ (fun ⟨h₁, h₂⟩ => hg.apart i hi (hInPro _ h₁ h₂)) (hg.ctxCells i hi).2.1
  have hrspPro : corePro.readReg .rsp = a'.sp := by
    show (core₂.setReg .rsp (a.sp - UInt64.ofNat l.size)).readReg .rsp = _
    rw [Validate.readReg_setReg, if_pos rfl]
  have hreg15 : corePro.readReg .r15 = W.ctx := by
    show (core₂.setReg .rsp (a.sp - UInt64.ofNat l.size)).readReg .r15 = W.ctx
    rw [Validate.readReg_setReg, if_neg (by decide), h2_regs .r15 (by decide)]
    exact hafter.agree.ctxReg
  have hglob : Global W mem'
      (inFrame corePro (UInt32.ofNat ((ctxOf S.placed pl).labelBase + L)) 0 m.returns) holesPro := by
    refine ⟨fun z hz => ?_, fun i hi => ?_, hg.apart, fun z hz => ?_, ?_, ?_, ?_, hg.top, hg.low, hg.room⟩
    · show mem'.readable z = false ∧ mem'.writable z = false ∧ memPro.readable z = true ∧ memPro.writable z = true
      rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.stack z hz
    · show mem'.readable _ = false ∧ mem'.writable _ = false ∧ memPro.readable _ = true ∧ memPro.writable _ = true
      rw [hperm₁, hperm₂, hperm₃, hperm₄]; exact hg.ctxCells i hi
    · rw [hperm₁, hperm₂]; exact hg.holesFree z (hholes z hz)
    · have he := hg.entry
      refine ⟨?_, fun i hi hh => he.cellData i hi (hholes _ hh), he.outer, fun i hi => ?_,
        fun i hi j hj hh => he.savesData i hi j hj (hholes _ hh), hreg15, he.rsp0⟩
      · show memPro.read64? (W.ctx - 64) = _
        rw [← he.cell]
        exact read64?_keep hperm₃ fun j hj => by simpa using hkeepCtx j (by omega)
      · show memPro.read64? _ = _
        rw [← he.saves i hi]
        refine read64?_keep hperm₃ fun j hj => ?_
        have hb : (W.entrySp + UInt64.ofNat (8 + 8 * i) + UInt64.ofNat j).toNat = W.entrySp.toNat + (8 + 8 * i) + j := by
          rw [addr_toNat (by rw [addr_toNat (by omega)]; omega), addr_toNat (by omega)]
        exact hkeepAbove _ (by rw [hb]; rw [hEffSz0] at hhigh; omega) (by rw [hb]; omega)
    · show memPro.read64 (W.ctx - 56) = W.limit
      have h56 : W.ctx - 56 = W.ctx - 64 + UInt64.ofNat 8 := by
        rw [UInt64.sub_eq_add_neg, UInt64.sub_eq_add_neg, UInt64.add_assoc]; congr 1
      rw [← hg.limit, h56]
      exact read64_keep fun j hj => by
        rw [UInt64.add_assoc, ← UInt64.ofNat_add, hkeepCtx (8 + j) (by omega)]
    · exact fun i hi hh => hg.limitData i hi (hholes _ hh)
  have gspan : FrameSpan W a'.sp l f.facts.inArgs :=
    ⟨hlow, by simp only [a', hSp', hkin]; rw [hEffSz0] at hhigh; omega, by rw [hkin]; omega, htopE⟩
  have hblkL : blockOf S.placed pl a' L = (ctxOf S.placed pl).labelBase + L := rfl
  have hoffL : actOffsetOf pl a' L 0 codes' = 0 := by simp [actOffsetOf, actPreOf, framedPreOf, a', hL0]
  refine ⟨rfl, rfl, hm.returns, hm.ctx, ⟨f, l, pl, ?_⟩, ?_, hglob⟩
  · refine ⟨by simpa [hctl.fn] using hf, ⟨tb, codes', post', t', hpos',
        by simp only [inFrame, actPcOf]; exact congrArg (PC.mk _) (congrArg UInt32.ofNat hoffL.symm)⟩,
      ⟨hafter.agree.size, ?_, hreg15, ?_, ?_, ?_⟩, hrspPro, ?_, ?_, ?_, fun _ => hroom, ?_, fun h => by cases h⟩
    · intro r hr v hv
      have hneRsp : r ≠ .rsp := fun e => by subst e; simp [Xl.reserved] at hr
      show (core₂.setReg .rsp _).readReg r = v
      rw [Validate.readReg_setReg, if_neg hneRsp]
      by_cases h11 : r = .r11
      · subst h11
        by_cases hne : core₂.readReg .r11 = core₁.readReg .r11
        · rw [hne]; exact hafter.agree.regsRel .r11 hr v hv
        · have hchk := h2_r11 hne
          have hn := hr11None' hchk
          rw [Xl.read_reg (by decide)] at hn
          rw [hn] at hv; cases hv
      · rw [h2_regs r h11]; exact hafter.agree.regsRel r hr v hv
    · have hin := hafter.agree.inside
      show Inside mem' memPro
      refine ⟨fun x hx => by rw [hrPro, h2_mem]; exact hin.readable x hx,
        fun x hx => by rw [hwPro', h2_mem]; exact hin.writable x hx, fun x hx => ?_⟩
      rw [hbPro x fun ⟨h₁, h₂⟩ => ?_, h2_mem]
      · exact hin.bytes x hx
      · have hst := hg.stack x (hInPro x h₁ h₂)
        rw [hperm₁] at hx; rw [hperm₂] at hx
        rcases hx with hx | hx
        · rw [hst.1] at hx; cases hx
        · rw [hst.2.1] at hx; cases hx
    · intro y hy v hv
      rw [hnoCell' y hy] at hv; cases hv
    · simpa [effCtx, a'] using frameCells_of hglob hs gspan hf.play hf.pfacts hrspPro
    · intro r hr hrsp
      by_cases hsv : r ∈ l.saved
      · left; exact hsv
      · right
        show (core₂.setReg .rsp _).readReg r = a.entry r
        rw [Validate.readReg_setReg, if_neg hrsp]
        by_cases h11 : r = .r11
        · subst h11
          by_cases hne : core₂.readReg .r11 = core₁.readReg .r11
          · rw [hne]; exact hkept1 .r11 hr hrsp
          · exact absurd (hact.allowed .r11 (r11_allowed hf (h2_r11 hne))) hr
        · rw [h2_regs r h11]; exact hkept1 r hr hrsp
    · refine ⟨fun r o hro => ?_, fun r o hro => hdPro r o hro, by simpa [hctl.fn] using hact.allowed,
        ?_, ?_, hact.snapshot, ?_, hlow, gspan.high, gspan.inBound⟩
      · show memPro.read64 _ = a.entry r
        have hrmem := saveOff_mem hro
        have hne11 : r ≠ .r11 := by intro e; subst e; rcases saved_mem hs hrmem with h | h | h | h | h <;> cases h
        rw [hvPro r o hro, h2_regs r hne11]
        exact hkept1 r (saved_not_allowed hm.chain hf hs hrmem) (saved_ne_rsp hs hrmem)
      · simp only [effLayout, a', ↓reduceIte]
        rw [hslotEq]; exact (UInt64.sub_add_cancel _ _).symm
      · show memPro.read64 ret.returnSlot = _
        rw [← hact.retAddr, hslotEq]
        refine read64_keep fun j hj => ?_
        have hbj : (a.sp + UInt64.ofNat j).toNat = a.sp.toNat + j := addr_toNat (by rw [hEffSz0] at hhigh; omega)
        exact hkeepAbove _ (by rw [hbj]; omega) (by rw [hbj]; rw [hEffSz0] at hhigh; omega)
      · simp only [effLayout, a', ↓reduceIte, hSp']
        have := hact.align; rw [hEffSz0] at this; omega
    · intro y hy v hv _ _
      rw [hnoCell' y hy] at hv; cases hv
    · rw [hctl.inArgs]; exact htop.inArgs
  · refine Chain.mono (B := a.sp.toNat) htopE (fun z h₁ h₂ => hkeepAbove z h₁ (by omega))
      (fun z hz => .inl (hholes z hz))
      (Chain.tail (fr' := { fr'' with label := L, pos := 0 }) (a := a) (a' := a') hf hf''
        (by simp [effLayout, a', hfr, FrameLayout.empty, hSp']; omega) rfl rfl hkin rfl hm.chain) ?_
    intro fr₁ a₁ ret₁ rest e f₁ l₁ pl₁ hf₁
    have hc := hm.chain
    rw [e] at hc
    obtain ⟨-, hlink, -⟩ := hc
    have := (hlink f l pl hf f₁ l₁ pl₁ hf₁).1.room
    rw [hEffSz0, hkin] at this; omega

/-- Execute a crossing bridge at `bridgeBaseOf pl plan + k * strideOf pl`: optional
stack check (exiting with status 2 on overflow), `prologue l`, and `.jump` to
the framed block `L`. -/
private theorem bridge_steps {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes}
    {fr : Xl.Frame} {a : Act} (hfr : a.framed = false)
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {plan : ShrinkPlan} (hsw : ShrinkPlan.compute f l f.facts = some plan)
    {k : Nat} {L : Lir.Label} (hk : plan.targets[k]? = some L) {tb : Block Loc} (htb : f.blocks[L]? = some tb)
    {D : List Loc} (hwrites : ∀ r, Loc.reg r ∈ D → r ∈ f.facts.writes)
    (hpreD : (∀ r, Loc.reg r ∈ D → r ∉ l.saved) ∧
      (FrameLayout.checked f.facts l = true → Loc.reg .r11 ∉ D) ∧ (∀ y ∈ D, y.isCell = false))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory} {core₁ : Core} {holes₁ : Holes}
    (hafter : After (preCtxOf S.placed pl plan) D s.regs fr s.mem m.core regs' fr'' mem' W.ctx core₁)
    (hholes₁ : ∀ y, holes₁ y → holes y) :
    (∃ n holes' after,
      SafeSteps Runtime.rejecting S.cs n holes₁
        (inFrame core₁ (UInt32.ofNat (bridgeBaseOf pl plan + k * strideOf pl)) 0 m.returns) holes' after ∧
      Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
    (∃ n holes' m' a',
      SafeSteps Runtime.rejecting S.cs n holes₁
        (inFrame core₁ (UInt32.ofNat (bridgeBaseOf pl plan + k * strideOf pl)) 0 m.returns) holes' m' ∧
      Match S W { s with mem := mem', regs := regs', stack := { fr'' with label := L, pos := 0 } :: below.map (·.1) }
        m' holes' { fr'' with label := L, pos := 0 } a' ret below) := by
  have hg := hm.global
  have hf := htop.fn
  have hs := hf.checks.1
  have hact := htop.act
  have span := hact.span hg.top
  have hspec := ShrinkPlan.valid_spec (ShrinkPlan.compute_valid hsw)
  have hL0 : L ≠ 0 := by
    intro e; subst e
    exact (hspec.tgtValid 0 (List.mem_of_getElem? hk)).2 (List.mem_of_head? hspec.headZero)
  have hEffSz0 : (effLayout a l).size = 0 := by simp [effLayout, hfr, FrameLayout.empty]
  have hbd := hs.bounded
  have hlo := hg.low
  have hlow₀ := span.low
  have hhigh := span.high
  have hle : l.size ≤ a.sp.toNat := by simp only [maxFrame, slack] at hlo hbd; omega
  have hSp' : (a.sp - UInt64.ofNat l.size).toNat = a.sp.toNat - l.size := sub_ofNat_toNat hle
  have h1rsp : core₁.readReg .rsp = a.sp := by rw [hafter.rsp, htop.rsp]
  have h1r15 : core₁.readReg .r15 = W.ctx := hafter.agree.ctxReg
  have hbytes1_nw : ∀ z, s.mem.writable z = false → core₁.memory.bytes z = m.core.memory.bytes z := by
    intro z hnw
    refine hafter.bytes z hnw fun y hy hc _ _ _ _ _ => ?_
    rw [hpreD.2.2 y hy] at hc; cases hc
  obtain ⟨pl', hpl', -, -, -, hbr⟩ := bridge_at S hf.func hf.layout hsw hk
  have e : pl' = pl := Option.some.inj (hpl'.symm.trans hf.placed)
  subst e
  let bAt := bridgeBaseOf pl' plan + k * strideOf pl'
  by_cases hc : FrameLayout.checked f.facts l = true
  · simp only [hc, ↓reduceIte] at hbr
    obtain ⟨hblkChk, hblkPro⟩ := hbr
    obtain ⟨hkChk, -⟩ := block_fits (cs := S.cs) hblkChk
    have hbc : BlockCode S.cs (UInt32.ofNat bAt) [Instr.lea .r11 (rspBelow (l.size + slack))]
        (.branch cmpRM [.reg .r11, .mem stackLimitCell] .unsignedLt 1 (UInt32.ofNat (bAt + 1))) :=
      ⟨by rw [UInt32.toNat_ofNat_of_lt' (by simpa [UInt32.size] using hkChk)]; exact hblkChk, by simp [UInt32.size]⟩
    have hexit : ExitGroupAt S.cs := fun j hj => exit_at S.ok hj
    have h2 : S.cs.program.hasBlock 1 = true := (hexit.fail (k := 2) (by decide) (by decide)).hasBlock
    have hn : S.cs.program.hasBlock (UInt32.ofNat (bAt + 1)) = true := hasBlock_of hblkPro
    have hlimOk : core₁.memory.read64? (core₁.readReg .r15 - 56) = .ok W.limit := by
      rw [h1r15]
      simp only [Memory.read64?, Memory.read?, hafter.readable₂]
      rw [if_pos ((rangeAllowed_iff _ _ _).2 fun j hj => by
        have hj8 : j < 8 := hj
        rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
        exact (hg.ctxCells (8 + j) (by omega)).2.2.1)]
      congr 1
      rw [← hg.limit]
      exact read64_congr fun j hj => by
        rw [ctx_56, UInt64.add_assoc, ← UInt64.ofNat_add]
        exact hbytes1_nw _ (hg.ctxCells (8 + j) (by omega)).2.1
    have hdata : ReadableData holes₁ (core₁.readReg .r15 - 56) 8 := by
      rw [h1r15]; exact fun j hj hh => hg.limitData j hj (hholes₁ _ hh)
    have hchk := check_steps (returns := m.returns) hbc (by simp only [maxFrame, slack] at hbd ⊢; omega) h2 hn
      hlimOk hdata
    rw [h1rsp] at hchk
    by_cases hX : (a.sp - UInt64.ofNat (l.size + slack)).toNat < W.limit.toNat
    · -- Stack check fails: exit status 2
      left
      rw [if_pos hX] at hchk
      have he := hg.entry
      have hkeepCtx : ∀ i < 16, core₁.memory.bytes (W.ctx - 64 + UInt64.ofNat i) =
          m.core.memory.bytes (W.ctx - 64 + UInt64.ofNat i) := fun i hi =>
        hbytes1_nw _ (hg.ctxCells i hi).2.1
      have hkeepAbove : ∀ z, a.sp.toNat ≤ z.toNat → z.toNat < W.entrySp.toNat + 64 →
          core₁.memory.bytes z = m.core.memory.bytes z := fun z h₁ h₂ =>
        hbytes1_nw z (hg.stack z ⟨by have := span.low; omega, h₂⟩).2.1
      have hef : EntryFrame W.ctx W.entrySp W.core₀ W.retAddr
          (inFrame (core₁.setReg .r11 (a.sp - UInt64.ofNat (l.size + slack))) 1 0 m.returns) holes₁ := by
        refine ⟨?_, fun i hi hh => he.cellData i hi (hholes₁ _ hh), he.outer, fun i hi => ?_,
          fun i hi j hj hh => he.savesData i hi j hj (hholes₁ _ hh), ?_, he.rsp0⟩
        · show core₁.memory.read64? (W.ctx - 64) = _
          rw [← he.cell]
          exact read64?_keep hafter.readable₂ fun j hj => by simpa using hkeepCtx j (by omega)
        · show core₁.memory.read64? _ = _
          rw [← he.saves i hi]
          refine read64?_keep hafter.readable₂ fun j hj => ?_
          have hb : (W.entrySp + UInt64.ofNat (8 + 8 * i) + UInt64.ofNat j).toNat = W.entrySp.toNat + (8 + 8 * i) + j := by
            rw [addr_toNat (by rw [addr_toNat (by have := hg.top; omega)]; have := hg.top; omega),
              addr_toNat (by have := hg.top; omega)]
          exact hkeepAbove _ (by rw [hb]; rw [hEffSz0] at hhigh; omega) (by rw [hb]; omega)
        · show (core₁.setReg .r11 _).readReg .r15 = W.ctx
          rw [Validate.readReg_setReg, if_neg (by decide), h1r15]
      obtain ⟨n, after, -, hsafe, hexitE⟩ := Wrapper.fail_safe hexit Runtime.rejecting (k := 2) (by decide)
        (by decide) hef rfl rfl
      refine ⟨2 + n, holes₁, after, hchk.append hsafe, hexitE, ?_⟩
      rw [hexitE.rsp, hef.rsp0]
      have := hef.savesData 6 (by decide)
      simpa using this
    · -- Stack check passes: run prologue + jump
      right
      rw [if_neg hX] at hchk
      have hXn : (a.sp - UInt64.ofNat (l.size + slack)).toNat = a.sp.toNat - (l.size + slack) :=
        sub_ofNat_toNat (by simp only [maxFrame, slack] at hlo hbd ⊢; omega)
      obtain ⟨holes', m', hpro, hmatch⟩ := bridge_prologue_match hfr hm htop hsw htb hL0 hwrites hpreD
        hafter hholes₁ hblkPro (core₂ := core₁.setReg .r11 (a.sp - UInt64.ofNat (l.size + slack)))
        (by rw [Validate.readReg_setReg, if_neg (by decide), h1rsp])
        (fun r hr => by rw [Validate.readReg_setReg, if_neg hr])
        (fun _ => hc) rfl
        (by rw [hSp']; rw [hXn] at hX; omega)
        (fun _ => by rw [hSp']; rw [hXn] at hX; omega)
      exact ⟨2 + ((prologue l).length + 1), holes', m', _, hchk.append hpro, hmatch⟩
  · -- Unchecked bridge: slack suffices by `Chain.room` + `unchecked_slack`
    right
    simp only [hc, ↓reduceIte] at hbr
    obtain ⟨hsl, hnc⟩ := unchecked_slack hs hc
    have hroomC := hm.chain.room hg hf
    rw [hEffSz0] at hroomC
    obtain ⟨holes', m', hpro, hmatch⟩ := bridge_prologue_match hfr hm htop hsw htb hL0 hwrites hpreD
      hafter hholes₁ hbr (core₂ := core₁) h1rsp (fun _ _ => rfl) (fun h => absurd rfl h) rfl
      (by rw [hSp']; simp only [slack] at hsl hroomC ⊢; omega)
      (fun h => by rw [hnc] at h; cases h)
    exact ⟨(prologue l).length + 1, holes', m', _, hpro, hmatch⟩

/-- A jump from a shrink-wrapped pre-prologue block (`a.framed = false`): either stays
in the pre-prologue set, or crosses through its bridge into the framed body. -/
private theorem step_jmp_pre {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    (hfr : a.framed = false)
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr a f l pl b codes post t)
    (hpc : m.pc = actPcOf S pl a fr.label (actOffsetOf pl a fr.label fr.pos codes))
    (hend : fr.pos = b.body.size) {e : Edge Loc} (hterm : b.term = .jmp e) {s' : Xl.State} {c : Bool}
    (hstep : Xl.takeEdge f s fr (below.map (·.1)) s.regs e = .next s' c) :
    (∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
    (∃ n holes' m' a', c.toNat ≤ n ∧ SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W s' m' holes' { fr with label := e.target, pos := 0 } a' ret below) := by
  obtain ⟨plan, hplan, hmem, -, -⟩ := htop.preOk hfr
  have hsw : ShrinkPlan.compute f l f.facts = some plan := by
    simpa [shrinkOf, htop.fn.pfunc, htop.fn.play, htop.fn.pfacts] using hplan
  have hspec := ShrinkPlan.valid_spec (ShrinkPlan.compute_valid hsw)
  have hterm' := hpos.term
  rw [hterm] at hterm'
  simp only [effCtx, hfr, Bool.false_eq_true, ↓reduceIte, hplan, FnCtx.term, bind, Except.bind, pure, Except.pure] at hterm'
  split at hterm'
  · simp at hterm'
  rename_i blk hedge
  simp only [Except.ok.injEq, Prod.mk.injEq] at hterm'
  obtain ⟨rfl, rfl⟩ := hterm'
  obtain ⟨hargs, hdst⟩ := preEdge_ok htop.fn.pfunc htop.fn.play htop.fn.pfacts hspec hedge
  obtain ⟨hcode, -⟩ := hpos.blockCode
  have hlen : actOffsetOf pl a fr.label fr.pos codes = (actPreOf pl a fr.label ++ codes.flatten ++ []).length := by
    simp [actOffsetOf, hend, ← hpos.len, List.take_length]
  rw [hlen] at hpc
  have hL : e.target ≠ 0 := by
    have := htop.fn.noEntryEdge b (List.mem_of_getElem? (by simpa using hpos.block))
    simpa [hterm, Term.succs, Term.edges, eq_comm] using this
  rcases hdst with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩
  · -- Stay in `plan.preLabels`
    right
    obtain ⟨tb, htb, -⟩ := hspec.preBlocks e.target (List.mem_of_getElem? hi)
    obtain ⟨hparams, codes', post', t', hpos'⟩ := xlPos_start_pre hfr htop.fn hsw hi htb
    rw [takeEdge_empty hargs htb hparams] at hstep
    simp only [Sem.Step.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hidx : plan.preLabels.idxOf e.target = i := by
      have hlt : plan.preLabels.idxOf e.target < plan.preLabels.length :=
        List.idxOf_lt_length_of_mem (List.mem_of_getElem? hi)
      have hget : plan.preLabels[plan.preLabels.idxOf e.target]? = some e.target := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
      exact nodup_getElem?_inj hspec.preNodup hget hi
    have hblkE : blockOf S.placed pl a e.target = pl.start + i := by
      simp [blockOf, hfr, hplan, hidx]
    have hvalid : S.cs.program.hasBlock (UInt32.ofNat (pl.start + i)) = true := by
      simpa [hblkE] using (hpos'.blockCode.1).hasBlock
    have hjmp := hcode.safe_jump hvalid Runtime.rejecting m.core m.returns holes
    rw [← machine_at hm.running hpc] at hjmp
    refine ⟨1, holes, _, a, by cases decide (e.target ≤ fr.label) <;> simp, hjmp, ?_⟩
    have := Match.jump hm htop (D := []) (fun _ h => by cases h)
      (fun _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩)
      (After.refl htop.agree) (fun _ h => h) (fun _ h => by cases h) htb hL
      (fun _ plan' hp => by
        have e : plan' = plan := Option.some.inj (hp.symm.trans hplan)
        subst e; exact List.mem_of_getElem? hi)
    rwa [hblkE] at this
  · -- Cross through bridge `k`
    have hlt : e.target < f.blocks.size := (hspec.tgtValid e.target (List.mem_of_getElem? hk)).1
    obtain ⟨tb, htb⟩ : ∃ tb, f.blocks[e.target]? = some tb := ⟨_, Array.getElem?_eq_getElem hlt⟩
    obtain ⟨hparams, -⟩ := xlPos_start (a := { a with framed := true }) rfl htop.fn htb
    rw [takeEdge_empty hargs htb hparams] at hstep
    simp only [Sem.Step.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨pl', hpl', -, -, -, hbr⟩ := bridge_at S htop.fn.func htop.fn.layout hsw hk
    have ep : pl' = pl := Option.some.inj (hpl'.symm.trans htop.fn.placed)
    subst ep
    have hvalid : S.cs.program.hasBlock (UInt32.ofNat (bridgeBaseOf pl' plan + k * strideOf pl')) = true := by
      by_cases hc : FrameLayout.checked f.facts l = true
      · simp only [hc, ↓reduceIte] at hbr; exact hasBlock_of hbr.1
      · simp only [hc, ↓reduceIte] at hbr; exact hasBlock_of hbr
    have hjmp := hcode.safe_jump hvalid Runtime.rejecting m.core m.returns holes
    rw [← machine_at hm.running hpc] at hjmp
    have hagree : Agree (preCtxOf S.placed pl' plan) s.regs fr s.mem W.ctx m.core := by
      simpa [effCtx, hfr, hplan] using htop.agree
    rcases bridge_steps hfr hm htop hsw hk htb (D := []) (fun _ h => by cases h)
        ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
        (After.refl hagree) (fun _ h => h) with
      ⟨n, holes', after, hbrSteps, hexit, hdata⟩ | ⟨n, holes', m', a', hbrSteps, hmatch⟩
    · exact .inl ⟨1 + n, holes', after, hjmp.append hbrSteps, hexit, hdata⟩
    · exact .inr ⟨1 + n, holes', m', a', by cases decide (e.target ≤ fr.label) <;> simp, hjmp.append hbrSteps, hmatch⟩

/-- A branch from a shrink-wrapped pre-prologue block (`a.framed = false`): either stays
in the pre-prologue set, or crosses through the taken target's bridge into the framed body. -/
private theorem step_jcc_pre {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    (hfr : a.framed = false)
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr a f l pl b codes post t)
    (hpc : m.pc = actPcOf S pl a fr.label (actOffsetOf pl a fr.label fr.pos codes))
    (hend : fr.pos = b.body.size) {p : Op} {pargs : List (XArg Loc)} {defs : List Loc} {cond : Condition}
    {e₁ e₂ : Edge Loc} (hterm : b.term = .jcc p pargs defs cond e₁ e₂) {bs : List (Bound Loc)}
    (hbs : bindRow p defs pargs = some bs) {regs' : Xl.Regs} {fr'' : Xl.Frame} {mem' : Memory}
    {flags : ByteEval.Flags} (hrun : Xl.execBound [(p, bs)] s.regs fr s.mem s.ctx = some (regs', fr'', mem', flags))
    {taken : Bool} (htk : jccTaken cond flags = some taken) {s' : Xl.State} {c : Bool}
    (hstep : Xl.takeEdge f { s with mem := mem' } fr'' (below.map (·.1)) regs' (if taken then e₁ else e₂) =
      .next s' c) :
    (∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
      Exit W.core₀ W.retAddr 2 0 after ∧ ReadableData holes' (after.core.readReg .rsp) 8) ∨
    (∃ n holes' m' a', c.toNat ≤ n ∧ SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W s' m' holes' { fr'' with label := (if taken then e₁ else e₂).target, pos := 0 } a' ret below) := by
  rw [hm.ctx] at hrun
  obtain ⟨plan, hplan, hmem, -, -⟩ := htop.preOk hfr
  have hsw : ShrinkPlan.compute f l f.facts = some plan := by
    simpa [shrinkOf, htop.fn.pfunc, htop.fn.play, htop.fn.pfacts] using hplan
  have hspec := ShrinkPlan.valid_spec (ShrinkPlan.compute_valid hsw)
  have hterm' := hpos.term
  rw [hterm] at hterm'
  simp only [effCtx, hfr, Bool.false_eq_true, ↓reduceIte, hplan, FnCtx.term, FnCtx.bind, hbs,
    bind, Except.bind, pure, Except.pure] at hterm'
  have key : ∃ xs y n, (preCtxOf S.placed pl plan).rowArgs bs = .ok xs ∧ rowShape p bs xs false = true ∧
      (preCtxOf S.placed pl plan).edge e₁ = .ok y ∧ (preCtxOf S.placed pl plan).edge e₂ = .ok n ∧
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
  have hagree : Agree (preCtxOf S.placed pl plan) s.regs fr s.mem W.ctx m.core := by
    simpa [effCtx, hfr, hplan] using htop.agree
  obtain ⟨core', hex, hafter, hfoot, -⟩ := op_sim hbs hxs hshape hagree hrun
  rw [(bindRow_regs hbs).2] at hafter
  have hsucc := htop.fn.noEntryEdge b (List.mem_of_getElem? (by simpa using hpos.block))
  rw [hterm] at hsucc
  simp only [Term.succs, Term.edges, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at hsucc
  obtain ⟨ha₁, hd₁⟩ := preEdge_ok htop.fn.pfunc htop.fn.play htop.fn.pfacts hspec hy
  obtain ⟨ha₂, hd₂⟩ := preEdge_ok htop.fn.pfunc htop.fn.play htop.fn.pfacts hspec hn
  have hE : ∃ (eT : Edge Loc) (blkT : BlockId),
      eT = (if taken then e₁ else e₂) ∧ blkT = (if taken then y else n) ∧
      eT.args = [] ∧ eT.target ≠ 0 ∧
      ((∃ i, plan.preLabels[i]? = some eT.target ∧ blkT = UInt32.ofNat (pl.start + i)) ∨
       (∃ k, plan.targets[k]? = some eT.target ∧ blkT = UInt32.ofNat (bridgeBaseOf pl plan + k * strideOf pl))) := by
    cases taken
    · exact ⟨e₂, n, rfl, rfl, ha₂, fun h => hsucc.2 h.symm, hd₂⟩
    · exact ⟨e₁, y, rfl, rfl, ha₁, fun h => hsucc.1 h.symm, hd₁⟩
  obtain ⟨eT, blkT, heT, hblkT, hargs, hL, hdst⟩ := hE
  rw [← heT] at hstep ⊢
  obtain ⟨hcode, -⟩ := hpos.blockCode
  have hlen : actOffsetOf pl a fr.label fr.pos codes = (actPreOf pl a fr.label ++ codes.flatten ++ []).length := by
    simp [actOffsetOf, hend, ← hpos.len, List.take_length]
  rw [hlen] at hpc
  have hsafe := (by simpa [effCtx, hfr, hplan] using hfoot : Foot (effCtx S.placed pl a) _ _ _ _ _ _).safe
    hm htop rfl fun u hu _ => by
      have h := hrun
      rw [Xl.execBound_eq] at h
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, _, -, _, -, vs, hread, -⟩ := h
      exact readAll_some hread u hu
  have htested : flags.test cond = some taken := by rw [← jccTaken_eq]; exact htk
  have hpreD : (∀ r, Loc.reg r ∈ defs → r ∉ l.saved) ∧
      (FrameLayout.checked f.facts l = true → Loc.reg .r11 ∉ defs) ∧ (∀ y ∈ defs, y.isCell = false) := by
    obtain ⟨b', hb', hbf, -⟩ := hspec.preBlocks fr.label hmem
    have heqb : b' = b := Option.some.inj (hb'.symm.trans hpos.block)
    subst heqb
    obtain ⟨h0, -, hnosave, hr11⟩ := blockFrameless_spec hbf
    have hd_eq : b'.term.defs = defs := by rw [hterm]; rfl
    refine ⟨fun r hr => hnosave r (blockFacts_term (by rw [hd_eq]; exact hr)),
      fun hchk hr => hr11 hchk (blockFacts_term (by rw [hd_eq]; exact hr)),
      fun y hy => blockFacts_noCell_term (by rw [hd_eq]; exact hy) h0⟩
  have hwrites : ∀ r, Loc.reg r ∈ defs → r ∈ f.facts.writes :=
    fun r hr => facts_term (List.mem_of_getElem? (by simpa using hpos.block)) (by rw [hterm]; exact hr)
  rcases hdst with ⟨i, hi, hblkEq⟩ | ⟨k, hk, hblkEq⟩
  · -- Stay in `plan.preLabels`
    right
    obtain ⟨tb, htb, -⟩ := hspec.preBlocks eT.target (List.mem_of_getElem? hi)
    obtain ⟨hparams, codes', post', t', hpos'⟩ := xlPos_start_pre hfr htop.fn hsw hi htb
    rw [takeEdge_empty hargs htb hparams] at hstep
    simp only [Sem.Step.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    have hidx : plan.preLabels.idxOf eT.target = i := by
      have hlt : plan.preLabels.idxOf eT.target < plan.preLabels.length :=
        List.idxOf_lt_length_of_mem (List.mem_of_getElem? hi)
      have hget : plan.preLabels[plan.preLabels.idxOf eT.target]? = some eT.target := by
        rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf]
      exact nodup_getElem?_inj hspec.preNodup hget hi
    have hblkE : blockOf S.placed pl a eT.target = pl.start + i := by
      simp [blockOf, hfr, hplan, hidx]
    have hvalid : S.cs.program.hasBlock (if taken then y else n) = true := by
      rw [← hblkT, hblkEq]
      simpa [hblkE] using (hpos'.blockCode.1).hasBlock
    have hbr := hcode.safe_branch Runtime.rejecting m.core m.returns holes hsafe hex htested hvalid
    rw [← machine_at hm.running hpc, ← hblkT, hblkEq] at hbr
    refine ⟨1, _, _, a, by cases decide (eT.target ≤ fr''.label) <;> simp, hbr, ?_⟩
    have := Match.jump hm htop (D := defs) (holes' := nextHoles holes (.op p xs) m.core) hwrites (fun _ => hpreD)
      (by simpa [effCtx, hfr, hplan] using hafter) (fun y hy => nextHoles_op_sub y hy)
      (fun y hy hc _ _ => by rw [hpreD.2.2 y hy] at hc; cases hc) htb hL
      (fun _ plan' hp => by
        have e : plan' = plan := Option.some.inj (hp.symm.trans hplan)
        subst e; exact List.mem_of_getElem? hi)
    rwa [hblkE] at this
  · -- Cross through bridge `k`
    have hlt : eT.target < f.blocks.size := (hspec.tgtValid eT.target (List.mem_of_getElem? hk)).1
    obtain ⟨tb, htb⟩ : ∃ tb, f.blocks[eT.target]? = some tb := ⟨_, Array.getElem?_eq_getElem hlt⟩
    obtain ⟨hparams, -⟩ := xlPos_start (a := { a with framed := true }) rfl htop.fn htb
    rw [takeEdge_empty hargs htb hparams] at hstep
    simp only [Sem.Step.next.injEq] at hstep
    obtain ⟨rfl, rfl⟩ := hstep
    obtain ⟨pl', hpl', -, -, -, hbrAt⟩ := bridge_at S htop.fn.func htop.fn.layout hsw hk
    have ep : pl' = pl := Option.some.inj (hpl'.symm.trans htop.fn.placed)
    subst ep
    have hvalid : S.cs.program.hasBlock (if taken then y else n) = true := by
      rw [← hblkT, hblkEq]
      by_cases hc : FrameLayout.checked f.facts l = true
      · simp only [hc, ↓reduceIte] at hbrAt; exact hasBlock_of hbrAt.1
      · simp only [hc, ↓reduceIte] at hbrAt; exact hasBlock_of hbrAt
    have hbr := hcode.safe_branch Runtime.rejecting m.core m.returns holes hsafe hex htested hvalid
    rw [← machine_at hm.running hpc, ← hblkT, hblkEq] at hbr
    rcases bridge_steps hfr hm htop hsw hk htb hwrites hpreD hafter (fun y hy => nextHoles_op_sub y hy) with
      ⟨n', holes', after, hbrSteps, hexit, hdata⟩ | ⟨n', holes', m', a', hbrSteps, hmatch⟩
    · exact .inl ⟨1 + n', holes', after, hbr.append hbrSteps, hexit, hdata⟩
    · exact .inr ⟨1 + n', holes', m', a', by cases decide (eT.target ≤ fr''.label) <;> simp, hbr.append hbrSteps, hmatch⟩

/-- One Xl step from a matched state, as checked machine steps. -/
theorem step_sim {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    (hwc : WrapCont S W) : StepOk S W m holes (Xl.step S.p S.env s) := by
  obtain ⟨f, l, pl, htop⟩ := hm.top
  obtain ⟨b, codes, post, t, hpos, hpc⟩ := htop.code
  have hfunc := htop.fn.func
  have hblock := hpos.block
  obtain ⟨smem, sctx, sregs, sstack⟩ := s
  have hstk : sstack = fr :: below.map (·.1) := hm.stack
  subst hstk
  unfold Xl.step
  simp only [hfunc, hblock]
  split
  · -- A body instruction
    rename_i hlt
    obtain ⟨x, hx⟩ : ∃ x, b.body[fr.pos]? = some x := ⟨_, Array.getElem?_eq_getElem hlt⟩
    have hxe : b.body[fr.pos] = x := by
      rw [Array.getElem?_eq_getElem hlt] at hx; exact Option.some.inj hx
    rw [hxe]
    cases x with
    | call g args rets =>
      dsimp only
      split
      · trivial
      · rename_i hconv
        simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at hconv
        split
        · rename_i callee regs' hce
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hce
          obtain ⟨vals, hread, henter⟩ := hce
          rcases step_call hm htop hpos hpc hx hconv.1 hread henter with h | ⟨n, holes', m', a', ret', hn, hst, hm'⟩
          · exact .inl h
          · exact .inr ⟨n, holes', m', _, a', ret', _, by simpa using hn, hst, hm'⟩
        · trivial
    | op o defs args =>
      dsimp only
      split
      · rename_i regs' fr'' mem' hexec
        obtain ⟨holes', m', hst, hm'⟩ := step_op hm htop hpos hpc hx hexec
        exact .inr ⟨1, holes', m', _, a, ret, below, by simp, hst, hm'⟩
      · trivial
    | fused p pargs q defs cargs =>
      dsimp only
      split
      · rename_i regs' fr'' mem' hexec
        obtain ⟨n, holes', m', hst, hm'⟩ := step_fused hm htop hpos hpc hx hexec
        exact .inr ⟨n, holes', m', _, a, ret, below, by simp, hst, hm'⟩
      · trivial
    | move dst src =>
      dsimp only
      split
      · rename_i regs' fr'' mem' hexec
        obtain ⟨n, holes', m', hst, hm'⟩ := step_move hm htop hpos hpc hx hexec
        exact .inr ⟨n, holes', m', _, a, ret, below, by simp, hst, hm'⟩
      · trivial
    | zero y =>
      dsimp only
      split
      · rename_i regs' fr'' mem' hexec
        obtain ⟨holes', m', hst, hm'⟩ := step_zero hm htop hpos hpc hx hexec
        exact .inr ⟨1, holes', m', _, a, ret, below, by simp, hst, hm'⟩
      · trivial
  · -- The terminator
    rename_i hge
    have hend : fr.pos = b.body.size := by have := hpos.pos; omega
    cases hterm : b.term with
    | jmp e =>
      dsimp only
      refine (fun st hst => ?_ : ∀ st, Xl.takeEdge f ⟨smem, sctx, sregs, fr :: below.map (·.1)⟩ fr (below.map (·.1)) sregs e = st →
        StepOk S W m holes st) _ rfl
      cases st with
      | next s' c =>
        cases hfr : a.framed with
        | true =>
          obtain ⟨m', hsteps, hc, hm'⟩ := step_jmp hfr hm htop hpos hpc hend hterm hst
          exact .inr ⟨1, holes, m', _, a, ret, below, hc, hsteps, hm'⟩
        | false =>
          rcases step_jmp_pre hfr hm htop hpos hpc hend hterm hst with h | ⟨n, holes', m', a', hc, hsteps, hm'⟩
          · exact .inl h
          · exact .inr ⟨n, holes', m', _, a', ret, below, hc, hsteps, hm'⟩
      | stuck => trivial
      | done v => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
      | fail r => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
      | trap => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
    | jcc p pargs defs cond e₁ e₂ =>
      dsimp only
      split
      · rename_i regs' fr'' mem' taken hrun
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrun
        obtain ⟨bs, hbs, ⟨regs₁, fr₁, mem₁, flags⟩, hexec, tk, htk, he⟩ := hrun
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl⟩ := he
        refine (fun st hst => ?_ : ∀ st, Xl.takeEdge f ⟨mem₁, sctx, sregs, fr :: below.map (·.1)⟩ fr₁ (below.map (·.1)) regs₁
          (if tk then e₁ else e₂) = st → StepOk S W m holes st) _ rfl
        cases st with
        | next s' c =>
          cases hfr : a.framed with
          | true =>
            obtain ⟨holes', m', hsteps, hc, hm'⟩ := step_jcc hfr hm htop hpos hpc hend hterm hbs hexec htk hst
            exact .inr ⟨1, holes', m', _, a, ret, below, hc, hsteps, hm'⟩
          | false =>
            rcases step_jcc_pre hfr hm htop hpos hpc hend hterm hbs hexec htk hst with
              h | ⟨n, holes', m', a', hc, hsteps, hm'⟩
            · exact .inl h
            · exact .inr ⟨n, holes', m', _, a', ret, below, hc, hsteps, hm'⟩
        | stuck => trivial
        | done v => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
        | fail r => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
        | trap => simp [Xl.takeEdge] at hst; split at hst <;> (try split at hst) <;> simp at hst
      · trivial
    | ret vs =>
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
            have hres : f.results = 1 := (hm.chain f l pl htop.fn).results
            exact step_done hm htop hpos hpc hend hterm hcr hread hres hwc
          | cons x rest =>
            obtain ⟨fr₁, a₁, ret₁⟩ := x
            simp only [List.map_cons]
            split
            · trivial
            · rename_i hres
              simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hres
              obtain ⟨n, m', hst, hm'⟩ := step_ret hm htop hpos hpc hend hterm hcr hread hres
              exact .inr ⟨n, holes, m', _, a₁, ret₁, rest, by simp, hst, hm'⟩
    | tail g args =>
      dsimp only
      split
      · trivial
      · rename_i hconv
        simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_or,
          Nat.not_lt, Bool.not_eq_false] at hconv
        split
        · rename_i callee regs' hce
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hce
          obtain ⟨vals, hread, henter⟩ := hce
          rcases step_tail hm htop hpos hpc hend hterm hconv.1 hconv.2 hread henter with
            h | ⟨n, holes', m', a', hn, hst, hm'⟩
          · exact .inl h
          · exact .inr ⟨n, holes', m', _, a', ret, below, by simpa using hn, hst, hm'⟩
        · trivial
    | fail r =>
      dsimp only
      have hk := statusOf_range r
      have ht := term_fail (k := statusOf r) (.inl ⟨rfl, rfl⟩) (hterm ▸ hpos.term)
      obtain ⟨n, after, hst, hexit, hdata⟩ := step_fail hm htop hpos hpc hend hk.1 hk.2 ht
      exact ⟨n, holes, after, hst, hexit, hdata⟩
    | trap =>
      dsimp only
      have ht := term_fail (r := .heap) (k := trapStatus) (.inr ⟨rfl, rfl⟩) (hterm ▸ hpos.term)
      obtain ⟨n, after, hst, hexit, hdata⟩ := step_fail hm htop hpos hpc hend (by decide) (by decide) ht
      exact ⟨n, holes, after, hst, hexit, hdata⟩

/-- **The stacking simulation.** From a state the invariant relates to the
machine, the machine's checked run ends as Xl's clocked run does. -/
theorem sim {S : Stk} {W : Wrap} (hwc : WrapCont S W) {s : Xl.State} {k : Nat} {r : Lir.Outcome}
    (hr : Sem.Reaches (Xl.step S.p S.env) s k r) :
    ∀ {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act} {ret : ReturnFrame}
      {below : List (Xl.Frame × Act × ReturnFrame)}, Match S W s m holes fr a ret below →
      ∃ n holes' after, SafeSteps Runtime.rejecting S.cs n holes m holes' after ∧
        Outcome W.core₀ W.retAddr k n holes' after r := by
  induction hr with
  | @final s k r hf =>
    intro m holes fr a ret below hm
    have hstep := step_sim hm hwc
    generalize Xl.step S.p S.env s = st at hf hstep
    cases hf with
    | done =>
      obtain ⟨n, holes', after, hst, val, hexit, hfin, hdata⟩ := hstep
      exact ⟨n, holes', after, hst, .inr ⟨val, hexit, hfin, hdata⟩⟩
    | fail =>
      obtain ⟨n, holes', after, hst, hexit, hdata⟩ := hstep
      exact ⟨n, holes', after, hst, .inr ⟨0, hexit, hdata⟩⟩
    | trap =>
      obtain ⟨n, holes', after, hst, hexit, hdata⟩ := hstep
      exact ⟨n, holes', after, hst, .inr ⟨0, hexit, hdata⟩⟩
    | stuck => exact ⟨0, holes, m, .refl _ _, .inr trivial⟩
  | @free s s' k r hs _ ih =>
    intro m holes fr a ret below hm
    have hstep := step_sim hm hwc
    rw [hs] at hstep
    rcases hstep with ⟨n, holes', after, hst, hexit, hdata⟩ | ⟨n, holes', m', fr', a', ret', below', -, hst, hm'⟩
    · exact ⟨n, holes', after, hst, .inl ⟨0, hexit, hdata⟩⟩
    · obtain ⟨n', holes'', after, hst', hout⟩ := ih hm'
      exact ⟨n + n', holes'', after, hst.append hst', hout.mono (by omega)⟩
  | @charge s s' k r hs _ ih =>
    intro m holes fr a ret below hm
    have hstep := step_sim hm hwc
    rw [hs] at hstep
    rcases hstep with ⟨n, holes', after, hst, hexit, hdata⟩ | ⟨n, holes', m', fr', a', ret', below', hn, hst, hm'⟩
    · exact ⟨n, holes', after, hst, .inl ⟨0, hexit, hdata⟩⟩
    · obtain ⟨n', holes'', after, hst', hout⟩ := ih hm'
      simp only [Bool.toNat_true] at hn
      refine ⟨n + n', holes'', after, hst.append hst', ?_⟩
      have := hout.succ.mono (n' := n + n') (by omega)
      exact this
  | timeout hs =>
    intro m holes fr a ret below hm
    exact ⟨0, holes, m, .refl _ _, .inr ⟨Nat.le_refl 0, hm.running⟩⟩

end IxCC.Xv.Stacking.Proof
