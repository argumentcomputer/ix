import IxCC.Xv.Stacking.Proof.Machine
import IxCC.X86.VecRegProof

/-!
# Body instructions, step by step

Each Xl body instruction other than a call is matched by checked machine
steps of its stacked code, after which the invariant holds one instruction
on: a row (`step_op`, one step).
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream

theorem offsetOf_succ {l : FrameLayout} {label pos : Nat} {codes : List (List Instr)} {code : List Instr}
    (hc : codes[pos]? = some code) :
    offsetOf l label (pos + 1) codes = offsetOf l label pos codes + code.length := by
  simp only [offsetOf, List.take_add_one, hc, Option.toList_some, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_append]
  omega

theorem machine_next {m : Machine} (hr : m.status = .running) (hk : m.kernel = none)
    {S : Stk} {pl : Placed} {label offset : Nat}
    {core : Core} :
    { m with core, pc := pcOf S pl label offset } =
      inFrame core (UInt32.ofNat ((ctxOf S.placed pl).labelBase + label)) offset m.returns := by
  obtain ⟨core₀, pc, returns, status, kernel⟩ := m
  simp only at hr hk
  subst hr hk
  rfl

/-- Holes after a row: only fewer, and none on what it writes. -/
theorem nextHoles_op_sub {holes : Holes} {o : Op} {xs : List Arg} {core : Core} (x : Word)
    (h : nextHoles holes (.op o xs) core x) : holes x :=
  clearAccesses_sub _ _ x h

theorem nextHoles_op_clears {holes : Holes} {o : Op} {xs : List Arg} {core : Core} {acc : Access}
    (h : acc ∈ Op.writes o xs core) : ReadableData (nextHoles holes (.op o xs) core) acc.address acc.bytes :=
  clearAccesses_clears h

/-- A row: one checked step, after which the invariant holds one
instruction on. -/
theorem step_op {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {o : Op} {defs : List Loc} {args : List (XArg Loc)} (hx : b.body[fr.pos]? = some (.op o defs args))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.op o defs args) = some (regs', fr'', xmms', mem')) :
    ∃ holes' m', SafeSteps Runtime.rejecting S.cs 1 holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
  obtain ⟨bs, hbs, ⟨regs₁, fr₁, mem₁, fl⟩, hrun, he⟩ := hexec
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hm.ctx] at hrun
  -- The stacked code
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  simp only [FnCtx.inst, FnCtx.bind, hbs, bind, Except.bind, pure, Except.pure] at hinst
  have key : ∃ xs, (ctxOf S.placed pl).rowArgs bs = .ok xs ∧ rowShape o bs xs false = true ∧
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
  -- Xl's uses are defined
  have huses : ∀ u ∈ bs.flatMap Bound.uses, ∃ v, Xl.read s.regs fr u = some v := by
    have h := hrun
    rw [Xl.execBound_eq] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, vs, hread, -⟩ := h
    exact readAll_some hread
  obtain ⟨core', hex, hafter, hfoot, -⟩ := op_sim hbs hxs hshape htop.agree hrun
  have hvecNone : (desc o).vecSem = none := by
    simp only [rowShape, Bool.and_eq_true] at hshape
    exact Option.isNone_iff_eq_none.1 hshape.1.1.1.1.2
  have hxmmsEq : core'.xmms = m.core.xmms := Op.exec_xmms_of_vecSem_none hvecNone hex
  rw [(bindRow_regs hbs).2] at hafter
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  have hsafe := hfoot.safe hm htop rfl fun u hu _ => huses u hu
  have hstep := hseg.safe_op (by simpa using hfits) Runtime.rejecting hsafe hex
  rw [← machine_at hm.running hm.kernel hpc] at hstep
  refine ⟨_, _, hstep, ?_⟩
  have hb := Match.body hm htop hpos hx (x := .op o defs args) hafter htop.xmmsSize
    (fun x v hv => by show core'.xmms x = v; rw [hxmmsEq]; exact htop.xmms x v hv)
    (fun y hy => nextHoles_op_sub y hy)
    (fun y hy hc mm hmm => by
      have := hfoot.defs y (by rw [(bindRow_regs hbs).2]; exact hy) hc mm hmm
      exact nextHoles_op_clears this)
  rwa [machine_next hm.running hm.kernel, offsetOf_succ hcode] at hb

/-- An instruction whose stacked code is one row: one checked step. -/
theorem step_row {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {x : Inst Loc} (hx : b.body[fr.pos]? = some x) {o : Op} {xs : List Arg}
    (hcode : codes[fr.pos]? = some [.op o xs]) {core' : Core} {fl : ByteEval.Flags}
    (hex : o.exec xs m.core {} = .ok (core', fl)) {U D : List Loc}
    (hfoot : Foot (ctxOf S.placed pl) o xs s.mem m.core U D)
    (hU : ∀ u ∈ U, u.isCell = true → ∃ v, Xl.read s.regs fr u = some v)
    (hD : ∀ y ∈ x.defs, y.isCell = true → y ∈ D)
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hafter : After (ctxOf S.placed pl) x.defs s.regs fr s.mem m.core regs' fr'' mem' W.ctx core')
    (hxmmsSize : xmms'.size = 16)
    (hxmms : ∀ q v, xmms'.get q = some v → core'.readXmm q = v) :
    ∃ holes' m', SafeSteps Runtime.rejecting S.cs 1 holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  have hsafe := hfoot.safe hm htop rfl hU
  have hstep := hseg.safe_op (by simpa using hfits) Runtime.rejecting hsafe hex
  rw [← machine_at hm.running hm.kernel hpc] at hstep
  refine ⟨_, _, hstep, ?_⟩
  have hb := Match.body hm htop hpos hx hafter hxmmsSize hxmms (fun y hy => nextHoles_op_sub y hy)
    (fun y hy hc mm hmm => nextHoles_op_clears (hfoot.defs y (hD y hy hc) hc mm hmm))
  rwa [machine_next hm.running hm.kernel, offsetOf_succ hcode] at hb

/-- A move: no step (a location to itself) or one row. -/
theorem step_move {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {dst src : Loc} (hx : b.body[fr.pos]? = some (.move dst src))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.move dst src) = some (regs', fr'', xmms', mem')) :
    ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
  obtain ⟨v, hv, ⟨regs₁, fr₁⟩, hw, he⟩ := hexec
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  simp only [FnCtx.inst] at hinst
  rcases move_sim hinst htop.agree hv hw with ⟨rfl, hafter⟩ | ⟨o, xs, core', fl, rfl, hex, -, hfoot, hafter⟩
  · refine ⟨0, holes, m, .refl _ _, ?_⟩
    have hds : dst = src := by
      rcases move_cases hinst with ⟨h, -⟩ | h | h | h
      · exact h
      all_goals (obtain ⟨_, _, _, _, _, _, h'⟩ := h; simp at h')
    subst hds
    have hb := Match.body hm htop hpos hx (x := .move dst dst) hafter htop.xmmsSize htop.xmms (fun _ h => h) (fun y hy hc mm hmm => by
      simp only [Inst.defs, List.mem_singleton] at hy
      subst hy
      exact htop.cellsData _ hc v hv mm hmm)
    have hm' : { m with core := m.core, pc := pcOf S pl fr.label (offsetOf l fr.label (fr.pos + 1) codes) } = m := by
      rw [offsetOf_succ hcode, List.length_nil, Nat.add_zero, ← hpc]
    rwa [hm'] at hb
  · have hvecNone : (desc o).vecSem = none := by
      rcases move_cases hinst with ⟨-, hc⟩ | ⟨_, _, _, _, _, _, hc⟩ | ⟨_, _, _, _, _, _, hc⟩ | ⟨_, _, _, _, _, _, hc⟩
      · simp at hc
      all_goals (simp at hc; obtain ⟨rfl, -⟩ := hc; rfl)
    have hxmmsEq : core'.xmms = m.core.xmms := Op.exec_xmms_of_vecSem_none hvecNone hex
    obtain ⟨holes', m', hstep, hmatch⟩ := step_row hm htop hpos hpc hx hcode hex hfoot
      (fun u hu _ => by simp at hu; subst hu; exact ⟨v, hv⟩) (fun y hy _ => hy) hafter
      htop.xmmsSize (fun q w hw => by show core'.xmms q = w; rw [hxmmsEq]; exact htop.xmms q w hw)
    exact ⟨1, holes', m', hstep, hmatch⟩

/-- A zeroing: one row. -/
theorem step_zero {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {x : Loc} (hx : b.body[fr.pos]? = some (.zero x))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.zero x) = some (regs', fr'', xmms', mem')) :
    ∃ holes' m', SafeSteps Runtime.rejecting S.cs 1 holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  cases x with
  | reg r =>
    obtain ⟨hr, e₁, e₂, e₃, e₄⟩ := zero_sim hexec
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
    have hw : Xl.write s.regs fr (.reg r) 0 = some (s.regs.set r (some 0), fr) := by simp [Xl.write, hr]
    have hafter := after_reg htop.agree hw
    have hfoot : Foot (ctxOf S.placed pl) zeroRow [.reg r, .reg r] s.mem m.core [] [] :=
      ⟨(fun acc h => by rw [(zero_foot r m.core).1] at h; cases h),
        (fun acc h => by rw [(zero_foot r m.core).2] at h; cases h), (fun _ h => by cases h)⟩
    exact step_row hm htop hpos hpc hx (x := .zero (.reg r)) hcode hex hfoot (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
      (fun y hy hc => by simp only [Inst.defs, List.mem_singleton] at hy; subst hy; simp [Loc.isCell] at hc) hafter
      htop.xmmsSize htop.xmms
  | _ => simp [Xl.execInst] at hexec

/-! ## Fused pairs -/

/-- The registers `zs` zeroed in turn. -/
def zeroAll (core : Core) : List GPR → Core
  | [] => core
  | r :: rs => zeroAll (core.setReg r 0) rs

theorem zeroAll_readReg : ∀ (core : Core) (zs : List GPR) (q : GPR),
    (zeroAll core zs).readReg q = if q ∈ zs then 0 else core.readReg q
  | core, [], q => by simp [zeroAll]
  | core, r :: rs, q => by
      rw [zeroAll, zeroAll_readReg]
      by_cases hq : q ∈ rs
      · simp [hq]
      · by_cases e : q = r
        · subst e; simp [hq, Validate.readReg_setReg]
        · simp [hq, e, Validate.readReg_setReg]

theorem zeroAll_memory : ∀ (core : Core) (zs : List GPR), (zeroAll core zs).memory = core.memory
  | _, [] => rfl
  | core, r :: rs => by rw [zeroAll, zeroAll_memory]; rfl

theorem zeroAll_xmms : ∀ (core : Core) (zs : List GPR), (zeroAll core zs).xmms = core.xmms
  | _, [] => rfl
  | core, r :: rs => by rw [zeroAll, zeroAll_xmms]; rfl

/-- The zeroing before a fused pair: one checked step per register, no
memory touched. -/
theorem zero_steps {cs : Checked} {block : BlockId} {returns : List ReturnFrame} {holes : Holes} :
    ∀ (zs : List GPR) {off : Nat} {core : Core}, Straight.Segment cs block off (zs.map zeroReg) →
      off + zs.length < UInt32.size →
      SafeSteps Runtime.rejecting cs zs.length holes (inFrame core block off returns) holes
        (inFrame (zeroAll core zs) block (off + zs.length) returns)
  | [], off, core, _, _ => by simpa [zeroAll] using SafeSteps.refl holes (inFrame core block off returns)
  | r :: rs, off, core, hseg, hfits => by
      have hseg' : Straight.Segment cs block off ([zeroReg r] ++ rs.map zeroReg) := by simpa using hseg
      obtain ⟨fl, hex⟩ := zero_exec r core {}
      obtain ⟨hsafe, hkeep⟩ := OperationSafe.of_noMemory (o := zeroRow) (args := [.reg r, .reg r]) (core := core)
        (holes := holes) (returns := returns)
        (zero_foot r core).1 (zero_foot r core).2
      have one := hseg'.left.safe_op (by simp at hfits; omega) Runtime.rejecting hsafe hex
      rw [hkeep] at one
      have rest := zero_steps (returns := returns) (holes := holes) rs (off := off + 1) (core := core.setReg r 0) (by simpa using hseg'.right)
        (by simp [UInt32.size] at hfits ⊢; omega)
      have := one.append rest
      simpa [zeroAll, Nat.add_assoc, Nat.add_comm 1] using this

theorem zeroes_regs {g : Loc → Except String Instr}
    (hg : ∀ l z, g l = .ok z → ∃ r, l = .reg r ∧ Xl.reserved r = false ∧ z = zeroReg r) :
    ∀ {L : List Loc} {zeroes : List Instr}, L.mapM g = .ok zeroes →
      ∃ zs : List GPR, L = zs.map Loc.reg ∧ zeroes = zs.map zeroReg ∧ ∀ r ∈ zs, Xl.reserved r = false
  | [], zeroes, h => by
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], rfl, h.symm, by simp⟩
  | l :: L, zeroes, h => by
      rw [List.mapM_cons] at h
      obtain ⟨z, hz, h'⟩ := bind_ok.1 h
      obtain ⟨zs', hzs, h''⟩ := bind_ok.1 h'
      cases h''
      obtain ⟨r, rfl, hr, rfl⟩ := hg l z hz
      obtain ⟨zs, rfl, rfl, hzs'⟩ := zeroes_regs hg hzs
      refine ⟨r :: zs, rfl, rfl, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hr
      · exact hzs' q hq

/-- A fused pair: one step per zeroed register, then the pair. -/
theorem step_fused {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {p q : Op} {pargs cargs : List (XArg Loc)} {defs : List Loc}
    (hx : b.body[fr.pos]? = some (.fused p pargs q defs cargs))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.fused p pargs q defs cargs) = some (regs', fr'', xmms', mem')) :
    ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
  obtain ⟨pb, hpb, qb, hqb, ⟨regs₁, fr₁, mem₁, fl⟩, hrun, he⟩ := hexec
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hm.ctx] at hrun
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  simp only [FnCtx.inst, FnCtx.bind, hpb, hqb, bind, Except.bind, pure, Except.pure] at hinst
  have key : ∃ (pxs qxs : List Arg) (zs : List GPR), (ctxOf S.placed pl).rowArgs pb = .ok pxs ∧ (ctxOf S.placed pl).rowArgs qb = .ok qxs ∧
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
      · intro l z hz
        try simp only [throw, throwThe, MonadExceptOf.throw] at hz
        split at hz
        · simp at hz
        · split at hz
          · simp at hz
          · rename_i r hg
            simp only [Except.ok.injEq] at hz
            cases l with
            | reg r' =>
              obtain ⟨hres, e⟩ := gpr_ok hg
              subst e
              exact ⟨_, rfl, hres, hz.symm⟩
            | _ => simp [gpr, throw, throwThe, MonadExceptOf.throw] at hg
    · simp [throw, throwThe, MonadExceptOf.throw] at hinst
  obtain ⟨pxs, qxs, zs, hpx, hqx, hps, hqs, hzs, hzr, rfl⟩ := key
  have hzsp : GPR.rsp ∉ zs := fun h => by have := hzr _ h; simp [Xl.reserved] at this
  -- Xl's uses are defined
  have huses : ∀ u ∈ (pb ++ qb).flatMap Bound.uses, ∃ v, Xl.read s.regs fr u = some v := by
    have h := hrun
    rw [Xl.execBound_eq] at h
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, vs, hread, -⟩ := h
    exact readAll_some hread
  have hz₁ : ∀ r ∈ zs, (zeroAll m.core zs).readReg r = 0 := fun r hr => by simp [zeroAll_readReg, hr]
  have hz₂ : ∀ r, r ∉ zs → (zeroAll m.core zs).readReg r = m.core.readReg r := fun r hr => by
    simp [zeroAll_readReg, hr]
  obtain ⟨core₁, fl₁, core', hp, hq, hafter, footP, footQ, -, -⟩ :=
    fused_sim hpb hqb hpx hqx hps hqs hzs htop.agree hz₁ hz₂ (zeroAll_memory _ _) hrun
  have hvp : (desc p).vecSem = none := by
    simp only [rowShape, Bool.and_eq_true] at hps; exact Option.isNone_iff_eq_none.1 hps.1.1.1.1.2
  have hvq : (desc q).vecSem = none := by
    simp only [rowShape, Bool.and_eq_true] at hqs; exact Option.isNone_iff_eq_none.1 hqs.1.1.1.1.2
  have hxmmsEq : core'.xmms = m.core.xmms :=
    (Op.exec_xmms_of_vecSem_none hvq hq).trans ((Op.exec_xmms_of_vecSem_none hvp hp).trans (zeroAll_xmms _ _))
  rw [(bindRow_regs hqb).2] at hafter
  have hcz : (zeroAll m.core zs).readReg .rsp = m.core.readReg .rsp := hz₂ _ hzsp
  have hpsafe := footP.safe hm htop hcz fun u hu _ => huses u (by rw [List.flatMap_append]; exact List.mem_append_left _ hu)
  have hqsafe := footQ.safe hm htop hcz fun u hu _ => huses u (by rw [List.flatMap_append]; exact List.mem_append_right _ hu)
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  have hzero := zero_steps (returns := m.returns) (holes := holes) zs (core := m.core) hseg.left
    (by simp [UInt32.size] at hfits ⊢; omega)
  have hfused := hseg.right.safe_fused (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting hpsafe hqsafe hp hq
  rw [List.length_map] at hfused
  have hsteps := hzero.append hfused
  rw [← machine_at hm.running hm.kernel hpc] at hsteps
  refine ⟨_, _, _, hsteps, ?_⟩
  have hb := Match.body hm htop hpos hx (x := .fused p pargs q defs cargs) hafter htop.xmmsSize
    (fun x v hv => by show core'.xmms x = v; rw [hxmmsEq]; exact htop.xmms x v hv)
    (fun y hy => nextHoles_op_sub y hy)
    (fun y hy hc mm hmm => by
      have := footQ.defs y (by rw [(bindRow_regs hqb).2]; exact hy) hc mm hmm
      have hcl := nextHoles_op_clears (holes := holes) this
      rwa [cell_rsp hmm hcz] at hcl)
  rw [machine_next hm.running hm.kernel, offsetOf_succ hcode] at hb
  simpa [Nat.add_assoc] using hb

/-! ## Scratch-XMM 16-byte operations (`vec16`) -/

private theorem amode_eval_agree {c : FnCtx} {regs : Xl.Regs} {fr : Xl.Frame} {mem : Memory}
    {ctx : Word} {core : Core} (ha : Agree c regs fr mem ctx core)
    {am : Amode Loc} {m : MemAddr} {w : Word}
    (hm : amode am = .ok m) (he : Xl.evalAmode regs ctx am = some w) :
    m.eval core = w := by
  rcases am with ⟨base, index, disp⟩
  cases base with
  | none =>
    cases index with
    | none =>
      simp [amode, Amode.toMem, pure, Except.pure] at hm; subst hm
      simp [Xl.evalAmode] at he; subst he
      simp [MemAddr.eval]
    | some p =>
      obtain ⟨x, s⟩ := p
      cases x with
      | reg r =>
        cases hres : Xl.reserved r with
        | true => simp [Xl.evalAmode, hres] at he
        | false =>
          cases hget : regs.get r with
          | none => simp [Xl.evalAmode, hres, hget] at he
          | some val =>
            simp [Xl.evalAmode, hres, hget] at he; subst he
            cases hi : indexReg r with
            | none => simp [amode, Amode.toMem, hres, hi, throw, throwThe, MonadExceptOf.throw] at hm
            | some ir =>
              simp [amode, Amode.toMem, hres, hi, pure, Except.pure] at hm; subst hm
              simp [MemAddr.eval, indexReg_gpr hi, ha.regsRel r hres val hget]
      | _ => simp [Xl.evalAmode] at he
  | some b =>
    cases b with
    | ctx =>
      cases index with
      | none =>
        simp [amode, Amode.toMem, pure, Except.pure] at hm; subst hm
        simp [Xl.evalAmode] at he; subst he
        simp [MemAddr.eval, ha.ctxReg]
      | some p =>
        obtain ⟨x, s⟩ := p
        cases x with
        | reg r =>
          cases hres : Xl.reserved r with
          | true => simp [Xl.evalAmode, hres] at he
          | false =>
            cases hget : regs.get r with
            | none => simp [Xl.evalAmode, hres, hget] at he
            | some val =>
              simp [Xl.evalAmode, hres, hget] at he; subst he
              cases hi : indexReg r with
              | none => simp [amode, Amode.toMem, hres, hi, throw, throwThe, MonadExceptOf.throw] at hm
              | some ir =>
                simp [amode, Amode.toMem, hres, hi, pure, Except.pure] at hm; subst hm
                simp [MemAddr.eval, ha.ctxReg, indexReg_gpr hi, ha.regsRel r hres val hget]
        | _ => simp [Xl.evalAmode] at he
    | r l =>
      cases l with
      | reg rb =>
        cases hrb : Xl.reserved rb with
        | true => simp [Xl.evalAmode, hrb] at he
        | false =>
          cases hgb : regs.get rb with
          | none => simp [Xl.evalAmode, hrb, hgb] at he
          | some vb =>
            cases index with
            | none =>
              simp [Xl.evalAmode, hrb, hgb] at he; subst he
              simp [amode, Amode.toMem, hrb, pure, Except.pure] at hm; subst hm
              simp [MemAddr.eval, ha.regsRel rb hrb vb hgb]
            | some p =>
              obtain ⟨x, s⟩ := p
              cases x with
              | reg rx =>
                cases hrx : Xl.reserved rx with
                | true => simp [Xl.evalAmode, hrb, hgb, hrx] at he
                | false =>
                  cases hgx : regs.get rx with
                  | none => simp [Xl.evalAmode, hrb, hgb, hrx, hgx] at he
                  | some vx =>
                    simp [Xl.evalAmode, hrb, hgb, hrx, hgx] at he; subst he
                    cases hi : indexReg rx with
                    | none => simp [amode, Amode.toMem, hrb, hrx, hi, throw, throwThe, MonadExceptOf.throw] at hm
                    | some ir =>
                      simp [amode, Amode.toMem, hrb, hrx, hi, pure, Except.pure] at hm; subst hm
                      simp [MemAddr.eval, indexReg_gpr hi, ha.regsRel rb hrb vb hgb, ha.regsRel rx hrx vx hgx]
              | _ => simp [Xl.evalAmode, hrb, hgb] at he
      | _ => simp [Xl.evalAmode] at he

private theorem inside_read128? {xm mm : Memory} (h : Inside xm mm) {a : Word} {v : Vec128}
    (hr : xm.read128? a = .ok v) :
    mm.read128? a = .ok v ∧ ∀ i < 16, xm.readable (a + UInt64.ofNat i) = true := by
  simp only [Memory.read128?] at hr ⊢
  split at hr
  · rename_i hall
    have hall' := (rangeAllowed_iff _ _ _).1 hall
    have hmm : Memory.rangeAllowed mm.readable a 16 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => h.readable _ (hall' i hi)
    rw [ite_eq_left hmm]
    simp only [Except.ok.injEq] at hr
    subst hr
    refine ⟨?_, hall'⟩
    congr 1
    simp only [Memory.read128, Memory.read64, Memory.read, w64_bytes]
    have hlo : mm.readLittle a 8 = xm.readLittle a 8 :=
      Memory.readLittle_congr _ _ _ _ fun i hi => h.bytes _ (.inl (hall' i (by omega)))
    have hhi : mm.readLittle (a + 8) 8 = xm.readLittle (a + 8) 8 :=
      Memory.readLittle_congr _ _ _ _ fun i hi => by
        have h1 := hall' (8 + i) (by omega)
        have hadd : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
        rw [hadd]
        exact h.bytes _ (.inl h1)
    rw [hlo, hhi]
  · simp at hr

private theorem inside_write128? {xm mm : Memory} (h : Inside xm mm) {a : Word} {v : Vec128}
    {xm' : Memory} (hw : xm.write128? a v = .ok xm') :
    ∃ mm', mm.write128? a v = .ok mm' ∧ Inside xm' mm' ∧
      xm'.readable = xm.readable ∧ xm'.writable = xm.writable ∧
      mm'.readable = mm.readable ∧ mm'.writable = mm.writable ∧
      (∀ b, xm.writable b = false → mm'.bytes b = mm.bytes b) ∧
      (∀ i < 16, xm.writable (a + UInt64.ofNat i) = true) := by
  simp only [Memory.write128?] at hw ⊢
  split at hw
  · rename_i hall
    have hall' := (rangeAllowed_iff _ _ _).1 hall
    have hmm : Memory.rangeAllowed mm.writable a 16 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => h.writable _ (hall' i hi)
    rw [ite_eq_left hmm]
    simp only [Except.ok.injEq] at hw
    subst hw
    have hall1 : Memory.rangeAllowed xm.writable a 8 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => hall' i (by omega)
    have hmall1 : Memory.rangeAllowed mm.writable a 8 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => h.writable _ (hall' i (by omega))
    have hw1 : xm.write? .w64 a v.lo = .ok (xm.write64 a v.lo) := by
      simp [Memory.write?, Memory.write64, w64_bytes, hall1]
    obtain ⟨mm1, hmm1, hI1, hr1, hw1p, hmr1, hmw1, hB1⟩ := h.write? hw1
    have hw1_eq : mm1 = mm.write64 a v.lo := by
      simp only [Memory.write?, w64_bytes, hmall1, ↓reduceIte, Except.ok.injEq] at hmm1
      exact hmm1.symm
    subst hw1_eq
    have hall2 : Memory.rangeAllowed xm.writable (a + 8) 8 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => by
        have hadd : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
        rw [hadd]; exact hall' (8 + i) (by omega)
    have hmall2 : Memory.rangeAllowed mm.writable (a + 8) 8 = true :=
      (rangeAllowed_iff _ _ _).2 fun i hi => by
        have hadd : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [show (8 : Word) = UInt64.ofNat 8 from rfl, UInt64.add_assoc, ← UInt64.ofNat_add]
        rw [hadd]; exact h.writable _ (hall' (8 + i) (by omega))
    have hw2 : (xm.write64 a v.lo).write? .w64 (a + 8) v.hi =
        .ok ((xm.write64 a v.lo).write64 (a + 8) v.hi) := by
      simp [Memory.write?, Memory.write64, w64_bytes, hall2]
    obtain ⟨mm2, hmm2, hI2, hr2, hw2p, hmr2, hmw2, hB2⟩ := hI1.write? hw2
    have hw2_eq : mm2 = (mm.write64 a v.lo).write64 (a + 8) v.hi := by
      simp only [Memory.write?, Memory.write64, w64_bytes, write_writable, hmall2, ↓reduceIte, Except.ok.injEq] at hmm2
      exact hmm2.symm
    subst hw2_eq
    refine ⟨_, rfl, hI2, hr2.trans hr1, hw2p.trans hw1p, hmr2.trans hmr1, hmw2.trans hmw1, fun b hb => ?_, hall'⟩
    change ((mm.write64 a v.lo).write64 (a + 8) v.hi).bytes b = mm.bytes b
    rw [hB2 b (by rw [hw1p]; exact hb), hB1 b hb]
  · simp at hw

private theorem after_mem_only {c : FnCtx} {regs : Xl.Regs} {fr : Xl.Frame} {mem mem' : Memory}
    {ctx : Word} {core core' : Core} (ha : Agree c regs fr mem ctx core)
    (hregs : ∀ r, core'.readReg r = core.readReg r)
    (hI : Inside mem' core'.memory)
    (hp1 : mem'.readable = mem.readable) (hp2 : mem'.writable = mem.writable)
    (hp3 : core'.memory.readable = core.memory.readable) (hp4 : core'.memory.writable = core.memory.writable)
    (hB : ∀ b, mem.writable b = false → core'.memory.bytes b = core.memory.bytes b) :
    After c [] regs fr mem core regs fr mem' ctx core' := by
  have hrsp : core'.readReg .rsp = core.readReg .rsp := hregs .rsp
  refine ⟨⟨ha.size, fun r hr v hv => (hregs r).trans (ha.regsRel r hr v hv),
    (hregs .r15).trans ha.ctxReg, hI, fun l hl v hv => ?_,
    ha.frame.keep hrsp hp1 hp2 hp3 hp4⟩,
    Xl.Frame.SameCtl.refl _, hrsp, hp1, hp2, hp3, hp4,
    fun r _ => hregs r, fun x hx _ => hB x hx, fun _ _ => rfl⟩
  obtain ⟨m, hm, hm'⟩ := ha.cells l hl v hv
  refine ⟨m, hm, ?_⟩
  rw [cell_rsp hm hrsp, ← hm']
  exact read64_congr fun i hi => hB _ ((ha.frame.cell l m hm).noWrite i hi)

private theorem foot_noMem {c : FnCtx} {o : Op} {xs : List Arg} {mem : Memory} {core : Core}
    (h : Op.reads o xs core = [] ∧ Op.writes o xs core = []) : Foot c o xs mem core [] [] where
  reads _ ha := by rw [h.1] at ha; cases ha
  writes _ ha := by rw [h.2] at ha; cases ha
  defs _ hl := by cases hl

private theorem foot_load16 {c : FnCtx} {r : XMM} {m : MemAddr} {mem : Memory} {core : Core}
    (hread : ∀ i < 16, mem.readable (m.eval core + UInt64.ofNat i) = true) :
    Foot c Op.movdquLoad [.xmm r, .mem m.normalize] mem core [] [] where
  reads acc ha := by
    rw [(Vec16Op.movdquLoad_foot r m core).1] at ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact .inl hread
  writes acc ha := by rw [(Vec16Op.movdquLoad_foot r m core).2] at ha; cases ha
  defs _ hl := by cases hl

private theorem foot_store16 {c : FnCtx} {m : MemAddr} {r : XMM} {mem : Memory} {core : Core}
    (hwrite : ∀ i < 16, mem.writable (m.eval core + UInt64.ofNat i) = true) :
    Foot c Op.movdquStore [.mem m.normalize, .xmm r] mem core [] [] where
  reads acc ha := by rw [(Vec16Op.movdquStore_foot m r core).1] at ha; cases ha
  writes acc ha := by
    rw [(Vec16Op.movdquStore_foot m r core).2] at ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact .inl hwrite
  defs _ hl := by cases hl

private theorem mapM_opt_some {α β : Type} {f : α → Option β} {a : α} {o : Option β}
    (h : (some a).mapM f = some o) : ∃ v, f a = some v ∧ o = some v := by
  cases hf : f a with
  | none => simp [Option.mapM, hf] at h
  | some v => simp [Option.mapM, hf] at h; exact ⟨v, rfl, h.symm⟩

private theorem mapM_except_some {ε α β : Type} {f : α → Except ε β} {a : α} {o : Option β}
    (h : (some a).mapM f = .ok o) : ∃ v, f a = .ok v ∧ o = some v := by
  cases hf : f a with
  | error e => simp [Option.mapM, Functor.map, Except.map, hf] at h
  | ok v => simp [Option.mapM, Functor.map, Except.map, hf] at h; exact ⟨v, rfl, h.symm⟩

/-- A scratch-XMM 16-byte memory operation (`vec16`): 2 or 4 checked SSE2 steps. -/
theorem step_vec16 {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {op : Vec16Op} {dst : Amode Loc} {src1 src2 : Option (Amode Loc)}
    (hx : b.body[fr.pos]? = some (.vec16 op dst src1 src2))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.vec16 op dst src1 src2) = some (regs', fr'', xmms', mem')) :
    ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
    Prod.mk.injEq] at hexec
  obtain ⟨d, hd, os1, hos1, os2, hos2, mem1, heval, rfl, rfl, rfl, rfl⟩ := hexec
  rw [hm.ctx] at hd hos1 hos2
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
  cases hmd : amode dst with
  | error e => simp [hmd] at hinst
  | ok md =>
    cases hms1 : src1.mapM amode with
    | error e => simp [hmd, hms1] at hinst
    | ok ms1 =>
      cases hms2 : src2.mapM amode with
      | error e => simp [hmd, hms1, hms2] at hinst
      | ok ms2 =>
        simp only [hmd, hms1, hms2] at hinst
        cases hrows : op.emitRows md ms1 ms2 with
        | none => simp [hrows, throw, throwThe, MonadExceptOf.throw] at hinst
        | some rows =>
          simp only [hrows, Except.ok.injEq] at hinst
          subst hinst
          have hdEq : md.eval m.core = d := amode_eval_agree htop.agree hmd hd
          obtain ⟨hseg, hfits⟩ := hpos.segment hcode
          have hxmmsSz : ((s.xmms.clear .xmm0).clear .xmm1).size = 16 := by
            rw [Xmms.size_clear, Xmms.size_clear, htop.xmmsSize]
          have hfin : ∀ {k : Nat} {holes' : Holes} {core' : Core},
              SafeSteps Runtime.rejecting S.cs k holes m holes'
                (inFrame core' (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
                  (offsetOf l fr.label fr.pos codes + rows.length) m.returns) →
              (∀ y, holes' y → holes y) →
              (∀ r, core'.readReg r = m.core.readReg r) →
              (∀ x, x ≠ .xmm0 → x ≠ .xmm1 → core'.readXmm x = m.core.readXmm x) →
              Inside mem1 core'.memory →
              mem1.readable = s.mem.readable → mem1.writable = s.mem.writable →
              core'.memory.readable = m.core.memory.readable → core'.memory.writable = m.core.memory.writable →
              (∀ y, s.mem.writable y = false → core'.memory.bytes y = m.core.memory.bytes y) →
              ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
                Match S W { s with mem := mem1, xmms := (s.xmms.clear .xmm0).clear .xmm1,
                                   stack := { fr with pos := fr.pos + 1 } :: below.map (·.1) }
                  m' holes' { fr with pos := fr.pos + 1 } a ret below := by
            intro k holes' core' hsteps hsub hregs hxm hI hp1 hp2 hp3 hp4 hB
            refine ⟨k, holes', _, hsteps, ?_⟩
            have hafter := after_mem_only htop.agree hregs hI hp1 hp2 hp3 hp4 hB
            have hxmAgree : ∀ x v, ((s.xmms.clear .xmm0).clear .xmm1).get x = some v → core'.readXmm x = v := by
              intro x v hv
              rw [Xmms.get_clear _ (by rw [Xmms.size_clear, htop.xmmsSize]),
                Xmms.get_clear _ htop.xmmsSize] at hv
              by_cases h1 : x = .xmm1
              · simp [h1] at hv
              · by_cases h0 : x = .xmm0
                · simp [h0] at hv
                · simp only [h1, h0, ↓reduceIte] at hv
                  rw [hxm x h0 h1]
                  exact htop.xmms x v hv
            have hb := Match.body hm htop hpos hx (x := .vec16 op dst src1 src2) hafter hxmmsSz hxmAgree hsub
              (fun _ hy => by cases hy)
            rw [machine_next hm.running hm.kernel, offsetOf_succ hcode, List.length_map] at hb
            exact hb
          cases op with
          | zero16 =>
            cases src1 with
            | some a1 =>
              obtain ⟨_, _, rfl⟩ := mapM_opt_some hos1; simp [Vec16Op.eval] at heval
            | none =>
              cases src2 with
              | some a2 =>
                obtain ⟨_, _, rfl⟩ := mapM_opt_some hos2; simp [Vec16Op.eval] at heval
              | none =>
                simp only [Option.mapM, pure, Option.some.injEq] at hos1 hos2
                subst hos1 hos2
                simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at hms1 hms2
                subst hms1 hms2
                simp only [Vec16Op.emitRows, Option.some.injEq] at hrows
                subst hrows
                simp only [Vec16Op.eval] at heval
                cases hw : s.mem.write128? d 0 with
                | error _ => simp only [hw] at heval; cases heval
                | ok m' =>
                  simp only [hw, Option.some.injEq] at heval; subst heval
                  obtain ⟨mm', hmm', hI, hp1, hp2, hp3, hp4, hB, hwr⟩ := inside_write128? htop.agree.inside hw
                  have hseg12 : Straight.Segment S.cs (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
                      (offsetOf l fr.label fr.pos codes)
                      ([Instr.op Op.pxorRR [.xmm .xmm0, .xmm .xmm0]] ++
                       [Instr.op Op.movdquStore [.mem md.normalize, .xmm .xmm0]]) := by
                    simpa using hseg
                  have h1safe :=
                    (foot_noMem (Vec16Op.pxor_foot .xmm0 .xmm0 m.core)).safe hm htop rfl (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                  have h1 := hseg12.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h1safe
                    (Vec16Op.exec_pxor_self m.core {})
                  let c1 := m.core.setXmm .xmm0 0
                  have h1keep : nextHoles holes (.op Op.pxorRR [.xmm .xmm0, .xmm .xmm0]) m.core = holes :=
                    (OperationSafe.of_noMemory (returns := m.returns) (Vec16Op.pxor_foot .xmm0 .xmm0 m.core).1
                      (Vec16Op.pxor_foot .xmm0 .xmm0 m.core).2).2
                  rw [h1keep] at h1
                  have h2safe :=
                    (foot_store16 (m := md) (r := .xmm0) (core := c1) (by simpa [c1, Vec16Op.eval_setXmm, hdEq] using hwr)).safe hm htop
                      (show c1.readReg .rsp = m.core.readReg .rsp from rfl)
                      (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                  have h2exec : Op.movdquStore.exec [.mem md.normalize, .xmm .xmm0] c1 {} =
                      .ok ({ c1 with memory := mm' }, {}) :=
                    Vec16Op.exec_movdquStore md .xmm0 c1 {}
                      (by
                        change m.core.memory.write128? (md.eval c1) (c1.readXmm .xmm0) = .ok mm'
                        simpa [c1, Vec16Op.eval_setXmm, Vec16Op.readXmm_setXmm, hdEq] using hmm')
                  have h2 := hseg12.right.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h2safe h2exec
                  have hsteps := h1.append h2
                  rw [← machine_at hm.running hm.kernel hpc] at hsteps
                  exact hfin (core' := { c1 with memory := mm' }) (by simpa [Nat.add_assoc] using hsteps)
                    (fun y hy => nextHoles_op_sub y hy) (fun _ => rfl)
                    (fun x h0 _ => by show c1.readXmm x = m.core.readXmm x; simp [c1, Vec16Op.readXmm_setXmm, h0])
                    hI hp1 hp2 hp3 hp4 hB
          | copy16 =>
            cases src1 with
            | none =>
              simp only [Option.mapM, pure, Option.some.injEq] at hos1; subst hos1
              simp [Vec16Op.eval] at heval
            | some a1 =>
              cases src2 with
              | some a2 =>
                obtain ⟨_, _, rfl⟩ := mapM_opt_some hos2; simp [Vec16Op.eval] at heval
              | none =>
                obtain ⟨s1, hs1, rfl⟩ := mapM_opt_some hos1
                simp only [Option.mapM, pure, Option.some.injEq] at hos2
                subst hos2
                obtain ⟨m1, hm1, rfl⟩ := mapM_except_some hms1
                simp only [Option.mapM, pure, Except.pure, Except.ok.injEq] at hms2
                subst hms2
                simp only [Vec16Op.emitRows, Option.some.injEq] at hrows; subst hrows
                simp only [Vec16Op.eval] at heval
                cases hr1 : s.mem.read128? s1 with
                | error _ => simp only [hr1] at heval; cases heval
                | ok v1 =>
                  simp only [hr1] at heval
                  cases hw : s.mem.write128? d v1 with
                  | error _ => simp only [hw] at heval; cases heval
                  | ok m' =>
                    simp only [hw, Option.some.injEq] at heval; subst heval
                    have hs1Eq : m1.eval m.core = s1 := amode_eval_agree htop.agree hm1 hs1
                    obtain ⟨hmr1, hrd1⟩ := inside_read128? htop.agree.inside hr1
                    obtain ⟨mm', hmm', hI, hp1, hp2, hp3, hp4, hB, hwr⟩ := inside_write128? htop.agree.inside hw
                    have hseg12 : Straight.Segment S.cs (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
                        (offsetOf l fr.label fr.pos codes)
                        ([Instr.op Op.movdquLoad [.xmm .xmm0, .mem m1.normalize]] ++
                         [Instr.op Op.movdquStore [.mem md.normalize, .xmm .xmm0]]) := by
                      simpa using hseg
                    have h1safe :=
                      (foot_load16 (r := .xmm0) (m := m1) (by simpa [hs1Eq] using hrd1)).safe hm htop rfl (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                    have h1 := hseg12.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h1safe
                      (Vec16Op.exec_movdquLoad .xmm0 m1 m.core {} (by simpa [hs1Eq] using hmr1))
                    let c1 := m.core.setXmm .xmm0 v1
                    have h1keep : nextHoles holes (.op Op.movdquLoad [.xmm .xmm0, .mem m1.normalize]) m.core = holes := by
                      funext x; simp [nextHoles, operationWrites, clearAccesses, (Vec16Op.movdquLoad_foot .xmm0 m1 m.core).2]
                    rw [h1keep] at h1
                    have h2safe :=
                      (foot_store16 (m := md) (r := .xmm0) (core := c1) (by simpa [c1, Vec16Op.eval_setXmm, hdEq] using hwr)).safe hm htop
                        (show c1.readReg .rsp = m.core.readReg .rsp from rfl)
                        (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                    have h2exec : Op.movdquStore.exec [.mem md.normalize, .xmm .xmm0] c1 {} =
                        .ok ({ c1 with memory := mm' }, {}) :=
                      Vec16Op.exec_movdquStore md .xmm0 c1 {}
                        (by
                          change m.core.memory.write128? (md.eval c1) (c1.readXmm .xmm0) = .ok mm'
                          simpa [c1, Vec16Op.eval_setXmm, Vec16Op.readXmm_setXmm, hdEq] using hmm')
                    have h2 := hseg12.right.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h2safe h2exec
                    have hsteps := h1.append h2
                    rw [← machine_at hm.running hm.kernel hpc] at hsteps
                    exact hfin (core' := { c1 with memory := mm' }) (by simpa [Nat.add_assoc] using hsteps)
                      (fun y hy => nextHoles_op_sub y hy) (fun _ => rfl)
                      (fun x h0 _ => by show c1.readXmm x = m.core.readXmm x; simp [c1, Vec16Op.readXmm_setXmm, h0])
                      hI hp1 hp2 hp3 hp4 hB
          | xor16 | and16 | or16 | add8x16 | add32x4 =>
            have hbin : ∀ (bop : Vec16Op),
                (bop = .xor16 ∨ bop = .and16 ∨ bop = .or16 ∨ bop = .add8x16 ∨ bop = .add32x4) →
                bop.emitRows md ms1 ms2 = some rows →
                bop.eval s.mem d os1 os2 = some mem1 →
                b.body[fr.pos]? = some (.vec16 bop dst src1 src2) →
                (∀ {k : Nat} {holes' : Holes} {core' : Core},
                  SafeSteps Runtime.rejecting S.cs k holes m holes'
                    (inFrame core' (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
                      (offsetOf l fr.label fr.pos codes + rows.length) m.returns) →
                  (∀ y, holes' y → holes y) →
                  (∀ r, core'.readReg r = m.core.readReg r) →
                  (∀ x, x ≠ .xmm0 → x ≠ .xmm1 → core'.readXmm x = m.core.readXmm x) →
                  Inside mem1 core'.memory →
                  mem1.readable = s.mem.readable → mem1.writable = s.mem.writable →
                  core'.memory.readable = m.core.memory.readable → core'.memory.writable = m.core.memory.writable →
                  (∀ y, s.mem.writable y = false → core'.memory.bytes y = m.core.memory.bytes y) →
                  ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
                    Match S W { s with mem := mem1, xmms := (s.xmms.clear .xmm0).clear .xmm1,
                                       stack := { fr with pos := fr.pos + 1 } :: below.map (·.1) }
                      m' holes' { fr with pos := fr.pos + 1 } a ret below) →
                ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
                  Match S W { s with mem := mem1, xmms := (s.xmms.clear .xmm0).clear .xmm1,
                                     stack := { fr with pos := fr.pos + 1 } :: below.map (·.1) }
                    m' holes' { fr with pos := fr.pos + 1 } a ret below := by
              intro bop hb hrows' heval' hx' hfin'
              cases src1 with
              | none =>
                simp only [Option.mapM, pure, Option.some.injEq] at hos1; subst hos1
                rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [Vec16Op.eval] at heval'
              | some a1 =>
                cases src2 with
                | none =>
                  simp only [Option.mapM, pure, Option.some.injEq] at hos2; subst hos2
                  rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp [Vec16Op.eval] at heval'
                | some a2 =>
                  obtain ⟨s1, hs1, rfl⟩ := mapM_opt_some hos1
                  obtain ⟨s2, hs2, rfl⟩ := mapM_opt_some hos2
                  obtain ⟨m1, hm1, rfl⟩ := mapM_except_some hms1
                  obtain ⟨m2, hm2, rfl⟩ := mapM_except_some hms2
                  have hrowsEq : rows =
                      [(Op.movdquLoad, [.xmm .xmm0, .mem m1.normalize]),
                       (Op.movdquLoad, [.xmm .xmm1, .mem m2.normalize]),
                       (bop.binRow, [.xmm .xmm0, .xmm .xmm1]),
                       (Op.movdquStore, [.mem md.normalize, .xmm .xmm0])] := by
                    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
                      simpa [Vec16Op.emitRows] using hrows'.symm
                  subst hrowsEq
                  have hevalEq : (match s.mem.read128? s1, s.mem.read128? s2 with
                      | .ok v1, .ok v2 => match s.mem.write128? d (bop.applyBin v1 v2) with | .ok m' => some m' | .error _ => none
                      | _, _ => none) = some mem1 := by
                    rcases hb with rfl | rfl | rfl | rfl | rfl <;> exact heval'
                  cases hr1 : s.mem.read128? s1 with
                  | error _ => simp only [hr1] at hevalEq; cases hevalEq
                  | ok v1 =>
                    cases hr2 : s.mem.read128? s2 with
                    | error _ => simp only [hr1, hr2] at hevalEq; cases hevalEq
                    | ok v2 =>
                      simp only [hr1, hr2] at hevalEq
                      cases hw : s.mem.write128? d (bop.applyBin v1 v2) with
                      | error _ => simp only [hw] at hevalEq; cases hevalEq
                      | ok m' =>
                        simp only [hw, Option.some.injEq] at hevalEq; subst hevalEq
                        have hs1Eq : m1.eval m.core = s1 := amode_eval_agree htop.agree hm1 hs1
                        have hs2Eq : m2.eval m.core = s2 := amode_eval_agree htop.agree hm2 hs2
                        obtain ⟨hmr1, hrd1⟩ := inside_read128? htop.agree.inside hr1
                        obtain ⟨hmr2, hrd2⟩ := inside_read128? htop.agree.inside hr2
                        obtain ⟨mm', hmm', hI, hp1, hp2, hp3, hp4, hB, hwr⟩ := inside_write128? htop.agree.inside hw
                        have hseg1 : Straight.Segment S.cs (UInt32.ofNat ((ctxOf S.placed pl).labelBase + fr.label))
                            (offsetOf l fr.label fr.pos codes)
                            ([Instr.op Op.movdquLoad [.xmm .xmm0, .mem m1.normalize]] ++
                             ([Instr.op Op.movdquLoad [.xmm .xmm1, .mem m2.normalize]] ++
                              ([Instr.op bop.binRow [.xmm .xmm0, .xmm .xmm1]] ++
                               [Instr.op Op.movdquStore [.mem md.normalize, .xmm .xmm0]]))) := by
                          simpa using hseg
                        have h1safe :=
                          (foot_load16 (r := .xmm0) (m := m1) (by simpa [hs1Eq] using hrd1)).safe hm htop rfl (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                        have h1 := hseg1.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h1safe
                          (Vec16Op.exec_movdquLoad .xmm0 m1 m.core {} (by simpa [hs1Eq] using hmr1))
                        let c1 := m.core.setXmm .xmm0 v1
                        have h1keep : nextHoles holes (.op Op.movdquLoad [.xmm .xmm0, .mem m1.normalize]) m.core = holes := by
                          funext x; simp [nextHoles, operationWrites, clearAccesses, (Vec16Op.movdquLoad_foot .xmm0 m1 m.core).2]
                        rw [h1keep] at h1
                        have h2safe :=
                          (foot_load16 (r := .xmm1) (m := m2) (core := c1) (by simpa [c1, Vec16Op.eval_setXmm, hs2Eq] using hrd2)).safe hm htop
                            (show c1.readReg .rsp = m.core.readReg .rsp from rfl)
                            (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                        have h2 := hseg1.right.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting h2safe
                          (Vec16Op.exec_movdquLoad .xmm1 m2 c1 {}
                            (by
                              change m.core.memory.read128? (m2.eval c1) = .ok v2
                              simpa [c1, Vec16Op.eval_setXmm, hs2Eq] using hmr2))
                        let c2 := c1.setXmm .xmm1 v2
                        have h2keep : nextHoles holes (.op Op.movdquLoad [.xmm .xmm1, .mem m2.normalize]) c1 = holes := by
                          funext x; simp [nextHoles, operationWrites, clearAccesses, (Vec16Op.movdquLoad_foot .xmm1 m2 c1).2]
                        rw [h2keep] at h2
                        have h3safe :=
                          (foot_noMem (Vec16Op.binRow_foot bop .xmm0 .xmm1 c2)).safe hm htop
                            (show c2.readReg .rsp = m.core.readReg .rsp from rfl)
                            (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                        have h3exec := Vec16Op.exec_binRow bop hb c2 {}
                        have h3 := hseg1.right.right.left.safe_op (by simp [UInt32.size] at hfits ⊢; omega)
                          Runtime.rejecting h3safe h3exec
                        let c3 := c2.setXmm .xmm0 (bop.applyBin (c2.readXmm .xmm0) (c2.readXmm .xmm1))
                        have h3keep : nextHoles holes (.op bop.binRow [.xmm .xmm0, .xmm .xmm1]) c2 = holes :=
                          (OperationSafe.of_noMemory (returns := m.returns) (Vec16Op.binRow_foot bop .xmm0 .xmm1 c2).1
                            (Vec16Op.binRow_foot bop .xmm0 .xmm1 c2).2).2
                        rw [h3keep] at h3
                        have h4safe :=
                          (foot_store16 (m := md) (r := .xmm0) (core := c3) (by simpa [c3, c2, c1, Vec16Op.eval_setXmm, hdEq] using hwr)).safe
                            hm htop (show c3.readReg .rsp = m.core.readReg .rsp from rfl)
                            (fun _ (h : _ ∈ ([] : List Loc)) _ => by cases h)
                        have h4exec : Op.movdquStore.exec [.mem md.normalize, .xmm .xmm0] c3 {} =
                            .ok ({ c3 with memory := mm' }, {}) :=
                          Vec16Op.exec_movdquStore md .xmm0 c3 {}
                            (by
                              change m.core.memory.write128? (md.eval c3) (c3.readXmm .xmm0) = .ok mm'
                              simpa [c3, c2, c1, Vec16Op.eval_setXmm, Vec16Op.readXmm_setXmm, hdEq] using hmm')
                        have h4 := hseg1.right.right.right.safe_op (by simp [UInt32.size] at hfits ⊢; omega)
                          Runtime.rejecting h4safe h4exec
                        have hsteps := ((h1.append h2).append h3).append h4
                        rw [← machine_at hm.running hm.kernel hpc] at hsteps
                        exact hfin' (core' := { c3 with memory := mm' }) (by simpa [Nat.add_assoc] using hsteps)
                          (fun y hy => nextHoles_op_sub y hy) (fun _ => rfl)
                          (fun x h0 h1 => by
                            show c3.readXmm x = m.core.readXmm x
                            simp [c3, c2, c1, Vec16Op.readXmm_setXmm, h0, h1])
                          hI hp1 hp2 hp3 hp4 hB
            exact hbin _ (by simp) hrows heval hx hfin

/-! ## Register-resident 128-bit XMM operations (`vec`) -/

private theorem xmms_agree_set {xmms : X86.Xmms} {core : Core}
    (hsz : xmms.size = 16) (ha : ∀ x v, xmms.get x = some v → core.readXmm x = v)
    (d : XMM) (w : Vec128) :
    (xmms.set d (some w)).size = 16 ∧
      ∀ x v, (xmms.set d (some w)).get x = some v → (core.setXmm d w).readXmm x = v := by
  refine ⟨by rw [Xmms.size_set, hsz], fun x v hv => ?_⟩
  rw [Xmms.get_set xmms hsz d x (some w)] at hv
  rw [Vec16Op.readXmm_setXmm]
  by_cases h : x = d
  · subst h; simp at hv ⊢; exact hv
  · simp [h] at hv ⊢; exact ha x v hv

private theorem after_setXmm {c : FnCtx} {regs : Xl.Regs} {fr : Xl.Frame} {mem : Memory}
    {ctx : Word} {core : Core} (ha : Agree c regs fr mem ctx core) (d : XMM) (w : Vec128) :
    After c [] regs fr mem core regs fr mem ctx (core.setXmm d w) :=
  after_mem_only ha (fun _ => rfl) ha.inside rfl rfl rfl rfl (fun _ _ => rfl)

/-- A register-resident 128-bit XMM instruction (`vec`): one checked step. -/
theorem step_vec {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {vi : VecInst Loc} (hx : b.body[fr.pos]? = some (.vec vi))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.vec vi) = some (regs', fr'', xmms', mem')) :
    ∃ holes' m', SafeSteps Runtime.rejecting S.cs 1 holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  cases vi with
  | vload128 d src =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexec
    obtain ⟨addr, haddr, hread⟩ := hexec
    rw [hm.ctx] at haddr
    cases hr : s.mem.read128? addr with
    | error _ => rw [hr] at hread; cases hread
    | ok v =>
      rw [hr] at hread
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hread
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hread
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hms : amode src with
      | error _ => simp [hms] at hinst
      | ok ms =>
        simp only [hms, Except.ok.injEq] at hinst; subst hinst
        have haEq : ms.eval m.core = addr := amode_eval_agree htop.agree hms haddr
        obtain ⟨hmr, hrd⟩ := inside_read128? htop.agree.inside hr
        have hex := Vec16Op.exec_movdquLoad d ms m.core {} (by simpa [haEq] using hmr)
        have hfoot := foot_load16 (c := ctxOf S.placed pl) (r := d) (m := ms) (core := m.core) (by simpa [haEq] using hrd)
        obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d v
        exact step_row hm htop hpos hpc hx (x := .vec (.vload128 d src)) hcode hex hfoot
          (fun _ h _ => by cases h) (fun _ h _ => by cases h)
          (after_setXmm htop.agree d v) hsz' hxm'
  | vstore128 dst sr =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexec
    obtain ⟨addr, haddr, v, hv, hwrite⟩ := hexec
    rw [hm.ctx] at haddr
    cases hw : s.mem.write128? addr v with
    | error _ => rw [hw] at hwrite; cases hwrite
    | ok m' =>
      rw [hw] at hwrite
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at hwrite
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hwrite
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hmd : amode dst with
      | error _ => simp [hmd] at hinst
      | ok md =>
        simp only [hmd, Except.ok.injEq] at hinst; subst hinst
        have haEq : md.eval m.core = addr := amode_eval_agree htop.agree hmd haddr
        have hvEq : m.core.readXmm sr = v := htop.xmms sr v hv
        obtain ⟨mm', hmm', hI, hp1, hp2, hp3, hp4, hB, hwr⟩ := inside_write128? htop.agree.inside hw
        have hex := Vec16Op.exec_movdquStore md sr m.core {} (by simpa [haEq, hvEq] using hmm')
        have hfoot := foot_store16 (c := ctxOf S.placed pl) (m := md) (r := sr) (core := m.core) (by simpa [haEq] using hwr)
        have hafter := after_mem_only htop.agree (core' := { m.core with memory := mm' }) (fun _ => rfl) hI hp1 hp2 hp3 hp4 hB
        exact step_row hm htop hpos hpc hx (x := .vec (.vstore128 dst sr)) hcode hex hfoot
          (fun _ h _ => by cases h) (fun _ h _ => by cases h) hafter htop.xmmsSize htop.xmms
  | vmov d sr =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨v, hv, rfl, rfl, rfl, rfl⟩ := hexec
    simp only [FnCtx.inst, pure, Except.pure, Except.ok.injEq] at hinst; subst hinst
    have hvEq : m.core.readXmm sr = v := htop.xmms sr v hv
    have hex := VecReg.exec_vmov d sr m.core {}; rw [hvEq] at hex
    obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d v
    exact step_row hm htop hpos hpc hx (x := .vec (.vmov d sr)) hcode hex
      (foot_noMem (VecReg.vmov_foot d sr m.core))
      (fun _ h _ => by cases h) (fun _ h _ => by cases h)
      (after_setXmm htop.agree d v) hsz' hxm'
  | vzero d =>
    simp only [Xl.execInst, Xl.execVecInst, pure, Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hexec
    simp only [FnCtx.inst, pure, Except.pure, Except.ok.injEq] at hinst; subst hinst
    obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d 0
    exact step_row hm htop hpos hpc hx (x := .vec (.vzero d)) hcode (VecReg.exec_vzero d m.core {})
      (foot_noMem (Vec16Op.pxor_foot d d m.core))
      (fun _ h _ => by cases h) (fun _ h _ => by cases h)
      (after_setXmm htop.agree d 0) hsz' hxm'
  | vbin op d sr =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl, rfl⟩ := hexec
    simp only [FnCtx.inst, pure, Except.pure, Except.ok.injEq] at hinst; subst hinst
    have hex := VecReg.exec_vbin op d sr m.core {}
    rw [htop.xmms d v1 hv1, htop.xmms sr v2 hv2] at hex
    obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d (op.apply v1 v2)
    exact step_row hm htop hpos hpc hx (x := .vec (.vbin op d sr)) hcode hex
      (foot_noMem (VecReg.vbin_foot op d sr m.core))
      (fun _ h _ => by cases h) (fun _ h _ => by cases h)
      (after_setXmm htop.agree d (op.apply v1 v2)) hsz' hxm'
  | vshift op d imm =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨v, hv, rfl, rfl, rfl, rfl⟩ := hexec
    simp only [FnCtx.inst, pure, Except.pure, Except.ok.injEq] at hinst; subst hinst
    have hex := VecReg.exec_vshift op d imm m.core {}
    rw [htop.xmms d v hv] at hex
    obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d (op.apply v imm)
    exact step_row hm htop hpos hpc hx (x := .vec (.vshift op d imm)) hcode hex
      (foot_noMem (VecReg.vshift_foot op d imm m.core))
      (fun _ h _ => by cases h) (fun _ h _ => by cases h)
      (after_setXmm htop.agree d (op.apply v imm)) hsz' hxm'
  | vpshufd d sr imm =>
    simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
      Option.some.injEq, Prod.mk.injEq] at hexec
    obtain ⟨v, hv, rfl, rfl, rfl, rfl⟩ := hexec
    simp only [FnCtx.inst, pure, Except.pure, Except.ok.injEq] at hinst; subst hinst
    have hex := VecReg.exec_vpshufd d sr imm m.core {}
    rw [htop.xmms sr v hv] at hex
    obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d (Table.vecShuf32 v (signExtend8 imm))
    exact step_row hm htop hpos hpc hx (x := .vec (.vpshufd d sr imm)) hcode hex
      (foot_noMem (VecReg.vpshufd_foot d sr imm m.core))
      (fun _ h _ => by cases h) (fun _ h _ => by cases h)
      (after_setXmm htop.agree d (Table.vecShuf32 v (signExtend8 imm))) hsz' hxm'
  | vmovdFromGpr d src =>
    cases src with
    | reg r =>
      simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨_, hguard, w, hw, rfl, rfl, rfl, rfl⟩ := hexec
      have hres : Xl.reserved r = false := by
        cases hr : Xl.reserved r <;> simp [hr, guard, failure] at hguard; rfl
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hg : gpr (.reg r) with
      | error _ => simp [hg] at hinst
      | ok r' =>
        rw [hg] at hinst; simp only [Except.ok.injEq] at hinst; subst hinst
        obtain ⟨-, e⟩ := gpr_ok hg; subst r'
        have hwEq : m.core.readReg r = w := htop.agree.regsRel r hres w hw
        have hex := VecReg.exec_vmovdFromGpr d r m.core {}; rw [hwEq] at hex
        obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d (BitVec.ofNat 128 (w &&& 0xffffffff).toNat)
        exact step_row hm htop hpos hpc hx (x := .vec (.vmovdFromGpr d (.reg r))) hcode hex
          (foot_noMem (VecReg.vmovdFromGpr_foot d r m.core))
          (fun _ h _ => by cases h) (fun _ h _ => by cases h)
          (after_setXmm htop.agree d _) hsz' hxm'
    | _ => simp [Xl.execInst, Xl.execVecInst] at hexec
  | vmovdToGpr dst sr =>
    cases dst with
    | reg r =>
      simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨_, hguard, v, hv, rfl, rfl, rfl, rfl⟩ := hexec
      have hres : Xl.reserved r = false := by
        cases hr : Xl.reserved r <;> simp [hr, guard, failure] at hguard; rfl
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hg : gpr (.reg r) with
      | error _ => simp [hg] at hinst
      | ok r' =>
        rw [hg] at hinst; simp only [Except.ok.injEq] at hinst; subst hinst
        obtain ⟨-, e⟩ := gpr_ok hg; subst r'
        have hex := VecReg.exec_vmovdToGpr r sr m.core {}
        rw [htop.xmms sr v hv] at hex
        let w := Width.w32.truncate (UInt64.ofNat (Table.vecLane32 v 0).toNat)
        have hwr : Xl.write s.regs fr (.reg r) w = some (s.regs.set r (some w), fr) := by simp [Xl.write, hres]
        exact step_row hm htop hpos hpc hx (x := .vec (.vmovdToGpr (.reg r) sr)) hcode hex
          (foot_noMem (VecReg.vmovdToGpr_foot r sr m.core))
          (fun _ h _ => by cases h)
          (fun y hy hc => by simp only [Inst.defs, VecInst.defs, List.mem_singleton] at hy; subst hy; simp [Loc.isCell] at hc)
          (after_reg htop.agree hwr) htop.xmmsSize htop.xmms
    | _ => simp [Xl.execInst, Xl.execVecInst] at hexec
  | vmovqFromGpr d src =>
    cases src with
    | reg r =>
      simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨_, hguard, w, hw, rfl, rfl, rfl, rfl⟩ := hexec
      have hres : Xl.reserved r = false := by
        cases hr : Xl.reserved r <;> simp [hr, guard, failure] at hguard; rfl
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hg : gpr (.reg r) with
      | error _ => simp [hg] at hinst
      | ok r' =>
        rw [hg] at hinst; simp only [Except.ok.injEq] at hinst; subst hinst
        obtain ⟨-, e⟩ := gpr_ok hg; subst r'
        have hwEq : m.core.readReg r = w := htop.agree.regsRel r hres w hw
        have hex := VecReg.exec_vmovqFromGpr d r m.core {}; rw [hwEq] at hex
        obtain ⟨hsz', hxm'⟩ := xmms_agree_set htop.xmmsSize htop.xmms d (Vec128.ofWords w 0)
        exact step_row hm htop hpos hpc hx (x := .vec (.vmovqFromGpr d (.reg r))) hcode hex
          (foot_noMem (VecReg.vmovqFromGpr_foot d r m.core))
          (fun _ h _ => by cases h) (fun _ h _ => by cases h)
          (after_setXmm htop.agree d _) hsz' hxm'
    | _ => simp [Xl.execInst, Xl.execVecInst] at hexec
  | vmovqToGpr dst sr =>
    cases dst with
    | reg r =>
      simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨_, hguard, v, hv, rfl, rfl, rfl, rfl⟩ := hexec
      have hres : Xl.reserved r = false := by
        cases hr : Xl.reserved r <;> simp [hr, guard, failure] at hguard; rfl
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hg : gpr (.reg r) with
      | error _ => simp [hg] at hinst
      | ok r' =>
        rw [hg] at hinst; simp only [Except.ok.injEq] at hinst; subst hinst
        obtain ⟨-, e⟩ := gpr_ok hg; subst r'
        have hex := VecReg.exec_vmovqToGpr r sr m.core {}
        rw [htop.xmms sr v hv] at hex
        have hwr : Xl.write s.regs fr (.reg r) v.lo = some (s.regs.set r (some v.lo), fr) := by simp [Xl.write, hres]
        exact step_row hm htop hpos hpc hx (x := .vec (.vmovqToGpr (.reg r) sr)) hcode hex
          (foot_noMem (VecReg.vmovqToGpr_foot r sr m.core))
          (fun _ h _ => by cases h)
          (fun y hy hc => by simp only [Inst.defs, VecInst.defs, List.mem_singleton] at hy; subst hy; simp [Loc.isCell] at hc)
          (after_reg htop.agree hwr) htop.xmmsSize htop.xmms
    | _ => simp [Xl.execInst, Xl.execVecInst] at hexec
  | vpmovmskb dst sr =>
    cases dst with
    | reg r =>
      simp only [Xl.execInst, Xl.execVecInst, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at hexec
      obtain ⟨_, hguard, v, hv, rfl, rfl, rfl, rfl⟩ := hexec
      have hres : Xl.reserved r = false := by
        cases hr : Xl.reserved r <;> simp [hr, guard, failure] at hguard; rfl
      simp only [FnCtx.inst, bind, Except.bind, pure, Except.pure] at hinst
      cases hg : gpr (.reg r) with
      | error _ => simp [hg] at hinst
      | ok r' =>
        rw [hg] at hinst; simp only [Except.ok.injEq] at hinst; subst hinst
        obtain ⟨-, e⟩ := gpr_ok hg; subst r'
        have hex := VecReg.exec_vpmovmskb r sr m.core {}
        rw [htop.xmms sr v hv] at hex
        let w := Width.w32.truncate (Table.vecMovMask8 v)
        have hwr : Xl.write s.regs fr (.reg r) w = some (s.regs.set r (some w), fr) := by simp [Xl.write, hres]
        exact step_row hm htop hpos hpc hx (x := .vec (.vpmovmskb (.reg r) sr)) hcode hex
          (foot_noMem (VecReg.vpmovmskb_foot r sr m.core))
          (fun _ h _ => by cases h)
          (fun y hy hc => by simp only [Inst.defs, VecInst.defs, List.mem_singleton] at hy; subst hy; simp [Loc.isCell] at hc)
          (after_reg htop.agree hwr) htop.xmmsSize htop.xmms
    | _ => simp [Xl.execInst, Xl.execVecInst] at hexec

end IxCC.Xv.Stacking.Proof
