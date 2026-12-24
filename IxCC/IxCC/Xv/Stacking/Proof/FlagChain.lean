import IxCC.Xv.Stacking.Proof.StepBody
import IxCC.Xv.Stacking.Proof.InstXl
import IxCC.Xv.Validate.Proof.Seq

/-!
# A flag chain, stacked

The stacked code of an Xl chain (`FnCtx.chainCode`) is the zeroing of the
last row's narrow destinations, then one typed `.chain` of the rows. Its
operands are registers (`FnCtx.chainRowFits`), so Xl's row core and the
machine run the same rows on the same registers: they agree on every register
a remaining row reads, on the narrow destinations and on every register an
earlier row wrote (`chain_rows_rel`, by `part_rel` row by row). `chain_sim`
re-establishes `After` for the chain, and `step_chain` takes its checked
steps (`zero_steps`, then `Straight.Segment.safe_chain`, which leaves the
holes unchanged).
-/

namespace IxCC.Xv.Stacking.Proof

open IxCC.X86 IxCC.X86.Stream
open IxCC.Xv.Xl (placeL xlLocs xlNamed xlCells xlFree xlTable)
open IxCC.Xv.Validate (Wide rowWrites implicitWrites)

/-! ## The emitted rows -/

theorem chainRowFits_facts {o : Op} {bs : List (Bound Loc)} {xs : List Arg} {last : Bool}
    (h : FnCtx.chainRowFits o bs xs last = true) :
    rowShape o bs xs last = true ∧ (∀ b ∈ bs, ∀ l ∈ b.uses ++ b.defs, l.isCell = false) := by
  simp only [FnCtx.chainRowFits, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, fun b hb l hl => h.2 b hb l hl⟩

theorem chainRows_cons {c : FnCtx} {o : Op} {bs : List (Bound Loc)} {rest : List (Op × List (Bound Loc))}
    {rows : List (Op × List Arg)} (h : c.chainRows ((o, bs) :: rest) = .ok rows) :
    ∃ xs rows', c.rowArgs bs = .ok xs ∧ FnCtx.chainRowFits o bs xs rest.isEmpty = true ∧
      c.chainRows rest = .ok rows' ∧ rows = (o, xs) :: rows' := by
  simp only [FnCtx.chainRows] at h
  cases hx : c.rowArgs bs with
  | error e => simp [hx, bind, Except.bind] at h
  | ok xs =>
    cases hf : FnCtx.chainRowFits o bs xs rest.isEmpty with
    | false => simp [hx, hf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      cases hr : c.chainRows rest with
      | error e => simp [hx, hf, hr, bind, Except.bind, pure, Except.pure] at h
      | ok rows' =>
        simp [hx, hf, hr, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact ⟨xs, rows', rfl, hf, rfl, rfl⟩

/-- No row of a chain but the last has a narrow destination. -/
theorem chainRows_narrow {c : FnCtx} :
    ∀ {bss : List (Op × List (Bound Loc))} {rows : List (Op × List Arg)},
      c.chainRows bss = .ok rows → ∀ q ∈ bss.dropLast, ∀ b ∈ q.2, b.narrowOutput = false
  | [], _, _ => by simp
  | (o, bs) :: rest, rows, h => by
      obtain ⟨xs, rows', -, hf, hr, -⟩ := chainRows_cons h
      cases rest with
      | nil => simp
      | cons p rest' =>
        intro q hq b hb
        rw [List.dropLast_cons_cons] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · have hs := (chainRowFits_facts hf).1
          simp only [rowShape, List.isEmpty_cons, Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true,
            false_or, Bool.not_eq_true', List.any_eq_false] at hs
          have := hs.2 b hb
          simpa using this
        · exact chainRows_narrow hr q hq b hb

/-- A chain's operands are registers. -/
theorem chainRows_nocell {c : FnCtx} :
    ∀ {bss : List (Op × List (Bound Loc))} {rows : List (Op × List Arg)},
      c.chainRows bss = .ok rows → ∀ b ∈ bss.flatMap Prod.snd, ∀ l ∈ b.uses ++ b.defs, l.isCell = false
  | [], _, _ => by simp
  | (o, bs) :: rest, rows, h => by
      obtain ⟨xs, rows', -, hf, hr, -⟩ := chainRows_cons h
      intro b hb
      simp only [List.flatMap_cons, List.mem_append] at hb
      rcases hb with hb | hb
      · exact (chainRowFits_facts hf).2 b hb
      · exact chainRows_nocell hr b hb

theorem chainCode_ok {c : FnCtx} {bss : List (Op × List (Bound Loc))} {code : List Instr}
    (h : c.chainCode bss = .ok code) :
    ∃ (first : Op × List Arg) (rest : List (Op × List Arg)) (zs : List GPR), c.chainRows bss = .ok (first :: rest) ∧
      distinctLocs ((bss.flatMap Prod.snd).flatMap Bound.defs) = true ∧
      (((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs = zs.map Loc.reg ∧
      (∀ r ∈ zs, Xl.reserved r = false) ∧ code = zs.map zeroReg ++ [.chain first rest] := by
  unfold FnCtx.chainCode at h
  cases hr : c.chainRows bss with
  | error e => simp [hr, bind, Except.bind] at h
  | ok rows =>
    cases hd : distinctLocs ((bss.flatMap Prod.snd).flatMap Bound.defs) with
    | false => simp [hr, hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | true =>
      cases hz : FnCtx.chainZeroes ((bss.flatMap Prod.snd).flatMap Bound.uses)
          ((((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs) with
      | error e => simp [hr, hd, hz, bind, Except.bind, pure, Except.pure] at h
      | ok zeroes =>
        cases rows with
        | nil => simp [hr, hd, hz, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
        | cons first rest =>
          simp [hr, hd, hz, bind, Except.bind, pure, Except.pure] at h
          unfold FnCtx.chainZeroes at hz
          have hz' := zeroes_regs ?_ hz
          · obtain ⟨zs, hzs, rfl, hzr⟩ := hz'
            refine ⟨first, rest, zs, rfl, rfl, hzs, hzr, ?_⟩
            first | exact h.symm | exact h
          · intro l z hz
            try simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hz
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

/-! ## The rows, Xl's and the machine's -/

/-- A chain's rows, part by part: Xl's run on its row core and the machine's
run on the stacked core, from cores that agree on what the rows read, end
agreeing on every register the rows define; each side keeps the registers no
row defines, and the machine's non-writable bytes are kept. -/
theorem chain_rows_rel {c : FnCtx} {LB : List (Bound Loc)} (hcells : (xlCells LB).length ≤ (xlFree LB).length) :
    ∀ {bss : List (Op × List (Bound Loc))} {rows margs : List (Op × List Arg)} {d₁ d₂ e₁ : Core}
      {fl fl' : ByteEval.Flags},
      c.chainRows bss = .ok rows →
      bss.mapM (Xl.partArgs (Xl.placeIn (xlTable LB))) = some margs →
      (∀ q ∈ bss, ∃ defs args, bindRow q.1 defs args = some q.2) →
      (∀ b ∈ bss.flatMap Prod.snd, b ∈ LB) →
      (∀ b ∈ bss.flatMap Prod.snd, Xl.Bound.placeable b = true) →
      (∀ b ∈ bss.flatMap Prod.snd, ∀ l ∈ b.uses ++ b.defs, l.isCell = false) →
      (∀ u ∈ (bss.flatMap Prod.snd).flatMap Bound.uses, ∀ r, u = .reg r → Xl.reserved r = false) →
      (∀ u ∈ (bss.flatMap Prod.snd).flatMap Bound.uses, LocAgree c LB d₁ d₂ u) →
      (∀ b ∈ bss.flatMap Prod.snd, b.narrowOutput = true → ∀ d ∈ b.defs, ∀ r, d = .reg r →
        d₁.readReg r = d₂.readReg r) →
      d₁.readReg .r15 = d₂.readReg .r15 → Inside d₁.memory d₂.memory →
      margs.foldlM rowStep (d₁, fl) = some (e₁, fl') →
      ∃ e₂, execChain rows d₂ fl = .ok (e₂, fl') ∧ Inside e₁.memory e₂.memory ∧
        e₁.memory.readable = d₁.memory.readable ∧ e₁.memory.writable = d₁.memory.writable ∧
        e₂.memory.readable = d₂.memory.readable ∧ e₂.memory.writable = d₂.memory.writable ∧
        (∀ r, Loc.reg r ∈ (bss.flatMap Prod.snd).flatMap Bound.defs → e₂.readReg r = e₁.readReg r) ∧
        (∀ r, Loc.reg r ∉ (bss.flatMap Prod.snd).flatMap Bound.defs → e₂.readReg r = d₂.readReg r) ∧
        (∀ r, Loc.reg r ∉ (bss.flatMap Prod.snd).flatMap Bound.defs → e₁.readReg r = d₁.readReg r) ∧
        (∀ x, d₁.memory.writable x = false → e₂.memory.bytes x = d₂.memory.bytes x) ∧
        e₂.xmms = d₂.xmms
  | [], rows, margs, d₁, d₂, e₁, fl, fl', hrows, hm, _, _, _, _, _, _, _, _, hin, hrun => by
      simp only [FnCtx.chainRows, pure, Except.pure, Except.ok.injEq] at hrows
      subst hrows
      simp only [List.mapM_nil, pure, Option.some.injEq] at hm
      subst hm
      simp only [List.foldlM_nil, pure, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨d₂, execChain_nil d₂ fl, hin, rfl, rfl, rfl, rfl, by simp, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, rfl⟩
  | (o, bs) :: rest, rows, margs, d₁, d₂, e₁, fl, fl', hrows, hm, hshape, hsub, hplace, hnc, hres, huse,
      hnar, h15, hin, hrun => by
      obtain ⟨xs₂, rows', hx₂, hf, hrows', rfl⟩ := chainRows_cons hrows
      have hshp := (chainRowFits_facts hf).1
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hm
      obtain ⟨a₁, ha₁, margs', hm', rfl⟩ := hm
      rw [partArgs_eq] at ha₁
      simp only [Option.map_eq_map, Option.map_eq_some_iff] at ha₁
      obtain ⟨xs₁, hx₁, rfl⟩ := ha₁
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
      obtain ⟨⟨d₁', fl₁⟩, hstep, hrest⟩ := hrun
      have hexec₁ : o.exec xs₁ d₁ fl = .ok (d₁', fl₁) := by
        simp only [rowStep, execRow] at hstep
        split at hstep
        · rename_i r heq
          simp only [Option.some.injEq] at hstep
          rw [heq, hstep]
        · cases hstep
      have hmemb : ∀ b ∈ bs, b ∈ ((o, bs) :: rest).flatMap Prod.snd := fun b hb =>
        List.mem_flatMap.2 ⟨(o, bs), List.mem_cons_self, hb⟩
      have hmemr : ∀ b ∈ rest.flatMap Prod.snd, b ∈ ((o, bs) :: rest).flatMap Prod.snd := fun b hb => by
        simp only [List.flatMap_cons]; exact List.mem_append_right _ hb
      have hfu : (((o, bs) :: rest).flatMap Prod.snd).flatMap Bound.uses =
          bs.flatMap Bound.uses ++ (rest.flatMap Prod.snd).flatMap Bound.uses := by
        simp [List.flatMap_append]
      have hfd : (((o, bs) :: rest).flatMap Prod.snd).flatMap Bound.defs =
          bs.flatMap Bound.defs ++ (rest.flatMap Prod.snd).flatMap Bound.defs := by
        simp [List.flatMap_append]
      have hcellD : ∀ d ∈ bs.flatMap Bound.defs, d.isCell = false := fun d hd => by
        obtain ⟨b, hb, hdb⟩ := List.mem_flatMap.1 hd
        exact hnc b (hmemb b hb) d (List.mem_append_right _ hdb)
      obtain ⟨defs, args, hbind⟩ := hshape (o, bs) List.mem_cons_self
      have hpp : bs.all Xl.Bound.placeable = true := List.all_eq_true.2 fun b hb => hplace b (hmemb b hb)
      unfold FnCtx.rowArgs at hx₂
      simp only [hpp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at hx₂
      obtain ⟨d₂', hexec₂, out, hW₂, hW₁, hCW, -, -, -, -⟩ := part_rel (c := c) hcells hbind
        (fun b hb => hsub b (hmemb b hb)) (fun b hb => hplace b (hmemb b hb)) hx₁ hx₂ hshp
        (fun u hu => huse u (by rw [hfu]; exact List.mem_append_left _ hu))
        (fun u hu => hres u (by rw [hfu]; exact List.mem_append_left _ hu))
        (fun d hd hc => absurd hc (by rw [hcellD d hd]; simp))
        (fun b hb hn d hd r e => hnar b (hmemb b hb) hn d hd r e) h15 hin hexec₁
      -- Xl's row writes the machine's row's registers
      have hw12 : ∀ r, r ∈ rowWrites o xs₁ → r ∈ rowWrites o xs₂ := fun r hr => by
        obtain ⟨l, hl, rfl⟩ := (hW₁ r).1 hr
        cases l with
        | reg r' => rw [Xl.placeL_reg]; exact (hW₂ r').2 hl
        | _ => exact absurd (hcellD _ hl) (by simp [Loc.isCell])
      -- so a register both sides agree on, they still agree on
      have hkeep : ∀ r, d₁.readReg r = d₂.readReg r → d₁'.readReg r = d₂'.readReg r := fun r h => by
        by_cases hw : r ∈ rowWrites o xs₂
        · exact (out.written r hw).symm
        · rw [out.frame₁ r fun h' => hw (hw12 r h'), out.frame₂ r hw, h]
      have huse' : ∀ u ∈ (rest.flatMap Prod.snd).flatMap Bound.uses, LocAgree c LB d₁' d₂' u := by
        intro u hu
        have hu' : u ∈ (((o, bs) :: rest).flatMap Prod.snd).flatMap Bound.uses := by
          rw [hfu]; exact List.mem_append_right _ hu
        obtain ⟨b, hb, hub⟩ := List.mem_flatMap.1 hu
        cases u with
        | reg r => exact hkeep r (huse _ hu')
        | _ => exact absurd (hnc b (hmemr b hb) _ (List.mem_append_left _ hub)) (by simp [Loc.isCell])
      obtain ⟨e₂, hrun₂, hin₂, hr₁, hw₁, hr₂, hw₂, hwr, hk₂, hk₁, hby, hxm⟩ := chain_rows_rel hcells hrows' hm'
        (fun q hq => hshape q (List.mem_cons_of_mem _ hq)) (fun b hb => hsub b (hmemr b hb))
        (fun b hb => hplace b (hmemr b hb)) (fun b hb l hl => hnc b (hmemr b hb) l hl)
        (fun u hu r e => hres u (by rw [hfu]; exact List.mem_append_right _ hu) r e)
        huse' (fun b hb hn d hd r e => hkeep r (hnar b (hmemr b hb) hn d hd r e)) (hkeep _ h15)
        out.inside hrest
      have hvecNone : (desc o).vecSem = none := by
        simp only [rowShape, Bool.and_eq_true] at hshp
        exact Option.isNone_iff_eq_none.1 hshp.1.1.1.1.2
      have hxm₁ : d₂'.xmms = d₂.xmms := Op.exec_xmms_of_vecSem_none hvecNone hexec₂
      refine ⟨e₂, ?_, hin₂, hr₁.trans out.readable₁, hw₁.trans out.writable₁, hr₂.trans out.readable₂,
        hw₂.trans out.writable₂, ?_, ?_, ?_, ?_, hxm.trans hxm₁⟩
      · rw [execChain_cons]
        simp only [hexec₂]
        exact hrun₂
      · intro r hr
        rw [hfd] at hr
        by_cases hr' : Loc.reg r ∈ (rest.flatMap Prod.snd).flatMap Bound.defs
        · exact hwr r hr'
        · have hb : Loc.reg r ∈ bs.flatMap Bound.defs := by
            rcases List.mem_append.1 hr with h | h
            · exact h
            · exact absurd h hr'
          rw [hk₂ r hr', hk₁ r hr']
          exact out.written r ((hW₂ r).2 hb)
      · intro r hr
        rw [hfd] at hr
        rw [hk₂ r fun h => hr (List.mem_append_right _ h),
          out.frame₂ r fun h => hr (List.mem_append_left _ ((hW₂ r).1 h))]
      · intro r hr
        rw [hfd] at hr
        rw [hk₁ r fun h => hr (List.mem_append_right _ h),
          out.frame₁ r fun h => hr (List.mem_append_left _ ((hW₂ r).1 (hw12 r h)))]
      · intro x hx
        rw [hby x (by rw [out.writable₁]; exact hx)]
        exact out.bytes x hx fun a r hcw => absurd (hCW a r hcw) (by
          rintro ⟨l, hl, hc, -⟩
          rw [hcellD l hl] at hc
          cases hc)

/-! ## The chain -/

/-- A chain: when Xl runs its bound rows, the stacked code, having zeroed the
last row's narrow destinations `zs` (`core_z`), runs its `.chain`, and the
frame agrees again. -/
theorem chain_sim {c : FnCtx} {bss : List (Op × List (Bound Loc))} {rows : List (Op × List Arg)}
    (hrows : c.chainRows bss = .ok rows) (hshape : ∀ q ∈ bss, ∃ defs args, bindRow q.1 defs args = some q.2)
    (hdist : distinctLocs ((bss.flatMap Prod.snd).flatMap Bound.defs) = true)
    {zs : List GPR}
    (hzs : (((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs = zs.map Loc.reg)
    {regs : Xl.Regs} {fr : Xl.Frame} {mem : Memory} {ctx : Word} {core : Core} (ha : Agree c regs fr mem ctx core)
    {core_z : Core} (hz₁ : ∀ r ∈ zs, core_z.readReg r = 0) (hz₂ : ∀ r, r ∉ zs → core_z.readReg r = core.readReg r)
    (hz₃ : core_z.memory = core.memory)
    {regs' : Xl.Regs} {fr' : Xl.Frame} {mem' : Memory} {flags : ByteEval.Flags}
    (h : Xl.execBound bss regs fr mem ctx true = some (regs', fr', mem', flags)) :
    ∃ core', execChain rows core_z {} = .ok (core', flags) ∧
      After c ((bss.flatMap Prod.snd).flatMap Bound.defs) regs fr mem core regs' fr' mem' ctx core' ∧
      core'.xmms = core_z.xmms := by
  rw [Xl.execBound_eq] at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, hg₁, _, hg₂, _, hg₃, vs, hread, _, hg₅, margs, hmargs, cf, hrows₁, rf, hrf, hfin⟩ := h
  have hplace : (bss.flatMap Prod.snd).all Xl.Bound.placeable = true := optGuard_some hg₁
  have hnamed := optGuard_some hg₂
  have hcells : (xlCells (bss.flatMap Prod.snd)).length ≤ (xlFree (bss.flatMap Prod.snd)).length :=
    optGuard_some hg₃
  have hzero : Xl.zeroedRegs bss true = zs := by
    simp only [Xl.zeroedRegs, ↓reduceIte, hzs, List.filterMap_map]
    simp [Function.comp_def, Xl.Loc.reg?]
  rw [hzero] at hg₅ hrows₁
  obtain ⟨e₁, fle⟩ := cf
  simp only [Option.some.injEq, Prod.mk.injEq] at hfin
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hfin
  have hall := List.all_eq_true.1 hplace
  have hzu : ∀ r ∈ zs, Loc.reg r ∉ (bss.flatMap Prod.snd).flatMap Bound.uses := fun r hr hu => by
    have := List.all_eq_true.1 (optGuard_some hg₅) r hr
    simp only [Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq] at this
    exact this _ hu rfl
  have hlocU : ∀ u ∈ (bss.flatMap Prod.snd).flatMap Bound.uses, u ∈ xlLocs (bss.flatMap Prod.snd) :=
    fun u hu => by
      obtain ⟨b, hb, hu⟩ := List.mem_flatMap.1 hu
      exact List.mem_flatMap.2 ⟨b, hb, Xl.Bound.mem_locs.2 (List.mem_append_left _ hu)⟩
  have hlocD : ∀ l ∈ (bss.flatMap Prod.snd).flatMap Bound.defs, l ∈ xlLocs (bss.flatMap Prod.snd) :=
    fun l hl => by
      obtain ⟨b, hb, hl⟩ := List.mem_flatMap.1 hl
      exact List.mem_flatMap.2 ⟨b, hb, Xl.Bound.mem_locs.2 (List.mem_append_right _ hl)⟩
  have hresN : ∀ r, r ∈ xlNamed (bss.flatMap Prod.snd) → Xl.reserved r = false := fun r hr => by
    simpa using List.all_eq_true.1 hnamed r hr
  have hlastIn : ∀ b ∈ (bss.getLast?.map (·.2)).getD [], b ∈ bss.flatMap Prod.snd := fun b hb => by
    cases hl : bss.getLast? with
    | none => rw [hl] at hb; simp at hb
    | some q => rw [hl] at hb; exact List.mem_flatMap.2 ⟨q, List.mem_of_getLast? hl, hb⟩
  have hzdefs : ∀ r ∈ zs, Loc.reg r ∈ (bss.flatMap Prod.snd).flatMap Bound.defs := fun r hr => by
    have : Loc.reg r ∈ (((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs := by
      rw [hzs]; exact List.mem_map_of_mem hr
    obtain ⟨b, hb, hd⟩ := List.mem_flatMap.1 this
    exact List.mem_flatMap.2 ⟨b, hlastIn b (List.mem_filter.1 hb).1, hd⟩
  have hzNamed : ∀ r ∈ zs, r ∈ xlNamed (bss.flatMap Prod.snd) := fun r hr =>
    Xl.mem_xlNamed.2 (hlocD _ (hzdefs r hr))
  have hzRes : ∀ r ∈ zs, Xl.reserved r = false := fun r hr => hresN r (hzNamed r hr)
  have hz15 : GPR.r15 ∉ zs := fun h => by have := hzRes _ h; simp [Xl.reserved] at this
  have hzsp : GPR.rsp ∉ zs := fun h => by have := hzRes _ h; simp [Xl.reserved] at this
  have hdefsRes : ∀ r, Loc.reg r ∈ (bss.flatMap Prod.snd).flatMap Bound.defs → Xl.reserved r = false :=
    fun r hr => hresN r (Xl.mem_xlNamed.2 (hlocD _ hr))
  have huseRes : ∀ u ∈ (bss.flatMap Prod.snd).flatMap Bound.uses, ∀ r, u = .reg r → Xl.reserved r = false :=
    fun u hu r e => hresN r (Xl.mem_xlNamed.2 (e ▸ hlocU u hu))
  -- The row core Xl builds, against the machine's after the zeroing
  have hagree₀ : ∀ u ∈ (bss.flatMap Prod.snd).flatMap Bound.uses,
      LocAgree c (bss.flatMap Prod.snd)
        { registers := Xl.rowRegisters regs fr ctx (xlTable (bss.flatMap Prod.snd)) zs, memory := mem } core_z u := by
    intro u hu
    obtain ⟨v, hv⟩ := readAll_some hread u hu
    have hzu' : ∀ r, u = .reg r → r ∉ zs := fun r e hr => hzu r hr (e ▸ hu)
    refine (uses_agree hcells ha hzNamed hnamed (hlocU u hu) hzu' hv).keep
      (fun r e => ⟨rfl, hz₂ r (hzu' r e)⟩) (fun _ => rfl) (hz₂ _ hzsp) rfl rfl (by rw [hz₃]) (by rw [hz₃])
      (fun m _ i _ => by rw [hz₃])
  have h15₀ : ({ registers := Xl.rowRegisters regs fr ctx (xlTable (bss.flatMap Prod.snd)) zs, memory := mem } : Core).readReg .r15 =
      core_z.readReg .r15 := by
    rw [hz₂ _ hz15, ha.ctxReg]; exact Xl.rowRegisters_r15 regs fr ctx (xlTable (bss.flatMap Prod.snd)) zs
  -- The narrow destinations are the last row's, zeroed on both sides
  have hnl := chainRows_narrow hrows
  have hnarrow₀ : ∀ b ∈ bss.flatMap Prod.snd, b.narrowOutput = true → ∀ d ∈ b.defs, ∀ r, d = .reg r →
      ({ registers := Xl.rowRegisters regs fr ctx (xlTable (bss.flatMap Prod.snd)) zs, memory := mem } : Core).readReg r =
        core_z.readReg r := by
    intro b hb hn d hd r e
    subst e
    obtain ⟨q, hq, hbq⟩ := List.mem_flatMap.1 hb
    have hlast : bss.getLast? = some q := mem_getLast_of_not_dropLast hq fun hd' => by
      rw [hnl q hd' b hbq] at hn; cases hn
    have hr : r ∈ zs := by
      have : Loc.reg r ∈ (((bss.getLast?.map (·.2)).getD []).filter Bound.narrowOutput).flatMap Bound.defs := by
        rw [hlast]
        exact List.mem_flatMap.2 ⟨b, List.mem_filter.2 ⟨hbq, hn⟩, hd⟩
      rw [hzs] at this
      obtain ⟨r', hr', e⟩ := List.mem_map.1 this
      cases e; exact hr'
    show Xl.rowRegisters regs fr ctx (xlTable (bss.flatMap Prod.snd)) zs r = core_z.readReg r
    rw [hz₁ r hr]
    exact Xl.rowRegisters_zeroed (fun e => hz15 (e ▸ hr)) hr
  -- The rows
  rw [execRows_eq] at hrows₁
  have hnc := chainRows_nocell hrows
  obtain ⟨e₂, hrun₂, hin₂, hr₁, hw₁, hr₂, hw₂, hwr, hk₂, -, hby, hxm⟩ := chain_rows_rel (c := c) hcells hrows hmargs
    hshape (fun b hb => hb) (fun b hb => hall b hb) hnc (fun u hu r e => huseRes u hu r e) hagree₀ hnarrow₀
    h15₀ (by rw [hz₃]; exact ha.inside) hrows₁
  -- Writing back
  rw [readback_loc hcells (fun b hb => hb) hall] at hrf
  have hrf' : ((((bss.flatMap Prod.snd).flatMap Bound.defs).map fun l => (l, placeL (bss.flatMap Prod.snd) l)).map
      fun p => (p.1, some p.2)).foldlM (Xl.writeBack e₁) (regs, fr) = some rf := by
    rw [List.map_map]; exact hrf
  have hnd : ((bss.flatMap Prod.snd).flatMap Bound.defs).Nodup := distinctLocs_nodup hdist
  refine ⟨e₂, hrun₂, ?_, hxm⟩
  refine finish hnd hdefsRes ha hrf' (fun r hr => hwr r hr) (fun r hr => ?_) (fun l hl hc => ?_)
    (fun x hx _ => ?_) hin₂ hr₁ hw₁ (hr₂.trans (by rw [hz₃])) (hw₂.trans (by rw [hz₃]))
  · have hz : r ∉ zs := fun hz => hr (hzdefs r hz)
    rw [hk₂ r hr, hz₂ r hz]
  · obtain ⟨b, hb, hlb⟩ := List.mem_flatMap.1 hl
    exact absurd hc (by rw [hnc b hb l (List.mem_append_right _ hlb)]; simp)
  · rw [hby x hx, hz₃]

/-- A chain: one step per zeroed register, then the chain. -/
theorem step_chain {S : Stk} {W : Wrap} {s : Xl.State} {m : Machine} {holes : Holes} {fr : Xl.Frame} {a : Act}
    {ret : ReturnFrame} {below : List (Xl.Frame × Act × ReturnFrame)} (hm : Match S W s m holes fr a ret below)
    {f : Func Loc} {l : FrameLayout} {pl : Placed} (htop : Top S W s m holes fr a ret f l pl)
    {b : Block Loc} {codes : List (List Instr)} {post : List Instr} {t : X86.Terminator}
    (hpos : XlPos S fr f l pl b codes post t) (hpc : m.pc = pcOf S pl fr.label (offsetOf l fr.label fr.pos codes))
    {parts : List (Op × List Loc × List (XArg Loc))}
    (hx : b.body[fr.pos]? = some (.chain parts))
    {regs' : Xl.Regs} {fr'' : Xl.Frame} {xmms' : X86.Xmms} {mem' : Memory}
    (hexec : Xl.execInst s.regs fr s.xmms s.mem s.ctx (.chain parts) = some (regs', fr'', xmms', mem')) :
    ∃ n holes' m', SafeSteps Runtime.rejecting S.cs n holes m holes' m' ∧
      Match S W { s with mem := mem', regs := regs', xmms := xmms', stack := { fr'' with pos := fr.pos + 1 } :: below.map (·.1) }
        m' holes' { fr'' with pos := fr.pos + 1 } a ret below := by
  simp only [Xl.execInst, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hexec
  obtain ⟨bss, hbss, ⟨regs₁, fr₁, mem₁, fl⟩, hrun, he⟩ := hexec
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rw [hm.ctx] at hrun
  obtain ⟨code, hcode, hinst⟩ := hpos.insts fr.pos _ hx
  simp only [FnCtx.inst, hbss] at hinst
  obtain ⟨first, rest, zs, hrows, hdist, hzs, hzr, rfl⟩ := chainCode_ok hinst
  have hz₁ : ∀ r ∈ zs, (zeroAll m.core zs).readReg r = 0 := fun r hr => by simp [zeroAll_readReg, hr]
  have hz₂ : ∀ r, r ∉ zs → (zeroAll m.core zs).readReg r = m.core.readReg r := fun r hr => by
    simp [zeroAll_readReg, hr]
  obtain ⟨core', hrunM, hafter, hxm⟩ := chain_sim hrows (bindParts_shape hbss) hdist hzs htop.agree hz₁ hz₂
    (zeroAll_memory _ _) hrun
  obtain ⟨hseg, hfits⟩ := hpos.segment hcode
  have hzero := zero_steps (returns := m.returns) (holes := holes) zs (core := m.core) hseg.left
    (by simp [UInt32.size] at hfits ⊢; omega)
  have hchain := hseg.right.safe_chain (by simp [UInt32.size] at hfits ⊢; omega) Runtime.rejecting
    (holes := holes) (returns := m.returns) hrunM
  rw [List.length_map] at hchain
  have hsteps := hzero.append hchain
  rw [← machine_at hm.running hpc] at hsteps
  refine ⟨_, _, _, hsteps, ?_⟩
  have hdefs : (Inst.chain parts).defs = (bss.flatMap Prod.snd).flatMap Bound.defs := by
    simp only [Inst.defs]; exact ((bindParts_regs hbss).2).symm
  have hb := Match.body hm htop hpos hx (x := .chain parts) (by rw [hdefs]; exact hafter)
    htop.xmmsSize (fun x v hv => by show core'.xmms x = v; rw [hxm, zeroAll_xmms]; exact htop.xmms x v hv)
    (fun y hy => hy)
    (fun y hy hc mm hmm => by
      rw [hdefs] at hy
      obtain ⟨bb, hbb, hyb⟩ := List.mem_flatMap.1 hy
      exact absurd hc (by rw [chainRows_nocell hrows bb hbb y (List.mem_append_right _ hyb)]; simp))
  rw [machine_next hm.running, offsetOf_succ hcode] at hb
  simpa [Nat.add_assoc] using hb

end IxCC.Xv.Stacking.Proof
