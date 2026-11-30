import IxCC.Backend

/-!
# What an emitted object is

`emit_parts`: an object `Backend.emit` returns is the stacked program
(`Stacking.run` on the configured or produced layouts), tunnelled and laid
out in the checked order (`Layout.runWithK`, preserving `Layout.run` via
`Layout.runWithK_eq_run`), checked (`Program.checkK`), compact-encoded
with its E2 certificate (`StreamCompact.encodeKWith`), and written with its
ELF certificate (`ELF.writeCheckedK`). The certificates are the twins'
own (`StreamCompact.Certified.valid`, `ELF.Certified.valid`), so the object's
input satisfies `StreamCompact.Valid` and `ELF.Valid`, its entry block is the
laid-out program's, and its entry symbol is `main`'s wrapper.
-/

namespace IxCC.Backend

open IxCC.Xv

/-- The parts of an emitted object. -/
structure Emitted (l : LProgram) (cfg : Config) (art : Artifact) (input : X86.ELF.Input) : Prop where
  stacked : Stacking.run l (cfg.layouts.getD (Stacking.produce l)) cfg.reps cfg.env = .ok art.stacked
  laid : ∃ pos, X86.Layout.run (X86.Layout.tunnel art.stacked.program) art.stacked.shape
    (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel art.stacked.program) art.stacked.shape)) =
      .ok (art.program, pos)
  checked : art.checked.program = art.program
  stream : X86.StreamCompact.Valid art.checked.program art.plan input.encoded
  object : X86.ELF.Valid input art.object
  entry : input.entryBlock = art.checked.program.entry
  name : input.exportName = art.exportName
  encoded : input.encoded = art.encoded
  main : ∃ e ∈ art.stacked.exports, e.fn = l.main ∧ e.symbol = art.exportName

/-- Under the default `{ relaxShort := true }` layout options, `lay` followed by
`checkSymbols` and `finish` (default plan) equals `emit`. -/
theorem emit_of_lay_finish {l : LProgram} {cfg : Config} {stacked : Stacking.Stacked}
    {program : X86.Program} {exports : List (String × X86.BlockId)} {art : Artifact}
    (hopts : cfg.layoutOpts = { relaxShort := true })
    (hlay : lay l cfg = .ok (stacked, program, exports))
    (hsym : checkSymbols stacked.exports = .ok ())
    (hfin : finish l.main stacked program exports cfg.provenance = .ok art) :
    emit l cfg = .ok art := by
  unfold lay layWith at hlay
  simp only [bind, Except.bind, Except.mapError] at hlay
  cases hs : Stacking.run l (cfg.layouts.getD (Stacking.produce l)) cfg.reps cfg.env with
  | error e => simp [hs] at hlay
  | ok st =>
    simp only [hs] at hlay
    cases hr : X86.Layout.runWithK (X86.Layout.tunnel st.program) st.shape
        (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel st.program) st.shape)) cfg.layoutOpts with
    | error e => simp [hr] at hlay
    | ok res =>
      obtain ⟨prog, pos, plan⟩ := res
      simp only [hr, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlay
      obtain ⟨rfl, rfl, rfl⟩ := hlay
      have hplan : plan = X86.Layout.planForProgramK prog { relaxShort := true } := by
        rw [hopts] at hr
        unfold X86.Layout.runWithK at hr
        cases hl : X86.Layout.run (X86.Layout.tunnel st.program) st.shape
            (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel st.program) st.shape)) with
        | error e => simp [hl, bind, Except.bind] at hr
        | ok rp =>
          obtain ⟨prog', pos'⟩ := rp
          simp only [hl, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl, rfl⟩ := hr
          rfl
      unfold emit layWith
      simp only [bind, Except.bind, Except.mapError, hs, hr, pure, Except.pure, hsym]
      rw [hplan]
      exact hfin

/-- An emitted object is the stacked, laid-out, checked, compact-encoded and written
program, with its certificates. -/
theorem emit_parts {l : LProgram} {cfg : Config} {art : Artifact} (h : emit l cfg = .ok art) :
    ∃ input, Emitted l cfg art input := by
  unfold emit layWith finish at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hs : Stacking.run l (cfg.layouts.getD (Stacking.produce l)) cfg.reps cfg.env with
  | error e => simp [hs] at h
  | ok stacked =>
    simp only [hs] at h
    cases hl : X86.Layout.runWithK (X86.Layout.tunnel stacked.program) stacked.shape
        (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape)) cfg.layoutOpts with
    | error e => simp [hl] at h
    | ok pp =>
      obtain ⟨program, pos, plan⟩ := pp
      simp only [hl, pure, Except.pure] at h
      obtain ⟨u, hsym⟩ : ∃ u, checkSymbols stacked.exports = .ok u := by
        cases hsym : checkSymbols stacked.exports with
        | error e => simp [hsym] at h
        | ok u => exact ⟨u, rfl⟩
      simp only [hsym] at h
      cases hc : program.checkK with
      | error e => simp [hc] at h
      | ok checked =>
        simp only [hc, Option.getD_some] at h
        cases he : X86.StreamCompact.encodeKWith checked plan with
        | error e => simp [he] at h
        | ok stream =>
          simp only [he] at h
          cases hf : stacked.exports.find? (·.fn == l.main) with
          | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
          | some entry =>
            simp only [hf] at h
            split at h
            · cases h
            · rename_i object hw
              cases h
              have hprog : checked.program = program := by
                unfold X86.Program.checkK at hc
                split at hc
                · cases hc; rfl
                · split at hc <;> cases hc
              have hmain := List.find?_some hf
              have hmem := List.mem_of_find?_eq_some hf
              split at hw
              · cases hw
              · rename_i object hcert
                cases hw
                exact ⟨_, ⟨hs, ⟨pos, X86.Layout.runWithK_eq_run hl⟩, hprog, stream.valid, object.valid,
                  by rw [hprog], rfl, rfl, ⟨entry, hmem, by simpa using hmain, rfl⟩⟩⟩

end IxCC.Backend
