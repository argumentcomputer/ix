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
  laid : ∃ laidProg pos,
    X86.Layout.run (X86.Layout.tunnel art.stacked.program) art.stacked.shape
      (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel art.stacked.program) art.stacked.shape)) =
        .ok (laidProg, pos) ∧
    (laidProg = art.program ∨
      ∃ (cl : X86.Checked) (map : Array Nat),
        cl.program = laidProg ∧
        X86.BlockSharing.checkSharing laidProg art.program map = true)
  checked : art.checked.program = art.program
  stream : X86.StreamCompact.Valid art.checked.program art.plan input.encoded
  object : X86.ELF.Valid input art.object
  entry : input.entryBlock = art.checked.program.entry
  name : input.exportName = art.exportName
  encoded : input.encoded = art.encoded
  main : ∃ e ∈ art.stacked.exports, e.fn = l.main ∧ e.symbol = art.exportName

theorem checkK_program {p : X86.Program} {c : X86.Checked} (h : p.checkK = .ok c) :
    c.program = p := by
  unfold X86.Program.checkK at h
  split at h
  · cases h; rfl
  · split at h <;> cases h

theorem shareProgramChecked_ok {p q : X86.Program} {map : Array Nat}
    (h : X86.BlockSharing.shareProgramChecked p = some (q, map)) :
    X86.BlockSharing.checkSharing p q map = true := by
  unfold X86.BlockSharing.shareProgramChecked at h
  dsimp only at h
  split at h
  · rename_i hchk
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hchk
  · cases h

theorem shareChecked_spec {program : X86.Program} {checked0 : X86.Checked}
    {exports : List (String × X86.BlockId)} {plan0 : X86.Compact.EncodingPlan}
    (hc0 : checked0.program = program) :
    let r := shareChecked program checked0 exports plan0
    r.2.1.program = r.1 ∧
    ((r.1 = program ∧ r.2.2.1 = exports ∧ r.2.2.2.2 = none) ∨
     ∃ map, r.2.2.2.2 = some map ∧
       X86.BlockSharing.checkSharing program r.1 map = true ∧
       r.2.2.1 = X86.BlockSharing.remapExports map exports) := by
  unfold shareChecked
  cases hsp : X86.BlockSharing.shareProgramChecked program with
  | none =>
      exact ⟨hc0, .inl ⟨rfl, rfl, rfl⟩⟩
  | some sm =>
      obtain ⟨shared, map⟩ := sm
      dsimp only
      split
      · cases hsc : shared.checkK with
        | error _ => exact ⟨hc0, .inl ⟨rfl, rfl, rfl⟩⟩
        | ok sc =>
            exact ⟨checkK_program hsc, .inr ⟨map, rfl, shareProgramChecked_ok hsp, rfl⟩⟩
      · exact ⟨hc0, .inl ⟨rfl, rfl, rfl⟩⟩

/-- Under the default `{ relaxShort := true, alignLoops := true }` layout options,
`lay` followed by `checkSymbols` and `finish` (default plan) equals `emit`. -/
theorem emit_of_lay_finish {l : LProgram} {cfg : Config} {stacked : Stacking.Stacked}
    {program : X86.Program} {exports : List (String × X86.BlockId)} {art : Artifact}
    (hopts : cfg.layoutOpts = { relaxShort := true, alignLoops := true })
    (hlay : lay l cfg = .ok (stacked, program, exports))
    (hsym : checkSymbols stacked.exports = .ok ())
    (hfin : finish l.main stacked program exports cfg.provenance = .ok art) :
    emit l cfg = .ok art := by
  unfold lay at hlay
  simp only [bind, Except.bind, Except.mapError] at hlay
  cases hs : Stacking.run l (cfg.layouts.getD (Stacking.produce l)) cfg.reps cfg.env with
  | error e => simp [hs] at hlay
  | ok st =>
    simp only [hs] at hlay
    cases hl : X86.Layout.run (X86.Layout.tunnel st.program) st.shape
        (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel st.program) st.shape)) with
    | error e => simp [hl] at hlay
    | ok rp =>
      obtain ⟨prog, pos⟩ := rp
      simp only [hl, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hlay
      obtain ⟨rfl, rfl, rfl⟩ := hlay
      have hr : X86.Layout.runWithK (X86.Layout.tunnel st.program) st.shape
          (cfg.order.getD (X86.Layout.Order.produce (X86.Layout.tunnel st.program) st.shape))
          cfg.layoutOpts =
          .ok (prog, pos, X86.Layout.planForProgramK prog { relaxShort := true, alignLoops := true }) := by
        rw [hopts]
        unfold X86.Layout.runWithK
        simp only [hl, bind, Except.bind, pure, Except.pure]
        rfl
      unfold emit layWith
      simp only [bind, Except.bind, Except.mapError, hs, hr, pure, Except.pure, hsym]
      exact hfin

/-- An emitted object is the stacked, laid-out, optionally block-shared, checked,
compact-encoded and written program, with its certificates. -/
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
      obtain ⟨laidProg, pos, plan0⟩ := pp
      simp only [hl, pure, Except.pure] at h
      obtain ⟨u, hsym⟩ : ∃ u, checkSymbols stacked.exports = .ok u := by
        cases hsym : checkSymbols stacked.exports with
        | error e => simp [hsym] at h
        | ok u => exact ⟨u, rfl⟩
      simp only [hsym] at h
      cases hc0 : laidProg.checkK with
      | error e => simp [hc0] at h
      | ok checked0 =>
        simp only [hc0, Option.getD_some] at h
        have hprog0 : checked0.program = laidProg := checkK_program hc0
        have hspec := shareChecked_spec (exports := stacked.exports.map fun e => (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))) (plan0 := plan0) hprog0
        generalize hsh : shareChecked laidProg checked0
          (stacked.exports.map fun e => (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))) plan0 = res at h hspec
        obtain ⟨program, checked, exports, plan, map?⟩ := res
        dsimp only at h hspec
        obtain ⟨hprog, hrel⟩ := hspec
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
              have hmain := List.find?_some hf
              have hmem := List.mem_of_find?_eq_some hf
              split at hw
              · cases hw
              · rename_i object hcert
                cases hw
                have hlaidRel : laidProg = program ∨
                    ∃ (cl : X86.Checked) (map : Array Nat),
                      cl.program = laidProg ∧ X86.BlockSharing.checkSharing laidProg program map = true := by
                  rcases hrel with ⟨heq, -, -⟩ | ⟨map, -, hchk, -⟩
                  · exact .inl heq.symm
                  · exact .inr ⟨checked0, map, hprog0, hchk⟩
                exact ⟨_, ⟨hs, ⟨laidProg, pos, X86.Layout.runWithK_eq_run hl, hlaidRel⟩, hprog,
                  stream.valid, object.valid, by rw [hprog], rfl, rfl,
                  ⟨entry, hmem, by simpa using hmain, rfl⟩⟩⟩

end IxCC.Backend
