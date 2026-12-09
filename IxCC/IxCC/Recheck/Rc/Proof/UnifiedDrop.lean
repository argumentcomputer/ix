import IxCC.Recheck.Rc.Proof.UnifiedSound

/-! # The Emitted `cx_drop` Export of `RcReplay.runUnified`

`runUnified_drop` locates the public drop export in the validated program of either lowering of
`Cfg.Rc.Public.lowerUnifiedAuto`; `drop_sim_linked_unified` proves that the emitted machine code of
that export simulates `Lir.eval` of the drop wrapper on the owned machine word. -/

set_option autoImplicit false
namespace IxCC.Recheck.RcReplay
open IxCC.Xv.Stacking.Proof

/-- The lowered program holds `Public.dropWrapper` at `f.drop` on both lowerings. -/
theorem unified_public_drop {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {lowered : Cfg.Rc.Public.Lowered}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout}
    (accepted : Cfg.Rc.Public.lowerUnifiedAuto config F bodies P borrows uniqs ll = .ok lowered) :
    lowered.runtime.program.funcs[lowered.drop]? =
      some (Cfg.Rc.Public.dropWrapper (Cfg.Rc.Native.Spec.layoutOf P).decProc) := by
  unfold Cfg.Rc.Public.lowerUnifiedAuto at accepted
  split at accepted
  · obtain ⟨original, _, rfl, _⟩ := Cfg.Rc.Proof.Array.arrayPublic_lower_parts accepted
    exact Cfg.Rc.Public.Spec.assemble_drop original _
  · exact Cfg.Rc.Public.Spec.accepted_drop_auto accepted

/-- The validated program of an accepted unified run has the one-argument `cx_drop` export at
`a.front.drop`, whose single argument is a raw machine word. -/
theorem runUnified_drop {cfg : Config} {P : Src.Program} {c : Cert} {ll : Rt.Rc.Array.ListLayout}
    {a : Artifact} (accepted : runUnified cfg P c ll = .ok a)
    {xv : Xv.VProgram} {xl : Xv.LProgram}
    (selected : Xv.Select.select a.front.lowered.program = .ok xv)
    (validated : Xv.Validate.run (a.front.envUnified (Recheck.replayEnv cfg c.base)) xv
      c.base.alloc = .ok xl) :
    ∃ xf, xl.funcs[a.front.drop]? = some xf ∧ xf.conv = .sysvExport "cx_drop" ∧
      xf.params.length = 1 ∧ (emittedConfigUnified cfg a.front c.base).reps a.front.drop = some [.word] := by
  have hlow := (runFrontUnified_spec (runUnified_parts accepted).1).2.2.2.2.2.2.2.2
  obtain ⟨xf, xfLookup, xfConv, xfParams⟩ :=
    Backend.xl_func selected validated (unified_public_drop hlow)
  refine ⟨xf, xfLookup, xfConv, ?_, ?_⟩
  · rw [xfParams]; rfl
  · simp [emittedConfigUnified, Front.reps, Cfg.Rc.Public.Lowered.reps]

/-- The emitted drop export takes the owned machine word unchanged. Its only caller premise is the
backend entry contract; unlike a numeric root, it has no `Nat`-range premise on that word. -/
theorem drop_sim_linked_unified {cfg : Config} {P : Src.Program} {c : Cert}
    {ll : Rt.Rc.Array.ListLayout} {a : Artifact}
    (accepted : runUnified cfg P c ll = .ok a) {driver : X86.Driver}
    (driverOk : driver.Ok a.backend.encoded.text.size)
    {word : Lir.Word} {bytes : Lir.Word → UInt8} {memory : X86.Memory}
    (entry : EntryBase (driver.core [word] bytes) driver.ret memory driver.ctx) :
    Sem.Sim (X86.ObjectEval.Lifted Backend.StackFinal)
      (fun clock => (a.backend.stacked.program.blocks.size + 1) * (2 * clock + 1))
      (fun clock => Lir.eval { a.front.lowered.program with main := a.front.drop }
        clock [word] memory driver.ctx)
      (X86.ObjectEval.call a.backend.object "cx_drop" driver.base
        (driver.core [word] bytes) driver.flags) := by
  obtain ⟨_, xv, xl, selected, validated, emitted, apart⟩ := runUnified_parts accepted
  obtain ⟨function, lookup, convention, _, reps⟩ := runUnified_drop accepted selected validated
  let config := emittedConfigUnified cfg a.front c.base
  have validated' : Xv.Validate.run config.env xv c.base.alloc = .ok xl := validated
  have representation : mainReps { xl with main := a.front.drop } config.reps = [.word] := by
    simp only [mainReps, lookup, Xv.Stacking.exportReps,
      show config.reps a.front.drop = some [.word] from reps, Option.getD_some]
  have inv : EntryInv { xl with main := a.front.drop } config.reps
      (driver.core [word] bytes) driver.ret [word] memory driver.ctx :=
    { toEntryBase := entry
      args := by rw [representation]; rfl
      fit := by
        rw [representation]
        simp [ArgsFit, Xv.Stacking.sysvArgs] }
  exact Backend.call_sim_export selected validated' emitted apart lookup convention
    [word] memory driver.ctx (driver.core [word] bytes) driver.base driver.ret
    driver.flags inv driverOk.retOut

end IxCC.Recheck.RcReplay
