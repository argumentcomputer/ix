import IxCC.Recheck.DefAssertsCore
import IxCC.Recheck.Rc.CellsReplay

/-! # `DefAsserts` Enforcement for Certified Counted-Cells Replay (`IxCC.Recheck.Rc.CellsAsserts`)

Pure D17-compatible `DefAsserts` and written-contract enforcement for the counted-cells
(`natCells := true`) certified replay path (`CellsFront`, `CellsArtifact`, `CellsCert`,
`CellsOptCert`):

* `RawInput.ofCellsFront` and `ctxOfCellsFront` construct a `DefAsserts.CheckCtx` whose raw gate
  reads `(RawInput.ofCellsFront front ll).lowerCells front.slow`, whose `rcOwn` carries
  `Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir` paired with
  `front.admittedOwn`, and whose `firOpt` pairs `front.rawFir` with `front.fir`.
* `checkCellsWithReading` and `checkOptCellsWithReading` enforce middle-end inline preservation
  (`checkMidNoUnsafeInline`), written `@borrowed`/`@unique` contracts (`writtenHonouredE`),
  `@[no_rc]`, `@[no_alloc]`, `@[in_place]`, `@[unboxed]`, and `@[bounded_stack]` on counted-cells
  artifacts (on both pre-`Lir.Opt` and post-`Lir.Opt` LIR for `CellsOptCert`, lifting post-GC
  frame layouts via `Lir.Gc.unmapList`).
* `runCellsWithReading` and `runOptCellsWithReading` compose certified counted-cells replay with
  `DefAsserts` enforcement, with exact decomposition theorems (`runCellsWithReading_ok`,
  `runOptCellsWithReading_ok`). -/

set_option autoImplicit false

namespace IxCC.Recheck.DefAsserts

open IxCC.Src (NatMap)

/-- The raw-program inputs of a replayed counted-cells front half (`RcReplay.CellsFront`). -/
def RawInput.ofCellsFront (front : Recheck.RcReplay.CellsFront)
    (ll : Rt.Rc.Array.ListLayout := {}) : RawInput :=
  { fir := front.fir
    bodies := front.admittedOwn.bodies
    cfg := front.cfg
    borrows := front.admittedOwn.borrows
    uniqs := front.admittedOwn.uniqs
    ll
    roots := front.lowered.runtime.roots }

/-- Build a `CheckCtx` for a counted-cells `Recheck.RcReplay.CellsFront` paired with the emitted
`Lir.Program` (`front.lowered.runtime.program`, or `optLir` on `--opt`) and its frame layouts:
the `@[no_rc]`/`@[no_alloc]`/`@[in_place]`/`@[unboxed]` gates read the front's counted-cells raw
program (`RawInput.lowerCells`), while `@[bounded_stack]` reads `lir`. -/
def ctxOfCellsFront (front : Recheck.RcReplay.CellsFront) (lir : Lir.Program)
    (frames : List Xv.Stacking.FrameLayout) (ll : Rt.Rc.Array.ListLayout := {}) : CheckCtx :=
  { cfg := front.cfg.base
    lir
    frames
    lam := some front.lam
    rawProg := some fun _ => (RawInput.ofCellsFront front ll).lowerCells front.slow
    rcOwn := some {
      fir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
      own := front.admittedOwn }
    writtenOrigins := writtenContractOrigins front.src
    firOpt := some (some front.rawFir, front.fir) }

/-- Verify that written `@borrowed`/`@unique` contracts on `front` are honoured by its admitted
counted-cells ownership certificate (`Own.Plain.writtenHonouredE`). -/
def checkCellsWrittenContracts (front : Recheck.RcReplay.CellsFront) : Except Err Unit :=
  (Own.Plain.writtenHonouredE
    (Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir)
    front.admittedOwn.borrows front.admittedOwn.uniqs).mapError fun message =>
    { stage := .cert, code := "assert.contract.written", message }

/-- Enforce `asserts` on an unoptimized counted-cells `Recheck.RcReplay.CellsArtifact`. -/
def checkCellsArtifact (asserts : NatMap _root_.Ixon.DefAsserts)
    (art : Recheck.RcReplay.CellsArtifact) (frames : List Xv.Stacking.FrameLayout)
    (ll : Rt.Rc.Array.ListLayout := {}) (witness? : Option StackWitness := none) :
    Except Err Unit :=
  check (ctxOfCellsFront art.front art.front.lowered.runtime.program frames ll) asserts witness?

/-- Enforce decoded Ixon v5 `Definition.asserts` from `KernelFront.Reading` on an unoptimized
counted-cells `CellsArtifact` and its `CellsCert` (including middle-end inline-preservation
checks). -/
def checkCellsWithReading (rd : Src.KernelFront.Reading)
    (art : Recheck.RcReplay.CellsArtifact) (cert : Recheck.RcReplay.CellsCert)
    (ll : Rt.Rc.Array.ListLayout := {}) (witness? : Option StackWitness := none) :
    Except Err Unit := do
  let asserts := rd.assertsMap art.src
  checkMidNoUnsafeInline asserts art.src art.lam cert.base.mid
  checkCellsArtifact asserts art cert.base.frames ll witness?

/-- Enforce decoded Ixon v5 `Definition.asserts` from `KernelFront.Reading` on an optimized
counted-cells `CellsArtifact` and its `CellsOptCert` against **both** pre-`Lir.Opt`
`art.front.lowered.runtime.program` (preserving pre-inlining call-graph reachability) **and**
post-`Lir.Opt` `art.optLir` (lifting post-GC frame layouts back to pre-GC indices via
`art.gcMap`). -/
def checkOptCellsWithReading (rd : Src.KernelFront.Reading)
    (art : Recheck.RcReplay.CellsArtifact) (cert : Recheck.RcReplay.CellsOptCert)
    (ll : Rt.Rc.Array.ListLayout := {}) (witness? : Option StackWitness := none) :
    Except Err Unit := do
  let asserts := rd.assertsMap art.src
  checkMidNoUnsafeInline asserts art.src art.lam cert.cells.base.mid
  let preGcFrames := Lir.Gc.unmapList art.gcMap default cert.cells.base.frames
  let preCtx := ctxOfCellsFront art.front art.front.lowered.runtime.program preGcFrames ll
  check preCtx asserts none
  let postCtx := ctxOfCellsFront art.front art.optLir preGcFrames ll
  check postCtx asserts witness?

/-- Run `RcReplay.runCells` and enforce decoded Ixon v5 `Definition.asserts` from `rd`. -/
def runCellsWithReading (cfg : Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (c : RcReplay.CellsCert) (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (witness? : Option StackWitness := none) : Except Err RcReplay.CellsArtifact := do
  let art ← RcReplay.runCells cfg P c natLibEntries nUser diags ll
  checkCellsWithReading rd art c ll witness?
  pure art

/-- Run `RcReplay.runOptCells` and enforce decoded Ixon v5 `Definition.asserts` from `rd`. -/
def runOptCellsWithReading (cfg : Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (c : RcReplay.CellsOptCert) (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (witness? : Option StackWitness := none) : Except Err RcReplay.CellsArtifact := do
  let art ← RcReplay.runOptCells cfg P c natLibEntries nUser diags ll
  checkOptCellsWithReading rd art c ll witness?
  pure art

theorem runCellsWithReading_ok {cfg : Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {c : RcReplay.CellsCert} {natLibEntries : List NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {witness? : Option StackWitness} {art : RcReplay.CellsArtifact}
    (h : runCellsWithReading cfg P rd c natLibEntries nUser diags ll witness? = .ok art) :
    RcReplay.runCells cfg P c natLibEntries nUser diags ll = .ok art ∧
    checkCellsWithReading rd art c ll witness? = .ok () := by
  unfold runCellsWithReading at h
  simp only [bind, Except.bind] at h
  cases hr : RcReplay.runCells cfg P c natLibEntries nUser diags ll with
  | error e => simp [hr] at h
  | ok a =>
    simp only [hr] at h
    cases hc : checkCellsWithReading rd a c ll witness? with
    | error e => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hc⟩

theorem runOptCellsWithReading_ok {cfg : Config} {P : Src.Program} {rd : Src.KernelFront.Reading}
    {c : RcReplay.CellsOptCert} {natLibEntries : List NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {witness? : Option StackWitness} {art : RcReplay.CellsArtifact}
    (h : runOptCellsWithReading cfg P rd c natLibEntries nUser diags ll witness? = .ok art) :
    RcReplay.runOptCells cfg P c natLibEntries nUser diags ll = .ok art ∧
    checkOptCellsWithReading rd art c ll witness? = .ok () := by
  unfold runOptCellsWithReading at h
  simp only [bind, Except.bind] at h
  cases hr : RcReplay.runOptCells cfg P c natLibEntries nUser diags ll with
  | error e => simp [hr] at h
  | ok a =>
    simp only [hr] at h
    cases hc : checkOptCellsWithReading rd a c ll witness? with
    | error e => simp [hc] at h
    | ok u =>
      cases u
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hc⟩

end IxCC.Recheck.DefAsserts
