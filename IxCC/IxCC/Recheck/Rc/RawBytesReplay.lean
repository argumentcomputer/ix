import IxCC.Recheck.Rc.BytesReplay
import IxCC.Recheck.Rc.RawReplay
import IxCC.Recheck.Rc.RawOptReplay

/-! # Algebraic (Zero-JSON) Plain-RC & `--opt` Standard-Input Replay (`IxCC.Recheck.Rc.RawBytesReplay`)

Separated from `IxCC.Recheck.Rc.BytesReplay` so production `IxCC.Exe.Cert` / `IxCC.Cli` import
`BytesReplay` without pulling in `RawReplay` / `RawOptReplay` (which transitively depend on
`Exe.Cert.Proof`). -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

private def backTypedRawBytes (cfg : Config) (f : Front) (root : Ixon.Address) (c : Recheck.Cert) :
    Except RawReplayError (Lir.Program × Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked ×
      X86.Program × List (String × X86.BlockId)) := do
  let some (prog', entryFn) := wrapBytesProgram f | throw .rcLower
  let rcEnv := f.envUnified (Recheck.replayEnv cfg c)
  let xv ← (Xv.Select.selectFor cfg.isa prog').mapError fun _ => .select
  let () ← (Xv.Validate.program rcEnv xv c.alloc).mapError fun _ => .validate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun _ => .allocApply
  let backendCfg :=
    { Recheck.backendConfig cfg f.lowered root c with
      reps := f.repsBytes entryFn, env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError fun _ => .backendLay
  pure (prog', xv, xl, stacked, program, exports)

/-- Pure algebraic plain-RC `--stdin` replay returning `RawFull` (zero JSON, zero duplicate
selection/allocation). -/
def runRawFullBytes (cfg : Config) (P : Src.Program) (c : RcRawCert) :
    Except RawReplayError RawFull := do
  let f ← runFrontRaw cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg' := { cfg with provenance := some provenance }
  let (_, xv, xl, stacked, program, exports) ← backTypedRawBytes cfg' f root c.base
  unless (Recheck.sharedSymbol? stacked.exports).isNone do
    throw .sharedSymbols
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError
    fun _ => .backendFinish
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let artifact : Artifact :=
    { front := f, backend, roots := Recheck.rootsOf cfg' f.src f.cfg.base f.lowered rows, isa := cfg'.isa }
  pure { artifact, xv, xl }

/-- **Bridge**: any `RawFull` accepted by `runRawFullBytes` is also accepted by
`runUnifiedBytes` on `c.toCert` (with the exact same `artifact`), and `toRecheckArtifactBytes`
agrees on `src`, `checked`, `fir`, `cfg`, `backend`, `roots`. -/
theorem runRawFullBytes_to_runUnifiedBytes {cfg : Config} {P : Src.Program} {c : RcRawCert}
    {r : RawFull} (h : runRawFullBytes cfg P c = .ok r) :
    runUnifiedBytes cfg P c.toCert = .ok r.artifact ∧
    ∃ prog', wrapBytesProgram r.artifact.front = some prog' ∧
      r.artifact.toRecheckArtifactBytes c.toCert = .ok
        { r.toRecheckArtifact with
          lowered := { r.artifact.front.lowered with program := prog'.1 } } := by
  unfold runRawFullBytes at h
  cases hf : runFrontRaw cfg P c with
  | error e => rw [hf] at h; cases h
  | ok f =>
    rw [hf] at h
    dsimp only [bind, Except.bind] at h
    have hfu : runFrontUnified cfg P c.toCert = .ok f := runFrontRaw_to_runFront hf
    unfold backTypedRawBytes at h
    cases hw : wrapBytesProgram f with
    | none => rw [hw] at h; cases h
    | some pair =>
      rcases pair with ⟨prog', entryFn⟩
      rw [hw] at h
      dsimp only [bind, Except.bind, Except.mapError] at h
      cases hsel : Xv.Select.selectFor cfg.isa prog' with
      | error e => rw [hsel] at h; cases h
      | ok xv =>
        rw [hsel] at h
        dsimp only at h
        cases hval : Xv.Validate.program
            (f.envUnified (Recheck.replayEnv { cfg with provenance := some (cfg.provenance.getD
              (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base))
            xv c.base.alloc with
        | error e => rw [hval] at h; cases h
        | ok u =>
          rw [hval] at h
          dsimp only at h
          cases happ : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => rw [happ] at h; cases h
          | ok xl =>
            rw [happ] at h
            dsimp only at h
            cases hlay : Backend.lay xl
                { Recheck.backendConfig
                    { cfg with provenance := some (cfg.provenance.getD
                      (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) }
                    f.lowered ((f.src.roots.head?.map (·.1)).getD default) c.base with
                  reps := f.repsBytes entryFn
                  env := f.envUnified (Recheck.replayEnv { cfg with provenance := some (cfg.provenance.getD
                    (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) } c.base) } with
            | error e => rw [hlay] at h; cases h
            | ok tup =>
              rcases tup with ⟨stacked, program, exports⟩
              rw [hlay] at h
              dsimp only [pure, Except.pure] at h
              cases hsh : Recheck.sharedSymbol? stacked.exports with
              | some sym => simp [hsh] at h
              | none =>
                rw [hsh] at h
                simp only [Option.isNone_none, ↓reduceIte] at h
                cases hfin : Backend.finish xl.main stacked program exports
                    (cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)) with
                | error e => rw [hfin] at h; cases h
                | ok backend =>
                  rw [hfin] at h
                  simp only [Except.ok.injEq] at h
                  subst h
                  constructor
                  · unfold runUnifiedBytes
                    rw [hfu]
                    simp only [bind, Except.bind, hw, hsel, Except.mapError, RcRawCert.toCert,
                      hval, happ, hlay, Recheck.checkSymbols, hsh, hfin, pure, Except.pure]
                  · refine ⟨(prog', entryFn), hw, ?_⟩
                    unfold Artifact.toRecheckArtifactBytes RawFull.toRecheckArtifact
                    simp only [hw, hsel, Except.mapError, bind, Except.bind, happ, pure, Except.pure,
                      RcRawCert.toCert]

end IxCC.Recheck.RcReplay

namespace IxCC.Recheck.OptReplay

/-- **Algebraic plain-RC `--opt --stdin` replay** (zero `Lean.Json`). -/
def runOptRcRawBytes (cfg : Config) (P : Src.Program) (c : RcOptRawCert) :
    Except Err RcOptArtifact :=
  (RcReplay.runFrontRaw cfg P c.rc).mapError (fun _ => rawFrontErr) >>= fun f =>
    runOptRcBytesFrom cfg f c.rc.base c.trace

/-- **Bridge**: any artifact `runOptRcRawBytes` returns is the one `runOptRcBytes` returns on
`c.toCert`. -/
theorem runOptRcRawBytes_to_runOptRcBytes {cfg : Config} {P : Src.Program} {c : RcOptRawCert}
    {a : RcOptArtifact} (h : runOptRcRawBytes cfg P c = .ok a) :
    runOptRcBytes cfg P c.toCert = .ok a := by
  unfold runOptRcBytes
  unfold runOptRcRawBytes at h
  cases hf : RcReplay.runFrontRaw cfg P c.rc with
  | error e =>
    rw [hf] at h
    simp [Except.mapError, bind, Except.bind] at h
  | ok f =>
    rw [hf] at h
    have hu : RcReplay.runFrontUnified cfg P c.toCert.rc = .ok f :=
      RcReplay.runFrontRaw_to_runFront hf
    rw [hu]
    exact h

end IxCC.Recheck.OptReplay
