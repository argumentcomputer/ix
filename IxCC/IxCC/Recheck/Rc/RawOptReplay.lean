import IxCC.Recheck.Rc.RawReplay
import IxCC.Recheck.OptReplayCore

/-! # Algebraic plain-RC `--opt` certificate replay (`IxCC.Recheck.Rc.RawOptReplay`)

The grounded verifier (`IxCC.verifySoundCore`) replays certificates without `Lean.Json`: the
plain-RC ownership certificate is the algebraic `RcReplay.RcRawCert`, replayed by
`RcReplay.runFrontRaw`. This module gives the same for the plain-RC `--opt` certificate
(`OptReplay.RcOptReplayCert`, whose ownership part is JSON):

* `RcOptRawCert`: the algebraic ownership certificate, the optimised program and its optional plan.
* `runOptRcRaw`: `runOptRc` with the algebraic front half (`RcReplay.runFrontRaw`); the rest is
  `runOptRc`'s own back half (`runOptRcFrom`), unchanged: the certified `Lir.Opt.run` pipeline, the
  proved validator `checkOptCert` on the certificate's optimised program (with its plan, or
  `Lir.Opt.validateCert`, which infers the plan, when it carries none, as the pointer-tag
  unswitching producer leaves it), selection, allocation and emission.
* `runOptRcRaw_to_runOptRc`: whatever `runOptRcRaw` returns, `runOptRc` returns on the proof-only
  JSON certificate `c.toCert`, so every theorem about `runOptRc` applies unchanged.

New definitions and theorems only (IxMP lane R, E6). -/

set_option autoImplicit false

namespace IxCC.Recheck.OptReplay

/-- **Algebraic certified `--opt` plain-RC certificate**: the algebraic ownership certificate
(`RcReplay.RcRawCert`, no `Lean.Json`), the optimised `Lir` program and its optional plan. -/
structure RcOptRawCert where
  rc : RcReplay.RcRawCert
  optLir : Lir.Program
  optPlan : Option Lir.Opt.ProgPlan := none
  deriving Inhabited

/-- The proof-only `RcOptReplayCert` corresponding to `c` (its ownership part as JSON). -/
def RcOptRawCert.toCert (c : RcOptRawCert) : RcOptReplayCert :=
  { rc := c.rc.toCert, optLir := c.optLir, optPlan := c.optPlan }

/-- `runOptRc`'s back half after the front: the certified `Lir.Opt.run` pipeline, the validator
on the certificate's optimised program, selection, allocation and emission, with the certificate's
backend decisions `base`, optimised program `lir` and plan `plan`. -/
def runOptRcFrom (cfg : Config) (f : RcReplay.Front) (base : Recheck.Cert) (lir : Lir.Program)
    (plan : Option Lir.Opt.ProgPlan) : Except Err RcOptArtifact := do
  let structLir := OptReplay.gatedOpt cfg f.cfg.base f.lowered.program
  let optLir ← checkOptCert structLir lir plan
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := rcOptCompactBackendConfig cfg f base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (rcOptProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- `runOptRc` is its front half followed by `runOptRcFrom`. -/
theorem runOptRc_eq (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    runOptRc cfg P cert = (RcReplay.runFrontUnified cfg P cert.rc >>= fun f =>
      runOptRcFrom cfg f cert.rc.base cert.optLir cert.optPlan) := by
  rfl

/-- The refusal `runOptRcRaw` reports when the algebraic front half refuses. -/
def rawFrontErr : Err := { stage := .cert, code := "rc.raw", message := "" }

/-- **Algebraic plain-RC `--opt` replay**: `runOptRc` with the algebraic front half
(`RcReplay.runFrontRaw`, no `Lean.Json`). -/
def runOptRcRaw (cfg : Config) (P : Src.Program) (c : RcOptRawCert) :
    Except Err RcOptArtifact :=
  (RcReplay.runFrontRaw cfg P c.rc).mapError (fun _ => rawFrontErr) >>= fun f =>
    runOptRcFrom cfg f c.rc.base c.optLir c.optPlan

/-- **Bridge**: any artifact `runOptRcRaw` returns is the one `runOptRc` returns on the proof-only
JSON certificate `c.toCert`. -/
theorem runOptRcRaw_to_runOptRc {cfg : Config} {P : Src.Program} {c : RcOptRawCert}
    {a : RcOptArtifact} (h : runOptRcRaw cfg P c = .ok a) :
    runOptRc cfg P c.toCert = .ok a := by
  rw [runOptRc_eq]
  unfold runOptRcRaw at h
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
