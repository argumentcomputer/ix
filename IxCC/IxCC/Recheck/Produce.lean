import IxCC.Recheck.Run
import IxCC.Recheck.DefAssertsCore
import IxCC.Recheck.Codec.CertFile
import IxCC.Src.Hints
import IxCC.Src.AutoHints
import IxCC.Ixon.V3.Env
import IxCC.Src.Ingress
import IxCC.Src.Pinned
import IxCC.Src.Hints
import IxCC.Src.Table.Build
import IxCC.Src.KernelFront.Annotate
import IxCC.Src.Admit
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Stacking.Run
import IxCC.X86.Layout.Tunnel

/-! # Ingress, `produce` and `compile`

The untrusted half of the compiler (D17) and the whole compiler:

* `ingress` (not on the recheck path): Ixon v5 decoding, the
  `ixcc/k1-equations/1` sidecar (the roots chosen by name, and the
  table proposals), the certified kernel's acceptance of the whole
  role-bound environment (`Src.KernelFront.accept`, the kernel's tiered
  entry: not optional, and an unbound environment is refused), the
  records the seeds reach (`Src.Ingress.reach`, each within the consumer
  budget), the N5 mode-checker hook (`Src.KernelFront.ModeCheckHook`),
  ingress of those records into a `Src.Program`
  with the pinned identities of the kernel's admitted role table, and the
  program read against the kernel's reading
  (`Src.KernelFront.Reading.build`);
* `produce cfg input`: every search and oracle, natively and unconstrained
  (arrays, hash maps): `Table.build` on the sidecar's proposals, the
  relevance annotator over the kernel (`Src.KernelFront.Kernel.annotateChecked`),
  `Admit` (a producer gate: a program outside the
  admitted fragment is declined here), the middle end's default oracles
  (`Anf.Pipeline.produce`), then the closures step as the replay runs it
  (`Recheck.closuresOf`: the roots' entries and P8, a deterministic step that
  is not in the certificate), linear scan with its validated all-slots
  fallback (`Alloc.runProducer`), and the frame-layout and block-order oracles; the
  result is the certificate, read back from its file through the verifier's reader
  (`Cert.readBack`: every limit of `Cert.ofBytes`), so `produce` returns the certificate a
  verifier reads from the file it writes;
* `compile = ingress; produce; Recheck.run`: the object is `run`'s, never
  `produce`'s. -/

namespace IxCC.Recheck

open IxCC.Ixon
open IxCC.Src (CId)

/-- Ingress's output: the program `run` starts from, and what `produce`
also reads (the decoded environment; the kernel's acceptance and reading, which
the annotator asks; the sidecar for the table proposals and the roots'
names). -/
structure Input where
  env : V3.Env
  hints : Src.Hints
  program : Src.Program
  /-- The roots' names, by root position (the sidecar's; `root<i>` where
  it has none). -/
  names : List String
  /-- What the certified kernel accepted, and the program keyed to its
  reading. -/
  kernel : Src.KernelFront.Kernel

/-- The sidecar roots named `names`, in that order (every root when `names`
is empty); an unknown or repeated name is an error. -/
def selectRoots (roots : Array (Ixon.Address × Option String)) (names : List String) :
    Except Err (Array (Ixon.Address × Option String)) := do
  if names.isEmpty then return roots
  let mut out := #[]
  for n in names do
    if out.any (·.2 == some n) then
      throw { stage := .cli, code := "cli.root", message := s!"root {n} is named twice" }
    match roots.find? (·.2 == some n) with
    | some r => out := out.push r
    | none =>
      let known := roots.toList.filterMap (·.2)
      throw { stage := .cli, code := "cli.root", message := s!"no root named {n} in the sidecar (it names {known})" }
  return out

/-- The error code of a kernel refusal that is a decline by a limit: `kernel.limit.<field>`, the
field of `Admission.Limits` that bounds it (`ixcc` exits 6 on it and names the setting). -/
def kernelLimitCode : Ix.Kernel.Admission.Resource → String
  | .records => "kernel.limit.maxRecords"
  | .blobs => "kernel.limit.maxBlobs"
  | .totalBytes => "kernel.limit.maxTotalBytes"
  | .recordBytes => "kernel.limit.maxRecordBytes"
  | .recordUnivNodes => "kernel.limit.maxRecordUnivNodes"
  | .depth => "kernel.limit.maxDepth"
  | .levelBudget => "kernel.limit.levelBudget"

/-- The sidecar's `eqn` pairs at the kernel's addresses, from which the mode check binds its run
table (`Src.KernelFront.runTableOf`). -/
def modeCheckEqns (h : Src.Hints) : List (Src.KernelFront.KAddr × Src.KernelFront.KAddr) :=
  h.eqns.map fun (f, t) => (Src.KernelFront.kaddr f, Src.KernelFront.kaddr t)

/-- The ceiling on the envelope bytes `decodeEnvAt` admits however far a caller raises
`maxTotalBytes`, so the decoder's memory stays bounded. -/
def maxDecodeTotalBytes : Nat := 256 * 1024 * 1024

/-- The ceiling on the envelope's entries (records and blobs) `decodeEnvAt` admits. -/
def maxDecodeEntries : Nat := 262144

/-- The ceiling on one object's bytes `decodeEnvAt` admits. -/
def maxDecodeObjectBytes : Nat := 16 * 1024 * 1024

/-- The wire decoder's caps (total bytes, entries, bytes per object) under the kernel limits
`limits`: the decoder's defaults (16 MiB, 16384 entries, 1 MiB per object) raised to the limits a
caller raised, never lowered below those defaults, and never raised above the ceilings
`maxDecodeTotalBytes`, `maxDecodeEntries` and `maxDecodeObjectBytes`. -/
def decodeCaps (limits : Ix.Kernel.Admission.Limits) : Nat × Nat × Nat :=
  (min maxDecodeTotalBytes (max (16 * 1024 * 1024) limits.maxTotalBytes),
   min maxDecodeEntries (max 16384 (max limits.maxRecords limits.maxBlobs)),
   min maxDecodeObjectBytes (max (1024 * 1024) limits.maxRecordBytes))

/-- The envelope's decode under the kernel limits `limits`: `V3.decodeAnonymousEnv` at
`decodeCaps limits`. So a closure over 16 MiB decodes when the caller raised `maxTotalBytes`,
and a lowered limit is still the kernel's decline (`Src.KernelFront.accept`, code
`kernel.limit.*`) rather than a decode error. At `Src.KernelFront.defaultLimits` this is the wire
decoder at its defaults (`decodeEnvAt_defaultLimits`). -/
def decodeEnvAt (bytes : ByteArray) (limits : Ix.Kernel.Admission.Limits) :
    Except String V3.Env :=
  V3.decodeAnonymousEnv bytes (decodeCaps limits).1 (decodeCaps limits).2.1
    (decodeCaps limits).2.2

/-- **Ingress**: decode the envelope (`decodeEnvAt` under `limits`), choose the roots, the
certified kernel's
acceptance of the whole environment (refused with the kernel's reason and
classification, code `kernel`, or `kernelLimitCode` for a decline by a limit; only role-bound environments
are accepted; the kernel runs under `limits`, IxCC's decoder caps by default), the records the
seeds reach (`Src.Ingress.reach` from the seeds of the whole sidecar and the kernel's admitted
role table, `Seeds.of`; a reached record over IxCC's consumer budget is refused with code
`decode`, before the mode check reads it), the N5 mode-checker hook (`modeCheck`, defaulting to
`Src.KernelFront.defaultModeCheck`, which runs `IxCK.Resource.check`), IxCC's reading of
them into the table-free `Src.Program` for the chosen roots with the pinned
identities of the kernel's admitted role table (`pinsOfTable`), and the program
read against the kernel's reading (`Reading.build`, code `faithful`). The sidecar is the typed
`Src.Hints`; `ingress` is the same over its `ixcc/k1-equations/1` JSON text. -/
def ingressHints (bytes : ByteArray) (sidecar : Src.Hints) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck) :
    Except Err Input := do
  let env ← (decodeEnvAt bytes limits).mapError fun m => { stage := .ingress, code := "decode", message := m }
  let chosen ← selectRoots sidecar.roots roots
  if chosen.isEmpty then
    throw { stage := .ingress, code := "roots", message := "the sidecar names no root" }
  let hints := { sidecar with roots := chosen }
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  let records ← (Src.Ingress.reach env (Src.Ingress.Seeds.of sidecar
      (Src.KernelFront.pinsOfTable acc.table))).mapError fun m =>
    { stage := .ingress, code := "decode", message := m }
  (modeCheck { acc with eqns := modeCheckEqns sidecar }).mapError fun r =>
    { stage := .ingress, code := "mode-check", message := r.report }
  let p ← (Src.Ingress.readConsts env records (chosen.map (·.1))).mapError fun m =>
    { stage := .ingress, code := "ingress", message := m }
  let p := { p with known := { pins := Src.KernelFront.pinsOfTable acc.table } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    { stage := .ingress, code := "faithful", message := m }
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  pure { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }

/-- The sidecar's JSON text read by `Src.Hints.ofK1Json` (refused with code `hints`). -/
def hintsOfJson (equations : Lean.Json) : Except Err Src.Hints :=
  (Src.Hints.ofK1Json equations).mapError fun m => { stage := .ingress, code := "hints", message := m }

/-- `ingressHints` over the sidecar's JSON text (`hintsOfJson`). -/
def ingress (bytes : ByteArray) (equations : Lean.Json) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck) :
    Except Err Input := do
  ingressHints bytes (← hintsOfJson equations) roots limits modeCheck

/-- Auto-discovered ingress without an equations sidecar: decodes `bytes`, resolves `roots`
(`NAME`, `<64-hex>`, `NAME=<64-hex>`, or default `entry`/`main`), runs kernel acceptance,
discovers `.eqn`/`.word`/`.array` proposals via `Src.AutoHints.discover`, reaches seeds, runs
`modeCheck` with discovered equations, reads the `Src.Program`, and builds the faithful reading. -/
def ingressAuto (bytes : ByteArray) (roots : List String := [])
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (modeCheck : Src.KernelFront.ModeCheckHook := Src.KernelFront.defaultModeCheck)
    (extraProposals : Array Src.Proposal := #[]) :
    Except Err Input := do
  let env ← (decodeEnvAt bytes limits).mapError fun m => { stage := .ingress, code := "decode", message := m }
  let chosen ← (Src.AutoHints.resolveRoots env roots).mapError fun m => { stage := .cli, code := "cli.root", message := m }
  let acc ← (Src.KernelFront.accept env limits).mapError fun r =>
    { stage := .ingress, code := (r.limit.map kernelLimitCode).getD "kernel", message := r.report }
  let pins := Src.KernelFront.pinsOfTable acc.table
  let names := chosen.toList.zipIdx.map fun ((_, n), i) => n.getD s!"root{i}"
  let namedRoots := chosen.zipIdx.map fun ((a, n), i) => (a, some (n.getD s!"root{i}"))
  let hints : Src.Hints := { roots := namedRoots, proposals := Src.AutoHints.discover env pins ++ extraProposals }
  let records ← (Src.Ingress.reachPar env (Src.Ingress.Seeds.of hints pins)).mapError fun m =>
    { stage := .ingress, code := "decode", message := m }
  (modeCheck { acc with eqns := modeCheckEqns hints }).mapError fun r =>
    { stage := .ingress, code := "mode-check", message := r.report }
  let p ← (Src.Ingress.readConstsPar env records (namedRoots.map (·.1))).mapError fun m =>
    { stage := .ingress, code := "ingress", message := m }
  let p := { p with known := { pins } }
  let p := { p with known := Src.Pinned.known p }
  let rd ← (Src.KernelFront.Reading.build acc p).mapError fun m =>
    { stage := .ingress, code := "faithful", message := m }
  pure { env, hints, program := p, names, kernel := { acc, rd, fe := Ix.Kernel.mkFEnv acc.env } }

/-- What `produce` found beside the certificate, for reports. -/
structure Produced where
  cert : Cert
  /-- The certificate's file, which `cert` was read back from (`Cert.readBack`). -/
  bytes : ByteArray
  read : Cert.ofBytes bytes = .ok cert
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  fires : Anf.Walk.Fires
  /-- Anf's stages as the producer computed them. -/
  stages : List (String × Anf.Program)
  alloc : List Xv.Alloc.Outcome
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- Untrusted names from the sidecar, for diagnostics. -/
def sidecarName (h : Src.Hints) (a : Ixon.Address) : Option String :=
  match h.roots.find? (·.1 == a) with
  | some (_, n) => n
  | none => (h.proposals.find? (·.subject == a)).bind (·.name?)

/-- What the producer's front half makes: the unfolding table it built from the
sidecar's proposals (with the builder's diagnostics and statistics), the
relevance oracle's annotation, and the checked source with its relevance
evidence. -/
structure ProducedSource where
  table : Src.Table
  tableDiags : Array Src.Diag
  tableStats : Src.Table.Stats
  ann : Src.Relevance.Ann
  src : Src.Program
  checked : Src.Relevance.Checked
  /-- The word hints after admission (`Src.Table.wordHints`, stage W1). -/
  wordHints : Array Src.Diag := #[]

/-- The producer's front half: the table built from the sidecar's proposals
and validated, the relevance oracle, the annotation installed and checked
(`Src.Recheck.annotation`: tiers S and C, the canonical check, `Lazify`), and
the admission policy. Its `src` is the program SrcEval runs; `produceWith`
continues from it. -/
def produceSource (cfg : Config) (inp : Input) : Except Err ProducedSource := do
  let P := inp.program
  let (table, tableDiags, tableStats) := Src.Table.build cfg.table P inp.hints.proposals
  let p0 := { P with table }
  (Src.Table.validate cfg.table p0).mapError fun m => { stage := .table, code := "table.entry", message := m }
  let ann ← (inp.kernel.annotateChecked p0).mapError fun m =>
    { stage := .relevance, code := "relevance-oracle", message := m }
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m }
  let adm ← match Src.admit src (sidecarName inp.hints) cfg.admit with
    | .ok adm => pure adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      throw { Err.ofDiag .admit d with message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  pure { table, tableDiags, tableStats, ann, src, checked
         wordHints := Src.Table.wordHints src adm.reached }

/-- Collect all source `CId`s carrying non-default Ixon v5 `DefAsserts` or written
`@borrowed`/`@unique` parameter/result contracts so the ANF inline oracle never erases
an annotated definition into a different caller. -/
def assertedOrigins (rd : Src.KernelFront.Reading) (src : Src.Program) : Src.NatSet :=
  let fromAsserts :=
    (rd.assertsMap src).toList.filterMap fun (c, a) =>
      if a == ({} : _root_.Ixon.DefAsserts) then none else some c
  let fromContracts := (DefAsserts.writtenContractOrigins src).toList.map (·.1)
  Src.NatSet.ofList (fromAsserts ++ fromContracts)

/-- Merge `assertedOrigins` (both `DefAsserts` and written `@borrowed`/`@unique`
contract origins) into `budgets.inline.noInlineOrigins`. -/
def withAssertedNoInline (rd : Src.KernelFront.Reading) (src : Src.Program)
    (budgets : Anf.Pipeline.Budgets) : Anf.Pipeline.Budgets :=
  let origins := assertedOrigins rd src
  if origins.toList.isEmpty then budgets
  else
    let merged := origins.toList.foldl (fun s (c, _) => s.insert c) budgets.inline.noInlineOrigins
    { budgets with inline := { budgets.inline with noInlineOrigins := merged } }

/-- Produce an ANF middle-end trace under `budgets` (keeps `Anf.Pipeline.produce`
centralized inside `Recheck.Produce`). -/
def produceAnf (budgets : Anf.Pipeline.Budgets) (lam : Lam.Program) :
    Except Err Anf.Pipeline.Trace :=
  (Anf.Pipeline.produce budgets lam).mapError fun m =>
    { stage := .anf, code := "anf.produce", message := m }

/-- Array lowering can reject the representation of a word comparison after
size-based inlining has partially expanded it into tagged Nat arithmetic. On
limb arrays, retry that failure with only the structural inlining rules. Both
schedules use the usual ANF producer and the same representation check. -/
def produceArrayFir (src : Src.Program) (lam : Lam.Program)
    (info : Lam.Erase.Array.ArrayEraseInfo) (budgets : Anf.Pipeline.Budgets := {})
    (lower := Fir.lower) :
    Except Err (Anf.Pipeline.Trace × Anf.Program × Fir.Program × Fir.Rep.Cert) := do
  let attempt (inlineBudget : Anf.Inline.Budgets) := do
    let trace ← produceAnf { budgets with inline := inlineBudget } lam
    let (anf, _) ← produceClosures src trace
    let fir ← (lower anf).mapError Err.ofFir
    pure (trace, anf, fir, Fir.Rep.inferWithArrays fir info)
  let inlining := { budgets.inline with noInline := budgets.inline.noInline ++ info.noInline }
  let original@(_, _, fir, rep) ← attempt inlining
  if info.arrayKind == .limbs && !Fir.Rep.checkWithArrays fir rep then
    let mut fallback? : Option (Anf.Pipeline.Trace × Anf.Program × Fir.Program × Fir.Rep.Cert) := none
    for sz in [48, 40, 16, 0] do
      if inlining.size > sz then
        if let .ok retry@(tr', _, fir', rep') := attempt { inlining with size := sz } then
          if Fir.Rep.checkWithArrays fir' rep' then
            if tr'.postOut.isNone then return retry
            if fallback?.isNone then fallback? := some retry
    if let some retry := fallback? then return retry
  return original

/-- The producer: every oracle, run natively (see the module note). -/
def produceWith (cfg : Config) (inp : Input) : Except Err Produced := do
  let ⟨table, tableDiags, tableStats, ann, src, checked, wordHints⟩ ← produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← produceAnf (withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
  -- the closures step, as the replay runs it (`Recheck.anfOf`)
  let (anf, stages) ← produceClosures src trace
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let C := Cfg.lower (Own.immortal fir)
  checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 Rt.lower path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.program).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m => { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.reps cfg.env).mapError (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  -- the certificate as the verifier reads it: its file, read back through `Cert.ofBytes`
  let built : Cert := { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert,
                        alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨bytes, cert, read⟩ ← Cert.readBack built
  pure { cert, bytes, read, tableDiags, tableStats, fires := trace.fires, stages, alloc := r.outcomes
         wordHints }

/-- **Stage A**: `rel` is exactly the annotation the relevance annotator over
the kernel (`Src.KernelFront.Kernel.annotateChecked`) gives on the
theorem-validated table built from `tableCert` (independent of `inp.hints`).
The comparison is `Ann.eqb`, which runs in constant stack however long the
annotation's lists are. -/
def checkCanonicalRelevance (cfg : Config) (inp : Input)
    (tableCert : Src.Table.TableCert) (rel : Src.Relevance.Ann) : Bool :=
  match Src.Table.ofCert cfg.table inp.program tableCert with
  | .error _ => false
  | .ok table =>
    match inp.kernel.annotateChecked { inp.program with table } with
    | .ok ann => ann.eqb rel
    | .error _ => false

theorem checkCanonicalRelevance_iff (cfg : Config) (inp : Input)
    (tableCert : Src.Table.TableCert) (rel : Src.Relevance.Ann) :
    checkCanonicalRelevance cfg inp tableCert rel = true ↔
      ∃ table,
        Src.Table.ofCert cfg.table inp.program tableCert = .ok table ∧
        inp.kernel.annotateChecked { inp.program with table } = .ok rel := by
  unfold checkCanonicalRelevance
  cases htab : Src.Table.ofCert cfg.table inp.program tableCert with
  | error _ =>
    simp
  | ok table =>
    simp only [Except.ok.injEq, exists_eq_left']
    cases hann : inp.kernel.annotateChecked { inp.program with table } with
    | error _ => simp
    | ok ann =>
      simp only [Src.Relevance.Ann.eqb_iff, Except.ok.injEq]

/-- `produce` (D17): the certificate. -/
def produce (cfg : Config) (inp : Input) : Except Err Cert :=
  (·.cert) <$> produceWith cfg inp

/-- Front-half producer up to `Fir`: table, relevance annotation, admission, middle-end oracles,
closures, and `Fir.lower`. Skips ownership, Cfg, SysV parameter limits (`maxParams`), `rt.string`,
and the native x86 back end (`Rt`/`Xv`/`X86`). Returns a `Cert` with empty native back-end fields,
sufficient for `Recheck.runFir`. -/
def produceFir (cfg : Config) (inp : Input) : Except Err Cert := do
  let ⟨table, _, _, ann, src, checked, _⟩ ← produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← produceAnf (withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
  let (anf, _) ← produceClosures src trace
  let _ ← (Fir.lower anf).mapError Err.ofFir
  pure { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert }

/-- The configuration for an input: its root names unless the configuration
gives some, and the FIR copy gate over the assertions the kernel reading decodes. -/
def Config.forInput (cfg : Config) (inp : Input) : Config :=
  if cfg.names.isEmpty then
    { cfg with names := inp.names, copyGate := inp.kernel.rd.assertsMap inp.program }
  else { cfg with copyGate := inp.kernel.rd.assertsMap inp.program }

/-- The compiler on an ingested program: `produce`, `run`, and decoded Ixon v5
`DefAsserts` enforcement (`DefAsserts.runWithReading`). -/
def compileInput (cfg : Config) (inp : Input) : Except Err (Cert × Artifact) := do
  let cfg := cfg.forInput inp
  let c ← produce cfg inp
  let a ← DefAsserts.runWithReading cfg inp.program inp.kernel.rd c
  pure (c, a)

/-- The configuration without the middle end's inline-round retry
(`Anf.Pipeline.Budgets.retryInline`). -/
def Config.noRetry (cfg : Config) : Config :=
  { cfg with budgets := { cfg.budgets with retryInline := false } }

/-- `compileInput` with the inline-round retry the configuration asks for and,
if that fails at any stage, `compileInput` again without it: a retried round's
larger program may fail a budget that the program without it passes. Each run
is `compileInput` at its own configuration, so `compileInput_parts` and the
theorems after it cover whichever succeeds. -/
def compileInputRetry (cfg : Config) (inp : Input) : Except Err (Cert × Artifact) :=
  Anf.Pipeline.withRetryFallback cfg.budgets.retryInline fun retry =>
    compileInput (if retry then cfg else cfg.noRetry) inp

/-- The compiler on a typed sidecar: `ingressHints`, `produce`, `run`. -/
def compileHints (cfg : Config) (bytes : ByteArray) (hints : Src.Hints) (roots : List String := []) :
    Except Err (Cert × Artifact) := do
  compileInput cfg (← ingressHints bytes hints roots)

/-- `compileHints` over the sidecar's JSON text (`hintsOfJson`). -/
def compile (cfg : Config) (bytes : ByteArray) (equations : Lean.Json) (roots : List String := []) :
    Except Err (Cert × Artifact) := do
  compileHints cfg bytes (← hintsOfJson equations) roots

end IxCC.Recheck
