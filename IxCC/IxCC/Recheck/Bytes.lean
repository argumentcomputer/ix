import IxCC.Recheck
import IxCC.Recheck.Rc.Produce

/-! # Standard-input (`--stdin`) recheck and production (`IxCC.Recheck.Bytes`)

Twin of `Recheck.run`, `Recheck.runWithContracts`, `Recheck.produceWith`, and
`RcReplay.finishZeroRcCert` using `Rt.Lowered.repsBytes`, so that root 0's SysV
export wrapper passes its single `ByteArray` list word untagged (`ArgRep.word`,
`mov rdi, rsi`) rather than tagging it as a `Nat` (`lea rdi, [rsi+rsi+1]`).

`Recheck.run`, `Recheck.runWithContracts`, `Recheck.produceWith`, and every
theorem about them remain unchanged. -/

set_option autoImplicit false

namespace IxCC.Recheck

/-- Backend configuration for a standard-input executable: root 0's argument
passes as an untagged word (`Rt.Lowered.repsBytes`). -/
def backendConfigBytes (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    Backend.Config :=
  { backendConfig cfg l root c with reps := l.repsBytes }

/-- Total `Backend.Error → Err` conversion (mirroring `Recheck.Run`). -/
private def ofBackendCleanBytes : Backend.Error → Err
  | .select why => { stage := .select, code := "select", message := why }
  | .alloc why => { stage := .alloc, code := "alloc", message := why }
  | .stacking e =>
    let msg := match e with
      | .layouts expected given => s!"stacking: {given} frame layouts for {expected} functions"
      | .layout fn => s!"stacking: the frame layout of function {fn} fails its check"
      | .func fn why => s!"stacking: function {fn}: {why}"
      | .export fn why => s!"stacking: the wrapper of function {fn}: {why}"
      | .noEntry => "stacking: main is not a SysV export"
      | .tooLarge blocks => s!"stacking: program has too many blocks ({blocks})"
      | .clobbers fn _ => s!"stacking: function {fn} clobbers undeclared registers"
      | .malformed => "stacking: emitted typed program is malformed"
      | .arity fn => s!"stacking: arity mismatch in function {fn}"
    { stage := .stacking, code := stackingCode e, message := msg }
  | .layout why => { stage := .layout, code := "layout.order", message := why }
  | .check e =>
    let msg := match e with
      | .malformedControl => "malformedControl"
      | .malformedInstruction => "malformedInstruction"
    { stage := .x86, code := "x86.check", message := msg }
  | .stream e =>
    let msg := match e with
      | .encoder _ => "encoder error"
      | .invalidStream => "invalidStream"
    { stage := .x86, code := "x86.stream", message := msg }
  | .elf e =>
    let msg := match e with
      | .writer _ => "elf writer error"
      | .invalidObject => "invalidObject"
    { stage := .elf, code := "elf.check", message := msg }
  | .symbols s => { stage := .stacking, code := "stacking.symbols", message := s!"two exports share the symbol {s}" }

/-- `Recheck.backTyped` with `backendConfigBytes` (root 0 takes `.word`). -/
def backTypedBytes (cfg : Config) (l : Rt.Lowered) (root : Ixon.Address) (c : Cert) :
    Except Err (Xv.VProgram × Xv.LProgram × Xv.Stacking.Stacked × X86.Program ×
      List (String × X86.BlockId)) := do
  let xv ← (Xv.Select.selectFor cfg.isa l.program).mapError Err.ofSelect
  (Xv.Validate.program (replayEnv cfg c) xv c.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let (stacked, program, exports) ← (Backend.lay xl (backendConfigBytes cfg l root c)).mapError
    ofBackendCleanBytes
  pure (xv, xl, stacked, program, exports)

/-- `Recheck.runTyped` with `backTypedBytes` (root 0 takes `.word`). -/
def runTypedBytes (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Typed := do
  let f ← runLir cfg P c
  let root := (f.src.roots.head?.map (·.1)).getD default
  let (xv, xl, stacked, program, exports) ← backTypedBytes cfg f.lowered root c
  let rows := (List.range f.src.roots.length).zip (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := rootsOf cfg f.src f.cfg f.lowered rows
  pure { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf, fir := f.fir, own := f.own
         cfg := f.cfg, lowered := f.lowered, xv, xl, stacked, program, exports
         provenance := cfg.provenance.getD (defaultProvenance root), roots }

/-- **`Recheck.run` for standard-input executables (`--stdin`)**: identical to
`Recheck.run` except root 0's SysV export wrapper takes its `ByteArray` list
word untagged (`Rt.Lowered.repsBytes`). -/
def runBytes (cfg : Config) (P : Src.Program) (c : Cert) : Except Err Artifact := do
  let t ← runTypedBytes cfg P c
  checkSymbols t.stacked.exports
  let backend ← (Backend.finish t.xl.main t.stacked t.program t.exports t.provenance).mapError
    ofBackendCleanBytes
  pure { src := t.src, checked := t.checked, lam := t.lam, anf := t.anf, fir := t.fir
         own := t.own, cfg := t.cfg, lowered := t.lowered, xv := t.xv, xl := t.xl, backend
         roots := t.roots }

/-- `Recheck.runWithContracts` over `Recheck.runBytes`. -/
def runWithContractsBytes (cfg : Config) (P : Src.Program) (c : Cert)
    (params : Nat := Anf.maxParamTotal) : Except Err Artifact := do
  let a ← runBytes cfg P c
  (Own.Plain.Certificate.checkParamTotal params a.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  if a.checkContractOwn then
    pure a
  else
    throw { stage := .cert, code := "own.plain", message := "contract ownership domain check failed" }

/-- `Recheck.produceWith` for standard-input executables: produces block order
for the `.word` wrapper (`lowered.repsBytes`). -/
def produceWithBytes (cfg : Config) (inp : Input) : Except Err Produced := do
  let ⟨table, tableDiags, tableStats, ann, src, checked, wordHints⟩ ← produceSource cfg inp
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let trace ← produceAnf (withAssertedNoInline inp.kernel.rd src cfg.budgets) lam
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
  let stacked ← (Xv.Stacking.run r.program layouts lowered.repsBytes cfg.env).mapError (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Cert := { table := Src.Table.TableCert.ofTable table, relevance := ann, mid := trace.cert,
                        alloc := r.outs, frames := layouts, order }
  let ⟨bytes, cert, read⟩ ← Cert.readBack built
  pure { cert, bytes, read, tableDiags, tableStats, fires := trace.fires, stages, alloc := r.outcomes
         wordHints }

/-- `DefAsserts.runWithReading` over `Recheck.runBytes`. -/
def DefAsserts.runBytesWithReading (cfg : Config) (P : Src.Program) (rd : Src.KernelFront.Reading)
    (c : Cert) : Except Err Artifact := do
  let a ← runBytes cfg P c
  let asserts := rd.assertsMap P
  if !asserts.toList.isEmpty then
    DefAsserts.checkWithReading rd a c
  pure a

/-- `RcReplay.finishZeroRcCert` for standard-input executables (`lowered.repsBytes`). -/
def RcReplay.finishZeroRcCertBytes (cfg : Config) (front : ProducedFir) : Except Err Recheck.Produced := do
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the Phase 1 Rt.lower path requires DR3/DR4 Rt.lowerRep" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (xv, _) ← (Xv.Select.runFor cfg.isa lowered.program).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.repsBytes cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert := { table := front.tableCert, relevance := front.relevance, mid := front.mid,
                                alloc := r.outs, frames := layouts, order }
  let ⟨bytes, cert, read⟩ ← Recheck.Cert.readBack built
  pure { cert, bytes, read, tableDiags := front.tableDiags, tableStats := front.tableStats
         fires := front.fires, stages := front.stages, alloc := r.outcomes
         wordHints := front.wordHints }

end IxCC.Recheck
