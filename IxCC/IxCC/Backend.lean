import IxCC.Lir.Opt.Driver
import IxCC.Xv.Select.Driver
import IxCC.Xv.Alloc.Driver
import IxCC.Xv.Stacking.Run
import IxCC.X86.Layout.Tunnel
import IxCC.X86.Layout.Linearize
import IxCC.X86.Layout.RelaxShortK
import IxCC.X86.StreamValidate
import IxCC.X86.ELFValidate
import IxCC.X86.CheckK
import IxCC.X86.StreamK
import IxCC.X86.CompactK
import IxCC.X86.ELFWriteK
import IxCC.X86.BlockSharing

/-!
# The backend

`Backend.compile` takes a Lir program to a checked ELF object:

```text
Lir ─Select.runFor cfg.isa→ Xv ─Alloc.run (linear scan, validated; all-slots fallback)→ Xl
    ─stacking (FrameLayout per function, checked)→ X86 ─tunnel→ ─order (checked)→ ─linearize→
    ─Program.check→ E1 bytes ─Stream.encode (E2 check)→ ─ELF.writeChecked→ object
```

`Backend.emit` is the part below allocation, and `compileWith` takes any
allocator. The certificate fields here are the frame layouts and the
block order; when a configuration leaves them out, their
untrusted oracles supply them, and the checks run either way. (The
allocation's certificate is `Alloc.run`'s own.)

The object exports a symbol per export's wrapper: `main`'s is
the ELF entry symbol, and the others follow it in the symbol table
(`ELF.Input.exports`, certified by `ELF.Valid.exported`). -/

namespace IxCC.Backend

open IxCC.Xv

structure Config where
  /-- One frame layout per function; `none` runs `Stacking.produce`. -/
  layouts : Option (List Stacking.FrameLayout) := none
  /-- The block order, per layout group; `none` runs `Order.produce`. -/
  order : Option X86.Layout.Order := none
  /-- How each export passes its arguments (default: every one a `Nat`). -/
  reps : Lir.FunId → Option (List Stacking.ArgRep) := fun _ => none
  provenance : X86.ELF.Provenance
  /-- The calling convention's clobber sets, which allocation assumes and
  stacking checks. -/
  env : Xl.Env := {}
  /-- Code-layout optimization controls (`relaxShort` and 16-byte `alignLoops` enabled by default). -/
  layoutOpts : X86.Layout.LayoutOpts := { relaxShort := true, alignLoops := true }
  /-- The target ISA selection rewrites for (`Select.runFor`); `none` is `Select.run`'s
  selection. -/
  isa : Option Select.IsaTarget := none

inductive Error where
  | select (why : String)
  | alloc (why : String)
  | stacking (e : Stacking.Error)
  | layout (why : String)
  | check (e : X86.ValidationError)
  | stream (e : X86.Stream.Error)
  | elf (e : X86.ELF.CheckedError)
  /-- Two exports share this symbol (`sharedSymbol?`). -/
  | symbols (symbol : String)
  deriving Repr, Inhabited

private def renderValidationError : X86.ValidationError → String
  | .malformedControl => "malformedControl"
  | .malformedInstruction => "malformedInstruction"

private def renderEncodeError : X86.Encode.Error → String
  | .malformedControl => "malformedControl"
  | .missingBlock target => s!"missingBlock {target}"
  | .displacementOutOfRange src tgt => s!"displacementOutOfRange {src} {tgt}"
  | .invalidPatch off sz => s!"invalidPatch {off} {sz}"

private def renderStreamError : X86.Stream.Error → String
  | .encoder e => s!"encoder ({renderEncodeError e})"
  | .invalidStream => "invalidStream"

private def renderElfWriteError : X86.ELF.Error → String
  | .invalidExportName => "invalidExportName"
  | .missingEntryBlock b => s!"missingEntryBlock {b}"
  | .invalidEntryOffset off sz => s!"invalidEntryOffset {off} {sz}"
  | .invalidRelocation off sz => s!"invalidRelocation {off} {sz}"
  | .invalidRelocationAddend off addend => s!"invalidRelocationAddend {off} {addend}"
  | .duplicateSymbol name => s!"duplicateSymbol {name}"
  | .missingString name => s!"missingString {name}"
  | .missingSymbol name => s!"missingSymbol {name}"
  | .rodataSymbolWithoutSection name => s!"rodataSymbolWithoutSection {name}"
  | .invalidRodataSymbol name off sz rsz => s!"invalidRodataSymbol {name} {off} {sz} {rsz}"

private def renderElfCheckedError : X86.ELF.CheckedError → String
  | .writer e => s!"writer ({renderElfWriteError e})"
  | .invalidObject => "invalidObject"

def Error.toString : Error → String
  | .select why => s!"selection: {why}"
  | .alloc why => s!"allocation: {why}"
  | .stacking e => e.toString
  | .layout why => why
  | .check e => s!"x86 validation: {renderValidationError e}"
  | .stream e => s!"stream: {renderStreamError e}"
  | .elf e => s!"ELF: {renderElfCheckedError e}"
  | .symbols s => s!"stacking: two exports share the symbol {s}"

instance : ToString Error := ⟨Error.toString⟩

/-- Everything the backend produced, kept for tests and reports. -/
structure Artifact where
  stacked : Stacking.Stacked
  /-- The laid-out program. -/
  program : X86.Program
  checked : X86.Checked
  /-- The compact encoding plan (`rel8` branches/jumps, optional alignment padding). -/
  plan : X86.Compact.EncodingPlan
  encoded : X86.Encode.Output
  object : ByteArray
  exportName : String
  /-- Each export's wrapper block after layout. -/
  exports : List (String × X86.BlockId)

/-- Stacking, layout, and compact encoding plan computation (`X86.Layout.runWith`). -/
def layWith (p : LProgram) (cfg : Config) :
    Except Error (Stacking.Stacked × X86.Program × List (String × X86.BlockId) × X86.Compact.EncodingPlan) := do
  let layouts := cfg.layouts.getD (Stacking.produce p)
  let stacked ← (Stacking.run p layouts cfg.reps cfg.env).mapError .stacking
  let tunnelled := X86.Layout.tunnel stacked.program
  let order := cfg.order.getD (X86.Layout.Order.produce tunnelled stacked.shape)
  let (program, pos, plan) ← (X86.Layout.runWithK tunnelled stacked.shape order cfg.layoutOpts).mapError .layout
  let exports := stacked.exports.map fun e => (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))
  pure (stacked, program, exports, plan)

/-- Stacking and layout: the typed program an object is made of (skips computing
the compact encoding plan since `finish` computes it once from `program`). -/
def lay (p : LProgram) (cfg : Config) : Except Error (Stacking.Stacked × X86.Program × List (String × X86.BlockId)) := do
  let layouts := cfg.layouts.getD (Stacking.produce p)
  let stacked ← (Stacking.run p layouts cfg.reps cfg.env).mapError .stacking
  let tunnelled := X86.Layout.tunnel stacked.program
  let order := cfg.order.getD (X86.Layout.Order.produce tunnelled stacked.shape)
  let (program, pos) ← (X86.Layout.run tunnelled stacked.shape order).mapError .layout
  let exports := stacked.exports.map fun e => (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))
  pure (stacked, program, exports)

/-- Apply certified bottom-up block sharing (`X86.BlockSharing.shareProgramChecked`) when
it strictly shrinks the block count and passes `Program.checkK`; otherwise keep the
original checked program, exports, and compact encoding plan unchanged. -/
def shareChecked (program : X86.Program) (checked0 : X86.Checked)
    (exports : List (String × X86.BlockId)) (plan0 : X86.Compact.EncodingPlan) :
    X86.Program × X86.Checked × List (String × X86.BlockId) × X86.Compact.EncodingPlan × Option (Array Nat) :=
  match X86.BlockSharing.shareProgramChecked program with
  | some (shared, map) =>
      if shared.blocks.size < program.blocks.size then
        match shared.checkK with
        | .ok sc =>
            let splan := X86.Layout.planForProgramK shared { relaxShort := true, alignLoops := true }
            (shared, sc, X86.BlockSharing.remapExports map exports, splan, some map)
        | .error _ => (program, checked0, exports, plan0, none)
      else (program, checked0, exports, plan0, none)
  | none => (program, checked0, exports, plan0, none)

/-- The laid-out typed program to a checked ELF object: `Program.checkK`, certified
bottom-up block sharing (`shareChecked`), compact E1 encoding (`EncodeCompact.encodeKWith`)
with E2's kernel-reducible stream check (`StreamCompact.checkWithStreamK`, proved sound via
`StreamCompact.checkWith_sound`), and the ELF writer with its validator (`ELF.writeCheckedK`).
`main` is the function whose wrapper is the entry symbol.

When `plan?` is `none`, defaults to monotonic `rel8` relaxation plus 16-byte loop
header alignment (`X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true }`),
which coincides definitionally with `layWith`'s plan under the default `layoutOpts`. -/
def finish (main : Lir.FunId) (stacked : Stacking.Stacked) (program : X86.Program)
    (exports : List (String × X86.BlockId)) (provenance : X86.ELF.Provenance)
    (plan? : Option X86.Compact.EncodingPlan := none) :
    Except Error Artifact := do
  let checked0 ← program.checkK.mapError .check
  let plan0 := plan?.getD (X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true })
  let (program, checked, exports, plan, _) := shareChecked program checked0 exports plan0
  let stream ← (X86.StreamCompact.encodeKWith checked plan).mapError .stream
  let some entry := stacked.exports.find? (·.fn == main) | throw (.stacking .noEntry)
  let object ← (X86.ELF.writeCheckedK
    { encoded := stream.output, entryBlock := program.entry, exportName := entry.symbol,
      exports := exports.filter (·.1 != entry.symbol), provenance }).mapError .elf
  pure { stacked, program, checked, plan, encoded := stream.output, object := object.bytes,
         exportName := entry.symbol, exports }

/-- Compiled twin of `shareChecked`: defers computing the fallback
`planForProgramK program` until block sharing does not produce a smaller
checked program, avoiding a wasted relaxation pass whenever sharing shrinks
the block count. -/
def shareCheckedFast (program : X86.Program) (checked0 : X86.Checked)
    (exports : List (String × X86.BlockId)) (plan? : Option X86.Compact.EncodingPlan) :
    X86.Program × X86.Checked × List (String × X86.BlockId) × X86.Compact.EncodingPlan × Option (Array Nat) :=
  match X86.BlockSharing.shareProgramChecked program with
  | some (shared, map) =>
      if shared.blocks.size < program.blocks.size then
        match shared.checkK with
        | .ok sc =>
            let splan := X86.Layout.planForProgramK shared { relaxShort := true, alignLoops := true }
            (shared, sc, X86.BlockSharing.remapExports map exports, splan, some map)
        | .error _ =>
            let plan0 := plan?.getD (X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true })
            (program, checked0, exports, plan0, none)
      else
        let plan0 := plan?.getD (X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true })
        (program, checked0, exports, plan0, none)
  | none =>
      let plan0 := plan?.getD (X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true })
      (program, checked0, exports, plan0, none)

theorem shareChecked_eq_fast (program : X86.Program) (checked0 : X86.Checked)
    (exports : List (String × X86.BlockId)) (plan? : Option X86.Compact.EncodingPlan) :
    shareChecked program checked0 exports
        (plan?.getD (X86.Layout.planForProgramK program { relaxShort := true, alignLoops := true })) =
      shareCheckedFast program checked0 exports plan? := rfl

/-- Compiled twin of `finish` (`finish_csimp`): only runs `planForProgramK` on
the unshared program when `shareCheckedFast` keeps it. -/
def finishFast (main : Lir.FunId) (stacked : Stacking.Stacked) (program : X86.Program)
    (exports : List (String × X86.BlockId)) (provenance : X86.ELF.Provenance)
    (plan? : Option X86.Compact.EncodingPlan := none) :
    Except Error Artifact := do
  let checked0 ← program.checkK.mapError .check
  let (program, checked, exports, plan, _) := shareCheckedFast program checked0 exports plan?
  let stream ← (X86.StreamCompact.encodeKWith checked plan).mapError .stream
  let some entry := stacked.exports.find? (·.fn == main) | throw (.stacking .noEntry)
  let object ← (X86.ELF.writeCheckedK
    { encoded := stream.output, entryBlock := program.entry, exportName := entry.symbol,
      exports := exports.filter (·.1 != entry.symbol), provenance }).mapError .elf
  pure { stacked, program, checked, plan, encoded := stream.output, object := object.bytes,
         exportName := entry.symbol, exports }

@[csimp] theorem finish_csimp : @finish = @finishFast := by
  funext main stacked program exports provenance plan?
  rfl

/-- A symbol two exports share, if any (the first export's, in order). -/
def sharedSymbol? : List Stacking.Export → Option String
  | [] => none
  | e :: rest => if rest.any (·.symbol == e.symbol) then some e.symbol else sharedSymbol? rest

/-- Every export has its own symbol. `finish` lists the further exports
without the entry symbol, so an export sharing the entry's symbol would be
dropped and its symbol would run `main`'s wrapper; `Rt.symbolOf` replaces
characters, so distinct root names can share a symbol. The recheck path
runs the same check (`Recheck.checkSymbols`, `stacking.symbols`). -/
def checkSymbols (exports : List Stacking.Export) : Except Error Unit :=
  match sharedSymbol? exports with
  | none => pure ()
  | some s => .error (.symbols s)

/-- Xl to a checked ELF object exporting every export's wrapper, `main`'s
as the entry symbol; declined if two exports share a symbol. -/
def emit (p : LProgram) (cfg : Config) : Except Error Artifact := do
  let (stacked, program, exports, plan) ← layWith p cfg
  checkSymbols stacked.exports
  finish p.main stacked program exports cfg.provenance (some plan)

/-- Lir to an ELF object: selection, the given allocator, then `emit`. -/
def compileWith (alloc : VProgram → Except String LProgram) (p : Lir.Program) (cfg : Config) :
    Except Error Artifact := do
  let (xv, _) ← (Select.runFor cfg.isa p).mapError fun e => .select s!"{e.form}: {e.reason}"
  let xl ← (alloc xv).mapError .alloc
  emit xl cfg

/-- Lir to an ELF object with the register allocation: linear scan, validated,
falling back to all slots per function (`Alloc.run`). -/
def compile (p : Lir.Program) (cfg : Config) : Except Error Artifact :=
  compileWith (fun xv => (·.program) <$> Alloc.run cfg.env xv) p cfg

/-- Lir to an ELF object with validated SSA optimization (`Lir.Opt.run`),
selection, the given allocator, then `emit`. -/
def compileOptWith (alloc : VProgram → Except String LProgram) (p : Lir.Program) (cfg : Config) :
    Except Error Artifact :=
  compileWith alloc (Lir.Opt.run p) cfg

/-- Lir to an ELF object with validated SSA optimization (`Lir.Opt.run`)
followed by `Backend.compile`. -/
def compileOpt (p : Lir.Program) (cfg : Config) : Except Error Artifact :=
  compile (Lir.Opt.run p) cfg

/-- Lir to an ELF object using an externally supplied optimized `Lir.Program`
certificate `cert`, checked by `Lir.Opt.validateCert` before `Backend.compile`. -/
def compileWithOptCert (cert : Lir.Program) (p : Lir.Program) (cfg : Config) :
    Except Error Artifact := do
  let q ← (Lir.Opt.validateCert p cert).mapError .select
  compile q cfg

end IxCC.Backend
