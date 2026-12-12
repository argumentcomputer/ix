import IxCCAiur.IxVM.Entry
import IxCCAiur.IxVM.PureVerify
import IxCCAiur.Driver
import IxCK.Kernel.Audit.Runtime

/-! # Runtime Closure Audit for Compiled `IxVM` and Typed Aiur Lowering

`#print axioms` checks the logical definitions, not the compiled code that runs
in their place. Modeled on `Ix.RoleBinding.ArtifactAudit` and
`Ix.Cert.RuntimeAudit`, this module walks the compiled IR (and inlined logical
bodies) reachable from the compiled `IxVM` verifier entrypoints and the typed
`Fir → Formal Aiur` lowering driver via `Ix.Kernel.Audit.checkRuntimeWith`,
rejecting any unruled `@[extern]`, `implemented_by`, `unsafe`, `@[csimp]`, or
`partial` replacement outside `Init` and `Std`:

1. **`IxCCAiur.IxVM.Entry.verifyContains` and `IxCCAiur.IxVM.Entry.verifyReveal`:**
   Pure first-order wire decoders and hash checks (`standaloneEntryRulings`):
   zero `partial`, zero `unsafe`, zero `@[extern]`, zero `implemented_by`, zero
   project `@[csimp]`. Only ambient standard-axiom-proved `Mathlib` `@[csimp]`
   equations (installed on `Init` recursors by `Mathlib.Util.CompileInductive`
   in the combined environment importing `IxCCAiur.Driver`) are admitted via
   `csimpModules := #[`Mathlib]`; `prefixes` remains strictly `#[`Init, `Std]`.
2. **`IxCCAiur.IxVM.Entry.verifyClaim`:**
   Invokes the certified `IxCK` kernel checker (`IxCK.Kernel.Checker`,
   `Silent`, `FinalCheck`). Admits strictly the audited `IxCK` kernel runtime
   rulings (`verifyClaimRulings`):
   - the 4 `IxCK` `@[computed_field]` inductive types (`Level`, `Expr`,
     `Name`, `Key`);
   - `@[csimp]` replacements declared under `IxCK.Kernel` (and ambient
     `Mathlib.Util.CompileInductive` equations on `Init` recursors), each
     verified by `checkRuntimeWith` to depend solely on `[propext,
     Classical.choice, Quot.sound]`;
   - `Init`'s pointer/exclusivity primitives and the single proof-obligated
     `implemented_by` pair `(Ix.Kernel.withExclusive,
     Ix.Kernel.withExclusiveUnsafe)` (`k true = k false`).

   Admits **zero** `@[extern]` substitutions (`assumed := #[]`), **zero**
   `partial` definitions (`partialModules := #[]`), **zero** `Blake3.Rust.*`
   FFI symbols, **zero** `IxCK.Ixon.Codec` replacements, and **zero**
   `IxCK.Kernel.BasisGen` elaboration helpers. Circuit I/O and BLAKE3
   placeholders in `IxCCAiur.IxVM.Wire` are pure total Lean functions replaced
   only during circuit lowering (`IxCCAiur.IxVM.Schedule` and
   `IxCCAiur.CompressionIntrinsics`); they introduce no Lean runtime `@[extern]`.
3. **`IxCC.AiurBackend.Driver.lowerTyped`:**
   The typed `Fir → Formal Aiur` lowering pipeline (`FuelErase`,
   `DeadFieldErase`, `PolyFunSpecialize`, `SplitFastpath`, `TypedRep`,
   `GuessLower`, `BigNatLower`, `CompressionIntrinsics`, `*PrimLink`,
   `FieldLower`, `InlineFuse`, `PartialEval`). Admits **zero** `@[extern]`
   symbols (`Aiur.Trace.FFI`, `Aiur.Execution.FFI`, and `Blake3.Rust` are
   strictly outside its closure), **zero** `unsafe`, **zero** `implemented_by`,
   **zero** project `@[csimp]` (only ambient standard-axiom-proved `Mathlib`
   `@[csimp]`s on `Init` recursors/`SizeOf` helpers), and only the
   compiler-generated `deriving Repr` diagnostic formatters
   (`lowerTypedRulings.partialModules`: `IxCC.Key`, `IxCC.Shape.Basic`,
   `Aiur.Generic.AST`), matching `IxCCTests.Recheck.Audit`.

## Linker Boundary

No executable (`ixcc-aiur`, `ix`) imports this module:
`IxCK.Kernel.Audit.Runtime`'s negative controls declare an undefined
`@[extern "ix_kernel_audit_control"]` symbol, so linking it into a binary fails.
Instead, `IxCCAiur.IxVM.RuntimeAudit` is listed as a library root in
`IxCCAiur/lakefile.toml` so `lake -d IxCCAiur build IxCCAiur` builds it under
`warningAsError = true` and `Scripts/KernelReplay.lean` replays it cleanly. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.RuntimeAudit

/-- Runtime rulings for pure first-order standalone `Contains`/`Reveal`
entrypoints: zero project-level replacements of any kind. Admits only
standard-axiom-proved `Mathlib` `@[csimp]` equations on `Init` recursors
registered by `Mathlib.Util.CompileInductive` in the shared environment
(`prefixes` stays strictly `#[`Init, `Std]`). -/
def standaloneEntryRulings : Ix.Kernel.Audit.RuntimeRulings where
  csimpModules := #[`Mathlib]

/-- Runtime rulings for `IxCCAiur.IxVM.Entry.verifyClaim`: strictly the
audited `IxCK` kernel `@[computed_field]` overrides, standard-axiom proved
`IxCK.Kernel` `@[csimp]` replacements (plus ambient `Mathlib` `compile_inductive`
`@[csimp]`s on `Init` recursors), and the proof-obligated `withExclusive`
pair. Zero `partial`, zero project `@[extern]`, zero `assumed` substitutions. -/
def verifyClaimRulings : Ix.Kernel.Audit.RuntimeRulings where
  computedFieldTypes := #[`Ix.Kernel.Level, `Ix.Kernel.Expr, `Ix.Kernel.Name, `Ix.Kernel.Key]
  csimpModules := #[`IxCK.Kernel, `Mathlib]
  primitives := #[``withPtrEq, ``withPtrEqUnsafe, ``withPtrEqDecEq, ``withPtrAddr,
    ``withPtrAddrUnsafe, ``ptrEq, ``ptrAddrUnsafe, ``isExclusiveUnsafe]
  implementations := #[(`Ix.Kernel.withExclusive, `Ix.Kernel.withExclusiveUnsafe)]

/-- Runtime rulings for `IxCC.AiurBackend.Driver.lowerTyped`: zero `@[extern]`,
zero `unsafe`, zero `implemented_by`, zero project `@[csimp]` (only ambient
standard-axiom-proved `Mathlib` `compile_inductive` `@[csimp]`s on `Init`
recursors/`SizeOf` helpers), zero `assumed` substitutions, and only the
compiler-generated `deriving Repr` helpers on recursive AST/shape/key types
used in error-diagnostic strings (`IxCC.Key`, `IxCC.Shape.Basic`,
`Aiur.Generic.AST`). -/
def lowerTypedRulings : Ix.Kernel.Audit.RuntimeRulings where
  csimpModules := #[`Mathlib]
  partialModules := #[`IxCC.Key, `IxCC.Shape.Basic, `Aiur.Generic.AST]

/-- Pure first-order standalone entrypoints audited under `standaloneEntryRulings`. -/
def standaloneEntryRoots : Array Lean.Name :=
  #[``IxCCAiur.IxVM.Entry.verifyContains, ``IxCCAiur.IxVM.Entry.verifyReveal]

/-- Compiled `IxVM` verifier roots invoking the certified `IxCK` kernel
(`verifyClaimRulings`): both the IO-intrinsic `Entry.verifyClaim` and the pure
parameter-taking `IxCCAiur.IxVM.verify` entrypoint. -/
def kernelEntryRoots : Array Lean.Name :=
  #[``IxCCAiur.IxVM.Entry.verifyClaim, ``IxCCAiur.IxVM.verify]

/-- Typed compiler-driver roots audited under `lowerTypedRulings`. Extend this
array when a top-level verified key-derivation `build` entry is added. -/
def compilerDriverRoots : Array Lean.Name :=
  #[``IxCC.AiurBackend.Driver.lowerTyped]

/-- All audited roots for the standard-axiom boundary check. -/
def allAuditedRoots : Array Lean.Name :=
  standaloneEntryRoots ++ kernelEntryRoots ++ compilerDriverRoots

/-- Placeholder hash and circuit-IO stubs that MUST NEVER appear in the
transitive dependency closure of pure `IxCCAiur.IxVM.verify` (`H11`/`C3-3`). -/
def forbiddenPureVerifyConstants : Array Lean.Name :=
  #[``IxCCAiur.IxVM.Wire.blake3Hash,
    ``IxCCAiur.IxVM.Wire.blake3HashWords,
    ``IxCCAiur.IxVM.Wire.ioReadClaim,
    ``IxCCAiur.IxVM.Wire.ioReadChannel,
    ``IxCCAiur.IxVM.Wire.ioReadTag,
    ``IxCCAiur.IxVM.Wire.ioReadStream,
    ``IxCCAiur.IxVM.Wire.ioReadChannelWords,
    ``IxCCAiur.IxVM.Wire.ioReadChannelWords9,
    ``IxCCAiur.IxVM.Wire.ioReadTagWords,
    ``IxCCAiur.IxVM.Wire.ioReadTagWords9,
    ``IxCCAiur.IxVM.Wire.ioReadAuthClaim,
    ``IxCCAiur.IxVM.Wire.ioReadAuthChannel,
    ``IxCCAiur.IxVM.Wire.ioReadAuthChannel9,
    ``IxCCAiur.IxVM.ClaimVerify.hashLeaf33Circuit,
    ``IxCCAiur.IxVM.ClaimVerify.hashNode65Circuit,
    ``IxCCAiur.IxVM.ClaimVerify.hashProjSmallCircuit,
    ``IxCCAiur.IxVM.ClaimVerify.mutMemberProjAddrCircuit,
    ``IxCCAiur.IxVM.ClaimVerify.mutCtorProjAddrCircuit,
    ``IxCCAiur.IxVM.ClaimVerify.collectStandaloneRecsCircuit]

end IxCCAiur.IxVM.RuntimeAudit

/-! ## Pure Verifier Reachability Guard (`H11` / `C3-3`)

Compile-time proof that `IxCCAiur.IxVM.verify` reaches pure `blake3PureWords`
and has ZERO transitive references to placeholder `Wire.blake3Hash`,
`Wire.blake3HashWords`, circuit `Wire.ioRead*` stubs, or `*Circuit` hash helpers. -/

run_cmd do
  let env ← Lean.getEnv
  let st ← match Ix.Kernel.Audit.collect env ``IxCCAiur.IxVM.verify with
    | .ok st => pure st
    | .error e => Lean.throwError m!"{e}"
  unless st.visited.contains ``IxCCAiur.IxVM.blake3PureWords do
    Lean.throwError "sanity check failed: IxCCAiur.IxVM.verify does not reach blake3PureWords"
  let mut leaked : Array Lean.Name := #[]
  for forbidden in IxCCAiur.IxVM.RuntimeAudit.forbiddenPureVerifyConstants do
    unless env.contains forbidden do
      Lean.throwError m!"forbidden list contains unknown constant: {forbidden}"
    if st.visited.contains forbidden then
      leaked := leaked.push forbidden
  unless leaked.isEmpty do
    Lean.throwError m!"placeholder/circuit constants reached from IxCCAiur.IxVM.verify: {leaked}"

/-! ## Axiom Boundary Guards

Every safe declaration in the compiled `IxVM` verifier modules and every
audited root depends on no axiom beyond `[propext, Classical.choice,
Quot.sound]`. -/

#guard_module_axioms IxCCAiur.IxVM.Wire IxCCAiur.IxVM.IxonWire
  IxCCAiur.IxVM.ClaimVerify IxCCAiur.IxVM.PureVerify IxCCAiur.IxVM.Entry

run_cmd do
  let env ← Lean.getEnv
  for root in IxCCAiur.IxVM.RuntimeAudit.allAuditedRoots do
    let st ← match Ix.Kernel.Audit.collect env root with
      | .ok st => pure st
      | .error e => Lean.throwError m!"{e}"
    let extra := st.axioms.filter (!Ix.Kernel.Audit.logicalAxioms.contains ·)
    unless extra.isEmpty do
      Lean.throwError m!"non-standard axioms reached from {root}: {extra}"

/-! ## Runtime Closure Audits -/

-- First-order standalone `Contains` and `Reveal` entrypoints: zero project-level
-- replacements of any kind (`standaloneEntryRulings`).
run_cmd do
  Ix.Kernel.Audit.checkRuntimeWith
    IxCCAiur.IxVM.RuntimeAudit.standaloneEntryRoots
    #[`Init, `Std]
    IxCCAiur.IxVM.RuntimeAudit.standaloneEntryRulings

-- Full all-variant `IxVM::verify_claim` entrypoint: strictly `verifyClaimRulings`
-- (zero `partial`, zero project `@[extern]`, zero `assumed` substitutions).
run_cmd do
  Ix.Kernel.Audit.checkRuntimeWith
    IxCCAiur.IxVM.RuntimeAudit.kernelEntryRoots
    #[`Init, `Std]
    IxCCAiur.IxVM.RuntimeAudit.verifyClaimRulings

-- Typed `Fir → Formal Aiur` lowering driver: strictly `lowerTypedRulings`
-- (zero `@[extern]`, zero `unsafe`, zero `implemented_by`, zero `@[csimp]`).
run_cmd do
  Ix.Kernel.Audit.checkRuntimeWith
    IxCCAiur.IxVM.RuntimeAudit.compilerDriverRoots
    #[`Init, `Std]
    IxCCAiur.IxVM.RuntimeAudit.lowerTypedRulings
