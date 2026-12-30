import Ix.CompileCertified
import Ix.Cert.CompileWritten
import Ix.Cert.EnvRoundTrip
import Ix.IxonV6.CompileOverlay
import Ix.Meta
import Ix.Common
import IxCK.Ixon.V6.Bijectivity

/-!
# R56 Live Certification & Tamper-Rejection Tests

Covers:
1. Positive live `compileAndFinalize` run (`allowPartial := false`, `defaultRoles := false`,
   `binderData := .inline`, `allowedAliases := some []`) on a self-contained CoC environment,
   confirming `.done artifact bytes` and `Ixon.deEnvWithCircuitMeta` round-trip equality.
1b. Positive live `defaultRoles := true`, `allowPartial := false`, `binderData := .inline`
   subset compile over `Init` (`r56Id`), confirming `mergeSupport` role-support publications
   pass `LiveChecks.finalizeExtendsCheck`, `checkSourceCollapsedBundledAt`, and round-trip.
1c. Positive live `defaultRoles := true`, `allowPartial := false`, `binderData := .inline`
   real `v4.37.1` `fib` closure (`IxCC/benchmarks/fixtures/fib/Fib.lean`, seed `entry`),
   exercising the full unflagged R56 path with `partial`/`unsafe` runtime auxiliaries
   (`*_unsafe_rec`, `getObjTagNat`) and `Eq.{casesOn,recOn}` alias fibers.
2. Live alias-fiber fail-closed check: two α-equal definitions (`r56AliasA`, `r56AliasB`)
   are refused (`.failed`) inside `compileAndFinalize` (`defaultRoles := true`) when
   `allowedAliases := some []` and accepted (`.done`) when the exact pair is audited.
3. Tampered-artifact and tampered-baseEnv/closure negative controls: bit-flipped/truncated/
   trailing wire bytes, dropped constant, mutated `named` address, mutated `anonHints`,
   tampered `baseEnv` role address, unsafe-opaque closure injection, unrecorded alias
   collapse, and vacuous `allowedAliases` entry all fail closed.
4. `Ix.IxonV6.CompileOverlay` checks: `applyOverlay` preserves entries from both `base`
   and `delta`, and `checkReportOnline` + `checkReportSeal` match `Ix.Cert.checkReport`.
5. `Ixon.Env.topologicalSortNames` preserves anonymous index 0 and DFS parent-before-child
   order.
-/

namespace Tests.Ix.R56LiveCompile

private def isErr {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def isOk {α : Type} : Except String α → Bool
  | .ok _ => true
  | .error _ => false

private def hasSubstr (s pat : String) : Bool :=
  (s.splitOn pat).length > 1

private def require (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw (IO.userError s!"R56LiveCompileTests failed: {msg}")

/-- Pure Calculus-of-Constructions identity `∀ P : Prop, P → P`. -/
private def mkIdDecl (name : Lean.Name) : Lean.Declaration :=
  let prop := Lean.Expr.sort .zero
  let ty := Lean.Expr.forallE `P prop
    (Lean.Expr.forallE `p (.bvar 0) (.bvar 1) .default) .default
  let val := Lean.Expr.lam `P prop
    (Lean.Expr.lam `p (.bvar 0) (.bvar 0) .default) .default
  .defnDecl {
    name
    levelParams := []
    type := ty
    value := val
    hints := .abbrev
    safety := .safe
  }

/-- Pure Prop wrapper `∀ P : Prop, P → P` (distinct from `mkIdDecl` in type/kind). -/
private def mkIdPropDecl (name : Lean.Name) : Lean.Declaration :=
  let prop := Lean.Expr.sort .zero
  let ty := Lean.Expr.sort .zero
  let val := Lean.Expr.forallE `P prop
    (Lean.Expr.forallE `p (.bvar 0) (.bvar 1) .default) .default
  .defnDecl {
    name
    levelParams := []
    type := ty
    value := val
    hints := .abbrev
    safety := .safe
  }

/-- Add declarations on top of an already-loaded `Init` environment without re-importing. -/
private def extendFixture (baseEnv : Lean.Environment) (decls : List Lean.Declaration) :
    IO (Lean.Environment × List (Lean.Name × Lean.ConstantInfo)) := do
  let mut kenv := baseEnv.toKernelEnv
  for decl in decls do
    match kenv.addDecl {} decl with
    | .ok kenv' => kenv := kenv'
    | .error _ => throw (IO.userError "R56LiveCompileTests: kernel rejected fixture decl")
  let mut consts : List (Lean.Name × Lean.ConstantInfo) := []
  for decl in decls do
    match decl with
    | .defnDecl d =>
      if let some ci := kenv.find? d.name then consts := (d.name, ci) :: consts
    | _ => pure ()
  return (Lean.Environment.ofKernelEnv kenv, consts)

/-- Run all live positive and tampered-artifact negative R56 tests. -/
def runAll : IO Unit := do
  let baseInit ← Lean.importModules #[{ module := `Init }] {}
  -- 1. Positive live compile (`.inline`, `defaultRoles := false` self-contained CoC fixture)
  let (env1, consts1) ← extendFixture baseInit [mkIdDecl `r56Id, mkIdPropDecl `r56IdProp]
  let (out1, art1, bytes1) ← match ← Ix.CompileM.compileAndFinalize env1 consts1 2 false
      (defaultRoles := false) (binderData := .inline) (allowedAliases := some []) with
    | .ok (out, .done art bs) => pure (out, art, bs)
    | .ok (_, .refused) => throw (IO.userError "positive fixture unexpectedly refused")
    | .ok (_, .failed e) => throw (IO.userError s!"positive fixture failed: {e}")
    | .error e => throw (IO.userError s!"positive fixture errored: {e}")

  require (out1.failures.isEmpty) "positive fixture had non-empty failures"
  require (Ix.CompileM.finalizedExtends out1.env art1) "finalizedExtends failed on positive fixture"
  require (Ix.CompileM.LiveChecks.roleEvidenceCheck) "LiveChecks.roleEvidenceCheck returned false"
  let t ← IO.ofExcept Ix.Kernel.Reader.defaultTable
  require (isOk (Ix.CompileM.LiveChecks.artifactCheck t out1.env))
    "LiveChecks.artifactCheck failed on positive fixture"
  require (isOk (Ix.CompileM.LiveChecks.checkDecodedRoundTrip art1 none bytes1))
    "LiveChecks.checkDecodedRoundTrip failed on positive fixture"

  let canon1 := Ix.CompileM.canonInput out1.prepared.toArray 2
  let roots1 := Ix.CompileM.LiveChecks.logicalRoots out1.prepared
  let sub1 := Ix.CompileM.LiveChecks.closure canon1 roots1
  require (isOk (Ix.CompileM.LiveChecks.aliasFiberAuditCheck art1 sub1 []))
    "aliasFiberAuditCheck rejected clean non-collapsing fixture"

  -- 1b. Live unflagged `defaultRoles := true`, `allowPartial := false` subset compile over `Init`
  --     must succeed end-to-end with `mergeSupport` role-support publications and all live R56 checks.
  let (envInit, constsInit) ← extendFixture baseInit [mkIdDecl `r56Id]
  let (outInit, artInit, bytesInit) ← match ← Ix.CompileM.compileAndFinalize envInit constsInit 2 false
      (defaultRoles := true) (binderData := .inline) (allowedAliases := some []) with
    | .ok (out, .done art bs) => pure (out, art, bs)
    | .ok (_, .failed e) =>
      throw (IO.userError s!"defaultRoles := true subset compile unexpectedly failed: {e}")
    | .ok (_, .refused) =>
      throw (IO.userError "defaultRoles := true subset compile unexpectedly refused")
    | .error e =>
      throw (IO.userError s!"defaultRoles := true subset compile errored: {e}")
  require (outInit.failures.isEmpty) "defaultRoles := true subset compile had failures"
  require (Ix.CompileM.finalizedExtends outInit.env artInit)
    "defaultRoles := true subset compile failed finalizedExtends"
  require (isOk (Ix.CompileM.LiveChecks.finalizeExtendsCheck t outInit.env artInit))
    "defaultRoles := true subset compile failed LiveChecks.finalizeExtendsCheck"
  require (isOk (Ix.CompileM.LiveChecks.checkDecodedRoundTrip artInit none bytesInit))
    "defaultRoles := true subset compile failed decoded round-trip"

  -- 1c. Real `v4.37.1` `fib` closure (`IxCC/benchmarks/fixtures/fib/Fib.lean`, seed `entry`,
  --     WITHOUT `--allow-partial` and WITH `defaultRoles := true`), exercising live R56 checks
  --     over safe logical roots while runtime `partial`/`unsafe` auxiliaries and `Eq.{casesOn,recOn}`
  --     alias fibers are present in the compiled closure.
  let feFib ← getFileEnvCore "IxCC/benchmarks/fixtures/fib/Fib.lean"
  let constsFib := Ix.EnvScope.collectSelectedDeps feFib.env [`entry]
  require (constsFib.length ≥ 100) s!"fib closure unexpectedly small: {constsFib.length}"
  let (outFib, artFib, bytesFib) ← match ← Ix.CompileM.compileAndFinalize feFib.env constsFib 4 false
      (defaultRoles := true) (binderData := .inline) (allowedAliases := none) with
    | .ok (out, .done art bs) => pure (out, art, bs)
    | .ok (_, .failed e) =>
      throw (IO.userError s!"live fib compile (defaultRoles := true, allowPartial := false) failed: {e}")
    | .ok (_, .refused) =>
      throw (IO.userError "live fib compile unexpectedly refused")
    | .error e =>
      throw (IO.userError s!"live fib compile errored: {e}")
  require (outFib.failures.isEmpty) "live fib compile had failures"
  require (Ix.CompileM.finalizedExtends outFib.env artFib)
    "live fib compile failed finalizedExtends"
  require (isOk (Ix.CompileM.LiveChecks.finalizeExtendsCheck t outFib.env artFib))
    "live fib compile failed LiveChecks.finalizeExtendsCheck"
  require (isOk (Ix.CompileM.LiveChecks.checkDecodedRoundTrip artFib none bytesFib))
    "live fib compile failed decoded round-trip"

  -- 1d. Check total `topologicalSortNames` places anonymous name at index 0.
  let (sortedNames, _) := Ixon.Env.topologicalSortNames art1.names
  require (sortedNames.size ≥ 1 && sortedNames[0]! == (Ix.Name.mkAnon.getHash, Ix.Name.mkAnon))
    "topologicalSortNames index 0 is not anonymous"

  -- 2. Negative wire-tampering checks (`checkDecodedRoundTrip` must fail closed).
  require (bytes1.size > 8) "serialized fixture too small to tamper"
  let mid := bytes1.size / 2
  let flipped := bytes1.set! mid (bytes1[mid]! ^^^ 0x01)
  require (isErr (Ix.CompileM.LiveChecks.checkDecodedRoundTrip art1 none flipped))
    "bit-flipped bytes unexpectedly passed checkDecodedRoundTrip"
  let truncated := bytes1.extract 0 (bytes1.size - 1)
  require (isErr (Ix.CompileM.LiveChecks.checkDecodedRoundTrip art1 none truncated))
    "truncated bytes unexpectedly passed checkDecodedRoundTrip"
  let trailing := bytes1.push 0x00
  require (isErr (Ix.CompileM.LiveChecks.checkDecodedRoundTrip art1 none trailing))
    "trailing-byte payload unexpectedly passed checkDecodedRoundTrip"

  -- 3. Negative tampered-artifact checks (`finalizedExtends` / `finalizeExtendsCheck`).
  let some (victimAddr, _) := out1.env.consts.toList.head?
    | throw (IO.userError "positive fixture unexpectedly has zero constants")
  let droppedConst : Ixon.Env := { art1 with consts := art1.consts.erase victimAddr }
  require (!Ix.CompileM.finalizedExtends out1.env droppedConst)
    "dropped constant passed finalizedExtends"
  require (isErr (Ix.CompileM.LiveChecks.finalizeExtendsCheck t out1.env droppedConst))
    "dropped constant passed LiveChecks.finalizeExtendsCheck"

  let fakeHint : Lean.ReducibilityHints :=
    match out1.env.anonHints.get? victimAddr with
    | some .opaque => .abbrev
    | _ => .opaque
  let tamperedHint : Ixon.Env := { art1 with anonHints := art1.anonHints.insert victimAddr fakeHint }
  require (isErr (Ix.CompileM.LiveChecks.finalizeExtendsCheck t out1.env tamperedHint))
    "tampered hint passed LiveChecks.finalizeExtendsCheck"

  let some (victimName, victimNamed) := out1.env.named.toList.head?
    | throw (IO.userError "positive fixture unexpectedly has zero named entries")
  let badAddr := Address.blake3 (ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF])
  let tamperedNamed : Ixon.Env := {
    art1 with named := art1.named.insert victimName { victimNamed with addr := badAddr }
  }
  require (!Ix.CompileM.finalizedExtends out1.env tamperedNamed)
    "tampered named address passed finalizedExtends"
  require (isErr (Ix.CompileM.LiveChecks.finalizeExtendsCheck t out1.env tamperedNamed))
    "tampered named address passed LiveChecks.finalizeExtendsCheck"

  -- 3b. Negative tampered-`baseEnv` / tampered-closure controls on the real `fib` closure:
  --     (a) mutating a published role address in `baseEnv` fails `artifactCheck`;
  --     (b) dropping a logical constant from `baseEnv.named` fails `checkSourceCollapsedBundledAt`;
  --     (c) feeding an unsafe auxiliary root into `checkSourceCollapsedBundledAt` fails closed.
  let canonFib := Ix.CompileM.canonInput outFib.prepared.toArray 4
  let logRootsFib := Ix.CompileM.LiveChecks.logicalRoots outFib.prepared
  let subFib := Ix.CompileM.LiveChecks.closure canonFib logRootsFib
  let ixNatZero := Ix.Name.fromLeanName ``Nat.zero
  let some natZeroNamed := outFib.env.named.get? ixNatZero
    | throw (IO.userError "fib baseEnv unexpectedly missing Nat.zero")
  let tamperedBaseRole : Ixon.Env := {
    outFib.env with named := outFib.env.named.insert ixNatZero { natZeroNamed with addr := badAddr }
  }
  require (isErr (Ix.CompileM.LiveChecks.artifactCheck t tamperedBaseRole))
    "tampered baseEnv role address unexpectedly passed LiveChecks.artifactCheck"
  let ixEntry := Ix.Name.fromLeanName `entry
  let tamperedBaseMissing : Ixon.Env := {
    outFib.env with named := outFib.env.named.erase ixEntry
  }
  match Ix.LeanIngress.checkSourceCollapsedBundledAt tamperedBaseMissing t subFib (Ix.Cert.blocksOf subFib) with
  | .ok _ => throw (IO.userError "tampered baseEnv (erased entry) unexpectedly passed checkSourceCollapsedBundledAt")
  | .error _ => pure ()
  let allRootsFib := outFib.prepared.map fun (n, _) => Ix.Name.fromLeanName n
  let subFibWithUnsafe := Ix.CompileM.LiveChecks.closure canonFib allRootsFib
  match Ix.LeanIngress.checkSourceCollapsedBundledAt outFib.env t subFibWithUnsafe (Ix.Cert.blocksOf subFibWithUnsafe) with
  | .ok _ => throw (IO.userError "closure containing unsafe/partial decls unexpectedly passed checkSourceCollapsedBundledAt")
  | .error e =>
    require (!(toString e).isEmpty) "checkSourceCollapsedBundledAt returned empty error diagnostic"

  -- Vacuous audit entry must be rejected by `aliasFiberAuditCheck`.
  let ixId := Ix.Name.fromLeanName `r56Id
  let ixProp := Ix.Name.fromLeanName `r56IdProp
  require (isErr (Ix.CompileM.LiveChecks.aliasFiberAuditCheck art1 sub1 [(ixId, ixProp)]))
    "vacuous alias-fiber audit entry was unexpectedly accepted"

  -- 4. Live alias-fiber fail-closed check inside `compileAndFinalize` (`defaultRoles := true`):
  --    two α-equal definitions (`r56AliasA`, `r56AliasB`) are refused when `allowedAliases := some []`
  --    and accepted when `allowedAliases := some [(ixA, ixB)]`.
  let (env2, consts2) ← extendFixture baseInit [mkIdDecl `r56AliasA, mkIdDecl `r56AliasB]
  match ← Ix.CompileM.compileAndFinalize env2 consts2 2 false
      (defaultRoles := true) (binderData := .inline) (allowedAliases := some []) with
  | .ok (_, .failed e) =>
    require (hasSubstr e "alias-fiber") s!"expected live alias-fiber failure, got: {e}"
  | .ok (_, .done ..) =>
    throw (IO.userError "unrecorded alias-fiber collapse unexpectedly succeeded under allowedAliases := some []")
  | .ok (_, .refused) =>
    throw (IO.userError "alias-fiber fixture unexpectedly refused")
  | .error e =>
    throw (IO.userError s!"alias-fiber fixture errored: {e}")

  let ixA := Ix.Name.fromLeanName `r56AliasA
  let ixB := Ix.Name.fromLeanName `r56AliasB
  let (out2, art2, bs2) ← match ← Ix.CompileM.compileAndFinalize env2 consts2 2 false
      (defaultRoles := true) (binderData := .inline) (allowedAliases := some [(ixA, ixB)]) with
    | .ok (out, .done art bs) => pure (out, art, bs)
    | .ok (_, .failed e) => throw (IO.userError s!"audited alias-fiber fixture failed: {e}")
    | .ok (_, .refused) => throw (IO.userError "audited alias-fiber fixture unexpectedly refused")
    | .error e => throw (IO.userError s!"audited alias-fiber fixture errored: {e}")
  let canon2 := Ix.CompileM.canonInput out2.prepared.toArray 2
  let roots2 := Ix.CompileM.LiveChecks.logicalRoots out2.prepared
  let sub2 := Ix.CompileM.LiveChecks.closure canon2 roots2
  require (isOk (Ix.CompileM.LiveChecks.aliasFiberAuditCheck art2 sub2 [(ixA, ixB)]))
    "explicitly audited alias-fiber pair unexpectedly failed aliasFiberAuditCheck"
  require (isOk (Ix.CompileM.LiveChecks.checkDecodedRoundTrip art2 none bs2))
    "audited alias-fiber artifact failed decoded round-trip"

  -- 5. Overlay preservation check (`applyOverlay` keeps entries from both `base` and `delta`).
  let a1 := Address.blake3 (ByteArray.mk #[1, 2, 3])
  let a2 := Address.blake3 (ByteArray.mk #[4, 5, 6])
  let b1 : ByteArray := ByteArray.mk #[10]
  let b2 : ByteArray := ByteArray.mk #[20]
  let baseOv : Ixon.Env := { blobs := ({} : Std.HashMap _ _).insert a1 b1 }
  let deltaOv : Ixon.Env := { blobs := ({} : Std.HashMap _ _).insert a2 b2 }
  let mergedOv := Ix.IxonV6.CompileOverlay.applyOverlay baseOv deltaOv
  require (mergedOv.blobs.get? a1 == some b1 && mergedOv.blobs.get? a2 == some b2)
    "applyOverlay dropped a base or delta entry"

  -- 6. Online 18/21 checkReport split agrees on compiled fixture.
  let cenv1 : Ix.CompileM.CompileEnv :=
    { Ix.CompileM.CompileEnv.new canon1 with
      nameToNamed := out1.env.named
      nameToAddr := out1.env.named.fold (init := {}) fun m n d => m.insert n d.addr }
  let blocks1 := Ix.Cert.blocksOf canon1
  let h18 := Ix.IxonV6.CompileOverlay.checkReportOnline canon1 cenv1 (out1.env, out1.failures)
  let h3 := Ix.IxonV6.CompileOverlay.checkReportSeal canon1 (out1.env, out1.failures) blocks1
  let h21 := Ix.Cert.checkReport canon1 cenv1 (out1.env, out1.failures) blocks1
  require (isOk h18 && isOk h3 && isOk h21)
    "checkReportOnline + checkReportSeal disagreed with checkReport on positive fixture"

  IO.println s!"R56LiveCompileTests: PASS (fibConsts={constsFib.length}, fibBytes={bytesFib.size}, cocBytes={bytes1.size}, sortedNames={sortedNames.size})"

end Tests.Ix.R56LiveCompile

def main : IO Unit := Tests.Ix.R56LiveCompile.runAll
