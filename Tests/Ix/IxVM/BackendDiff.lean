import Ix.IxVM.ClaimHarness
import Ix.ClaimContext
import Ix.Cli.FormalAiur
import Ix.Cli.FormalKeys
import Ix.Aiur.Artifact
import Ix.Aiur.Invocation
import Tests.Ix.IxVM.Harness
import Tests.Ix.IxVM.Differential

/-!
# Differential runner: `ixvm-a` vs `ixvm-c`

Compares the circuit-mode verdicts of the two independent IxVM backends — handwritten Aiur
`ixvm-a` and certified compiled `ixvm-c` — on the exact same set of claim witnesses:

1. A corpus of Lean-accepted check targets compiled via `IxVM.ClaimHarness.loadSharedIxonEnv`
   (selected with `IX_DIFF_MODULES`, default `Init`, and sampled with `IX_DIFF_LIMIT`,
   default `16`, and `IX_DIFF_SEED`, default `0`; `IX_DIFF_LIMIT=0` runs the whole set),
   plus a binder-free positive-control constant (`sort0 : Type 0 := Prop`).
2. A set of malformed and adversarial inputs that **both** backends must actively reject
   (ill-typed `Sort 1 : Sort 0`, unsafe/partial definitions, out-of-bounds universe index,
   tampered channel-2 constant bytes, retired variant-9 claim `0xE8 0x01`, and a `Check`
   claim with reserved validator `8`).

## Fail-closed guarantees

* **Read-only resolution:** Neither `lake build` nor `cargo build` nor on-the-fly `.ixa`
  compilation is ever invoked (`allowAutoBuild := false`). If either backend artifact or the
  `ixvm-proof` host binary is missing (for example an `ixvm-c-*.ixa` cache miss / IX-36),
  the runner exits non-zero with a clear diagnostic naming the expected artifact.
* **No silent aliasing:** Resolves `ixvm-a` (`IX_AIUR_ARTIFACT` or pinned cache entry) and
  `ixvm-c` (`IX_IXVM_COMPILED_ARTIFACT` or pinned cache entry) separately without letting
  `ixvm-c` fall back to `IX_AIUR_ARTIFACT`, and rejects if both resolve to the same path or
  the same BLAKE3 digest.
* **Circuit-verdict mode:** Runs `ixvm-proof test` with `IX_AIUR_CIRCUIT_VERDICT=1` and
  checks `Tests.Ix.IxVM.circuitAcknowledgement` on stdout (requiring `> 0` enabled deferred
  assertions for `ixvm-a`, matching `Tests.Ix.IxVM.Harness`).
* **Strict verdict comparison:** Every case must be reported by both backends, both backends
  must agree, negative cases must not fail due to `missing hint` (and on `ixvm-c` must report
  `IxVM::verify_claim rejected`), and both must match the expected accept/reject verdict.

## TCB isolation

This module lives under `Tests/` and imports neither `IxVM_A*` nor `IxCC*` / `IxCCAiur*`;
both backends are executed strictly as compiled `.ixa` artifacts via `ixvm-proof test`.

Check read-only from the repository root:

```
lake env lean -DwarningAsError=true Tests/Ix/IxVM/BackendDiff.lean
```

Note: because `Ix.Address.blake3` and `Ix.IxVM.ClaimHarness` use the statically linked
`Blake3.Rust` FFI, executing `Tests.Ix.IxVM.BackendDiff.run` / `runWithEnv` against present
`.ixa` artifacts requires linking it into `IxTests` or a `lean_exe` (with `ix_rs` /
`blake3_rs` linked), just like `Tests.Ix.IxVM.Differential`. Plain `lake env lean --run`
checks artifact presence and fails closed on missing pinned cache entries before hashing,
but cannot invoke `Blake3.Rust` once an artifact file exists.
-/

set_option autoImplicit false

namespace Tests.Ix.IxVM.BackendDiff

open IxVM.ClaimHarness
open Tests.Ix.IxVM
open Tests.Ix.IxVM.Differential

/-! ## Backend Artifact & Host Resolution (Strictly Read-Only) -/

private def nonEmptyEnv (name : String) : IO (Option String) := do
  return (← IO.getEnv name).filter (!·.trimAscii.toString.isEmpty)

private def resolveIxvmAArtifact : IO String := do
  let explicit? ← nonEmptyEnv "IX_AIUR_ARTIFACT"
  try
    let (path, _) ← Ix.Cli.FormalAiur.targetPathWithPin default .ixvm
      (forceIxvmA := true) (allowAutoBuild := false) (allowEnvOverride := true)
    return path
  catch e =>
    if explicit?.isSome then throw e
    let cacheDir ← Ix.Cli.FormalAiur.artifactCacheDir
    let some pin ← Ix.Cli.FormalKeys.pinned? Ix.Cli.FormalKeys.ixvmAProgram
      | throw (IO.userError "missing ixvm-a artifact: set IX_AIUR_ARTIFACT=<PATH.ixa> (no `ixvm-a` pin in tools/formal-aiur.keys)")
    let cached := cacheDir / s!"ixvm-{pin.identity}.{Ix.AiurArtifact.extension}"
    if ← cached.pathExists then
      let _ ← Ix.AiurArtifact.admit "ixvm-a" cached.toString (some pin.identity)
      return cached.toString
    throw (IO.userError s!"missing ixvm-a artifact (expected {cached} matching pin {pin.identity}, \
      or set IX_AIUR_ARTIFACT=<PATH.ixa>); refusing to invoke `lake build` or export on the fly (IX-36)")

private def resolveIxvmCArtifact : IO String := do
  if let some p ← nonEmptyEnv "IX_IXVM_COMPILED_ARTIFACT" then
    let (resolved, _) ← Ix.Cli.FormalAiur.admitCompiledIxvmArtifact default p (allowEnvOverride := true)
    return resolved
  let some pin ← Ix.Cli.FormalKeys.pinned? Ix.Cli.FormalKeys.compiledIxvmProgram
    | throw (IO.userError "missing ixvm-c artifact: set IX_IXVM_COMPILED_ARTIFACT=<PATH.ixa> \
        (no `ixvm-c` pin in tools/formal-aiur.keys)")
  let cacheDir ← Ix.Cli.FormalAiur.artifactCacheDir
  let cached := cacheDir / s!"ixvm-c-{pin.identity}.{Ix.AiurArtifact.extension}"
  if ← cached.pathExists then
    let bytes ← IO.FS.readBinFile cached
    let actual := toString (Address.blake3 bytes)
    unless actual == pin.identity do
      throw (IO.userError s!"stale ixvm-c artifact {cached} (blake3 {actual} != pin {pin.identity}); \
        refusing to rebuild on the fly (IX-36)")
    let (resolved, _) ← Ix.Cli.FormalAiur.admitCompiledIxvmArtifact default cached.toString
      (allowEnvOverride := true)
    return resolved
  throw (IO.userError s!"missing ixvm-c artifact (expected {cached} matching pin {pin.identity}, \
    or set IX_IXVM_COMPILED_ARTIFACT=<PATH.ixa>); refusing to invoke `lake build` or `ixcc-aiur` \
    on the fly (IX-36)")

private def resolveHost : IO String := do
  if let some p ← nonEmptyEnv "IX_AIUR_HOST" then
    unless ← (System.FilePath.mk p).pathExists do
      throw (IO.userError s!"IX_AIUR_HOST does not exist: {p}")
    return p
  let root ← Ix.Cli.FormalAiur.repoRoot
  let path := root / "target" / "release" / "ixvm-proof"
  unless ← path.pathExists do
    throw (IO.userError s!"missing ixvm-proof host binary at {path}; set IX_AIUR_HOST or build with \
      `cargo build --release --locked -p ixvm --bin ixvm-proof --features parallel`")
  return path.toString

/-! ## Verdict Parsing for `ixvm-proof test` -/

inductive Verdict where
  | accepted
  | rejected (detail : String)
  | hostError (detail : String)
  | missing
  deriving BEq, Repr, Inhabited

def Verdict.isAccepted : Verdict → Bool
  | .accepted => true
  | _ => false

def Verdict.short : Verdict → String
  | .accepted => "accept"
  | .rejected _ => "reject"
  | .hostError d => s!"host-error({d})"
  | .missing => "missing"

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def parseCaseLine (line : String) (isIxvmC : Bool) : Option (String × Verdict) := do
  let body := (line.dropPrefix? "FAILED ").map (·.toString) |>.getD line
  let parts := body.splitOn ": "
  match parts with
  | label :: restHead :: restTail =>
    let rest := ": ".intercalate (restHead :: restTail)
    if rest.startsWith "accepted" then
      some (label, .accepted)
    else if rest.startsWith "rejected: " then
      let detail := (rest.dropPrefix? "rejected: ").map (·.toString) |>.getD rest
      if containsSubstr detail "missing hint" then
        some (label, .hostError detail)
      else if isIxvmC && !containsSubstr detail "IxVM::verify_claim rejected" then
        some (label, .hostError detail)
      else
        some (label, .rejected detail)
    else
      none
  | _ => none

private def runBatch (host artifact backendLabel : String) (isIxvmC : Bool)
    (cases : Array Case) : IO (Except String (Std.HashMap String Verdict)) := do
  IO.FS.withTempDir fun dir => do
    let ixtPath := dir / s!"backend-diff-{backendLabel}.ixt"
    let h ← IO.FS.Handle.mk ixtPath .write
    h.write Ix.AiurInvocation.casesHeader
    for c in cases do
      let c' :=
        if isIxvmC then
          let reason := if c.accept then none else some "IxVM::verify_claim rejected"
          { c with rejectsWith := reason, exercises := none, expectedFftCost := none, maxFftCost := none }
        else
          { c with rejectsWith := none, exercises := none, expectedFftCost := none, maxFftCost := none }
      h.write c'.encode
    h.write Ix.AiurInvocation.casesTrailer
    h.flush
    let out ← IO.Process.output {
      cmd := host
      args := #["test", artifact, ixtPath.toString]
      env := #[(circuitVerdictVar, some "1")]
    }
    match circuitAcknowledgement out.stdout with
    | none =>
      return .error s!"[{backendLabel}] host did not acknowledge circuit-verdict mode (exit {out.exitCode}): {out.stderr.trimAscii}"
    | some 0 =>
      if !isIxvmC then
        return .error s!"[{backendLabel}] host enabled 0 deferred assertions in circuit-verdict mode"
    | some _ => pure ()
    let mut verdicts : Std.HashMap String Verdict := {}
    for rawLine in out.stdout.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if line.isEmpty || line.startsWith "circuit verdict:" then continue
      if let some (label, v) := parseCaseLine line isIxvmC then
        verdicts := verdicts.insert label v
    -- If the host exited non-zero without printing all case verdicts, fail closed with stderr.
    if out.exitCode != 0 && verdicts.size < cases.size then
      return .error s!"[{backendLabel}] ixvm-proof exited {out.exitCode} after {verdicts.size}/{cases.size} cases: {out.stderr.trimAscii}"
    return .ok verdicts

/-! ## Synthetic Positive & Malformed Adversarial Cases -/

private def rawClaimWitness (claimBytes : ByteArray) : ClaimWitness :=
  let key := packedDigestKey (Address.blake3 claimBytes)
  let buf := (default : Aiur.IOBuffer).extend 0 key (claimBytes.data.map .ofUInt8)
  { funcName := `verify_claim, input := key, inputIOBuffer := buf }

private def storeOneConst (env : Ixon.Env) (c : Ixon.Constant) : Address × Ixon.Env :=
  let bytes := Ixon.serConstant c
  let a := Address.blake3 bytes
  (a, env.storeConst a c)

private def addrKeyBytes (a : Address) : Array Aiur.G :=
  a.hash.data.map .ofUInt8

private def buildMalformedCases : Except String (Array Case) := do
  let baseEnv ← withDefaultRoleBinding ({} : Ixon.Env)
  let ctx ← Ix.ClaimContext.ofEnv baseEnv true
  -- Positive control: binder-free `def sort0 : Type 0 := Prop`.
  let sort0Def : Ixon.Constant :=
    ⟨.defn ⟨.defn, .safe, {}, 0, .sort 1, .sort 0⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
  let (sort0Addr, env0) := storeOneConst baseEnv sort0Def
  let sort0Wit ← buildClaimWitness env0 (.check ctx sort0Addr none)
  -- Negative 1: ill-typed `Sort 1 : Sort 0`.
  let badSortDef : Ixon.Constant :=
    ⟨.defn ⟨.defn, .safe, {}, 0, .sort 0, .sort 1⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
  let (badSortAddr, env1) := storeOneConst baseEnv badSortDef
  let badSortWit ← buildClaimWitness env1 (.check ctx badSortAddr none)
  -- Negative 2: unsafe definition.
  let unsafeDef : Ixon.Constant :=
    ⟨.defn ⟨.defn, .unsaf, {}, 0, .sort 1, .sort 0⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
  let (unsafeAddr, env2) := storeOneConst baseEnv unsafeDef
  let unsafeWit ← buildClaimWitness env2 (.check ctx unsafeAddr none)
  -- Negative 3: partial definition.
  let partialDef : Ixon.Constant :=
    ⟨.defn ⟨.defn, .part, {}, 0, .sort 1, .sort 0⟩, #[], #[], #[.zero, .succ .zero], #[]⟩
  let (partialAddr, env3) := storeOneConst baseEnv partialDef
  let partialWit ← buildClaimWitness env3 (.check ctx partialAddr none)
  -- Negative 4: out-of-bounds universe index.
  let oobUnivDef : Ixon.Constant :=
    ⟨.defn ⟨.defn, .safe, {}, 0, .sort 5, .sort 0⟩, #[], #[], #[.zero], #[]⟩
  let (oobUnivAddr, env4) := storeOneConst baseEnv oobUnivDef
  let oobUnivWit ← buildClaimWitness env4 (.check ctx oobUnivAddr none)
  -- Negative 5: tampered channel-2 constant bytes (BLAKE3 mismatch on `sort0Def`).
  let rawSort0 := Ixon.serConstant sort0Def
  let last := rawSort0.size - 1
  let tampered := rawSort0.set! last (rawSort0[last]! ^^^ 0x01)
  let tamperedWit : ClaimWitness :=
    { sort0Wit with
      inputIOBuffer := sort0Wit.inputIOBuffer.extend 2 (addrKeyBytes sort0Addr) (tampered.data.map .ofUInt8) }
  -- Negative 6: retired variant-9 resource claim (`0xE8 0x01`, format 4, validator 2).
  let retiredBytes := ByteArray.mk (#[0xE8, 0x01, 0x04, 0x02] ++ Array.replicate 64 0x00)
  -- Negative 7: `Check` claim with reserved validator 8 (`0xE4 0x04 0x08 ...`).
  let badValBytes := ByteArray.mk
    (#[0xE4, 0x04, 0x08] ++ Array.replicate 32 0x00 ++ Array.replicate 32 0x00 ++ #[0x00] ++
     Array.replicate 32 0x00 ++ #[0x00])
  return #[
    { label := "ctrl/sort0-def", accept := true, witness := sort0Wit },
    { label := "malformed/type-mismatch-sort", accept := false, witness := badSortWit },
    { label := "malformed/unsafe-defn", accept := false, witness := unsafeWit },
    { label := "malformed/partial-defn", accept := false, witness := partialWit },
    { label := "malformed/univ-oob", accept := false, witness := oobUnivWit },
    { label := "malformed/tampered-const-hash", accept := false, witness := tamperedWit },
    { label := "malformed/retired-claim-v9", accept := false, witness := rawClaimWitness retiredBytes },
    { label := "malformed/bad-claim-validator-8", accept := false, witness := rawClaimWitness badValBytes }
  ]

/-! ## Entry Points -/

/-- Run `ixvm-a` vs `ixvm-c` differential comparison using a preloaded `Lean.Environment`. -/
def runWithEnv (leanEnv : Lean.Environment) : IO UInt32 := do
  -- Fail closed immediately if either backend artifact or the host binary is unavailable.
  let ixvmA ← try resolveIxvmAArtifact catch e =>
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  let ixvmC ← try resolveIxvmCArtifact catch e =>
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  let host ← try resolveHost catch e =>
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  let digA := toString (Address.blake3 (← IO.FS.readBinFile ixvmA))
  let digC := toString (Address.blake3 (← IO.FS.readBinFile ixvmC))
  if ixvmA == ixvmC || digA == digC then
    IO.eprintln s!"[ixvm-backend-diff] refused aliased backend artifacts: ixvm-a={ixvmA} ({digA}) vs ixvm-c={ixvmC} ({digC})"
    return 1
  IO.println s!"[ixvm-backend-diff] ixvm-a: {ixvmA} ({digA})"
  IO.println s!"[ixvm-backend-diff] ixvm-c: {ixvmC} ({digC})"
  IO.println s!"[ixvm-backend-diff] host:   {host}"

  -- Build positive Lean-accepted corpus cases + synthetic positive/malformed controls.
  let prefixes ← corpusPrefixes
  let limit := ((← IO.getEnv "IX_DIFF_LIMIT").bind String.toNat?).getD 16
  let seed := ((← IO.getEnv "IX_DIFF_SEED").bind String.toNat?).getD 0
  let constants := corpusConstants leanEnv prefixes
  let (lean, replayed) ← leanVerdicts leanEnv constants
  if let .error e := replayed then
    IO.eprintln s!"[ixvm-backend-diff] Lean kernel replay rejected a corpus constant: {e}"
    return 1
  let names := constants.map Prod.fst
  let ixon ← loadSharedIxonEnv names.toArray leanEnv
  let ctx ← IO.ofExcept (Ix.ClaimContext.ofEnv ixon true)
  let mut targets : Array (Lean.Name × Address) := #[]
  for n in names do
    if let some a := ixon.getAddr? (Ix.Name.fromLeanName n) then
      if let some c := ixon.getConst? a then
        if isCheckTarget c && lean.getD n false then
          targets := targets.push (n, a)
  let chosen := sample targets limit seed
  let mut cases : Array Case ← IO.ofExcept buildMalformedCases
  for (n, a) in chosen do
    let witness ← IO.ofExcept (buildClaimWitness ixon (.check ctx a none))
    cases := cases.push { label := s!"corpus/{n}", accept := true, witness }

  IO.println s!"[ixvm-backend-diff] running {cases.size} cases ({chosen.size} Lean-accepted corpus + \
    {cases.size - chosen.size} synthetic) in circuit-verdict mode"
  let resA ← runBatch host ixvmA "ixvm-a" false cases
  let resC ← runBatch host ixvmC "ixvm-c" true cases
  let mapA ← match resA with
    | .ok m => pure m
    | .error e => IO.eprintln s!"[ixvm-backend-diff] {e}"; return 1
  let mapC ← match resC with
    | .ok m => pure m
    | .error e => IO.eprintln s!"[ixvm-backend-diff] {e}"; return 1

  let mut agreed : Nat := 0
  let mut disagreed : Nat := 0
  let mut unexpected : Nat := 0
  IO.println "| case | expected | ixvm-a | ixvm-c | status |"
  IO.println "| --- | --- | --- | --- | --- |"
  for c in cases do
    let vA := mapA.getD c.label .missing
    let vC := mapC.getD c.label .missing
    let expStr := if c.accept then "accept" else "reject"
    let sameOutcome :=
      match vA, vC with
      | .accepted, .accepted => true
      | .rejected _, .rejected _ => true
      | _, _ => false
    let matchesExpected := vA.isAccepted == c.accept && vC.isAccepted == c.accept
    let status ←
      if !sameOutcome then do
        disagreed := disagreed + 1
        pure "FAIL (backend disagreement)"
      else if !matchesExpected then do
        unexpected := unexpected + 1
        pure "FAIL (both disagree with expected)"
      else do
        agreed := agreed + 1
        pure "PASS"
    IO.println s!"| {c.label} | {expStr} | {vA.short} | {vC.short} | {status} |"
  IO.println ""
  IO.println s!"[ixvm-backend-diff] summary: {agreed} pass, {disagreed} backend-disagreement, \
    {unexpected} unexpected-consensus, {cases.size} total"
  return if disagreed == 0 && unexpected == 0 then 0 else 1

/-- Standalone entry point: checks backend artifacts/host first, then loads the modules in
`IX_DIFF_MODULES` (default `Init`) and runs `runWithEnv`. -/
def run : IO UInt32 := do
  -- Check artifacts before importing `Init` so missing-artifact invocations fail immediately.
  if let .error e ← (resolveIxvmAArtifact |>.toBaseIO) then
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  if let .error e ← (resolveIxvmCArtifact |>.toBaseIO) then
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  if let .error e ← (resolveHost |>.toBaseIO) then
    IO.eprintln s!"[ixvm-backend-diff] {e}"
    return 1
  Lean.initSearchPath (← Lean.findSysroot)
  let prefixes ← corpusPrefixes
  let imports := prefixes.toArray.map fun m => ({ module := m } : Lean.Import)
  let env ← Lean.importModules imports {}
  runWithEnv env

end Tests.Ix.IxVM.BackendDiff

def main : IO UInt32 :=
  Tests.Ix.IxVM.BackendDiff.run
