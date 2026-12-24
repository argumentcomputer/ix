module

public import Ix.Ixon
public import Ix.Cli.CompileCmd

/-!
  Integration tests for the Ix CLI.
-/

/-- Spawn env for nested `lake` invocations: drop the LD_LIBRARY_PATH that
    `lake test` set for this process. It puts the Lean toolchain's lib dir,
    with its bundled libLLVM, ahead of the system libraries, so cargo build
    scripts in a nested build load the system libclang against the wrong
    libLLVM when both share a major version. lake finds its own libraries
    through RUNPATH. -/
private def Tests.Cli.spawnEnv : Array (String × Option String) :=
  #[("LD_LIBRARY_PATH", none)]

/-- Trust-affecting environment variables refused by `ix verify` on release paths
(matching `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`). -/
private def Tests.Cli.verifyEnvScrub : Array (String × Option String) := #[
  ("IX_IXVM_COMPILED_ARTIFACT", none),
  ("IX_IXVM_COMPILED_PIN", none),
  ("IX_IXVM_COMPILED_PIN_DIGEST", none),
  ("IX_IXVM_COMPILED_DIGEST", none),
  ("IX_IXVM_COMPILED_VK_DIGEST", none),
  ("IX_AIUR_ARTIFACT", none),
  ("IX_AIUR_ARTIFACT_DIGEST", none),
  ("IX_AGGR_ARTIFACT", none),
  ("IX_AGGR_ARTIFACT_DIGEST", none),
  ("IX_AGGR_FIXED_IXVM_VK", none),
  ("IX_VERIFIER_ARTIFACT", none),
  ("IX_VERIFIER_ARTIFACT_DIGEST", none),
  ("IX_AIUR_PIN", none),
  ("IX_AIUR_PIN_DIGEST", none),
  ("IX_AIUR_ALLOW_UNSIGNED_PIN", none),
  ("IX_AIUR_ADVICE", none),
  ("IX_AIUR_CIRCUIT_VERDICT", none),
  ("IX_PROVER_EXECUTOR", none),
  ("IX_FRONTEND_PARSE_ARTIFACT", none),
  ("IX_FRONTEND_ELAB_STX_ARTIFACT", none),
  ("IX_FRONTEND_ELAB_ARTIFACT", none),
  ("IX_FRONTEND_IXON_LITE_ARTIFACT", none)
]

def Tests.Cli.run (buildCmd: String) (buildArgs : Array String) (buildDir : Option System.FilePath) : IO Unit := do
  let proc : IO.Process.SpawnArgs :=
    match buildDir with
    | some bd => { cmd := buildCmd, args := buildArgs, cwd := bd, env := Tests.Cli.spawnEnv }
    | none => { cmd := buildCmd, args := buildArgs, env := Tests.Cli.spawnEnv }
  let out ← IO.Process.output proc
  if out.exitCode ≠ 0 then
    IO.eprintln out.stderr
    throw $ IO.userError out.stderr
  else
    IO.println out.stdout

private def Tests.Cli.testCompileNoBuild : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let ixCompile ← IO.FS.realPath ".lake/build/bin/ix-compile"
  let dir ← IO.FS.createTempDir
  let source := dir / "NoBuild.lean"
  let output := dir / "no-build.ixe"
  let leanOutput := dir / "no-build-standalone.ixe"
  let report := dir / "compile.json"
  try
    -- No Lake project or compiled target exists here. Only the toolchain's
    -- implicit Init imports are available; the CLI must elaborate this body.
    IO.FS.writeFile source
      "def noBuildMarker : Nat := 7\ntheorem noBuildProof : noBuildMarker = 7 := rfl\n"
    let args := #["compile", source.toString, "--consts", "noBuildProof", "--no-equations",
      "--out", output.toString, "--report", report.toString]
    let built ← IO.Process.output { cmd := ix.toString, args := args.push "--no-build" }
    unless built.exitCode == 0 do
      throw <| IO.userError s!"compile --no-build failed:\n{built.stdout}\n{built.stderr}"
    unless (← output.pathExists) && !(← IO.FS.readBinFile output).isEmpty do
      throw <| IO.userError "compile --no-build did not write a nonempty .ixe"
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile report))
    let schema ← IO.ofExcept (json.getObjValAs? Nat "schemaVersion")
    let version ← IO.ofExcept (json.getObjValAs? Nat "ixeFormatVersion")
    unless schema == 2 && version == 5 do
      throw <| IO.userError "compile report did not identify its emitted bound v5 envelope under schema2"
    -- Standalone `ix-compile` produces byte-identical output on the same flags.
    let standaloneArgs := #[source.toString, "--local", "--no-equations",
      "--out", leanOutput.toString]
    let standaloneBuilt ← IO.Process.output { cmd := ixCompile.toString, args := standaloneArgs.push "--no-build" }
    unless standaloneBuilt.exitCode == 0 do
      throw <| IO.userError s!"ix-compile --no-build failed:\n{standaloneBuilt.stdout}\n{standaloneBuilt.stderr}"
    unless (← leanOutput.pathExists) && (← IO.FS.readBinFile leanOutput) == (← IO.FS.readBinFile output) do
      throw <| IO.userError "ix-compile --no-build differs from `ix compile` output"
    for ext in ["olean", "c"] do
      if ← (source.withExtension ext).pathExists then
        throw <| IO.userError s!"compile --no-build unexpectedly wrote a .{ext} file"
    -- The default path must still require a Lake project/build.
    let defaultRun ← IO.Process.output { cmd := ix.toString, args }
    if defaultRun.exitCode == 0 then
      throw <| IO.userError "compile without --no-build unexpectedly skipped the Lake build"
    let standaloneDefault ← IO.Process.output { cmd := ixCompile.toString, args := standaloneArgs }
    if standaloneDefault.exitCode == 0 then
      throw <| IO.userError "ix-compile without --no-build unexpectedly skipped the Lake build"
    -- Missing imports must fail instead of silently fetching/building them.
    IO.FS.removeFile output
    IO.FS.removeFile leanOutput
    IO.FS.writeFile source "import IxCliNoBuildMissingImport\n"
    let missing ← IO.Process.output { cmd := ix.toString, args := args.push "--no-build" }
    if missing.exitCode == 0 || (← output.pathExists) then
      throw <| IO.userError "compile --no-build accepted a missing import"
    let standaloneMissing ← IO.Process.output { cmd := ixCompile.toString, args := standaloneArgs.push "--no-build" }
    if standaloneMissing.exitCode == 0 || (← leanOutput.pathExists) then
      throw <| IO.userError "ix-compile --no-build accepted a missing import"
    IO.println "compile and ix-compile --no-build: output parity, default builds, and missing-import checks passed"
  finally
    IO.FS.removeDirAll dir

/-- `ix compile` lowers valid annotated source and checks it with `ModeCheck`,
while refusing ill-moded annotated definitions and annotated opaque constants
outside the extern set without writing an artifact. -/
private def Tests.Cli.testCompileContracts : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let dir ← IO.FS.createTempDir
  let source := dir / "Contracts.lean"
  let output := dir / "contracts.ixe"
  try
    IO.FS.writeFile source
      "import Ix.Compile.SourceContract.Elab\n\
       import Tests.Ix.SourceContract.Imported\n\
       open scoped Ix.Modes\n\
       inductive CliBox | mk (a b : Nat)\n\
       def cliLocal (@[borrowed] x : CliBox) : @[borrowed] CliBox := x\n\
       def cliEscape (@[borrowed] x : CliBox) : CliBox := x\n"
    let compile := fun name flags => IO.Process.output {
      cmd := ix.toString
      args := #["compile", source.toString, "--no-build", "--consts", name,
        "--out", output.toString] ++ flags }
    for flags in [#[], #["--anon"], #["--allow-partial"]] do
      let result ← compile "cliLocal" flags
      unless result.exitCode == 0 && (← output.pathExists) do
        throw <| IO.userError s!"CLI failed on valid annotated source cliLocal {flags}:\n{result.stderr}\n{result.stdout}"
      let said := result.stderr ++ result.stdout
      unless (said.splitOn "mode checking: accepted by IxCK.Resource.check").length > 1 do
        throw <| IO.userError s!"CLI did not report uncertified mode-check acceptance for cliLocal {flags}"
      let env ← IO.ofExcept (Ixon.deEnv (← IO.FS.readBinFile output))
      unless env.roleBinding.isSome do
        throw <| IO.userError s!"CLI wrote no role binding for cliLocal {flags}"
      IO.FS.removeFile output
    for (name, expected) in [("cliEscape", "borrowEscape"),
        ("Tests.Ix.SourceContract.Imported.opaqueIdentity", "not in the extern set")] do
      for flags in [#[], #["--anon"], #["--allow-partial"]] do
        let result ← compile name flags
        if result.exitCode == 0 || (← output.pathExists) then
          throw <| IO.userError s!"CLI emitted an artifact for rejected annotated source: {name} {flags}"
        let said := result.stderr ++ result.stdout
        unless (said.splitOn expected).length > 1 do
          throw <| IO.userError s!"CLI refused {name} {flags} without '{expected}':\n{result.stderr}\n{result.stdout}"
    IO.println "CLI: valid annotated source compiles and passes ModeCheck; escaping and opaque contracts are refused"
  finally
    IO.FS.removeDirAll dir

/-- `ix compile --local`: the file's own constants with their selected
    closure. The output's named section holds the file's definition and its
    inductive's recursor (the selected closure carries recursors) but not an
    unrelated import-env constant; `--local` with `--consts` is refused
    (exit 1) and writes nothing. -/
private def Tests.Cli.testCompileLocal : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let dir ← IO.FS.createTempDir
  let source := dir / "LocalScope.lean"
  let output := dir / "local.ixe"
  try
    IO.FS.writeFile source
      "inductive LocalTree where\n  | leaf\n  | node (l r : LocalTree)\n\
def localSize : LocalTree → Nat\n  | .leaf => 1\n  | .node l r => localSize l + localSize r\n"
    let args := #["compile", source.toString, "--no-build", "--local", "--out", output.toString]
    let run ← IO.Process.output { cmd := ix.toString, args }
    unless run.exitCode == 0 do
      throw <| IO.userError s!"compile --local failed:\n{run.stdout}\n{run.stderr}"
    let env ← IO.ofExcept (Ixon.rsDeEnv (← IO.FS.readBinFile output))
    let has (s : String) : Bool := env.named.toList.any fun (n, _) => n.pretty == s
    for required in ["localSize", "LocalTree", "LocalTree.rec"] do
      unless has required do
        throw <| IO.userError s!"compile --local: the output lacks {required}"
    if has "Nat.gcd" then
      throw <| IO.userError "compile --local: the output holds the unrelated import Nat.gcd"
    IO.FS.removeFile output
    let both ← IO.Process.output
      { cmd := ix.toString, args := args ++ #["--consts", "localSize"] }
    if both.exitCode != 2 || (← output.pathExists) then
      throw <| IO.userError s!"compile --local --consts: expected exit 2 and no output, \
        got exit {both.exitCode}"
    IO.println s!"compile --local: {env.named.size} named entries (own constants, recursor, \
      no unrelated import); --local with --consts refused"
  finally
    IO.FS.removeDirAll dir

/-- Exercise the report-emitting fail-closed path with an actual ungrounded
status. -/
private def Tests.Cli.testCompileReportAbort : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  IO.FS.withTempDir fun dir => do
    let source := dir / "ReportAbort.lean"
    let output := dir / "stale.ixe"
    let report := dir / "report.json"
    -- As in the kernel tutorial fixtures, skip the kernel only to inject
    -- an absent reference. The compiler must report that axiom ungrounded.
    IO.FS.writeFile source <| String.intercalate "\n"
      [ "import Lean", "open Lean Elab Command in", "run_elab do"
      , "  withOptions (fun o => debug.skipKernelTC.set o true) do"
      , "    addDecl (.axiomDecl {"
      , "      name := `reportBad, levelParams := [],"
      , "      type := .const `reportMissing [], isUnsafe := false })", "" ]
    let stale := ByteArray.mk #[0xE5, 0xDE, 0xAD]
    IO.FS.writeBinFile output stale
    IO.FS.writeFile report "stale report"
    let result ← IO.Process.output {
      cmd := ix.toString
      args := #["compile", source.toString, "--no-build", "--consts", "reportBad",
        "--out", output.toString, "--report", report.toString] }
    unless result.exitCode == 1 && (← IO.FS.readBinFile output) == stale do
      throw <| IO.userError s!"report abort changed the artifact or exit code:\n{result.stderr}"
    let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile report))
    let schema ← IO.ofExcept (json.getObjValAs? Nat "schemaVersion")
    let written ← IO.ofExcept (json.getObjValAs? Bool "written")
    let version ← IO.ofExcept (json.getObjVal? "ixeFormatVersion")
    let ungrounded ← IO.ofExcept (json.getObjValAs? Nat "ungroundedCount")
    unless schema == 2 && !written && version == .null && ungrounded == 1 do
      throw <| IO.userError "report abort did not emit schema2/null for this invocation"
    IO.println "compile report: actual ungrounded abort writes null and preserves stale output"

private def Tests.Cli.testPublishedEnvelopeVersion : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let path := dir / "version.ixe"
    let payload := ByteArray.mk #[1, 2, 3]
    let env : Ixon.Env := { roleBinding := some ⟨Address.admissionHash payload, payload⟩ }
    IO.FS.writeBinFile path (← IO.ofExcept (Ixon.serEnv env))
    unless (← Ix.Cli.publishedEnvelopeVersion true path) == some 5 do
      throw <| IO.userError "published report did not read v5"
    unless (← Ix.Cli.publishedEnvelopeVersion false path).isNone &&
        (← Ix.Cli.publishedEnvelopeVersion false (dir / "absent.ixe")).isNone do
      throw <| IO.userError "aborted report inspected an output path"
    IO.FS.writeBinFile path (← IO.ofExcept (Ixon.serEnv {}))
    unless (← Ix.Cli.publishedEnvelopeVersion true path) == some 4 do
      throw <| IO.userError "published report did not read v4"

/-- `ix compile-export` binds another toolchain's roles where its export puts
them. The 4.35.0 fixture publishes `Int.decLt` at an address the default role
table does not bind it at (its `Decidable` has one constructor); it compiles
to an artifact with its own role binding. -/
private def Tests.Cli.testCompileExportForeignRoles : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  IO.FS.withTempDir fun dir => do
    let export_ := dir / "lean-4.35.0.ndjson"
    let unpacked ← IO.Process.output { cmd := "zstd", args := #["-dc", "-q", "-o",
      export_.toString, "Tests/Fixtures/toolchains/lean-4.35.0.ndjson.zst"] }
    unless unpacked.exitCode == 0 do
      throw <| IO.userError s!"zstd -dc lean-4.35.0.ndjson.zst: {unpacked.stderr}"
    let output := dir / "lean-4.35.0.ixe"
    let compiled ← IO.Process.output {
      cmd := ix.toString
      args := #["dev", "compile-export", export_.toString, "--out", output.toString, "--workers", "8"] }
    unless compiled.exitCode == 0 do
      throw <| IO.userError s!"compile-export of the 4.35.0 fixture failed:\n{compiled.stdout}\n{compiled.stderr}"
    let env ← IO.ofExcept (Ixon.deEnv (← IO.FS.readBinFile output))
    unless env.roleBinding.isSome do
      throw <| IO.userError "compile-export of the 4.35.0 fixture wrote no role binding"
    IO.println "compile-export: the 4.35.0 export compiles with its own role binding"

/-- `kernel-check-ixe` ends when its check raises after the watchdog started. It used to hang
there, with no CPU and nothing printed: the watchdog, a dedicated task, ran until a flag that
only the normal path cleared, and the runtime waits for its tasks before it reports an
uncaught error. Two such errors, each under a 60 s bound: a record nested 20,000 levels, which
the artifact's admission declines by the depth limit (`Binding.context`, `.limit .depth`), and
an artifact cut in half, which the loader refuses. -/
private def Tests.Cli.testCheckIxeExits : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let kci ← IO.FS.realPath ".lake/build/bin/kernel-check-ixe"
  let dir ← IO.FS.createTempDir
  try
    -- a theorem whose proof is `@id True (@id True (… True.intro))`, built by a loop and added
    -- without Lean's kernel check, so nothing on Lean's side recurses on its depth
    let source := dir / "KjDeep.lean"
    IO.FS.writeFile source
      "import Lean\nopen Lean\n\
       def kjNest (n : Nat) : Expr := Id.run do\n\
       \x20 let mut e : Expr := .const ``True.intro []\n\
       \x20 for _ in [0:n] do\n\
       \x20   e := mkApp2 (.const ``id [Level.zero]) (.const ``True []) e\n\
       \x20 return e\n\
       set_option debug.skipKernelTC true\n\
       run_cmd Lean.Elab.Command.liftCoreM do\n\
       \x20 addDecl (.thmDecl { name := `kjDeep, levelParams := [], type := .const ``True [], value := kjNest 20000 })\n"
    let deep := dir / "deep.ixe"
    let built ← IO.Process.output {
      cmd := ix.toString, env := Tests.Cli.spawnEnv
      args := #["compile", source.toString, "--no-build", "--consts", "kjDeep", "--out", deep.toString] }
    unless built.exitCode == 0 do
      throw <| IO.userError s!"compile of the 20,000-level record failed:\n{built.stdout}\n{built.stderr}"
    let truncated := dir / "truncated.ixe"
    let bytes ← IO.FS.readBinFile deep
    IO.FS.writeBinFile truncated (bytes.extract 0 (bytes.size / 2))
    -- the depth decline exits 6 (`Ix.Kernel.Host.exitDeclined`) naming the setting; the loader's refusal 1
    for (label, input, code, needle) in [("deep", deep, 6, "declined by the depth limit (16384, default)"),
        ("truncated", truncated, 1, "")] do
      let out ← IO.Process.output {
        cmd := "timeout", env := Tests.Cli.spawnEnv
        args := #["--kill-after=5", "60", kci.toString, input.toString, (dir / s!"{label}.jsonl").toString] }
      if out.exitCode == 124 || out.exitCode == 137 then
        throw <| IO.userError s!"kernel-check-ixe on the {label} artifact ran past 60 s"
      unless out.exitCode == code && (needle.isEmpty || (out.stderr.splitOn needle).length > 1) do
        throw <| IO.userError s!"kernel-check-ixe on the {label} artifact: exit {out.exitCode}, \
expected {code} with '{needle}'\n{out.stdout}\n{out.stderr}"
  finally
    IO.FS.removeDirAll dir

/-- Run `cmd args` with `env` added; exit code, stdout, stderr. -/
private def Tests.Cli.runEnv (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO IO.Process.Output :=
  IO.Process.output { cmd, args, env := Tests.Cli.spawnEnv ++ env }

private def Tests.Cli.expect (what : String) (out : IO.Process.Output) (code : UInt32)
    (needles : List String := []) : IO Unit := do
  unless out.exitCode == code do
    throw <| IO.userError s!"{what}: exit {out.exitCode}, expected {code}\n{out.stdout}\n{out.stderr}"
  for n in needles do
    unless (out.stderr.splitOn n).length > 1 || (out.stdout.splitOn n).length > 1 do
      throw <| IO.userError s!"{what}: no '{n}' in its output\n{out.stdout}\n{out.stderr}"

/-- Compile, into `dir`, an artifact whose one theorem `kjDeep`'s proof is
`@id True (… True.intro)` nested `n` levels (built by a loop, added without Lean's kernel
check). The producer runs on a 4 GiB stack: it recurses on the depth and is not under test. -/
private def Tests.Cli.compileDeep (ix dir : System.FilePath) (n : Nat) : IO System.FilePath := do
  let source := dir / s!"KjDeep{n}.lean"
  IO.FS.writeFile source
    s!"import Lean\nopen Lean\n\
     def kjNest (n : Nat) : Expr := Id.run do\n\
     \x20 let mut e : Expr := .const ``True.intro []\n\
     \x20 for _ in [0:n] do\n\
     \x20   e := mkApp2 (.const ``id [Level.zero]) (.const ``True []) e\n\
     \x20 return e\n\
     set_option debug.skipKernelTC true\n\
     run_cmd Lean.Elab.Command.liftCoreM do\n\
     \x20 addDecl (.thmDecl \{ name := `kjDeep, levelParams := [], type := .const ``True [], value := kjNest {n} })\n"
  let out := dir / s!"deep{n}.ixe"
  let built ← IO.Process.output {
    cmd := ix.toString, env := Tests.Cli.spawnEnv ++ #[("LEAN_STACK_SIZE_KB", some "4194304")]
    args := #["compile", source.toString, "--no-build", "--consts", "kjDeep", "--out", out.toString] }
  unless built.exitCode == 0 do
    throw <| IO.userError s!"compile of the {n}-level record failed:\n{built.stdout}\n{built.stderr}"
  return out

/-- **A deep record is declined, not a crash** (the root loaders scan a record's depth before
they decode it: `Ix/Ixon.lean`'s `getEnv`/`getEnvVerifiedLazy`, the stream's `decodeOwn`). A
record nested 20,000 levels, past the default depth limit (16,384): `ix check-lean`, `ix
verify-host` (a statement issued for a 10-level artifact, replayed against the deep one; the
loader runs first) and `kernel-check-ixe` exit 6 naming the limit. A record nested 100,000
levels on an 8 MiB stack (`LEAN_STACK_SIZE_KB=8192`), on which `check-lean` used to abort
with a stack overflow while it decoded: every host exits 6 (`kernel-check-ixe` keeps its
caller's stack). Each run under a 120 s bound. -/
private def Tests.Cli.testDeepRecordExits : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let ixck ← IO.FS.realPath ".lake/build/bin/ixck"
  let kci ← IO.FS.realPath ".lake/build/bin/kernel-check-ixe"
  let dir ← IO.FS.createTempDir
  try
    let shallow ← Tests.Cli.compileDeep ix dir 10
    let deep ← Tests.Cli.compileDeep ix dir 20000
    let deeper ← Tests.Cli.compileDeep ix dir 100000
    let stmt := dir / "deep10.stmt"
    let issued ← Tests.Cli.runEnv ix.toString #["check", "kernel", shallow.toString, "--host-out", stmt.toString]
    Tests.Cli.expect "check kernel on the 10-level artifact" issued 0
    let some line := issued.stdout.splitOn "\n" |>.find? (·.startsWith "[check] host admission statement: ")
      | throw <| IO.userError s!"no host statement line\n{issued.stdout}"
    let address := (line.drop "[check] host admission statement: ".length).toString.trimAscii.toString
    let bounded := fun (cmd : System.FilePath) (args : Array String) => #["--kill-after=5", "120", cmd.toString] ++ args
    let declined := "declined by the depth limit (16384, default)"
    for (input, label, vars) in [(deep, "20,000 levels, defaults",
          (#[("LEAN_STACK_SIZE_KB", none)] : Array (String × Option String))),
        (deeper, "100,000 levels, 8 MiB stack", #[("LEAN_STACK_SIZE_KB", some "8192")])] do
      for (host, args) in [("check kernel", bounded ix #["check", "kernel", input.toString]),
          ("ixck verify-host", bounded ixck #["verify-host", address, input.toString, "--statement-file", stmt.toString]),
          ("kernel-check-ixe", bounded kci #[input.toString, (dir / "rows.jsonl").toString])] do
        let out ← Tests.Cli.runEnv "timeout" args vars
        if out.exitCode == 124 || out.exitCode == 137 then
          throw <| IO.userError s!"{host} on the record of {label} ran past 120 s"
        Tests.Cli.expect s!"{host} on the record of {label}" out 6 [declined]
    IO.println "deep records: 20,000 levels at the defaults and 100,000 on an 8 MiB stack \
      declined (exit 6) by check kernel, ixck verify-host and kernel-check-ixe"
  finally
    IO.FS.removeDirAll dir

/-! ## The kernel's limits as settings (`IxCK/Host/Limits.lean`, `docs/kernel.md`, "Limits at
the command line, and exit codes"): each limit lowered and raised by its flag and by its
variable, the flag over the variable, malformed values, the address-space refusal, on
`ix check-lean`, `ix verify-host`, `ix compile` and `kernel-check-ixe`. -/

private def Tests.Cli.testKernelLimits : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let ixck ← IO.FS.realPath ".lake/build/bin/ixck"
  let kci ← IO.FS.realPath ".lake/build/bin/kernel-check-ixe"
  let dir ← IO.FS.createTempDir
  let source := dir / "Limits.lean"
  let art := dir / "limits.ixe"
  try
    IO.FS.writeFile source
      "def kjText : String := \"kernel limits\"\ndef kjNum : Nat := 123456789\n\
       theorem kjProof : kjNum = 123456789 := rfl\n\
       def kjLvl.{u, v} : Sort (max (u + 2) (v + 2)) := Sort (max (v + 1) (u + 1))\n"
    let built ← Tests.Cli.runEnv ix.toString #["compile", source.toString, "--no-build",
      "--consts", "kjText,kjProof,kjLvl", "--out", art.toString]
    Tests.Cli.expect "compile the limits artifact" built 0
    let env ← IO.ofExcept (Ixon.runGetExact Ixon.Env.getEnv (← IO.FS.readBinFile art))
    let sizes := env.consts.toList.map fun (_, c) => c.len
    let total := sizes.foldl (· + ·) 0 + env.blobs.fold (fun n _ b => n + b.size) 0
    let largest := sizes.foldl max 0
    let checkLean := fun (flags : Array String) (vars : Array (String × Option String)) =>
      Tests.Cli.runEnv ix.toString (#["check", "kernel", art.toString] ++ flags) vars
    Tests.Cli.expect "check-lean at the defaults" (← checkLean #[] #[]) 0
    -- each limit below what the artifact needs: a decline, exit 6, naming its source
    let mut lowered : List (String × String × String × Nat) := [
      ("max-records", "IX_KERNEL_MAX_RECORDS", "record count", env.consts.size - 1),
      ("max-total-bytes", "IX_KERNEL_MAX_TOTAL_BYTES", "total bytes", total - 1),
      ("max-record-bytes", "IX_KERNEL_MAX_RECORD_BYTES", "record bytes", largest - 1),
      ("max-record-univ-nodes", "IX_KERNEL_MAX_RECORD_UNIV_NODES", "universe nodes per record", 1),
      ("max-depth", "IX_KERNEL_MAX_DEPTH", "depth", 2),
      ("level-budget", "IX_KERNEL_LEVEL_BUDGET", "level comparison budget", 1)]
    if env.blobs.size > 1 then
      lowered := ("max-blobs", "IX_KERNEL_MAX_BLOBS", "blob count", env.blobs.size - 1) :: lowered
    for (flag, var, word, n) in lowered do
      Tests.Cli.expect s!"--{flag} {n}" (← checkLean #[s!"--{flag}", toString n] #[]) 6
        [s!"declined by the {word} limit ({n}, --{flag}); raise it with --{flag} N or {var}=N"]
      Tests.Cli.expect s!"{var}={n}" (← checkLean #[] #[(var, some (toString n))]) 6
        [s!"declined by the {word} limit ({n}, {var})"]
      -- raised past the default, by the flag and by the variable: accepted, the source printed
      -- (the depth limit sizes the threads' stacks, 16 KiB a level: raised to 100,000, not 2^40)
      let up := if flag == "max-depth" then "100000"
        else if flag == "level-budget" then "200000"
        else "1099511627776"
      Tests.Cli.expect s!"--{flag} raised" (← checkLean #[s!"--{flag}", up] #[]) 0
        [s!"{flag} {up} (--{flag})"]
      Tests.Cli.expect s!"{var} raised" (← checkLean #[] #[(var, some up)]) 0
        [s!"{flag} {up} ({var})"]
    -- the flag wins over the variable
    Tests.Cli.expect "flag over variable (max-depth)" (← checkLean #["--max-depth", "2"]
      #[("IX_KERNEL_MAX_DEPTH", some "100000")]) 6 ["(2, --max-depth)"]
    Tests.Cli.expect "flag over variable (level-budget lowered)" (← checkLean #["--level-budget", "1"]
      #[("IX_KERNEL_LEVEL_BUDGET", some "200000")]) 6 ["(1, --level-budget)"]
    Tests.Cli.expect "flag over variable (level-budget raised)" (← checkLean #["--level-budget", "200000"]
      #[("IX_KERNEL_LEVEL_BUDGET", some "1")]) 0 ["level-budget 200000 (--level-budget)"]
    for w in ["1", "3"] do
      Tests.Cli.expect s!"--workers {w}" (← checkLean #["--workers", w] #[]) 0 [s!"workers {w} (--workers)"]
      Tests.Cli.expect s!"IX_KERNEL_WORKERS={w}" (← checkLean #[] #[("IX_KERNEL_WORKERS", some w)]) 0
        [s!"workers {w} (IX_KERNEL_WORKERS)"]
    -- malformed values: usage errors naming the flag or the variable
    for (flags, vars, needle) in [(#["--max-depth", "abc"], #[], "--max-depth takes a positive whole number"),
        (#["--max-depth", "0"], #[], "--max-depth takes a positive whole number"),
        (#["--level-budget", "abc"], #[], "--level-budget takes a positive whole number"),
        (#["--level-budget", "0"], #[], "--level-budget takes a positive whole number"),
        (#["--workers", "0"], #[], "--workers takes a positive whole number"),
        (#[], #[("IX_KERNEL_MAX_DEPTH", some "-1")], "IX_KERNEL_MAX_DEPTH takes a positive whole number"),
        (#[], #[("IX_KERNEL_LEVEL_BUDGET", some "0")], "IX_KERNEL_LEVEL_BUDGET takes a positive whole number"),
        (#[], #[("IX_KERNEL_WORKERS", some "x")], "IX_KERNEL_WORKERS takes a positive whole number")] do
      Tests.Cli.expect s!"malformed {flags} {vars.map (·.1)}" (← checkLean flags vars) 2 [needle]
    -- the address-space check (`Ix.Kernel.Host.spaceCheck`), each run under `ulimit -v` and a
    -- 120 s bound: exit 2 only when the run certainly cannot fit; a warning line when the
    -- estimate (twice the runtime's pool plus 8 threads) does not fit, and the run goes on
    let capped := fun (cap : Nat) (vars cmd : String) => do
      let out ← Tests.Cli.runEnv "bash" #["-c",
        s!"ulimit -v {cap * 1024 * 1024}; exec env {vars} timeout --kill-after=5 120 {cmd}"]
      if out.exitCode == 124 || out.exitCode == 137 then
        throw <| IO.userError s!"under a {cap} GiB cap, '{cmd}' ran past 120 s"
      pure out
    let warning := "may fail to create a thread under the address-space limit"
    -- one stack (16 KiB a level: 15.3 GiB at a depth of 1,000,000) over an 8 GiB cap
    Tests.Cli.expect "one stack over the cap" (← capped 8 "-u LEAN_STACK_SIZE_KB"
      s!"{ix} check kernel {art} --max-depth 1000000") 2 ["one thread stack", "--max-depth"]
    -- 64 workers' 256 MiB stacks over an 8 GiB cap
    Tests.Cli.expect "64 workers over the cap" (← capped 8 "-u LEAN_STACK_SIZE_KB"
      s!"{ix} check kernel {art} --workers 64") 2 ["64 worker threads", "--workers"]
    -- the estimate over the cap (a pool of 64: 136 threads of 320 MiB), the run within it
    let warned ← capped 32 "LEAN_NUM_THREADS=64" s!"{ix} check kernel {art}"
    Tests.Cli.expect "the estimate over a 32 GiB cap" warned 0 [warning, "LEAN_NUM_THREADS"]
    -- a pool of 2 and two workers under 8 GiB: no line
    let small ← capped 8 "LEAN_NUM_THREADS=2" s!"{ix} check kernel {art} --workers 2"
    Tests.Cli.expect "a pool of 2 under 8 GiB" small 0
    if (small.stderr.splitOn warning).length > 1 then
      throw <| IO.userError s!"a pool of 2 under 8 GiB: a warning\n{small.stderr}"
    -- kernel-check-ixe keeps the caller's stack: 16 workers on 1 GiB stacks over 8 GiB; 8 MiB
    -- stacks with a pool of 2 fit
    Tests.Cli.expect "kernel-check-ixe, 16 workers over the cap" (← capped 8
      "LEAN_STACK_SIZE_KB=1048576 IX_KERNEL_WORKERS=16" s!"{kci} {art} {dir / "capped.jsonl"}") 2
      ["16 worker threads", "LEAN_STACK_SIZE_KB"]
    let kciSmall ← capped 8 "LEAN_STACK_SIZE_KB=8192 LEAN_NUM_THREADS=2" s!"{kci} {art} {dir / "capped.jsonl"}"
    Tests.Cli.expect "kernel-check-ixe, 8 MiB stacks and a pool of 2 under 8 GiB" kciSmall 0
    if (kciSmall.stderr.splitOn warning).length > 1 then
      throw <| IO.userError s!"kernel-check-ixe under 8 GiB: a warning\n{kciSmall.stderr}"
    -- verify-host: a v1 statement issued with `--host-v1` at the defaults, replayed under each setting
    let stmt := dir / "limits.stmt"
    let issued ← checkLean #["--host-out", stmt.toString, "--host-v1"] #[]
    Tests.Cli.expect "issue a host statement (v1)" issued 0
    let some line := issued.stdout.splitOn "\n" |>.find? (·.startsWith "[check] host admission statement: ")
      | throw <| IO.userError s!"no host statement line\n{issued.stdout}"
    let address := (line.drop "[check] host admission statement: ".length).toString.trimAscii.toString
    let verify := fun (flags : Array String) (vars : Array (String × Option String)) =>
      Tests.Cli.runEnv ixck.toString (#["verify-host", "--v1", address, art.toString, "--statement-file",
        stmt.toString] ++ flags) vars
    Tests.Cli.expect "verify-host at the defaults" (← verify #[] #[]) 0
    Tests.Cli.expect "verify-host lowered" (← verify #["--max-depth", "2"] #[]) 6
      ["declined by the depth limit (2, --max-depth)"]
    Tests.Cli.expect "verify-host variable" (← verify #[] #[("IX_KERNEL_MAX_DEPTH", some "2")]) 6
      ["declined by the depth limit (2, IX_KERNEL_MAX_DEPTH)"]
    Tests.Cli.expect "verify-host raised" (← verify #["--max-depth", "100000"] #[]) 0
    Tests.Cli.expect "verify-host level-budget lowered" (← verify #["--level-budget", "1"] #[]) 6
      ["declined by the level comparison budget limit (1, --level-budget)"]
    Tests.Cli.expect "verify-host level-budget variable" (← verify #[] #[("IX_KERNEL_LEVEL_BUDGET", some "1")]) 6
      ["declined by the level comparison budget limit (1, IX_KERNEL_LEVEL_BUDGET)"]
    Tests.Cli.expect "verify-host level-budget raised" (← verify #["--level-budget", "200000"] #[]) 0
    Tests.Cli.expect "verify-host malformed" (← verify #["--max-depth", "x"] #[]) 2
      ["--max-depth takes a positive whole number"]
    Tests.Cli.expect "verify-host level-budget malformed" (← verify #["--level-budget", "0"] #[]) 2
      ["--level-budget takes a positive whole number"]
    -- kernel-check-ixe: the variables; a decline exits 6
    let rows := dir / "rows.jsonl"
    Tests.Cli.expect "kernel-check-ixe lowered" (← Tests.Cli.runEnv kci.toString
      #[art.toString, rows.toString] #[("IX_KERNEL_MAX_DEPTH", some "2")]) 6
      ["declined by the depth limit (2, IX_KERNEL_MAX_DEPTH)"]
    Tests.Cli.expect "kernel-check-ixe --entry authenticated level-budget lowered" (← Tests.Cli.runEnv kci.toString
      #["--entry", "--allow-dropped", "authenticated", art.toString] #[("IX_KERNEL_LEVEL_BUDGET", some "1")]) 6
      ["declined by the level comparison budget limit (1, IX_KERNEL_LEVEL_BUDGET)"]
    Tests.Cli.expect "kernel-check-ixe malformed" (← Tests.Cli.runEnv kci.toString
      #[art.toString, rows.toString] #[("IX_KERNEL_MAX_DEPTH", some "0")]) 2
    Tests.Cli.expect "kernel-check-ixe level-budget malformed" (← Tests.Cli.runEnv kci.toString
      #[art.toString, rows.toString] #[("IX_KERNEL_LEVEL_BUDGET", some "0")]) 2
    -- ix compile: the typing of an input with semantic contracts declines by a lowered limit
    let contracts := dir / "Contracts.lean"
    IO.FS.writeFile contracts
      "import Ix.Compile.SourceContract.Elab\nimport Tests.Ix.SourceContract.Imported\n\
       open scoped Ix.Modes\n\
       def cliLvl.{u, v} : Sort (max (u + 2) (v + 2)) := Sort (max (v + 1) (u + 1))\n\
       inductive CliBox | mk (a b : Nat)\n\
       def cliLocal (@[borrowed] x : CliBox) : @[borrowed] CliBox := let _ := cliLvl.{0, 0}; x\n"
    let compile := fun (flags : Array String) (vars : Array (String × Option String)) =>
      Tests.Cli.runEnv ix.toString (#["compile", contracts.toString, "--no-build", "--consts",
        "cliLocal", "--out", (dir / "contracts.ixe").toString] ++ flags) vars
    Tests.Cli.expect "compile, contracts, defaults" (← compile #[] #[]) 0
    Tests.Cli.expect "compile, contracts, lowered" (← compile #["--max-depth", "2"] #[]) 6
      ["declined by the depth limit (2, --max-depth)"]
    Tests.Cli.expect "compile, contracts, variable" (← compile #[] #[("IX_KERNEL_MAX_DEPTH", some "2")]) 6
      ["declined by the depth limit (2, IX_KERNEL_MAX_DEPTH)"]
    Tests.Cli.expect "compile, contracts, level-budget lowered" (← compile #["--level-budget", "1"] #[]) 6
      ["declined by the level comparison budget limit (1, --level-budget)"]
    Tests.Cli.expect "compile, contracts, level-budget variable" (← compile #[] #[("IX_KERNEL_LEVEL_BUDGET", some "1")]) 6
      ["declined by the level comparison budget limit (1, IX_KERNEL_LEVEL_BUDGET)"]
    Tests.Cli.expect "compile, --workers 0" (← compile #["--workers", "0"] #[]) 2
      ["--workers takes a positive whole number"]
  finally
    IO.FS.removeDirAll dir

/-- `ix compile`'s equations on a file with a structurally recursive, a
well-founded and a mutual definition, reached from a non-recursive root:
realized `eq_def` unfolding theorems are embedded directly into the `.ixe`
closure (with no `.equations.json` sidecar written, and retired `--equations-out`
refused), and are on by default for a selected closure. -/
private def Tests.Cli.testCompileEquations : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  IO.FS.withTempDir fun dir => do
    let source := dir / "Equations.lean"
    IO.FS.writeFile source <| String.intercalate "\n"
      [ "def eqLen : List Nat → Nat", "  | [] => 0", "  | _ :: t => eqLen t + 1"
      , "def eqLog (n : Nat) : Nat :=", "  if h : n < 2 then 0 else eqLog (n / 2) + 1"
      , "termination_by n", "decreasing_by omega"
      , "mutual", "def eqEven : Nat → Bool", "  | 0 => true", "  | n + 1 => eqOdd n"
      , "def eqOdd : Nat → Bool", "  | 0 => false", "  | n + 1 => eqEven n", "end"
      , "def eqEntry (l : List Nat) (n : Nat) : Nat := eqLen l + eqLog n + (if eqEven n then 1 else 0)", "" ]
    let run (out : String) (flags : Array String) : IO IO.Process.Output :=
      IO.Process.output { cmd := ix.toString, args := #["compile", source.toString,
        "--no-build", "--consts", "eqEntry", "--out", (dir / s!"{out}.ixe").toString] ++ flags }
    let compile (out : String) (flags : Array String) : IO ByteArray := do
      let result ← run out flags
      unless result.exitCode == 0 do
        throw <| IO.userError s!"compile {flags} failed:\n{result.stdout}\n{result.stderr}"
      if ← (dir / s!"{out}.ixe.equations.json").pathExists then
        throw <| IO.userError s!"compile {flags} unexpectedly wrote a .equations.json sidecar"
      IO.FS.readBinFile (dir / s!"{out}.ixe")
    let anonBytes ← compile "anon" #["--equations", "--anon"]
    let namedBytes ← compile "named" #["--equations"]
    let anon ← IO.ofExcept (Ixon.deEnv anonBytes)
    let named ← IO.ofExcept (Ixon.deEnv namedBytes)
    unless anon.named.isEmpty do
      throw <| IO.userError "compile --equations --anon: names in the anonymous artifact"
    unless anon.consts.size == named.consts.size do
      throw <| IO.userError s!"compile --equations: anon consts ({anon.consts.size}) != named ({named.consts.size})"
    for d in ["eqLen", "eqLog", "eqEven", "eqOdd"] do
      let addrArgs := #["env", "addr", "--ixe", (dir / "named.ixe").toString, s!"{d}.eq_def"]
      let addr ← IO.Process.output { cmd := ix.toString, args := addrArgs }
      unless addr.exitCode == 0 && addr.stdout.trimAscii.toString.length == 64 do
        throw <| IO.userError s!"env addr {d}.eq_def in the named artifact: {addr.stdout}{addr.stderr}"
    let entryEq ← IO.Process.output { cmd := ix.toString, args := #["env", "addr", "--ixe",
      (dir / "named.ixe").toString, "eqEntry.eq_def"] }
    if entryEq.exitCode == 0 then
      throw <| IO.userError "compile --equations: unexpected eqEntry.eq_def in named artifact"
    -- The default for a selected closure embeds the exact same unfolding theorems without
    -- adding word equations (the omega proof that reaches word operations is a theorem).
    let defaultBytes ← compile "default" #[]
    let explicitBytes ← compile "explicit" #["--equations", "--word-equations"]
    let noWordsBytes ← compile "no-words" #["--no-word-equations"]
    unless defaultBytes == namedBytes && explicitBytes == namedBytes && noWordsBytes == namedBytes do
      throw <| IO.userError "compile default / --equations --word-equations / --no-word-equations .ixe bytes differ"
    let offBytes ← compile "off" #["--no-equations"]
    let offEnv ← IO.ofExcept (Ixon.deEnv offBytes)
    unless offEnv.consts.size < named.consts.size do
      throw <| IO.userError s!"compile --no-equations did not omit unfolding theorems ({offEnv.consts.size} vs {named.consts.size})"
    let offEq ← IO.Process.output { cmd := ix.toString, args := #["env", "addr", "--ixe",
      (dir / "off.ixe").toString, "eqLen.eq_def"] }
    if offEq.exitCode == 0 then
      throw <| IO.userError "compile --no-equations still included eqLen.eq_def"
    for (flags, what) in [(#["--equations-out", (dir / "x.json").toString],
          "retired --equations-out"),
        (#["--equations", "--no-equations"], "--equations with --no-equations"),
        (#["--word-equations", "--no-word-equations"], "--word-equations with --no-word-equations"),
        (#["--word-equations", "--no-equations"], "--word-equations with --no-equations")] do
      let refused ← run "refused" flags
      if refused.exitCode == 0 || (← (dir / "refused.ixe").pathExists) then
        throw <| IO.userError s!"compile accepted {what}"
    IO.println s!"compile: unfolding theorems embedded in .ixe by default and with --equations \
      ({named.consts.size} consts vs {offEnv.consts.size} with --no-equations); no sidecar JSON; \
      retired --equations-out and contradictory flags refused"

/-- `ix compile` automatically embeds closure-scoped `Ix.Circuit` attributes and
Tier-2 `checked def` guess specs into unhashed Ixon §7 binary metadata without
requiring `--circuit-schedule-out` or `--circuit-guesses-out`, without mutating
any constant content address or the constant Merkle root, and keeping both named
and `--anon` `.ixe` artifacts accepted by `ix check-lean` and Lean/Rust readers. -/
private def Tests.Cli.testCompileCircuitMeta : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  IO.FS.withTempDir fun dir => do
    -- Bare file (zero imports) verifies per-declaration content addresses never mutate.
    let bareSrc := dir / "Bare.lean"
    IO.FS.writeFile bareSrc <| String.intercalate "\n"
      [ "def cmAdd (x y : Nat) : Nat := x + y"
      , "def cmMul (x y : Nat) : Nat := x * y"
      , "def cmEntry (x y : Nat) : Nat := cmAdd x (cmMul x y)", "" ]
    -- Same-import unannotated file (same `alwaysBoundFor` compiler-trust roles)
    -- verifies bit-identical Merkle root and Header + §1..§6 prefix.
    let plainSrc := dir / "Plain.lean"
    IO.FS.writeFile plainSrc <| String.intercalate "\n"
      [ "import Ix.Compile.CircuitContract"
      , "def cmAdd (x y : Nat) : Nat := x + y"
      , "def cmMul (x y : Nat) : Nat := x * y"
      , "def cmEntry (x y : Nat) : Nat := cmAdd x (cmMul x y)", "" ]
    let annotSrc := dir / "Annotated.lean"
    IO.FS.writeFile annotSrc <| String.intercalate "\n"
      [ "import Ix.Compile.CircuitContract"
      , "open scoped Ix.Circuit"
      , "@[circuit_inline, circuit_static, circuit_repr(u64), circuit_intrinsic \"arith.add\", circuit_fuel]"
      , "def cmAdd (x y : Nat) : Nat := x + y"
      , "@[circuit_noinline, circuit_group \"arith\", circuit_unroll 4, circuit_lanes 2, circuit_split_fastpath, circuit_nofuel]"
      , "def cmMul (x y : Nat) : Nat := x * y"
      , "@[circuit_range_table pair, circuit_budget 16 256 64 128 4096]"
      , "def cmEntry (x y : Nat) : Nat := cmAdd x (cmMul x y)"
      , "checked def cmDouble (x : Nat) : Nat :="
      , "  hint x + x"
      , "  where check fun r => r == x + x"
      , "  by"
      , "    intro r hr"
      , "    simp [cmDouble.check, cmDouble] at hr"
      , "    exact hr"
      , "  complete by"
      , "    simp [cmDouble.check, cmDouble]"
      , "def cmGuessEntry (x : Nat) : Nat := cmDouble x + 1", "" ]
    let runIx (args : Array String) (label : String) : IO IO.Process.Output := do
      let out ← IO.Process.output { cmd := ix.toString, args }
      unless out.exitCode == 0 do
        throw <| IO.userError s!"{label} failed (exit {out.exitCode}):\n{out.stdout}\n{out.stderr}"
      return out
    let bareIxe := dir / "bare.ixe"
    let plainIxe := dir / "plain.ixe"
    let annotIxe := dir / "annotated.ixe"
    let guessIxe := dir / "guess.ixe"
    let guessAnonIxe := dir / "guess-anon.ixe"
    discard <| runIx #["compile", bareSrc.toString, "--no-build", "--no-equations",
      "--consts", "cmEntry", "--out", bareIxe.toString] "compile Bare.lean"
    discard <| runIx #["compile", plainSrc.toString, "--no-build", "--no-equations",
      "--consts", "cmEntry", "--out", plainIxe.toString] "compile Plain.lean"
    discard <| runIx #["compile", annotSrc.toString, "--no-build", "--no-equations",
      "--consts", "cmEntry", "--out", annotIxe.toString] "compile Annotated.lean (cmEntry)"
    let bareBytes ← IO.FS.readBinFile bareIxe
    let plainBytes ← IO.FS.readBinFile plainIxe
    let annotBytes ← IO.FS.readBinFile annotIxe
    let (bareEnv, bareMeta?) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta bareBytes)
    let (plainEnv, plainMeta?) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta plainBytes)
    let (annotEnv, annotMeta?) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta annotBytes)
    unless bareMeta?.isNone && plainMeta?.isNone do
      throw <| IO.userError "Unannotated file unexpectedly embedded §7 circuit metadata"
    let some cm := annotMeta?
      | throw <| IO.userError "Annotated.lean did not auto-embed §7 circuit metadata"
    -- Hard invariant: ZERO constant address or Merkle root mutation, and exact
    -- byte-for-byte identical Header + §1..§6 prefix!
    unless plainEnv.merkleRoot == annotEnv.merkleRoot do
      throw <| IO.userError s!"Merkle root mutated by circuit metadata: {repr plainEnv.merkleRoot} vs {repr annotEnv.merkleRoot}"
    unless plainEnv.consts.size == annotEnv.consts.size do
      throw <| IO.userError s!"const count mutated: {plainEnv.consts.size} vs {annotEnv.consts.size}"
    unless annotBytes.size > plainBytes.size && annotBytes.extract 0 plainBytes.size == plainBytes do
      throw <| IO.userError "Header + §1..§6 bytes mutated by §7 circuit metadata"
    let lookupAddr (env : Ixon.Env) (s : String) : IO Address := do
      let nm := Ix.Name.mkStr Ix.Name.mkAnon s
      match env.getAddr? nm with
      | some a => pure a
      | none => throw <| IO.userError s!"missing constant '{s}' in compiled env"
    let addAddrBare ← lookupAddr bareEnv "cmAdd"
    let addAddrPlain ← lookupAddr plainEnv "cmAdd"
    let addAddrAnnot ← lookupAddr annotEnv "cmAdd"
    let mulAddrBare ← lookupAddr bareEnv "cmMul"
    let mulAddrPlain ← lookupAddr plainEnv "cmMul"
    let mulAddrAnnot ← lookupAddr annotEnv "cmMul"
    let entryAddrBare ← lookupAddr bareEnv "cmEntry"
    let entryAddrPlain ← lookupAddr plainEnv "cmEntry"
    let entryAddrAnnot ← lookupAddr annotEnv "cmEntry"
    unless addAddrBare == addAddrPlain && addAddrPlain == addAddrAnnot &&
           mulAddrBare == mulAddrPlain && mulAddrPlain == mulAddrAnnot &&
           entryAddrBare == entryAddrPlain && entryAddrPlain == entryAddrAnnot do
      throw <| IO.userError "constant content addresses changed under @[circuit_*] attributes"
    unless cm.rangeCheck == .pairTable do
      throw <| IO.userError s!"expected rangeCheck=.pairTable, got {repr cm.rangeCheck}"
    let expectedBudget : Ixon.CircuitBudget := {
      maxChips := some 16, maxColumns := some 256, maxCallsPerChip := some 64,
      maxMemoryPerChip := some 128, maxTotalColumns := some 4096
    }
    unless cm.budget == expectedBudget do
      throw <| IO.userError s!"budget mismatch: {repr cm.budget}"
    unless cm.byAddress.size == 2 && cm.guesses.isEmpty do
      throw <| IO.userError s!"expected 2 fn schedules and 0 closure-scoped guesses, got {cm.byAddress.size} / {cm.guesses.size}"
    let some (_, addFs) := cm.byAddress.find? (·.1 == addAddrAnnot)
      | throw <| IO.userError "missing cmAdd in §7 byAddress"
    let some (_, mulFs) := cm.byAddress.find? (·.1 == mulAddrAnnot)
      | throw <| IO.userError "missing cmMul in §7 byAddress"
    unless addFs.inline == .always && addFs.isStatic && addFs.repr == some .u64 &&
           addFs.intrinsic == some "arith.add" && addFs.fuelParam == some "fuel" && !addFs.noFuel do
      throw <| IO.userError s!"cmAdd schedule mismatch: {repr addFs}"
    unless mulFs.inline == .never && mulFs.group == some "arith" && mulFs.unroll == some 4 &&
           mulFs.lanes == some 2 && mulFs.splitFastpath && mulFs.noFuel && mulFs.fuelParam.isNone do
      throw <| IO.userError s!"cmMul schedule mismatch: {repr mulFs}"
    -- Lean lazy verifier, Rust FFI readers, and `ix check-lean` all accept the §7 `.ixe`
    let parts ← IO.ofExcept (Ixon.deEnvVerifiedLazy annotBytes)
    unless parts.circuitMeta == some cm do
      throw <| IO.userError "deEnvVerifiedLazy did not return matching §7 circuit metadata"
    let rsFull ← IO.ofExcept (Ixon.rsDeEnv annotBytes)
    let rsLazy ← IO.ofExcept (Ixon.deEnvAnon annotBytes)
    unless rsFull.merkleRoot == plainEnv.merkleRoot && rsLazy.merkleRoot == plainEnv.merkleRoot do
      throw <| IO.userError "Rust readers disagreed on Merkle root for §7 .ixe"
    discard <| runIx #["check", "kernel", annotIxe.toString] "check kernel annotated.ixe"

    -- Tier-2 `checked def` guess auto-embedding with ZERO extra flags (named + `--anon`)
    discard <| runIx #["compile", annotSrc.toString, "--no-build", "--no-equations",
      "--consts", "cmGuessEntry", "--out", guessIxe.toString] "compile Annotated.lean (cmGuessEntry)"
    discard <| runIx #["compile", annotSrc.toString, "--no-build", "--no-equations", "--anon",
      "--consts", "cmGuessEntry", "--out", guessAnonIxe.toString] "compile Annotated.lean (cmGuessEntry --anon)"
    let guessBytes ← IO.FS.readBinFile guessIxe
    let guessAnonBytes ← IO.FS.readBinFile guessAnonIxe
    let (guessEnv, guessMeta?) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta guessBytes)
    let (guessAnonEnv, guessAnonMeta?) ← IO.ofExcept (Ixon.deEnvWithCircuitMeta guessAnonBytes)
    let some gcm := guessMeta?
      | throw <| IO.userError "cmGuessEntry did not auto-embed §7 guess metadata"
    let some gacm := guessAnonMeta?
      | throw <| IO.userError "cmGuessEntry --anon did not auto-embed §7 guess metadata"
    unless guessEnv.merkleRoot == guessAnonEnv.merkleRoot && guessAnonEnv.named.isEmpty do
      throw <| IO.userError "named vs --anon guess compile Merkle root mismatch or non-empty names"
    unless gcm.guesses.size == 1 && gacm.guesses.size == 1 do
      throw <| IO.userError s!"expected 1 embedded guess, got {gcm.guesses.size} / {gacm.guesses.size}"
    let g := gcm.guesses[0]!
    let ga := gacm.guesses[0]!
    unless g.name == some "cmDouble" && ga.name.isNone do
      throw <| IO.userError s!"unexpected guess diagnostic names: named={repr g.name}, anon={repr ga.name}"
    unless g.subject == ga.subject && g.checker == ga.checker &&
           g.theoremAddr == ga.theoremAddr && g.compAddr == ga.compAddr && g.compAddr.isSome do
      throw <| IO.userError "named vs --anon guess 32-byte addresses disagreed"
    for addr in [g.subject, g.checker, g.theoremAddr] ++ g.compAddr.toList do
      unless guessEnv.consts.contains addr do
        throw <| IO.userError s!"embedded guess address {addr} missing from compiled consts"
    discard <| runIx #["check", "kernel", guessIxe.toString] "check kernel guess.ixe"
    discard <| runIx #["check", "kernel", "--anon", guessAnonIxe.toString] "check kernel --anon guess-anon.ixe"
    IO.println "compile circuit-meta: auto-embedded §7 schedules & Tier-2 guesses (named + --anon), \
      zero address/Merkle-root mutation, verified by Lean/Rust readers and check kernel"

/-- End-to-end CLI fail-closed checks for default `IxVM-C` vs `--backend ixvm-a` opt-out:
- `--backend ixvm-a` combined with `--ixvm-compiled*` or `--allow-uncertified-ixvm` fails closed across
  all formal commands;
- bare `--dev-keys` without an explicit custom IxVM artifact fails closed;
- legacy pairing flags (`--aiur-gl`, `--aiur-chain`, `--l3-verifier`) on `ix legacy verify`/`compress`
  without `--backend ixvm-a` fail closed naming `ixvm-a`. -/
private def Tests.Cli.testIxvmBackendFlags : IO Unit := do
  let ix ← IO.FS.realPath ".lake/build/bin/ix"
  let zeroHex := String.ofList (List.replicate 64 '0')
  let conflictCases : List (String × Array String) := [
    ("verify --backend ixvm-a --ixvm-compiled", #["verify", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", zeroHex]),
    ("dev verify --backend ixvm-a --allow-uncertified-ixvm", #["dev", "verify", "--backend", "ixvm-a", "--allow-uncertified-ixvm", zeroHex]),
    ("prove claim --backend ixvm-a --ixvm-compiled", #["prove", "claim", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]),
    ("check vm --backend ixvm-a --ixvm-compiled", #["check", "vm", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]),
    ("aggregate --backend ixvm-a --ixvm-compiled", #["aggregate", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa"]),
    ("compress --backend ixvm-a --ixvm-compiled", #["compress", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", zeroHex]),
    ("prove binding --backend ixvm-a --ixvm-compiled", #["prove", "binding", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "e.ixe"]),
    ("dev codegen --backend ixvm-a --ixvm-compiled", #["dev", "codegen", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "--check"]),
    ("shard refine --backend ixvm-a --ixvm-compiled", #["shard", "refine", "--ixes", "m.ixes", "--out", "o.ixes", "--backend", "ixvm-a", "--ixvm-compiled", "c.ixa", "e.ixe"])
  ]
  let isVerify (args : Array String) : Bool :=
    args[0]? == some "verify" ||
      (args[0]? == some "legacy" && args[1]? == some "verify") ||
      (args[0]? == some "dev" && args[1]? == some "verify")
  for (label, args) in conflictCases do
    let out ← Tests.Cli.runEnv ix.toString args (if isVerify args then Tests.Cli.verifyEnvScrub else #[])
    Tests.Cli.expect label out 2 ["--backend ixvm-a cannot be combined with"]
  -- Release commands refuse bypass / prover-chosen-key flags at parse time (exit 2)
  let releaseRejectsDevFlags : List (String × Array String) := [
    ("release verify --rust-verifier", #["verify", "--rust-verifier", zeroHex]),
    ("release verify --dev-keys", #["verify", "--dev-keys", zeroHex]),
    ("release verify --allow-uncertified-ixvm", #["verify", "--allow-uncertified-ixvm", zeroHex]),
    ("release verify --dynamic-claim", #["verify", "--dynamic-claim", "c.bin", zeroHex]),
    ("release verify --outer-vk", #["verify", "--outer-vk", "o.vk", zeroHex]),
    ("release prove claim --dev-keys", #["prove", "claim", "--dev-keys"]),
    ("release check vm --dev-keys", #["check", "vm", "--dev-keys"]),
    ("release aggregate --dev-keys", #["aggregate", "--dev-keys"]),
    ("release compress --dev-keys", #["compress", "--dev-keys", zeroHex]),
    ("release prove binding --dev-keys", #["prove", "binding", "--dev-keys", "e.ixe"]),
    ("release shard refine --dev-keys", #["shard", "refine", "--ixes", "m.ixes", "--out", "o.ixes", "--dev-keys", "e.ixe"])
  ]
  for (label, args) in releaseRejectsDevFlags do
    let out ← Tests.Cli.runEnv ix.toString args (if isVerify args then Tests.Cli.verifyEnvScrub else #[])
    Tests.Cli.expect label out 2 []
  -- Under `ix dev`, bare `--dev-keys` without an explicit custom IxVM artifact still fails closed
  let bareDevKeyCases : List (String × Array String) := [
    ("dev prove claim --dev-keys", #["dev", "prove", "claim", "--dev-keys"]),
    ("dev check-vm --dev-keys", #["dev", "check-vm", "--dev-keys"]),
    ("dev aggregate --dev-keys", #["dev", "aggregate", "--dev-keys"]),
    ("dev prove binding --dev-keys", #["dev", "prove", "binding", "--dev-keys", "e.ixe"]),
    ("dev codegen --dev-keys", #["dev", "codegen", "--check", "--dev-keys"])
  ]
  let scrubbedEnv : Array (String × Option String) :=
    #[("IX_IXVM_COMPILED_ARTIFACT", none), ("IX_AIUR_ARTIFACT", none)]
  for (label, args) in bareDevKeyCases do
    let out ← Tests.Cli.runEnv ix.toString args scrubbedEnv
    Tests.Cli.expect label out 2 ["--dev-keys requires an explicit custom IxVM artifact"]
  -- R46: `ix legacy setup --dev-srs` returns exitPartial (4), never 0
  let devSrsSetup ← Tests.Cli.runEnv ix.toString #["legacy", "setup", "--dev-srs"]
  Tests.Cli.expect "legacy setup --dev-srs exits partial (4)" devSrsSetup 4 ["PARTIAL"]
  let legacyDefaultCases : List (String × Array String) := [
    ("legacy verify --l3-verifier without --backend ixvm-a", #["legacy", "verify", "--l3-verifier", "b.json", "--l3-verifier-digest", zeroHex, zeroHex]),
    ("legacy verify --aiur-gl without --backend ixvm-a", #["legacy", "verify", "--aggregate", "--aiur-gl", "g.ixa", zeroHex]),
    ("legacy compress --aiur-gl without --backend ixvm-a", #["legacy", "compress", "--aiur-gl", "g.ixa", zeroHex]),
    ("legacy compress --aiur-chain without --backend ixvm-a", #["legacy", "compress", "--aiur-chain", "c.json", "--aiur-chain-digest", zeroHex, zeroHex])
  ]
  for (label, args) in legacyDefaultCases do
    let out ← Tests.Cli.runEnv ix.toString args (if isVerify args then Tests.Cli.verifyEnvScrub else #[])
    Tests.Cli.expect label out 2 ["ixvm-a"]
  IO.println "CLI: --backend ixvm-a conflict guards, bare --dev-keys refusal, and default IxVM-C legacy pairing refusal passed"

public def Tests.Cli.suite : IO UInt32 := do
  Tests.Cli.run "lake" (#["exe", "ix", "--help"]) none
  Tests.Cli.testIxvmBackendFlags
  Tests.Cli.testCompileNoBuild
  Tests.Cli.testCompileContracts
  Tests.Cli.testCompileLocal
  Tests.Cli.testCompileReportAbort
  Tests.Cli.testPublishedEnvelopeVersion
  Tests.Cli.testCompileExportForeignRoles
  Tests.Cli.testCheckIxeExits
  Tests.Cli.testDeepRecordExits
  Tests.Cli.testKernelLimits
  Tests.Cli.testCompileEquations
  Tests.Cli.testCompileCircuitMeta
  --Tests.Cli.run "ix" (#["store", "ix_test/IxTest.lean"]) none
  --Tests.Cli.run "ix" (#["prove", "ix_test/IxTest.lean", "one"]) none
  return 0
