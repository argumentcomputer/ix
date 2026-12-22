import Tests.FormalChecks.Common

/-!
# `formal-checks controller`

Exercise the in-process aggregate controller (`ix prove --aggregate`,
`--lanes`) on production artifacts.

Uses the two-claim environment `claims.ixt.controller.ixe` that
`formal-aiur-tests` writes for `Scripts/CheckFormal.lean`, partitioned into two leaves:

- a claim whose record exceeds the per-record ceiling and cannot be split
  stops the run, and no manifest is published;
- the structural fold (`--structural-above 0`) proves on CPU lanes, reaches
  the composed verdict, verifies independently with `ix verify --aggregate`,
  passes the identity-blob pin checks (`formal-aiur-tests pins <root>`,
  accepting the pinned blob and rejecting every forged one), is refused as a
  claim proof, and a rerun resumes from the cache without executing a claim;
- the claims alone (`ix prove --ixe --ixes`) print one `shard address` line
  per claim, and `ix verify` accepts them against the partition proven.

`--pipeline` additionally runs the complete recursive aggregation, on CUDA
lanes with `--devices` (which needs a CUDA build of `ix`); `--devices` affects
nothing else. All logs and the report are preserved in the fixture directory.
-/

namespace Tests.FormalChecks.Controller

open Lean System Tests.FormalChecks

/-- Trust-affecting environment variables refused by `ix verify` on release paths
(matching `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`). -/
private def verifyForbiddenEnvVars : Array String := #[
  "IX_IXVM_COMPILED_ARTIFACT",
  "IX_IXVM_COMPILED_PIN",
  "IX_IXVM_COMPILED_PIN_DIGEST",
  "IX_IXVM_COMPILED_DIGEST",
  "IX_IXVM_COMPILED_VK_DIGEST",
  "IX_AIUR_ARTIFACT",
  "IX_AIUR_ARTIFACT_DIGEST",
  "IX_AGGR_ARTIFACT",
  "IX_AGGR_ARTIFACT_DIGEST",
  "IX_AGGR_FIXED_IXVM_VK",
  "IX_VERIFIER_ARTIFACT",
  "IX_VERIFIER_ARTIFACT_DIGEST",
  "IX_AIUR_PIN",
  "IX_AIUR_PIN_DIGEST",
  "IX_AIUR_ALLOW_UNSIGNED_PIN",
  "IX_AIUR_ADVICE",
  "IX_AIUR_CIRCUIT_VERDICT",
  "IX_PROVER_EXECUTOR",
  "IX_FRONTEND_PARSE_ARTIFACT",
  "IX_FRONTEND_ELAB_STX_ARTIFACT",
  "IX_FRONTEND_ELAB_ARTIFACT",
  "IX_FRONTEND_IXON_LITE_ARTIFACT"
]

/-- Return `env` with every variable in `verifyForbiddenEnvVars` explicitly unset (`none`). -/
private def scrubVerifyEnv (env : Array (String × Option String)) :
    Array (String × Option String) :=
  env.filter (fun (k, _) => !verifyForbiddenEnvVars.contains k) ++
    verifyForbiddenEnvVars.map (fun k => (k, none))

def usage : String :=
  "usage: formal-checks controller [--devices DEVICES] [--pipeline] [--pipeline-ram-gib N] [--ixvm-a | --pinned-aggregation-c] \
    [--ixvm-artifact A] --recursion-artifact A --aggregate-artifact A fixtures"

/-- The run's fixed context. -/
structure Context where
  out : FilePath
  report : Report
  env : Array (String × Option String)

/-- Run `command`, logged to `NN-name.log`, and record it. Its exit status must
be success unless `succeeds` is false. Returns the log. -/
def run (c : Context) (name : String) (command : Array String)
    (extra : Array (String × Option String) := #[]) (succeeds := true) : IO String := do
  let log := c.out / s!"{pad2 (← c.report.count "commands")}-{name}.log"
  let start ← seconds
  let child ← spawnLogged command (c.env ++ extra) log
  let code ← waitFor child (some 1800) name
  c.report.push "commands" (Json.mkObj [("name", toJson name), ("command", toJson command),
    ("log", toJson (log.fileName.getD "")), ("exit_code", toJson code.toNat),
    ("seconds", floatJson ((← seconds) - start))])
  c.report.save
  if (code == 0) != succeeds then
    let body := (← IO.FS.readFile log).trimAscii.toString
    let tail := if body.length > 1500 then s!"...\n{body.drop (body.length - 1500)}" else body
    fail s!"{name}: unexpected status {code}; see {log}\n--- log output ---\n{tail}"
  IO.FS.readFile log

def mentions (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

def logLines (text : String) : List String :=
  (text.splitOn "\n").map (·.trimAscii.toString)

/-- A store address as the CLI prints it: 64 lowercase hex digits. -/
def isAddress (s : String) : Bool :=
  s.length == 64 && s.all fun ch => ch.isDigit || ('a' ≤ ch && ch ≤ 'f')

/-- The root address an aggregating `ix prove` prints last on stdout. -/
def rootOf (name text : String) : IO String := do
  let some root := (logLines text).reverse.find? isAddress
    | fail s!"{name}: printed no root address"
  return root

/-- The `shard address` lines a claims-only `ix prove` prints. -/
def claimLines (text : String) : Array (Nat × String) :=
  (logLines text).toArray.filterMap fun line =>
    match line.splitOn " " with
    | [id, address] => (id.toNat?).bind fun id => if isAddress address then some (id, address) else none
    | _ => none

/-- Whether the controller's `[lanes]` log shows a claim being executed. -/
def executedClaim (text : String) : Bool :=
  (logLines text).any fun line => mentions line "claim" && mentions line "execution started"

def main (argv : List String) : IO UInt32 := do
  let args ← match Args.parse ["pipeline", "ixvm-a", "pinned-aggregation-c"] argv with
    | .ok a => pure a
    | .error e => return ← usageError usage e
  let some fixtures := args.positional[0]? | return ← usageError usage "missing fixtures"
  let ixvmA := args.has "ixvm-a"
  let pinned := args.has "pinned-aggregation-c"
  if pinned && ixvmA then return ← usageError usage "aggregation-c requires compiled IxVM"
  let ixvmArtifact? ← match args.flag? "ixvm-artifact" with
    | some p => pure (some p)
    | none => if ixvmA then pure none else IO.getEnv "IX_IXVM_COMPILED_ARTIFACT"
  let (some ixvmArtifact, some recursionArtifact, some aggregateArtifact) :=
      (ixvmArtifact?, args.flag? "recursion-artifact", args.flag? "aggregate-artifact")
    | return ← usageError usage "the three artifacts are required"
  let devices : Option (List (Option Nat)) := match args.flag? "devices" with
    | none => some [none, none]
    | some s => (s.splitOn ",").mapM fun d => (d.trimAscii.toString.toNat?).map some
  let some devices := devices | return ← usageError usage "invalid CUDA device indices"
  if devices.isEmpty || devices.any (fun d => d.any (· ≥ 2 ^ 31)) then
    return ← usageError usage "invalid CUDA device indices"
  let gpu := args.has "devices"
  let pipeline := args.has "pipeline"
  -- `ix prove --lanes N --gpu-device D` proves on devices D … D+N-1, or with
  -- IX_PROVER_SHARED_DEVICES=1 runs every lane on D.
  let first := (devices.head?.bind id).getD 0
  let shared := gpu && devices.length > 1 && devices.all (· == some first)
  if pipeline && gpu && !shared &&
      devices != (List.range devices.length).map (some <| first + ·) then
    return ← usageError usage "--pipeline needs consecutive or repeated CUDA devices"
  let pipelineRam := ((args.flag? "pipeline-ram-gib").bind String.toNat?).getD 192
  let fixtures ← IO.FS.realPath (System.FilePath.mk fixtures)
  let out ← freshDir fixtures "controller-check-"
  let ixBinary ← absolute ".lake/build/bin/ix"
  let formalAiurTests ← absolute ".lake/build/bin/formal-aiur-tests"
  unless ← formalAiurTests.pathExists do
    fail s!"missing {formalAiurTests}; build formal-aiur-tests first"
  let artifacts ← [ixvmArtifact, recursionArtifact, aggregateArtifact].toArray.mapM
    fun p => IO.FS.realPath (System.FilePath.mk p)
  let ixvmEnv : Array (String × Option String) :=
    if ixvmA then
      #[("IX_AIUR_ARTIFACT", some artifacts[0]!.toString), ("IX_IXVM_COMPILED_ARTIFACT", none)]
    else
      #[("IX_IXVM_COMPILED_ARTIFACT", some artifacts[0]!.toString), ("IX_AIUR_ARTIFACT", none)]
  let backendFlags : Array String := if ixvmA then #["--backend", "ixvm-a"] else #[]
  let oppositeBackendFlags : Array String := if ixvmA then #[] else #["--backend", "ixvm-a"]
  -- The two claims validate their binding in-claim, on both routes: on IxVM-C
  -- a two-shard `--aggregate` would otherwise prove a binding first.
  let bindingFlags : Array String := #["--no-assume-binding"]
  let aggrPathStr := artifacts[2]!.toString
  let isFixedAggr := mentions aggrPathStr "fixed-ixvm" || mentions aggrPathStr "aggregation-c" ||
    mentions aggrPathStr "aggregation-a"
  let aggrFlags : Array String :=
    if !isFixedAggr && !pinned then #["--aggr-mode", "dynamic"]
    else if pinned then #["--aggr-mode", "fixed"]
    else #[]
  -- Keep the dynamic artifact for the independent key checks. Resolve
  -- the compiled release verifier by its committed identity through the
  -- production CLI, including on a cache miss.
  let legacyEnv : Array (String × Option String) := #[
    ("IX_AGGR_ARTIFACT", some aggrPathStr)]
  let pinnedEnv : Array (String × Option String) := #[
    ("IX_AGGR_ARTIFACT", none)]
  let mut env : Array (String × Option String) := #[("IX_CUDA", some "0"),
    ("AIUR_TRACE_ONLY_LOOKUPS", some "0")] ++ ixvmEnv ++
      (if pinned then pinnedEnv else if !isFixedAggr then legacyEnv
       else #[("IX_AGGR_ARTIFACT", some aggrPathStr)])
  if shared then env := env.push ("IX_PROVER_SHARED_DEVICES", some "1")
  let report ← Report.new out [("success", false), ("devices", toJson devices),
    ("ixvm_a", toJson ixvmA), ("pinned_aggregation_c", toJson pinned),
    ("commands", Json.arr #[]), ("revision", toJson (← revision)),
    ("binary_sha256", toJson (← sha256 ixBinary)),
    ("artifact_sha256", toJson (← artifacts.mapM sha256))]
  IO.println s!"Controller validation logs: {out}"
  (← IO.getStdout).flush
  let c : Context := { out, report, env }
  let vc : Context := { c with env := scrubVerifyEnv c.env }
  let mut aggrDigestFlags : Array String := #[]
  if let some d ← IO.getEnv "IX_AGGR_ARTIFACT_DIGEST" then
    if !d.isEmpty then
      aggrDigestFlags := #["--aggr-artifact-digest", d]
  let verifyIxvmFlags : Array String :=
    if ixvmA then #["--aiur-artifact", artifacts[0]!.toString]
    else #["--ixvm-compiled", artifacts[0]!.toString]
  let verifyAggrIxvmFlags : Array String := if ixvmA then verifyIxvmFlags else #[]
  let verifyAggrFlags : Array String :=
    if pinned then #["--aggr-mode", "fixed"]
    else aggrFlags ++ #["--aggr-artifact", aggrPathStr] ++ aggrDigestFlags
  let crossVerifyAggrFlags : Array String :=
    if pinned then #["--aggr-mode", "dynamic", "--aggr-artifact", aggrPathStr] ++ aggrDigestFlags
    else verifyAggrFlags
  try
    -- A real dependency-bearing IxVM environment, split into two leaves.
    let tinyPath := fixtures / "claims.ixt.controller.ixe"
    unless ← tinyPath.pathExists do
      fail "regenerate formal-aiur-tests fixtures: missing controller environment"
    let tiny := tinyPath.toString
    let ix := ixBinary.toString
    let manifest := (out / "two.ixes").toString
    let _ ← run c "partition" #[ix, "shard", "split", tiny, "--shards", "2", "--out", manifest]

    -- Under a 1 KiB record ceiling every claim is bisected down to one
    -- atomic block that still does not fit, which must stop the run.
    let failedManifest := out / "failed.ixes"
    let text ← run c "ceiling-failure" (#[ix, "prove", "env", tiny] ++ backendFlags ++ aggrFlags ++ bindingFlags ++ #["--aggregate", "--no-cache", "--no-index",
        "--ixes", manifest, "--trace-shards", "--jobs", "2", "--exec-jobs", "2",
        "--max-ram", "16", "--out-ixes", failedManifest.toString])
      #[("AIUR_RECORD_MAX_BYTES", some "1024"),
        ("AIUR_HOST_WORKSPACE_BYTES", some (toString (4 * 2 ^ 30))),
        ("AIUR_LANES_CACHE_DIR", some (out / "failed-cache").toString)] (succeeds := false)
    unless mentions text "cannot be split further" do
      let tail := if text.length > 1500 then s!"...\n{text.drop (text.length - 1500)}" else text
      fail s!"an unsplittable claim over the record ceiling did not stop the run\n--- log output ---\n{tail}"
    if ← failedManifest.pathExists then fail "the failed run published a completed manifest"

    -- Every join structural: proves, passes the composed verdict, verifies
    -- independently, and resumes from the aggregate cache.
    let structuralManifest := (out / "structural.ixes").toString
    let structural := #[ix, "prove", "env", tiny] ++ backendFlags ++ aggrFlags ++ bindingFlags ++ #["--aggregate", "--structural-above", "0",
      "--ixes", manifest, "--trace-shards", "--jobs", "2", "--exec-jobs", "2", "--max-ram", "64",
      "--out-ixes", structuralManifest]
    -- Keep the fixed-key compiled controller inside the same 64 GiB
    -- budget as the handwritten path, with two 16 GiB proof workspaces.
    let cpuEnv := #[("AIUR_HOST_WORKSPACE_BYTES", some (toString (16 * 2 ^ 30))),
      ("AIUR_LANES_CACHE_DIR", some (out / "cache").toString)]
    let text ← run c "structural" structural cpuEnv
    let root ← rootOf "structural" text
    unless mentions text "composed verdict OK" do fail "the controller skipped the composed verdict"
    let _ ← run vc "structural-verify" (#[ix, "verify"] ++ backendFlags ++ verifyAggrIxvmFlags ++ verifyAggrFlags ++
      #["--aggregate", "--structural-above", "0", "--ixe", tiny, "--ixes", structuralManifest, root])
    let legacy := if pinned then
        { c with env := legacyEnv ++ #[("IX_IXVM_COMPILED_ARTIFACT", some artifacts[0]!.toString),
          ("IX_CUDA", some "0"), ("AIUR_TRACE_ONLY_LOOKUPS", some "0")] }
      else c
    let crossVerifyCtx : Context := { legacy with env := scrubVerifyEnv legacy.env }
    let crossLog ← run crossVerifyCtx "structural-cross-backend-reject"
      (#[ix, "verify"] ++ oppositeBackendFlags ++ crossVerifyAggrFlags ++
        #["--aggregate", "--structural-above", "0", "--ixe", tiny, "--ixes", structuralManifest, root])
      #[] (succeeds := false)
    if mentions crossLog "verify refused environment variable" then
      fail "structural-cross-backend-reject failed on environment-variable check instead of backend mismatch"
    -- Exercise the identity-blob half of `formal-aiur-tests pins ROOT` on the
    -- already-proved `IXAGGR2` aggregate root (zero extra proving time).
    if pinned then
      let _ ← run legacy "dynamic-key-pins" #["lake", "env", formalAiurTests.toString, "pins"]
    let pinsMode := if pinned then "pins-fixed" else if ixvmA && isFixedAggr then "pins-fixed-a" else "pins"
    let pinsText ← run c "structural-pins"
      #["lake", "env", formalAiurTests.toString, pinsMode, root]
    unless mentions pinsText "the root verifies under the pinned identity blob"
        && mentions pinsText "rejected under a forged aggregation entry index" do
      fail "formal-aiur-tests pins did not complete the aggregate root identity-blob checks"
    let rootAsClaimLog ← run vc "reject-root-as-claim" (#[ix, "verify"] ++ backendFlags ++ verifyIxvmFlags ++
      #["--ixe", tiny, "--ixes", structuralManifest, root]) (succeeds := false)
    if mentions rootAsClaimLog "verify refused environment variable" then
      fail "reject-root-as-claim failed on environment-variable check instead of rejecting the aggregate root"
    let text ← run c "structural-resume" structural cpuEnv
    unless (← rootOf "structural-resume" text) == root do
      fail "the resumed run proved another root"
    if executedClaim text then fail "the resumed run executed a claim again"
    unless mentions text "cache hit" do fail "the resumed run ignored the aggregate cache"
    report.set "structural_root" (toJson root)

    -- The claims alone: reuse the verified leaf proofs indexed under `out/cache`
    -- by `structural`, emit one `shard address` line per claim, and verify each.
    let claimsManifest := (out / "claims.ixes").toString
    let text ← run c "claims-only" (#[ix, "prove", "env", tiny] ++ backendFlags ++ #["--ixes", manifest, "--jobs", "2",
      "--exec-jobs", "2", "--max-ram", "64", "--out-ixes", claimsManifest]) cpuEnv
    let claims := claimLines text
    unless claims.size == 2 do
      fail s!"claims-only: expected two `shard address` lines, found {claims.size}"
    let _ ← run vc "claims-verify" (#[ix, "verify"] ++ backendFlags ++ verifyIxvmFlags ++
      #["--ixe", tiny, "--ixes", claimsManifest] ++ claims.map (·.2))
    report.set "claim_proofs" (toJson (claims.map (·.2)))

    if pipeline then
      let finalManifest := (out / "final.ixes").toString
      let mut command := #[ix, "prove", "env", tiny] ++ backendFlags ++ aggrFlags ++ bindingFlags ++ #["--aggregate", "--ixes", manifest,
        "--trace-shards", "--shard-rows", "4194304", "--max-ram", toString pipelineRam,
        "--exec-jobs", "2", "--out-ixes", finalManifest]
      if gpu then
        command := command ++ #["--lanes", toString devices.length, "--gpu-device", toString first]
      else
        command := command ++ #["--jobs", "2"]
      let cache := #[("AIUR_LANES_CACHE_DIR", some (out / "pipeline-cache").toString)]
      let address ← rootOf "pipeline" (← run c "pipeline" command cache)
      let _ ← run vc "pipeline-verify" (#[ix, "verify"] ++ backendFlags ++ verifyAggrIxvmFlags ++ verifyAggrFlags ++
        #["--aggregate", "--ixe", tiny, "--ixes", finalManifest, address])
      let text ← run c "pipeline-resume" command cache
      unless (← rootOf "pipeline-resume" text) == address do
        fail "the resumed pipeline proved another root"
      if executedClaim text then fail "the resumed pipeline executed a claim"
      report.set "pipeline_proof" (toJson address)
    report.set "success" true
    IO.println s!"Controller validation passed: {out / "report.json"}"
    report.save
    return 0
  catch e =>
    report.save
    throw e

end Tests.FormalChecks.Controller
