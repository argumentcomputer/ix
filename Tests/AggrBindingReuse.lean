module

public import LSpec
public import Ix.IxVM.ClaimHarness
public import Ix.CompileCertified
public import Ix.Meta

/-!
# One binding proof, two aggregates

End to end through the `ix` binary. The `binding` claim for the default role
table is proven once (`ix prove-binding`), from an environment that carries
the roles and their evidence. Two other environments with that binding, each
a different claim set and carrying only the binding's section, are sharded
(`ix shard`) and their shards proven assuming the binding (`ix prove
--assume-binding`). The second set is proven as trace-shard batches
(`--trace-shards`), whose proving ahead must assume the binding too. Each is
then aggregated with the same proof file (`ix aggregate --binding-proof`),
and its root verifies as the claim an aggregate
that validates its binding states (`ix verify --aggregate --ixe --ixes`).
The shard proofs alone compose only with the proof file (`ix verify --ixes
--binding-proof`); they do not compose without it, with a proof of another
claim in its place, or with the proof file corrupted, and without it the
aggregate refuses them.

The proof fixtures contain the non-string synthesized primitives and no
string literals. A separate execution-only comparison keeps the original
closures with String and String.ofList under test on both backends. IxVM-C
rejects the last shard of each expanded closure. IxVM-A executes every shard.

The two aggregates take minutes of recursion and about 190 GB, so `run`
(`aggregate-binding-reuse`) is a manual runner. `cli` (`binding-proof-cli`)
is the same flow without the two aggregates and their verification: the
binding proof, the shard proofs, their composition with the binding proof and
every refusal, in about a minute. Both need `.lake/build/bin/ix` (`lake build
ix`) and keep the store and caches in a temporary `HOME`.
-/

public section

namespace Tests.Aggr.BindingReuse

open LSpec

/-- The closures of `names` and of the constants the kernel fabricates
    during reduction, with every inductive's recursors
    (`IxVM.ClaimHarness.collectCertifiedClosure`: the binder-data annotator
    installs an inductive block only with its recursor, and leaves undecided
    data, which IxVM refuses, over a block it could not install), compiled,
    with the default role binding's section and nothing else: no role records
    or evidence, which a claim that assumes its binding never reads. -/
private def boundClosure (leanEnv : Lean.Environment) (names : Array Lean.Name)
    (includeStrings : Bool) :
    IO Ixon.Env := do
  for n in names do
    unless leanEnv.constants.contains n do
      throw (IO.userError s!"{n} is not in the test environment")
  let prims := IxVM.ClaimHarness.synthesizedPrimNames.filter fun n =>
    includeStrings || (n != `String && n != `String.ofList)
  let closure := IxVM.ClaimHarness.collectCertifiedClosure (names ++ prims) leanEnv
  let out ← IO.ofExcept (← Ix.CompileM.compileCertified leanEnv closure)
  let bytes ← IO.ofExcept Ix.Kernel.Reader.defaultTableBytes
  let address ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  pure { out.env with roleBinding := some { address, bytes } }

private def isAddressHex (s : String) : Bool :=
  s.length == 64 && s.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private def lines (s : String) : List String :=
  (s.splitOn "\n").map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- Where `ix` keeps the object at `hex` in the store under `home`
    (`Ix.Store.storePath`). -/
private def storeFile (home : System.FilePath) (hex : String) : System.FilePath :=
  home / ".ix" / "store" / (hex.take 2).toString / ((hex.drop 2).take 2).toString /
    ((hex.drop 4).take 2).toString / (hex.drop 6).toString

/-- Trust-affecting environment variables refused by `ix verify` on release paths
(matching `Ix.Cli.FormalAiur.verifyForbiddenEnvVars`). -/
private def verifyEnvScrub : Array (String × Option String) := #[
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

/-- Translate inherited artifact/mode environment variables for `ix verify` into explicit CLI
flags without combining `--ixvm-compiled*` and `--aiur-artifact*` or conflicting with
`--backend ixvm-a`. -/
private def verifyEnvFlags (ixvmA aggregate : Bool) : IO (Array String) := do
  let mut flags : Array String := #[]
  let pairs : Array (String × String) :=
    if ixvmA then
      #[("IX_AIUR_ARTIFACT", "--aiur-artifact"),
        ("IX_AIUR_ARTIFACT_DIGEST", "--aiur-artifact-digest")]
    else
      #[("IX_IXVM_COMPILED_ARTIFACT", "--ixvm-compiled"),
        ("IX_IXVM_COMPILED_PIN", "--ixvm-compiled-pin"),
        ("IX_IXVM_COMPILED_PIN_DIGEST", "--ixvm-compiled-pin-digest"),
        ("IX_IXVM_COMPILED_DIGEST", "--ixvm-compiled-digest"),
        ("IX_IXVM_COMPILED_VK_DIGEST", "--ixvm-compiled-vk-digest")]
  for (envVar, flag) in pairs do
    if let some val ← IO.getEnv envVar then
      if !val.isEmpty then
        flags := flags ++ #[flag, val]
  if aggregate then
    if let some raw ← IO.getEnv "IX_AGGR_FIXED_IXVM_VK" then
      match raw.trimAscii.toString.toLower with
      | "0" | "false" | "no" => flags := flags ++ #["--aggr-mode", "dynamic"]
      | "1" | "true" | "yes" => flags := flags ++ #["--aggr-mode", "fixed"]
      | _ => pure ()
    for (envVar, flag) in #[("IX_AGGR_ARTIFACT", "--aggr-artifact"),
        ("IX_AGGR_ARTIFACT_DIGEST", "--aggr-artifact-digest")] do
      if let some val ← IO.getEnv envVar then
        if !val.isEmpty then
          flags := flags ++ #[flag, val]
  return flags

/-- Run `ix` with `HOME` set to `home`, logging the command, its exit code
    and time, and on failure the end of its output. -/
private def ix (exe : String) (home : System.FilePath) (args : Array String)
    (extraEnv : Array (String × Option String) := #[]) :
    IO IO.Process.Output := do
  IO.eprintln s!"[binding-reuse] ix {" ".intercalate args.toList}"
  let started ← IO.monoMsNow
  let out ← IO.Process.output {
    cmd := "env", args := #[s!"HOME={home}", exe] ++ args, env := lakeSpawnEnv ++ extraEnv }
  IO.eprintln s!"[binding-reuse]   exit {out.exitCode} in {(← IO.monoMsNow) - started} ms"
  if out.exitCode != 0 then
    IO.eprintln s!"{(out.stdout.takeEnd 1500).toString}\n{(out.stderr.takeEnd 1500).toString}"
  pure out

/-- Run `ix verify` with trust-affecting environment variables unset and forwarded as CLI flags. -/
private def ixVerify (exe : String) (home : System.FilePath) (args : Array String)
    (ixvmA : Bool := false) (aggregate : Bool := false) : IO IO.Process.Output := do
  let envFlags ← verifyEnvFlags ixvmA aggregate
  ix exe home (#["verify"] ++ envFlags ++ args) verifyEnvScrub

/-- One claim set: shard it, prove its shards assuming the binding (one
    execution each, or with `traceShards` as trace-shard batches proven
    ahead), check their composition with the binding proof, and without it,
    with a shard proof in its place and with it corrupted; check that the
    aggregate refuses them without it; with `aggregate`, aggregate them
    with it and verify the root against the environment. -/
private def claimSet (exe : String) (home dir : System.FilePath) (label : String)
    (env : Ixon.Env) (shards : Nat) (bindingProof : System.FilePath) (aggregate : Bool)
    (traceShards : Bool := false) :
    IO (Array (String × Bool)) := do
  let ixe := dir / s!"{label}.ixe"
  let ixes := dir / s!"{label}.ixes"
  IO.FS.writeBinFile ixe (← IO.ofExcept (Ixon.serEnv env))
  let sharded ← ix exe home #["shard", "split", ixe.toString, "--shards", toString shards,
    "--out", ixes.toString]
  if sharded.exitCode != 0 then return #[(s!"{label}: ix shard split", false)]
  let proveFlags := if traceShards then #["--assume-binding", "--trace-shards"]
    else #["--assume-binding"]
  let proved ← ix exe home (#["prove", "env", ixe.toString, "--ixes", ixes.toString]
    ++ proveFlags)
  -- Claims proven on the controller print `shard-id address`.
  let proofs := (lines proved.stdout).filterMap (fun l => (l.splitOn " ").getLast?) |>.filter isAddressHex
  if proved.exitCode != 0 || proofs.isEmpty then
    return #[(s!"{label}: ix prove {" ".intercalate proveFlags.toList}", false)]
  let envArgs := #["--ixe", ixe.toString, "--ixes", ixes.toString]
  let composed ← ixVerify exe home (envArgs ++ proofs.toArray ++
    #["--binding-proof", bindingProof.toString])
  let unbound ← ixVerify exe home (envArgs ++ proofs.toArray)
  -- a proof of another claim (the first shard's) in the binding proof's place
  let otherClaim := dir / s!"{label}-shard-claim.proof"
  IO.FS.writeBinFile otherClaim (← IO.FS.readBinFile (storeFile home proofs.head!))
  let wrongClaim ← ixVerify exe home (envArgs ++ proofs.toArray ++
    #["--binding-proof", otherClaim.toString])
  -- the binding proof with its last byte, in the STARK proof's bytes, changed
  let good ← IO.FS.readBinFile bindingProof
  let corrupt := dir / s!"{label}-corrupt-binding.proof"
  IO.FS.writeBinFile corrupt (good.set! (good.size - 1) (good.get! (good.size - 1) ^^^ 1))
  let corrupted ← ixVerify exe home (envArgs ++ proofs.toArray ++
    #["--binding-proof", corrupt.toString])
  let aggrEnv? ← IO.getEnv "IX_AGGR_ARTIFACT"
  let aggrModeArgs : Array String := match aggrEnv? with
    | some p =>
      if !p.isEmpty && !((p.splitOn "fixed-ixvm").length > 1) &&
         !((p.splitOn "aggregation-c").length > 1) &&
         !((p.splitOn "aggregation-a").length > 1) then
        #["--aggr-mode", "dynamic"]
      else #[]
    | none => #[]
  let refused ← ix exe home (#["aggregate"] ++ aggrModeArgs ++ envArgs ++ proofs.toArray ++ #["--no-write"])
  let proven := if traceShards then "proven as trace-shard batches " else ""
  let notEnvRefusal (out : IO.Process.Output) : Bool :=
    !out.stderr.contains "verify refused environment variable"
  let refusals := #[
    (s!"{label}: {proofs.length} shard proofs {proven}that assume the binding compose with the binding proof",
      composed.exitCode == 0),
    (s!"{label}: without the binding proof they do not compose",
      unbound.exitCode != 0 && notEnvRefusal unbound),
    (s!"{label}: with a shard proof in the binding proof's place they do not compose",
      wrongClaim.exitCode != 0 && notEnvRefusal wrongClaim),
    (s!"{label}: with the binding proof corrupted they do not compose",
      corrupted.exitCode != 0 && notEnvRefusal corrupted),
    (s!"{label}: without the binding proof the aggregate refuses them", refused.exitCode != 0)]
  unless aggregate do return refusals
  let aggregated ← ix exe home (#["aggregate"] ++ aggrModeArgs ++ envArgs ++ proofs.toArray ++
    #["--binding-proof", bindingProof.toString])
  let root := (lines aggregated.stdout).getLast?.getD ""
  let verified ← if aggregated.exitCode == 0 && isAddressHex root then
      (·.exitCode == 0) <$> ixVerify exe home (#["--aggregate"] ++ aggrModeArgs ++ #[root] ++ envArgs) (aggregate := true)
    else pure false
  let crossBackendRejected ← if aggregated.exitCode == 0 && isAddressHex root then
      (fun out => out.exitCode != 0 && notEnvRefusal out) <$>
        ixVerify exe home (#["--aggregate", "--backend", "ixvm-a"] ++ aggrModeArgs ++ #[root] ++ envArgs)
          (ixvmA := true) (aggregate := true)
    else pure false
  return refusals ++ #[
    (s!"{label}: the aggregate with the binding proof file succeeds",
      aggregated.exitCode == 0 && isAddressHex root),
    (s!"{label}: its root verifies as the environment's claim validating its binding",
      verified),
    (s!"{label}: the default IxVM-C root is refused when verified under --backend ixvm-a",
      crossBackendRejected)]

/-- Successful shard executions print one claim digest each. Compare the
successful prefix and require the specific verifier rejection on the last
shard. A failure to load either artifact must fail the control. -/
private def stringControl (exe : String) (home dir : System.FilePath)
    (label : String) (env : Ixon.Env) (shards : Nat) : IO (Array (String × Bool)) := do
  let ixe := dir / s!"{label}.ixe"
  let ixes := dir / s!"{label}.ixes"
  IO.FS.writeBinFile ixe (← IO.ofExcept (Ixon.serEnv env))
  let sharded ← ix exe home #["shard", "split", ixe.toString, "--shards", toString shards,
    "--out", ixes.toString]
  if sharded.exitCode != 0 then return #[(s!"{label}: ix shard split", false)]
  let args := #["prove", "env", ixe.toString, "--ixes", ixes.toString,
    "--assume-binding", "--exec-only"]
  let compiled ← ix exe home args
  let handwritten ← ix exe home (args ++ #["--backend", "ixvm-a"])
  let digests := fun (out : IO.Process.Output) => (lines out.stdout).filterMap fun line => do
    let json ← (Lean.Json.parse line).toOption
    let digest ← (json.getObjVal? "claim_digest" >>= Lean.Json.getStr?).toOption
    guard (isAddressHex digest)
    return digest
  let expected := digests handwritten
  return #[
    (s!"{label}: IxVM-A executes every shard",
      handwritten.exitCode == 0 && expected.length == shards),
    (s!"{label}: IxVM-C rejects the last shard of the full string closure",
      compiled.exitCode == 1 && digests compiled == expected.take (shards - 1) &&
      compiled.stderr.contains s!"shard {shards - 1} (" &&
      compiled.stderr.contains "IxVM::verify_claim rejected (got=0x0 (0), expected=0x1 (1))")]

/-- Build the role-bearing environment and the bound closures from Init
before starting any prover subprocess. The two proof sets differ exactly
by id and Nat.add_zero. Neither declaration uses a string literal. -/
private def prepareEnvs : IO (Ixon.Env × Ixon.Env × Ixon.Env × Ixon.Env × Ixon.Env) := do
  let leanEnv ← getCompileEnv #[`Init]
  let roles ← IxVM.ClaimHarness.loadSharedIxonEnv #[] leanEnv
  let leftEnv ← boundClosure leanEnv #[``id] false
  let rightEnv ← boundClosure leanEnv #[``Nat.add_zero] false
  let fullLeft ← boundClosure leanEnv #[``id] true
  let fullRight ← boundClosure leanEnv #[``Nat.add_zero] true
  pure (roles, leftEnv, rightEnv, fullLeft, fullRight)

/-- The flow, with the two aggregates and their verification when `aggregate`;
    `name` labels the report. -/
def runWith (name : String) (aggregate : Bool) : IO UInt32 := do
  let ixExe : System.FilePath := ".lake" / "build" / "bin" / "ix"
  unless (← ixExe.pathExists) do
    IO.eprintln s!"{ixExe} missing — run `lake build ix` first"
    return 1
  let exe := (← IO.FS.realPath ixExe).toString
  let (roles, leftEnv, rightEnv, fullLeft, fullRight) ← prepareEnvs
  let home ← IO.FS.createTempDir
  let dir ← IO.FS.createTempDir
  try
    let controlLeft ← stringControl exe home dir "left-string" fullLeft 1
    let controlRight ← stringControl exe home dir "right-string" fullRight 2
    -- The binding proof, from an environment that carries the roles and the
    -- records they are validated against.
    let rolesIxe := dir / "roles.ixe"
    IO.FS.writeBinFile rolesIxe (← IO.ofExcept (Ixon.serEnv roles))
    let bindingProof := dir / "binding.proof"
    let proved ← ix exe home #["prove", "binding", rolesIxe.toString,
      "--max-ram", "64", "--out", bindingProof.toString]
    unless proved.exitCode == 0 && (← bindingProof.pathExists) do
      IO.eprintln "ix prove binding failed"
      return 1
    -- Two claim sets over that binding, both with the constants the kernel
    -- fabricates: `id` in one shard, and a theorem whose proof reduces
    -- through a bound operation in two.
    let left ← claimSet exe home dir "left" leftEnv 1
      bindingProof aggregate
    let right ← claimSet exe home dir "right"
      rightEnv 2 bindingProof aggregate (traceShards := true)
    LSpec.lspecMain (describe name do
      for (label, ok) in controlLeft ++ controlRight ++ left ++ right do
        itBool label ok) []
  finally
    IO.FS.removeDirAll home
    IO.FS.removeDirAll dir

/-- `aggregate-binding-reuse`: the whole flow, with both aggregates. -/
def run : IO UInt32 := runWith "aggregate-binding-reuse" true

/-- `binding-proof-cli`: the flow without the aggregates. -/
def cli : IO UInt32 := runWith "binding-proof-cli" false

end Tests.Aggr.BindingReuse

end
