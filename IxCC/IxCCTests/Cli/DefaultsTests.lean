import IxCC.Cli
import IxCC.Compile

/-! # Production Defaults & CLI Option Parsing Tests (`IxCCTests.Cli.DefaultsTests`)

Unit guards for `IxCC.Compile.Options` and `IxCC.Cli` production defaults, `--no-opt` /
`--opt` handling, `--rc auto|on|off` modes, `--bignat` implicit RC normalization and
conflict refusal, removal of retired/legacy flags, and modular subcommand/hook dispatch. -/

set_option autoImplicit false

namespace IxCCTests.Cli.DefaultsTests

open IxCC IxCC.Cli

private def expectOk (args : List String) (pred : Options → Bool) : Bool :=
  match Cli.parse args with
  | .ok o => pred o
  | .error _ => false

private def expectErr (args : List String) : Bool :=
  match Cli.parse args with
  | .ok _ => false
  | .error _ => true

private def base : List String := ["compile", "c.ixe", "-o", "out.o"]
private def sampleAddr : String := toString (Ixon.Address.replicate 7)

/-! ## Pure `Compile.Options` defaults -/

#guard ({} : Compile.Options).rc == .auto
#guard ({} : Compile.Options).kind == .plain
#guard ({} : Compile.Options).name == none

/-! ## CLI `compile` production defaults (`--rc auto`, `opt = true`) -/

#guard expectOk base fun o =>
  o.command == "compile" && o.rc == .auto && !o.rcExplicit &&
  o.opt && !o.optExplicit && !o.bignat && !o.defaultPath

#guard expectOk (base ++ ["--opt"]) fun o =>
  o.opt && o.optExplicit && o.rc == .auto && !o.defaultPath

#guard expectOk (base ++ ["--no-opt"]) fun o =>
  !o.opt && o.optExplicit && o.rc == .auto && o.defaultPath

#guard expectOk (base ++ ["--no-opt", "--opt"]) fun o =>
  o.opt && o.optExplicit && !o.defaultPath

#guard expectOk (base ++ ["--opt", "--no-opt"]) fun o =>
  !o.opt && o.optExplicit && o.defaultPath

#guard expectOk (base ++ ["--rc", "auto"]) fun o => o.rc == .auto && o.rcExplicit
#guard expectOk (base ++ ["--rc", "on"]) fun o => o.rc == .on && o.rcExplicit
#guard expectOk (base ++ ["--rc", "off"]) fun o => o.rc == .off && o.rcExplicit
#guard expectOk (base ++ ["--rc", "off", "--no-opt"]) fun o =>
  o.rc == .off && o.rcExplicit && !o.opt && o.defaultPath

/-! ## `--exe` embeds the certificate by default -/

#guard expectOk (base ++ ["--exe", "a.out"]) fun o => o.embedCert && !o.noEmbedCert
#guard expectOk (base ++ ["--exe", "a.out", "--embed-cert"]) fun o => o.embedCert
#guard expectOk (base ++ ["--exe", "a.out", "--no-embed-cert"]) fun o => !o.embedCert && o.noEmbedCert
#guard expectOk base fun o => !o.embedCert
#guard expectErr (base ++ ["--exe", "a.out", "--embed-cert", "--no-embed-cert"])
#guard expectErr (base ++ ["--no-embed-cert"])
#guard expectErr (base ++ ["--embed-cert"])
#guard expectErr (base ++ ["--exe", "a.out", "--no-embed-cert", "--cert-mode", "02"])
#guard expectOk (base ++ ["--exe", "a.out", "--cert-mode", "02"]) fun o => o.embedCert

-- Both `--exe` routes (`defaultPlan?` and `compilePlan`) print the certification line through
-- `qualifyNoEmbed`: under `--no-embed-cert` the line leads with the certificate the executable does
-- not carry and never begins with a level; unchanged otherwise.
#guard (qualifyNoEmbed true "certification: grounded (x)") ==
  "certification: none carried (--no-embed-cert): the executable carries no certificate and no \
    end-to-end claim; checked at compile time on the compiled artifact only: grounded (x)"
#guard !(qualifyNoEmbed true "certification: grounded").startsWith "certification: grounded"
#guard qualifyNoEmbed false "certification: grounded" == "certification: grounded"

/-! ## `--bignat` implicit RC resolution & explicit conflict rejection -/

-- `--bignat` needs `--uncertified` (the certified levels refuse it)
#guard expectErr (base ++ ["--bignat"])

#guard expectOk (base ++ ["--uncertified", "--bignat"]) fun o =>
  o.bignat && o.rc == .off && !o.rcExplicit && o.opt

#guard expectOk (base ++ ["--uncertified", "--bignat", "--no-opt"]) fun o =>
  o.bignat && o.rc == .off && !o.opt && o.optExplicit

#guard expectOk (base ++ ["--uncertified", "--bignat", "--rc", "off"]) fun o =>
  o.bignat && o.rc == .off && o.rcExplicit

#guard expectErr (base ++ ["--bignat", "--rc", "on"])
#guard expectErr (base ++ ["--bignat", "--rc", "auto"])
#guard expectErr (base ++ ["--exe", "a.out", "--bignat", "--machine"])

/-! ## `check-cert`, `compile --cert`, and `verify-exe` with default `opt = true` -/

#guard expectOk ["check-cert", "c.ixe", "--cert", "c.json"] fun o =>
  o.command == "check-cert" && !o.optExplicit && !o.rcExplicit

#guard expectOk ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o"] fun o =>
  o.cert == some "c.json" && !o.optExplicit && !o.defaultPath

#guard expectOk ["verify-exe", "a.out"] fun o =>
  o.command == "verify-exe" && !o.optExplicit && o.effectiveCertLevel == .grounded

#guard expectOk ["verify-exe", "a.out", "--grounded", "--expect-target", sampleAddr,
    "--expect-env", sampleAddr] fun o =>
  o.effectiveCertLevel == .grounded && o.expectTarget == some (Ixon.Address.replicate 7) &&
  o.expectEnv == some (Ixon.Address.replicate 7)

/-! ## Negative controls: misplaced `--opt`/`--no-opt` and removed legacy flags -/

#guard expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--opt"]
#guard expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--no-opt"]
#guard expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--opt"]
#guard expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--no-opt"]
#guard expectErr ["verify-exe", "a.out", "--opt"]
#guard expectErr ["verify-exe", "a.out", "--no-opt"]

-- Certification level flags, and a removed flag rejected as an unknown option
#guard expectOk (base ++ ["--uncertified"]) fun o => o.effectiveCertLevel == .replayOnly
#guard expectOk ["verify-exe", "a.out", "--strict-shape"] fun o => o.effectiveCertLevel == .shaped
#guard expectErr (base ++ ["--grounded", "--uncertified"])
#guard expectErr (base ++ ["--no-typecheck"])

/-! ## The default level is grounded and is never lowered without a flag -/

#guard expectOk base fun o => o.effectiveCertLevel == .grounded && !o.certLevelExplicit
#guard expectOk (base ++ ["--exe", "a.out", "--stdin"]) fun o => o.effectiveCertLevel == .grounded

-- `--machine` is outside grounding: refused at the default level, naming `--shape-only`, which
-- accepts it; `--replay-only` too
private def machineArgs : List String := base ++ ["--exe", "a.out", "--machine"]
#guard expectErr machineArgs
#guard (match Cli.parse machineArgs with
  | .error e => (e.splitOn shapeOnlyHint).length > 1 && (e.splitOn "refuses --machine").length > 1
  | .ok _ => false)
#guard expectOk (machineArgs ++ ["--shape-only"]) fun o => o.effectiveCertLevel == .shaped
#guard expectOk (machineArgs ++ ["--replay-only"]) fun o => o.effectiveCertLevel == .replayOnly

-- the refusal names the flag of the weaker level that would accept it
private def errOf (code : String) : IxCC.Recheck.Err := { stage := .cert, code, message := "m" }
#guard levelHint .grounded (errOf "ground.tier1") == some shapeOnlyHint
#guard levelHint .grounded (errOf "ground.multiroot") == some shapeOnlyHint
#guard levelHint .grounded (errOf "shape.root") == some replayOnlyHint
#guard levelHint .shaped (errOf "shape.root") == some replayOnlyHint
#guard levelHint .shaped (errOf "ground.tier1") == none
#guard levelHint .replayOnly (errOf "shape.root") == none
#guard levelHint .grounded (errOf "exe.result") == none
#guard (withLevelHint .grounded (errOf "shape.root")).message == s!"m; {replayOnlyHint}"
#guard (withLevelHint .grounded (errOf "shape.root")).code == "shape.root"
#guard (checkAtLevel .grounded (fun _ => .error (errOf "ground.tier1")) (fun _ => .ok (false, ⟨[], [], [], [], []⟩))
  |>.toOption).isNone
#guard (match checkAtLevel .grounded (fun _ => .error (errOf "ground.tier1")) (fun _ => .ok (false, ⟨[], [], [], [], []⟩)) with
  | .error e => e.code == "ground.tier1" && e.message == s!"m; {shapeOnlyHint}"
  | .ok _ => false)
#guard (checkAtLevel .shaped (fun _ => .error (errOf "ground.tier1")) (fun _ => .ok (true, ⟨[], [], [], [], []⟩))
  |>.toOption).map (fun (t, d, _) => (t, d)) == some (true, false)
#guard (checkAtLevel .replayOnly (fun _ => .error (errOf "ground.tier1"))
  (fun _ => .error (errOf "shape.root")) |>.toOption).map (fun (t, d, _) => (t, d)) == some (false, false)

-- Output / input clash controls intact
#guard expectErr (base ++ ["--emit-cert", "out.o"])
#guard expectErr (base ++ ["--signatures", "./out.o"])
#guard expectErr (base ++ ["--exe", "c.ixe"])

/-! ## Modular command enum, Wave-2 flags & subcommand dispatch -/

#guard Command.ofString? "compile" == some .compile
#guard Command.ofString? "check-cert" == some .checkCert
#guard Command.ofString? "verify-exe" == some .verifyExe
#guard Command.ofString? "unknown" == none
#guard (Command.compile.name == "compile" && Command.checkCert.name == "check-cert" &&
  Command.verifyExe.name == "verify-exe")
#guard (dispatchExternalSubcommand? "compile" []).isNone
#guard (dispatchExternalSubcommand? "unknown" []).isNone
#guard (dispatchExternalSubcommand? "thread-exe" ["--help"]).isSome
#guard (dispatchExternalSubcommand? "threads" ["--help"]).isSome
#guard (dispatchExternalSubcommand? "--threads" ["--help"]).isSome

/-! ## `--split-recheck` & `--check-ct` parsing, path routing, and CT policy -/

-- both are experimental: refused without `--experimental`, which refuses to stand alone
#guard expectErr (base ++ ["--split-recheck"])
#guard expectErr (base ++ ["--check-ct"])
#guard expectErr (base ++ ["--experimental"])

#guard expectOk (base ++ ["--experimental", "--split-recheck"]) fun o =>
  o.splitRecheck && !o.checkCt && !o.defaultPath

#guard expectOk (base ++ ["--no-opt", "--experimental", "--split-recheck"]) fun o =>
  !o.opt && o.splitRecheck && !o.defaultPath

#guard expectOk (base ++ ["--experimental", "--check-ct"]) fun o =>
  o.checkCt && !o.splitRecheck && !o.defaultPath

#guard expectOk (base ++ ["--no-opt", "--experimental", "--check-ct"]) fun o =>
  !o.opt && o.checkCt && !o.defaultPath

#guard expectOk (base ++ ["--experimental", "--split-recheck", "--check-ct"]) fun o =>
  o.splitRecheck && o.checkCt && !o.defaultPath

#guard expectOk ["check-cert", "c.ixe", "--cert", "c.json", "--experimental", "--split-recheck",
    "--check-ct"] fun o =>
  o.command == "check-cert" && o.splitRecheck && o.checkCt

#guard expectErr ["verify-exe", "a.out", "--split-recheck"]
#guard expectErr ["verify-exe", "a.out", "--check-ct"]

-- `ctPolicyForRoot`: `rdi` (ctx) & `rsp` public; value parameter registers secret up to arity
#guard (ctPolicyForRoot 0).gpr .rdi == .pub && (ctPolicyForRoot 0).gpr .rsi == .pub
#guard (ctPolicyForRoot 1).gpr .rdi == .pub && (ctPolicyForRoot 1).gpr .rsi == .secret &&
  (ctPolicyForRoot 1).gpr .rdx == .pub
#guard (ctPolicyForRoot 2).gpr .rdi == .pub && (ctPolicyForRoot 2).gpr .rsi == .secret &&
  (ctPolicyForRoot 2).gpr .rdx == .secret && (ctPolicyForRoot 2).gpr .rcx == .pub
#guard (ctPolicyForRoot 5).gpr .rsp == .pub && (ctPolicyForRoot 5).gpr .r9 == .secret &&
  (ctPolicyForRoot 5).memDefault == .secret && (ctPolicyForRoot 5).roMem == .pub

-- `usage` documents wired Wave-2 commands & flags
#guard (usage.splitOn "thread-exe").length > 1
#guard (usage.splitOn "--split-recheck").length > 1
#guard (usage.splitOn "--check-ct").length > 1

end IxCCTests.Cli.DefaultsTests
