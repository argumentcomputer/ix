import IxCC.Cli
import IxCC.Compile

/-! # Production Defaults & CLI Option Parsing Tests (`IxCCTests.Cli.DefaultsTests`)

Unit guards for `IxCC.Compile.Options` and `IxCC.Cli` production defaults, `--no-opt` /
`--opt` handling, `--rc auto|on|off` modes, removal of retired/legacy flags (`--bignat`),
and modular subcommand/hook dispatch. -/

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
  o.opt && !o.optExplicit

#guard expectOk (base ++ ["--opt"]) fun o =>
  o.opt && o.optExplicit && o.rc == .auto

#guard expectOk (base ++ ["--no-opt"]) fun o =>
  !o.opt && o.optExplicit && o.rc == .auto

#guard expectOk (base ++ ["--no-opt", "--opt"]) fun o =>
  o.opt && o.optExplicit

#guard expectOk (base ++ ["--opt", "--no-opt"]) fun o =>
  !o.opt && o.optExplicit

#guard expectOk (base ++ ["--rc", "auto"]) fun o => o.rc == .auto && o.rcExplicit
#guard expectOk (base ++ ["--rc", "on"]) fun o => o.rc == .on && o.rcExplicit
#guard expectErr (base ++ ["--rc", "off"])
#guard expectErr (base ++ ["--rc", "off", "--no-opt"])

/-! ## `--exe` embeds the certificate by default -/

#guard expectOk (base ++ ["--exe", "a.out"]) fun o => o.embedCert && !o.noEmbedCert
#guard expectOk (base ++ ["--exe", "a.out", "--embed-cert"]) fun o => o.embedCert
#guard expectErr (base ++ ["--exe", "a.out", "--no-embed-cert"])
#guard expectOk (base ++ ["--replay-only", "--exe", "a.out", "--no-embed-cert"]) fun o => !o.embedCert && o.noEmbedCert
#guard expectOk base fun o => !o.embedCert
#guard expectErr (base ++ ["--exe", "a.out", "--embed-cert", "--no-embed-cert"])
#guard expectErr (base ++ ["--no-embed-cert"])
#guard expectErr (base ++ ["--embed-cert"])
#guard expectErr (base ++ ["--exe", "a.out", "--no-embed-cert", "--cert-mode", "02"])
#guard expectErr (base ++ ["--exe", "a.out", "--cert-mode", "02"])
#guard expectErr (base ++ ["--exe", "a.out", "--cert-mode", "01"])

/-! ## `--bignat` is not an option -/

#guard expectErr (base ++ ["--bignat"])
#guard expectErr (base ++ ["--uncertified", "--bignat"])

/-! ## `check-cert`, `compile --cert`, and `verify-exe` with default `opt = true` -/

#guard expectOk ["check-cert", "c.ixe", "--cert", "c.json"] fun o =>
  o.command == "check-cert" && !o.optExplicit && !o.rcExplicit

#guard expectOk ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o"] fun o =>
  o.cert == some "c.json" && !o.optExplicit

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
#guard expectErr ["verify-exe", "a.out", "--strict-shape"]
#guard expectErr (base ++ ["--grounded", "--uncertified"])
#guard expectErr (base ++ ["--no-typecheck"])

/-! ## The default level is grounded and is never lowered without a flag -/

#guard expectOk base fun o => o.effectiveCertLevel == .grounded && !o.certLevelExplicit
#guard expectOk (base ++ ["--exe", "a.out", "--stdin"]) fun o => o.effectiveCertLevel == .grounded
#guard expectErr (base ++ ["--exe", "a.out", "--no-embed-cert"])

-- `--machine` is retired on the unified counted-cells backend
private def machineArgs : List String := base ++ ["--exe", "a.out", "--machine"]
#guard expectErr machineArgs
#guard expectErr (machineArgs ++ ["--shape-only"])
#guard expectErr (machineArgs ++ ["--replay-only"])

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

-- Retired experimental flags are refused
#guard expectErr (base ++ ["--split-recheck"])
#guard expectErr (base ++ ["--check-ct"])
#guard expectErr (base ++ ["--experimental"])
#guard expectErr (base ++ ["--experimental", "--split-recheck"])
#guard expectErr (base ++ ["--experimental", "--check-ct"])
#guard expectErr ["verify-exe", "a.out", "--split-recheck"]
#guard expectErr ["verify-exe", "a.out", "--check-ct"]

end IxCCTests.Cli.DefaultsTests
