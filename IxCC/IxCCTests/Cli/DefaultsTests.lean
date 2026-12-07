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

/-! ## `--bignat` implicit RC resolution & explicit conflict rejection -/

#guard expectOk (base ++ ["--bignat"]) fun o =>
  o.bignat && o.rc == .off && !o.rcExplicit && o.opt

#guard expectOk (base ++ ["--bignat", "--no-opt"]) fun o =>
  o.bignat && o.rc == .off && !o.opt && o.optExplicit

#guard expectOk (base ++ ["--bignat", "--rc", "off"]) fun o =>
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
  o.command == "verify-exe" && !o.optExplicit && !o.grounded

#guard expectOk ["verify-exe", "a.out", "--grounded", "--expect-target", sampleAddr,
    "--expect-env", sampleAddr] fun o =>
  o.grounded && o.expectTarget == some (Ixon.Address.replicate 7) &&
  o.expectEnv == some (Ixon.Address.replicate 7)

/-! ## Negative controls: misplaced `--opt`/`--no-opt` and removed legacy flags -/

#guard expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--opt"]
#guard expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--no-opt"]
#guard expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--opt"]
#guard expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--no-opt"]
#guard expectErr ["verify-exe", "a.out", "--opt"]
#guard expectErr ["verify-exe", "a.out", "--no-opt"]

-- Retired / removed flags rejected cleanly as unknown options
#guard expectErr (base ++ ["--uncertified"])
#guard expectErr (base ++ ["--uncertified", "--opt"])
#guard expectErr (base ++ ["--uncertified", "--bignat"])
#guard expectErr ["verify-exe", "a.out", "--strict-shape"]
#guard expectErr (base ++ ["--no-typecheck"])

-- Output / input clash controls intact
#guard expectErr (base ++ ["--emit-cert", "out.o"])
#guard expectErr (base ++ ["--signatures", "./out.o"])
#guard expectErr (base ++ ["--exe", "c.ixe"])

/-! ## Modular command enum & extension hooks -/

#guard Command.ofString? "compile" == some .compile
#guard Command.ofString? "check-cert" == some .checkCert
#guard Command.ofString? "verify-exe" == some .verifyExe
#guard Command.ofString? "unknown" == none
#guard (Command.compile.name == "compile" && Command.checkCert.name == "check-cert" &&
  Command.verifyExe.name == "verify-exe")
#guard (dispatchExternalSubcommand? "compile" []).isNone
#guard (dispatchExternalSubcommand? "unknown" []).isNone

end IxCCTests.Cli.DefaultsTests
