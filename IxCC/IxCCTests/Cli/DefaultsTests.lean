import IxCC.Cli
import IxCC.Compile
import IxCCTests.GuardRunner

/-! # Production Defaults & CLI Option Parsing Tests (`IxCCTests.Cli.DefaultsTests`)

Unit guards for `IxCC.Compile.Options` and `IxCC.Cli` production defaults, `--no-opt` /
`--opt` handling, `--rc auto|on|off` modes, removal of retired/legacy flags (`--bignat`),
and modular subcommand/hook dispatch. -/

set_option autoImplicit false

set_option compiler.extract_closed false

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

private def _guard_1 (_ : Unit) : Bool :=
  ({} : Compile.Options).rc == .auto
private def _guard_2 (_ : Unit) : Bool :=
  ({} : Compile.Options).kind == .plain
private def _guard_3 (_ : Unit) : Bool :=
  ({} : Compile.Options).name == none

/-! ## CLI `compile` production defaults (`--rc auto`, `opt = true`) -/

private def _guard_4 (_ : Unit) : Bool :=
  expectOk base fun o =>
    o.command == "compile" && o.rc == .auto && !o.rcExplicit &&
    o.opt && !o.optExplicit

private def _guard_5 (_ : Unit) : Bool :=
  expectOk (base ++ ["--opt"]) fun o =>
    o.opt && o.optExplicit && o.rc == .auto

private def _guard_6 (_ : Unit) : Bool :=
  expectOk (base ++ ["--no-opt"]) fun o =>
    !o.opt && o.optExplicit && o.rc == .auto

private def _guard_7 (_ : Unit) : Bool :=
  expectOk (base ++ ["--no-opt", "--opt"]) fun o =>
    o.opt && o.optExplicit

private def _guard_8 (_ : Unit) : Bool :=
  expectOk (base ++ ["--opt", "--no-opt"]) fun o =>
    !o.opt && o.optExplicit

private def _guard_9 (_ : Unit) : Bool :=
  expectOk (base ++ ["--rc", "auto"]) fun o => o.rc == .auto && o.rcExplicit
private def _guard_10 (_ : Unit) : Bool :=
  expectOk (base ++ ["--rc", "on"]) fun o => o.rc == .on && o.rcExplicit
private def _guard_11 (_ : Unit) : Bool :=
  expectErr (base ++ ["--rc", "off"])
private def _guard_12 (_ : Unit) : Bool :=
  expectErr (base ++ ["--rc", "off", "--no-opt"])

/-! ## `--exe` embeds the certificate by default -/

private def _guard_13 (_ : Unit) : Bool :=
  expectOk (base ++ ["--exe", "a.out"]) fun o => o.embedCert && !o.noEmbedCert
private def _guard_14 (_ : Unit) : Bool :=
  expectOk (base ++ ["--exe", "a.out", "--embed-cert"]) fun o => o.embedCert
private def _guard_15 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--no-embed-cert"])
private def _guard_16 (_ : Unit) : Bool :=
  expectOk (base ++ ["--replay-only", "--exe", "a.out", "--no-embed-cert"]) fun o => !o.embedCert && o.noEmbedCert
private def _guard_17 (_ : Unit) : Bool :=
  expectOk base fun o => !o.embedCert
private def _guard_18 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--embed-cert", "--no-embed-cert"])
private def _guard_19 (_ : Unit) : Bool :=
  expectErr (base ++ ["--no-embed-cert"])
private def _guard_20 (_ : Unit) : Bool :=
  expectErr (base ++ ["--embed-cert"])
private def _guard_21 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--no-embed-cert", "--cert-mode", "02"])
private def _guard_22 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--cert-mode", "02"])
private def _guard_23 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--cert-mode", "01"])

/-! ## `--bignat` is not an option -/

private def _guard_24 (_ : Unit) : Bool :=
  expectErr (base ++ ["--bignat"])
private def _guard_25 (_ : Unit) : Bool :=
  expectErr (base ++ ["--uncertified", "--bignat"])

/-! ## `check-cert`, `compile --cert`, and `verify-exe` with default `opt = true` -/

private def _guard_26 (_ : Unit) : Bool :=
  expectOk ["check-cert", "c.ixe", "--cert", "c.json"] fun o =>
    o.command == "check-cert" && !o.optExplicit && !o.rcExplicit

private def _guard_27 (_ : Unit) : Bool :=
  expectOk ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o"] fun o =>
    o.cert == some "c.json" && !o.optExplicit

private def _guard_28 (_ : Unit) : Bool :=
  expectOk ["verify-exe", "a.out"] fun o =>
    o.command == "verify-exe" && !o.optExplicit && o.effectiveCertLevel == .grounded

private def _guard_29 (_ : Unit) : Bool :=
  expectOk ["verify-exe", "a.out", "--grounded", "--expect-target", sampleAddr,
      "--expect-env", sampleAddr] fun o =>
    o.effectiveCertLevel == .grounded && o.expectTarget == some (Ixon.Address.replicate 7) &&
    o.expectEnv == some (Ixon.Address.replicate 7) && !o.allowUnpinned

private def _guard_66 (_ : Unit) : Bool :=
  expectOk ["verify-exe", "a.out", "--allow-unpinned"] fun o =>
    o.command == "verify-exe" && o.allowUnpinned && o.effectiveCertLevel == .grounded

private def _guard_67 (_ : Unit) : Bool :=
  expectErr (base ++ ["--allow-unpinned"])

private def _guard_68 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--replay-only", "--closure", "c.ixe", "--allow-unpinned"]

private def _guard_69 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--replay-only", "--closure", "c.ixe", "--cert", "c.cert",
    "--allow-unpinned"]

/-! ## Negative controls: misplaced `--opt`/`--no-opt` and removed legacy flags -/

private def _guard_30 (_ : Unit) : Bool :=
  expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--opt"]
private def _guard_31 (_ : Unit) : Bool :=
  expectErr ["check-cert", "c.ixe", "--cert", "c.json", "--no-opt"]
private def _guard_32 (_ : Unit) : Bool :=
  expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--opt"]
private def _guard_33 (_ : Unit) : Bool :=
  expectErr ["compile", "c.ixe", "--cert", "c.json", "-o", "out.o", "--no-opt"]
private def _guard_34 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--opt"]
private def _guard_35 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--no-opt"]

-- Certification level flags, and a removed flag rejected as an unknown option
private def _guard_36 (_ : Unit) : Bool :=
  expectOk (base ++ ["--uncertified"]) fun o => o.effectiveCertLevel == .replayOnly
private def _guard_37 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--strict-shape"]
private def _guard_38 (_ : Unit) : Bool :=
  expectErr (base ++ ["--grounded", "--uncertified"])
private def _guard_39 (_ : Unit) : Bool :=
  expectErr (base ++ ["--no-typecheck"])

/-! ## The default level is grounded and is never lowered without a flag -/

private def _guard_40 (_ : Unit) : Bool :=
  expectOk base fun o => o.effectiveCertLevel == .grounded && !o.certLevelExplicit
private def _guard_41 (_ : Unit) : Bool :=
  expectOk (base ++ ["--exe", "a.out", "--stdin"]) fun o => o.effectiveCertLevel == .grounded
private def _guard_42 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "a.out", "--no-embed-cert"])

-- `--machine` is retired on the unified counted-cells backend
private def machineArgs : List String := base ++ ["--exe", "a.out", "--machine"]
private def _guard_43 (_ : Unit) : Bool :=
  expectErr machineArgs
private def _guard_44 (_ : Unit) : Bool :=
  expectErr (machineArgs ++ ["--shape-only"])
private def _guard_45 (_ : Unit) : Bool :=
  expectErr (machineArgs ++ ["--replay-only"])

-- Output / input clash controls intact
private def _guard_46 (_ : Unit) : Bool :=
  expectErr (base ++ ["--emit-cert", "out.o"])
private def _guard_47 (_ : Unit) : Bool :=
  expectErr (base ++ ["--signatures", "./out.o"])
private def _guard_48 (_ : Unit) : Bool :=
  expectErr (base ++ ["--exe", "c.ixe"])

/-! ## Modular command enum, Wave-2 flags & subcommand dispatch -/

private def _guard_49 (_ : Unit) : Bool :=
  Command.ofString? "compile" == some .compile
private def _guard_50 (_ : Unit) : Bool :=
  Command.ofString? "check-cert" == some .checkCert
private def _guard_51 (_ : Unit) : Bool :=
  Command.ofString? "verify-exe" == some .verifyExe
private def _guard_52 (_ : Unit) : Bool :=
  Command.ofString? "unknown" == none
private def _guard_53 (_ : Unit) : Bool :=
  (Command.compile.name == "compile" && Command.checkCert.name == "check-cert" &&
    Command.verifyExe.name == "verify-exe")
private def _guard_54 (_ : Unit) : Bool :=
  (dispatchExternalSubcommand? "compile" []).isNone
private def _guard_55 (_ : Unit) : Bool :=
  (dispatchExternalSubcommand? "unknown" []).isNone
private def _guard_56 (_ : Unit) : Bool :=
  (dispatchExternalSubcommand? "thread-exe" ["--help"]).isSome
private def _guard_57 (_ : Unit) : Bool :=
  (dispatchExternalSubcommand? "threads" ["--help"]).isSome
private def _guard_58 (_ : Unit) : Bool :=
  (dispatchExternalSubcommand? "--threads" ["--help"]).isSome

-- Retired experimental flags are refused
private def _guard_59 (_ : Unit) : Bool :=
  expectErr (base ++ ["--split-recheck"])
private def _guard_60 (_ : Unit) : Bool :=
  expectErr (base ++ ["--check-ct"])
private def _guard_61 (_ : Unit) : Bool :=
  expectErr (base ++ ["--experimental"])
private def _guard_62 (_ : Unit) : Bool :=
  expectErr (base ++ ["--experimental", "--split-recheck"])
private def _guard_63 (_ : Unit) : Bool :=
  expectErr (base ++ ["--experimental", "--check-ct"])
private def _guard_64 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--split-recheck"]
private def _guard_65 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--check-ct"]

/-! ## Fail-closed `verify-exe` flags (Mode `0x03`/`0x04` grounded vs `--replay-only`) -/

private def _guard_70 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--root", "main"]
private def _guard_71 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--grounded", "--root", "main"]
private def _guard_72 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--stack", "65536"]
private def _guard_73 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--grounded", "--stack", "65536"]
private def _guard_74 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--region", "1048576"]
private def _guard_75 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--grounded", "--region", "1048576"]
private def _guard_76 (_ : Unit) : Bool :=
  expectErr ["verify-exe", "a.out", "--equations", "e.json"]
private def _guard_77 (_ : Unit) : Bool :=
  expectOk ["verify-exe", "a.out", "--replay-only", "--closure", "c.ixe",
      "--root", "main", "--stack", "65536", "--region", "1048576"] fun o =>
    o.effectiveCertLevel == .replayOnly && o.roots == ["main"] &&
    o.layout.stack == 65536 && o.layout.region == 1048576 && o.layoutGiven
private def _guard_78 (_ : Unit) : Bool :=
  (IxCC.Cli.Thread.usage.splitOn "no .ix.cert").length > 1 ||
    (IxCC.Cli.Thread.usage.splitOn "any .ix.cert").length > 1


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Cli.DefaultsTests"
  r.check "L31" (_guard_1 ())
  r.check "L32" (_guard_2 ())
  r.check "L33" (_guard_3 ())
  r.check "L37" (_guard_4 ())
  r.check "L41" (_guard_5 ())
  r.check "L44" (_guard_6 ())
  r.check "L47" (_guard_7 ())
  r.check "L50" (_guard_8 ())
  r.check "L53" (_guard_9 ())
  r.check "L54" (_guard_10 ())
  r.check "L55" (_guard_11 ())
  r.check "L56" (_guard_12 ())
  r.check "L60" (_guard_13 ())
  r.check "L61" (_guard_14 ())
  r.check "L62" (_guard_15 ())
  r.check "L63" (_guard_16 ())
  r.check "L64" (_guard_17 ())
  r.check "L65" (_guard_18 ())
  r.check "L66" (_guard_19 ())
  r.check "L67" (_guard_20 ())
  r.check "L68" (_guard_21 ())
  r.check "L69" (_guard_22 ())
  r.check "L70" (_guard_23 ())
  r.check "L74" (_guard_24 ())
  r.check "L75" (_guard_25 ())
  r.check "L79" (_guard_26 ())
  r.check "L82" (_guard_27 ())
  r.check "L85" (_guard_28 ())
  r.check "L88" (_guard_29 ())
  r.check "L95" (_guard_30 ())
  r.check "L96" (_guard_31 ())
  r.check "L97" (_guard_32 ())
  r.check "L98" (_guard_33 ())
  r.check "L99" (_guard_34 ())
  r.check "L100" (_guard_35 ())
  r.check "L103" (_guard_36 ())
  r.check "L104" (_guard_37 ())
  r.check "L105" (_guard_38 ())
  r.check "L106" (_guard_39 ())
  r.check "L110" (_guard_40 ())
  r.check "L111" (_guard_41 ())
  r.check "L112" (_guard_42 ())
  r.check "L116" (_guard_43 ())
  r.check "L117" (_guard_44 ())
  r.check "L118" (_guard_45 ())
  r.check "L121" (_guard_46 ())
  r.check "L122" (_guard_47 ())
  r.check "L123" (_guard_48 ())
  r.check "L127" (_guard_49 ())
  r.check "L128" (_guard_50 ())
  r.check "L129" (_guard_51 ())
  r.check "L130" (_guard_52 ())
  r.check "L131" (_guard_53 ())
  r.check "L133" (_guard_54 ())
  r.check "L134" (_guard_55 ())
  r.check "L135" (_guard_56 ())
  r.check "L136" (_guard_57 ())
  r.check "L137" (_guard_58 ())
  r.check "L140" (_guard_59 ())
  r.check "L141" (_guard_60 ())
  r.check "L142" (_guard_61 ())
  r.check "L143" (_guard_62 ())
  r.check "L144" (_guard_63 ())
  r.check "L145" (_guard_64 ())
  r.check "L146" (_guard_65 ())
  r.check "allow-unpinned-ok" (_guard_66 ())
  r.check "allow-unpinned-compile-err" (_guard_67 ())
  r.check "allow-unpinned-replay-err" (_guard_68 ())
  r.check "allow-unpinned-cert-err" (_guard_69 ())
  r.check "verify-exe-root-err" (_guard_70 ())
  r.check "verify-exe-grounded-root-err" (_guard_71 ())
  r.check "verify-exe-stack-err" (_guard_72 ())
  r.check "verify-exe-grounded-stack-err" (_guard_73 ())
  r.check "verify-exe-region-err" (_guard_74 ())
  r.check "verify-exe-grounded-region-err" (_guard_75 ())
  r.check "verify-exe-equations-err" (_guard_76 ())
  r.check "verify-exe-replay-only-root-layout-ok" (_guard_77 ())
  r.check "thread-exe-usage-honest-scope" (_guard_78 ())
  r.finish

end IxCCTests.Cli.DefaultsTests
