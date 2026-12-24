module
public import Cli
public import Ix.Cli.Options
public import Ix.Cli.AggregateCmd
public import Ix.Cli.BenchReport
public import Ix.Cli.CheckCmd
public import Ix.Cli.CodegenCmd
public import Ix.Cli.CompileExportCmd
public import Ix.Cli.CompressCmd
public import Ix.Cli.DecompileCmd
public import Ix.Cli.DiffCmd
public import Ix.Cli.MarginCmd
public import Ix.Cli.NetCmd
public import Ix.Cli.ProveCmd
public import Ix.Cli.ValidateLeanCmd
public import Ix.Cli.VerifyCmd

/-!
  `ix dev <subcommand>`: grouped developer, diagnostic, benchmarking,
  networking, and non-release bypass subcommands (`verify`, `prove`,
  `compress`, `aggregate`, `check-vm`, `margin`, `bench`, `codegen`, `validate-lean`,
  `diff`, `decompile`, `compile-export`, `net`).
-/

public section

def devCmd : Cli.Cmd :=
  Ix.Cli.Options.mkGroupCmd "dev"
    "Developer, diagnostic, and non-release bypass subcommands (`verify`, `prove`, `compress`, `aggregate`, `check-vm`, `margin`, `bench`, `codegen`, `validate-lean`, `diff`, `decompile`, `compile-export`, `net`)."
    #[devVerifyCmd, devProveCmd, devCompressCmd, devAggregateCmd, devCheckVmCmd, devMarginCmd,
      benchCmd, codegenCmd, validateLeanCmd, diffCmd, decompileCmd, compileExportCmd, netCmd]

end
