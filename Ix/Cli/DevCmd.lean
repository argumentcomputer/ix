module
public import Cli
public import Ix.Cli.Options
public import Ix.Cli.BenchReport
public import Ix.Cli.CodegenCmd
public import Ix.Cli.CompileExportCmd
public import Ix.Cli.DecompileCmd
public import Ix.Cli.DiffCmd
public import Ix.Cli.NetCmd
public import Ix.Cli.ValidateLeanCmd

/-!
  `ix dev <subcommand>`: grouped developer, diagnostic, benchmarking,
  and networking subcommands (`bench`, `codegen`, `validate-lean`, `diff`,
  `decompile`, `compile-export`, `net`).
-/

public section

def devCmd : Cli.Cmd :=
  Ix.Cli.Options.mkGroupCmd "dev"
    "Developer and diagnostic subcommands (benchmarks, codegen, validation, diffing, decompilation, and networking)."
    #[benchCmd, codegenCmd, validateLeanCmd, diffCmd, decompileCmd, compileExportCmd, netCmd]

end
