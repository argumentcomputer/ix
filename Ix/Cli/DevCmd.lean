import Cli
import Ix.Cli.BenchReport
import Ix.Cli.CodegenCmd
import Ix.Cli.CompileExportCmd
import Ix.Cli.CompileLeanCmd
import Ix.Cli.DecompileCmd
import Ix.Cli.DiffCmd
import Ix.Cli.ValidateLeanCmd

/-!
  `ix dev <subcommand>`: grouped developer, diagnostic, and benchmarking
  subcommands (`bench`, `codegen`, `validate-lean`, `diff`, `decompile`,
  `compile-lean`, `compile-export`).
-/

namespace Ix.Cli.DevCmd

def runDev (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

end Ix.Cli.DevCmd

open Ix.Cli.DevCmd in
def devCmd : Cli.Cmd := `[Cli|
  dev VIA runDev;
  "Developer and diagnostic subcommands (benchmarks, codegen, validation, diffing, decompilation, and Lean-side compilation)."

  SUBCOMMANDS:
    benchCmd;
    codegenCmd;
    validateLeanCmd;
    diffCmd;
    decompileCmd;
    compileLeanCmd;
    compileExportCmd
]
