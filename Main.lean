import Ix.Cli.AddrOfCmd
import Ix.Prover.Compiler
import Ix.Cli.AggregateCmd
import Ix.Cli.BenchReport
import Ix.Cli.CheckCmd
import Ix.Cli.CodegenCmd
import Ix.Cli.CheckLeanCmd
import Ix.Cli.CompileLeanCmd
import Ix.Cli.CompileExportCmd
import Ix.Cli.ValidateLeanCmd
import Ix.Cli.ClaimCmd
import Ix.Cli.CatalogCmd
import Ix.Cli.CompileCmd
import Ix.Cli.DecompileCmd
import Ix.Cli.DiffCmd
import Ix.Cli.ElabCmd
import Ix.Cli.MergeCmd
import Ix.Cli.MarginCmd
import Ix.Cli.NameOfCmd
import Ix.Cli.PackCmd
import Ix.Cli.CompressCmd
import Ix.Cli.AiurStages
import Ix.Cli.LegacyCmd
import Ix.Cli.DevCmd
import Ix.Cli.ProveCmd
import Ix.Cli.ProveBindingCmd
import Ix.Cli.ShardCmd
import Ix.Cli.TreeCmd
import Ix.Cli.VerifyCmd
import Ix.Cli.VerifyHostCmd
import Ix.Cli.ServeCmd
import Ix.Cli.ConnectCmd
import Ix.Runtime.Allocator
import Ix.Cli.TableAdmissionKernel
import Ix.Cli.BatchVerifierLean
import Ix.Cli.PureStarkVerifierKernel
import Ix

/-! CLI entry point for the `ix` executable. -/

def VERSION : String := Ix.versionString

def ixCmd : Cli.Cmd := `[Cli|
  ix NOOP; [VERSION]
  "A tool for generating content-addressed ZK proofs of Lean 4 code"

  SUBCOMMANDS:
    benchCmd;
    aggregateCmd;
    catalogCmd;
    compileCmd;
    decompileCmd;
    mergeCmd;
    checkCmd;
    deprecatedCheckLeanCmd;
    compileLeanCmd;
    compileExportCmd;
    validateLeanCmd;
    claimCmd;
    diffCmd;
    elabCmd;
    packCmd;
    treeCmd;
    marginCmd;
    proveCmd;
    proveBindingCmd;
    Ix.Cli.AiurStages.compressCmd;
    legacyCmd;
    devCmd;
    shardCmd;
    codegenCmd;
    verifyCmd;
    deprecatedVerifyHostCmd;
    addrOfCmd;
    nameOfCmd;
    serveCmd;
    connectCmd
]

def main (args : List String) : IO UInt32 := do
  Ix.Runtime.configureAllocator ()
  if args.isEmpty then
    ixCmd.printHelp
    return 0
  -- the kernel's admission of a claim's role table, for `verify` and `compress`
  Ix.Cli.TableAdmissionKernel.install
  -- the Lean batch verifier, which decides acceptance in `verify`
  Ix.Cli.BatchVerifierLean.install
  -- the pure-Lean production verifier (`--ixvm-vk`, `--aggr-vk`), the second path of `verify`
  Ix.Cli.PureStarkVerifierKernel.install
  ixCmd.validate args
