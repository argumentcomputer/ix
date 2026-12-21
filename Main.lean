import Ix.Prover.Compiler
import Ix.Cli.Options
import Ix.Cli.CompileCmd
import Ix.Cli.ElabCmd
import Ix.Cli.CheckCmd
import Ix.Cli.ProveCmd
import Ix.Cli.AggregateCmd
import Ix.Cli.CompressCmd
import Ix.Cli.VerifyCmd
import Ix.Cli.EnvCmd
import Ix.Cli.ShardCmd
import Ix.Cli.ClaimCmd
import Ix.Cli.TreeCmd
import Ix.Cli.MarginCmd
import Ix.Cli.CatalogCmd
import Ix.Cli.DevCmd
import Ix.Cli.LegacyCmd
import Ix.Runtime.Allocator
import Ix.Cli.TableAdmissionKernel
import Ix.Cli.BatchVerifierLean
import Ix.Cli.PureStarkVerifierKernel
import Ix

/-! CLI entry point for the `ix` executable. -/

def VERSION : String := Ix.versionString

private def ixCmdRaw : Cli.Cmd := `[Cli|
  ix NOOP; [VERSION]
  "A tool for generating content-addressed ZK proofs of Lean 4 code"

  SUBCOMMANDS:
    compileCmd;
    elabCmd;
    checkCmd;
    proveCmd;
    aggregateCmd;
    compressCmd;
    verifyCmd;
    envCmd;
    shardCmd;
    claimCmd;
    treeCmd;
    marginCmd;
    catalogCmd;
    devCmd;
    legacyCmd
]

def ixCmd : Cli.Cmd := Ix.Cli.Options.withGlobalStoreFlag ixCmdRaw

def main (args : List String) : IO UInt32 := do
  -- Immediate mimalloc page purging (`MI_OPTION_PURGE_DELAY=0`) caps RSS between
  -- prover execution records, but adds unnecessary madvise/page-fault churn during
  -- pure-Lean verification (which allocates no record pool).
  unless Ix.Cli.Options.isVerifyInvocation args do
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
  Ix.Cli.Options.runCli ixCmd args
