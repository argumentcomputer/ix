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
import Ix.Cli.IxProdBundle
import Ix

/-! CLI entry point for the `ix` executable. -/

def VERSION : String := Ix.versionString

private def replaceSubCmd (group : Cli.Cmd) (targetName : String) (replacement : Cli.Cmd) :
    Cli.Cmd :=
  let subs := group.subCmds.map fun sub =>
    if sub.meta.name == targetName then replacement else sub
  Ix.Cli.Options.fixParentNames (Cli.Cmd.init group.meta group.run subs group.extension?)

private def ixCmdRaw : Cli.Cmd :=
  let hooks := Ix.Cli.IxProdBundle.prodHooks
  let prodDevCmd :=
    replaceSubCmd
      (replaceSubCmd
        (replaceSubCmd devCmd "verify" (devVerifyCmdWith hooks))
        "compress" (devCompressCmdWith hooks))
      "margin" (devMarginCmdWith hooks)
  let prodLegacyCmd :=
    replaceSubCmd legacyCmd "verify" (legacyVerifyCmdWith hooks)
  let prodMarginCmd := marginCmdWith hooks
  let prodCompressCmd := compressCmdWith hooks
  let prodVerifyCmd := verifyCmdWith hooks
  `[Cli|
    ix NOOP; [VERSION]
    "A tool for generating content-addressed ZK proofs of Lean 4 code"

    SUBCOMMANDS:
      compileCmd;
      elabCmd;
      checkCmd;
      proveCmd;
      aggregateCmd;
      prodCompressCmd;
      prodVerifyCmd;
      envCmd;
      shardCmd;
      claimCmd;
      treeCmd;
      prodMarginCmd;
      catalogCmd;
      prodDevCmd;
      prodLegacyCmd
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
  Ix.Cli.Options.runCli ixCmd args
