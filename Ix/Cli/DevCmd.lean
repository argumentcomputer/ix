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
public import Ix.Cli.CheckCmd
public import Ix.Cli.ProveCmd
public import Ix.Cli.AggregateCmd
public import Ix.Cli.CompressCmd
public import Ix.Cli.VerifyCmd
public import Ix.Cli.ShardCmd
public import Ix.Cli.MarginCmd

/-!
  `ix dev <subcommand>`: grouped developer, diagnostic, benchmarking,
  and networking subcommands (`bench`, `codegen`, `validate-lean`, `diff`,
  `decompile`, `compile-export`, `net`), plus dev-flag variants of the release
  subcommands (`check`, `prove`, `aggregate`, `compress`, `verify`, `shard`,
  `margin`) that expose `--dev-keys`, `--allow-uncertified-ixvm`, and (where
  applicable) `--rust-verifier` and `--record`.
-/

public section

def devCmd : Cli.Cmd :=
  Ix.Cli.Options.mkGroupCmd "dev"
    "Developer and diagnostic subcommands (benchmarks, codegen, validation, diffing, decompilation, networking, and dev-flag variants of check/prove/aggregate/compress/verify/shard/margin)."
    #[benchCmd, codegenCmd, validateLeanCmd, diffCmd, decompileCmd, compileExportCmd, netCmd,
      devCheckCmd, devProveCmd, devAggregateCmd, devCompressCmd, devVerifyCmd, devShardCmd, devMarginCmd]

end
