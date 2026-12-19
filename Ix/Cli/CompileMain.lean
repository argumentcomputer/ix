import Ix.Cli.CompileCmd
import Ix.Cli.Options
import Ix.Runtime.Allocator

/-! Standalone CLI entry point for `ix-compile` (`ix compile`), linked against
`ix_rs` without `formal_generated` so compiled-IxVM artifact builds have no
build-graph cycle through `ix`. -/

def main (args : List String) : IO UInt32 := do
  Ix.Runtime.configureAllocator ()
  Ix.Cli.Options.runCli compileCmd args
