import IxCC.Cli

/-!
# CLI ISA admission (`IxCCTests.Xv.IsaVerifyTests`)

`--isa` parses to the target (`base`, `modern`, `avx512`); since Mode `0x04`, `--isa avx512 --exe`
(with or without `--embed-cert`) is accepted and emits a Mode `0x04` trailer carrying `IsaTarget`.
-/

namespace IxCCTests.Xv.IsaVerifyTests

open IxCC IxCC.Xv.Select

/-! ## `--isa` on the command line -/

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern"] with
  | .ok o => o.isa == some .modern
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512"] with
  | .ok o => o.isa == some .avx512
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "base"] with
  | .ok o => o.isa == some .base
  | .error _ => false

#guard match Cli.parse ["compile", "c.ixe", "-o", "c.o"] with
  | .ok o => o.isa == none
  | .error _ => false

#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v3"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v4"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern", "--no-opt"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512", "--no-opt"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--uncertified", "--isa", "base"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "base"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "modern"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "avx512"]).toBool
#guard (Cli.parse ["verify-exe", "a.out", "--isa", "v4"]).toBool == false
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "base"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "avx512"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "avx512"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--no-opt", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--replay-only", "--exe", "a.out", "--no-embed-cert", "--isa", "modern"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--replay-only", "--exe", "a.out", "--no-embed-cert", "--isa", "avx512"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--stdin", "--isa", "base"]).toBool
#guard (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "base"]).toBool
#guard (Cli.parse ["check-cert", "c.ixe", "--cert", "c.cert", "--isa", "base"]).toBool

end IxCCTests.Xv.IsaVerifyTests
