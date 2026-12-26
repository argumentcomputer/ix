import IxCC.Cli
import IxCCTests.GuardRunner

/-!
# CLI ISA admission (`IxCCTests.Xv.IsaVerifyTests`)

`--isa` parses to the target (`base`, `modern`, `avx512`); since Mode `0x04`, `--isa avx512 --exe`
(with or without `--embed-cert`) is accepted and emits a Mode `0x04` trailer carrying `IsaTarget`.
-/

set_option compiler.extract_closed false

namespace IxCCTests.Xv.IsaVerifyTests

open IxCC IxCC.Xv.Select

/-! ## `--isa` on the command line -/

private def _guard_1 (_ : Unit) : Bool :=
  match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern"] with
    | .ok o => o.isa == some .modern
    | .error _ => false

private def _guard_2 (_ : Unit) : Bool :=
  match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512"] with
    | .ok o => o.isa == some .avx512
    | .error _ => false

private def _guard_3 (_ : Unit) : Bool :=
  match Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "base"] with
    | .ok o => o.isa == some .base
    | .error _ => false

private def _guard_4 (_ : Unit) : Bool :=
  match Cli.parse ["compile", "c.ixe", "-o", "c.o"] with
    | .ok o => o.isa == none
    | .error _ => false

private def _guard_5 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v3"]).toBool == false
private def _guard_6 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "v4"]).toBool == false
private def _guard_7 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "modern", "--no-opt"]).toBool
private def _guard_8 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--isa", "avx512", "--no-opt"]).toBool
private def _guard_9 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--uncertified", "--isa", "base"]).toBool
private def _guard_10 (_ : Unit) : Bool :=
  (Cli.parse ["verify-exe", "a.out", "--isa", "base"]).toBool
private def _guard_11 (_ : Unit) : Bool :=
  (Cli.parse ["verify-exe", "a.out", "--isa", "modern"]).toBool
private def _guard_12 (_ : Unit) : Bool :=
  (Cli.parse ["verify-exe", "a.out", "--isa", "avx512"]).toBool
private def _guard_13 (_ : Unit) : Bool :=
  (Cli.parse ["verify-exe", "a.out", "--isa", "v4"]).toBool == false
private def _guard_14 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "base"]).toBool
private def _guard_15 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "modern"]).toBool
private def _guard_16 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--embed-cert", "--isa", "avx512"]).toBool
private def _guard_17 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "modern"]).toBool
private def _guard_18 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "avx512"]).toBool
private def _guard_19 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "-o", "c.o", "--no-opt", "--isa", "modern"]).toBool
private def _guard_20 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--replay-only", "--exe", "a.out", "--no-embed-cert", "--isa", "modern"]).toBool
private def _guard_21 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--replay-only", "--exe", "a.out", "--no-embed-cert", "--isa", "avx512"]).toBool
private def _guard_22 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--stdin", "--isa", "base"]).toBool
private def _guard_23 (_ : Unit) : Bool :=
  (Cli.parse ["compile", "c.ixe", "--exe", "a.out", "--isa", "base"]).toBool
private def _guard_24 (_ : Unit) : Bool :=
  (Cli.parse ["check-cert", "c.ixe", "--cert", "c.cert", "--isa", "base"]).toBool


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "Xv.IsaVerifyTests"
  r.check "L16" (_guard_1 ())
  r.check "L20" (_guard_2 ())
  r.check "L24" (_guard_3 ())
  r.check "L28" (_guard_4 ())
  r.check "L32" (_guard_5 ())
  r.check "L33" (_guard_6 ())
  r.check "L34" (_guard_7 ())
  r.check "L35" (_guard_8 ())
  r.check "L36" (_guard_9 ())
  r.check "L37" (_guard_10 ())
  r.check "L38" (_guard_11 ())
  r.check "L39" (_guard_12 ())
  r.check "L40" (_guard_13 ())
  r.check "L41" (_guard_14 ())
  r.check "L42" (_guard_15 ())
  r.check "L43" (_guard_16 ())
  r.check "L44" (_guard_17 ())
  r.check "L45" (_guard_18 ())
  r.check "L46" (_guard_19 ())
  r.check "L47" (_guard_20 ())
  r.check "L48" (_guard_21 ())
  r.check "L49" (_guard_22 ())
  r.check "L50" (_guard_23 ())
  r.check "L51" (_guard_24 ())
  r.finish

end IxCCTests.Xv.IsaVerifyTests
