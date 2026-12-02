import Lake

open Lake DSL

/- Optional measurement runner for the benchmark fixtures. It is not a
dependency of the compiler library or of the root flake's checks. -/
package benchmarkRunner

lean_lib Runner

@[default_target]
lean_exe runner where
  root := `Main

lean_exe «bench-k45» where
  root := `BenchK45

/- The peer-compiler comparison (`../comparisons/README.md`): IxCC against
CompCert, CakeML, OCaml, OxCaml, Koka, Lean, GCC and Clang on the K1–K5 fixtures. -/
lean_exe «bench-peers» where
  root := `Peers
