import Ix.Prover.Compiler
import Ix.Cli.FormalAiur
import Ix.Cert.MultiStark.FixedIxvmKeyCheck

/-! `formal-codegen DIR [--cuda] [--ixvm-a]`: the step of `lake build ix`
that writes the generated native executors of the certified IxVM (defaulting to
compiled `IxVM-C`, or Aiur-authored `IxVM-A` with `--ixvm-a` /
`IX_CODEGEN_IXVM_A=1`), recursive verifier and aggregation programs,
and with `--cuda` their CUDA trace writers, under `DIR`
(`.lake/build/formal-generated`) before Cargo compiles them into `ix`.
Each program comes from the artifact cache (`.lake/aiur`); misses compile
concurrently, once per compiler and program revision. The
`IX_IXVM_COMPILED_ARTIFACT` and `IX_*_ARTIFACT` variables select trusted packages
instead. -/

private def envEnabled (name : String) : IO Bool :=
  return (← IO.getEnv name) matches some "1" | some "true" | some "yes"

def main (args : List String) : IO UInt32 := do
  let admCfg : Ix.Cli.BatchVerifier.Config := {
    hooks := {
      fixedIxvmKeyAdmissible? :=
        some Ix.Cert.MultiStark.FixedIxvmKeyCheck.fixedIxvmKeyAdmissible
    }
  }
  let mut dir? : Option String := none
  let mut cuda := false
  let mut ixvmA ← envEnabled "IX_CODEGEN_IXVM_A"
  for arg in args do
    match arg with
    | "--cuda" => cuda := true
    | "--ixvm-a" => ixvmA := true
    | other =>
      if other.startsWith "-" || dir?.isSome then
        throw (IO.userError "usage: formal-codegen DIR [--cuda] [--ixvm-a]")
      dir? := some other
  let some directory := dir?
    | throw (IO.userError "usage: formal-codegen DIR [--cuda] [--ixvm-a]")
  Ix.Cli.FormalAiur.writeGenerated default directory cuda ixvmA admCfg
  return 0
