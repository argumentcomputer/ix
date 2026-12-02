import MultiStark.BLS.Program
import MultiStark.BLS.KzgPackedDeserialize
import MultiStark.BLS.KzgPackedShape
import MultiStark.BLS.KzgPcsPacked
import MultiStark.BLS.KzgPackedVerifier
import MultiStark.BLS.CompressBLSPacked

/-! The BLS12-381 column KZG verifier program extended with the packed-SHPLONK
verifier and the packed accumulator fold. -/
namespace MultiStark.BLS.Packed
open Aiur

def verifierEntry := "KzgPackedVerifier::verify_deferred"

def source : Modules.Program Nat :=
  Source.kzgPackedDeserialize.append Source.kzgPackedShape |>.append Source.kzgPcsPacked
    |>.append Source.kzgPackedVerifier |>.append Source.compressBLSPacked

#aiur_check MultiStark.BLS.libraries.append MultiStark.BLS.source |>.append source

def program : Modules.Program MultiStark.BLS.F :=
  MultiStark.BLS.program.append (source.toField MultiStark.BLS.F)

def compilePackage (trace : Bool := true) (entries : List String := [verifierEntry])
    (groups : List (String × List String) := []) (base : Modules.Program MultiStark.BLS.F := program) :
    IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare base entries)
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallelWide MultiStark.BLS.modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.packageWide exported MultiStark.BLS.modulus ZMod.val circuits)

end MultiStark.BLS.Packed
