import MultiStark.BLS.KzgBlake3
import MultiStark.BLS.KzgIO
import MultiStark.BLS.KzgTranscript
import MultiStark.BLS.KzgDeserialize
import MultiStark.BLS.KzgShape
import MultiStark.BLS.KzgAlgebra
import MultiStark.BLS.KzgMsm
import MultiStark.BLS.KzgPcs
import MultiStark.BLS.KzgAccumulator
import MultiStark.BLS.KzgVerifier
import MultiStark.BLS.CompressBLS
import Aiur.Library.Blake3.BLS12381
import Aiur.Library.Field.BLS12381.Fq
import Aiur.Library.Field.BLS12381.FqRelation
import Aiur.Library.Field.BLS12381.G1
import Aiur.Library.Field.BLS12381.G1Encoding
import Aiur.Artifact
import Aiur.Trace.Export

/-! Compiler entry points for native BLS12-381 Fr KZG verification and
recursive compression. Pairing operands remain explicit outputs (six u128
chunks) until a terminal program checks them against the policy's trusted G2
anchors. -/
namespace MultiStark.BLS
open Aiur

abbrev F := Library.Field.BLS12381.F
abbrev modulus := Library.Field.BLS12381.modulus

def verifierEntry := "KzgVerifier::verify_deferred"
def compressionEntry := "CompressBN::compress_v1"

def source : Modules.Program Nat :=
  MultiStark.Source.kzgBlake3.append Source.kzgIO |>.append Source.kzgTranscript
    |>.append Source.kzgDeserialize |>.append Source.kzgShape |>.append Source.kzgAlgebra
    |>.append Source.kzgMsm |>.append Source.kzgPcs |>.append Source.kzgAccumulator
    |>.append Source.kzgVerifier |>.append Source.compressBLS

def libraries : Modules.Program Nat :=
  Library.Blake3.templates.append Library.Field.BLS12381.Fq.declarations
    |>.append Library.Field.BLS12381.FqRelation.declarations
    |>.append Library.Field.BLS12381.G1.declarations
    |>.append Library.Field.BLS12381.G1Encoding.declarations

#aiur_check libraries.append source

def program : Modules.Program F :=
  Library.Blake3.BLS12381.program.append (Library.Field.BLS12381.Fq.declarations.toField F)
    |>.append (Library.Field.BLS12381.FqRelation.declarations.toField F)
    |>.append (Library.Field.BLS12381.G1.declarations.toField F)
    |>.append (Library.Field.BLS12381.G1Encoding.declarations.toField F)
    |>.append (source.toField F)

def compilePackage (trace : Bool := true) (entries : List String := [compressionEntry])
    (groups : List (String × List String) := []) : IO ByteArray := do
  let prepared ← IO.ofExcept (Modules.prepare program entries)
  let exported ← IO.ofExcept prepared.exportExecution
  let (exported, circuits) ← if trace then do
      let (exported, circuits) ← Trace.exportPlanParallelWide modulus ZMod.val
        prepared.environment.source prepared.entries exported groups
      pure (exported, some circuits)
    else pure (exported, none)
  IO.ofExcept (Artifact.packageWide exported modulus ZMod.val circuits)

end MultiStark.BLS
