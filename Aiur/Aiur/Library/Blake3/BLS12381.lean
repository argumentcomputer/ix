import Aiur.Library.Blake3
import Aiur.Library.Field.BLS12381.Prime

/-! BLAKE3 over the BLS12-381 scalar field. Byte and word arithmetic retains the
same checked tables and bounded integer formulas as the Goldilocks and BN254
instances. -/
namespace Aiur.Library.Blake3.BLS12381
open Aiur

abbrev F := Library.Field.BLS12381.F

def program : Modules.Program F :=
  U32.program F Library.Field.BLS12381.u32_compatible
    |>.append (U64.specialize F Library.Field.BLS12381.u64_compatible)
    |>.append (List.declarations.toField F)
    |>.append (Field.declarations.toField F)
    |>.append (Bytes.declarations.toField F)
    |>.append (Blake3.declarations.toField F)

end Aiur.Library.Blake3.BLS12381
