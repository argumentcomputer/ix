import Aiur.Library.Field.BLS12381.Pairing.FqProducts
import Aiur.Modules.Frontend
import Aiur.Artifact
import Aiur.Trace.Export

namespace BLS12381FqProductsFixture
open Aiur
open Library.Field.BLS12381

def source : Modules.Program Nat := aiur_library% (Pairing.FqProducts.dependencies.append Pairing.FqProducts.declarations) ⟦
module FqProductsTest {
  fn products(a:[Field;5],b:[Field;5],c:[Field;5],d:[Field;5],subtract:Field)->[Field;5] {
    BLS12381Fq::to_limbs(BLS12381FqProducts::reduce(BLS12381Fq::from_limbs(a),BLS12381Fq::from_limbs(b),BLS12381Fq::from_limbs(c),BLS12381Fq::from_limbs(d),subtract))
  }
  fn range86(value:Field)->() { BLS12381FqProducts::range86(value) }
}
⟧

def main (args : List String) : IO Unit := do
  let program := Pairing.FqProducts.program.append (source.toField Library.Field.BLS12381.F)
  let prepared ← IO.ofExcept (Modules.prepare program ["FqProductsTest::products","FqProductsTest::range86"])
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept prepared.compileOptimized
  let (exported, trace) ← IO.ofExcept (Trace.exportPlanWide Library.Field.BLS12381.modulus ZMod.val
    compiled.circuit.inlined.program compiled.circuit.artifact exported)
  let bytes ← IO.ofExcept (Artifact.packageWide exported Library.Field.BLS12381.modulus ZMod.val (some trace))
  let path := args.headD "crates/aiur/tests/fixtures/bls12-381-fq-products.ixa"
  if args.contains "--check" then
    let expected ← IO.FS.readBinFile path
    unless bytes.data == expected.data do throw (IO.userError "BLS12-381 Fq products fixture differs from Lean export")
  else Artifact.write path bytes
  IO.println s!"BLS12-381 Fq products fixture: {bytes.size} bytes"

end BLS12381FqProductsFixture

def main : List String → IO Unit := BLS12381FqProductsFixture.main
