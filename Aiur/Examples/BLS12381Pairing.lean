import Aiur.Library.Field.BLS12381.Pairing
import Aiur.Modules.Frontend
import Aiur.Artifact
import Aiur.Trace.Export

/-! Native BLS12-381 tower and fixed-G2 pairing compiler regression artifacts. -/
namespace BLS12381PairingFixture
open Aiur
open Library.Field.BLS12381

def entries : List String := ["PairingTest::fp2_mul", "PairingTest::fp2_square", "PairingTest::fp2_inverse", "PairingTest::fp6_mul", "PairingTest::fp6_square", "PairingTest::fp6_inverse", "PairingTest::fp6_frobenius1", "PairingTest::fp6_frobenius2", "PairingTest::fp6_frobenius3", "PairingTest::fp12_mul", "PairingTest::fp12_square", "PairingTest::fp12_inverse", "PairingTest::fp12_frobenius1", "PairingTest::fp12_frobenius2", "PairingTest::fp12_frobenius3", "PairingTest::easy_final", "PairingTest::cyclotomic_square", "PairingTest::exp_x", "PairingTest::final_exponentiation", "PairingTest::miller", "PairingTest::check", "PairingTest::check_chunks"]

def source : Modules.Program Nat := aiur_library% (Pairing.dependencies.append Pairing.signature) ⟦
module PairingTest {
  fn fp2_mul(a:[Field;10],b:[Field;10])->[Field;10] { BLS12381Fp2::to_raw(BLS12381Fp2::mul(BLS12381Fp2::from_raw(a),BLS12381Fp2::from_raw(b))) }
  fn fp2_square(a:[Field;10])->[Field;10] { BLS12381Fp2::to_raw(BLS12381Fp2::square(BLS12381Fp2::from_raw(a))) }
  fn fp2_inverse(a:[Field;10])->[Field;10] { BLS12381Fp2::to_raw(BLS12381Fp2::inverse(BLS12381Fp2::from_raw(a))) }
  fn fp6_mul(a:[Field;30],b:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::mul(BLS12381Fp6::from_raw(a),BLS12381Fp6::from_raw(b))) }
  fn fp6_square(a:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::square(BLS12381Fp6::from_raw(a))) }
  fn fp6_inverse(a:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::inverse(BLS12381Fp6::from_raw(a))) }
  fn fp6_frobenius1(a:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::frobenius1(BLS12381Fp6::from_raw(a))) }
  fn fp6_frobenius2(a:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::frobenius2(BLS12381Fp6::from_raw(a))) }
  fn fp6_frobenius3(a:[Field;30])->[Field;30] { BLS12381Fp6::to_raw(BLS12381Fp6::frobenius3(BLS12381Fp6::from_raw(a))) }
  fn fp12_mul(a:[Field;60],b:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::mul(BLS12381Fp12::from_raw(a),BLS12381Fp12::from_raw(b))) }
  fn fp12_square(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::square(BLS12381Fp12::from_raw(a))) }
  fn fp12_inverse(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::inverse(BLS12381Fp12::from_raw(a))) }
  fn fp12_frobenius1(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::frobenius1(BLS12381Fp12::from_raw(a))) }
  fn fp12_frobenius2(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::frobenius2(BLS12381Fp12::from_raw(a))) }
  fn fp12_frobenius3(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::frobenius3(BLS12381Fp12::from_raw(a))) }
  fn easy_final(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::easy_final(BLS12381Fp12::from_raw(a))) }
  fn cyclotomic_square(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::cyclotomic_square(BLS12381Fp12::easy_final(BLS12381Fp12::from_raw(a)))) }
  fn exp_x(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::exp_x(BLS12381Fp12::easy_final(BLS12381Fp12::from_raw(a)))) }
  fn final_exponentiation(a:[Field;60])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Fp12::final_exponentiation(BLS12381Fp12::from_raw(a))) }
  fn miller(a:[Field;11],b:[Field;11])->[Field;60] { BLS12381Fp12::to_raw(BLS12381Pairing::miller(BLS12381G1::from_raw(a),BLS12381G1::from_raw(b))) }
  fn check(a:[Field;11],b:[Field;11])->() { BLS12381Pairing::check(BLS12381G1::from_raw(a),BLS12381G1::from_raw(b)) }
  fn check_chunks(chunks:[Field;6])->() { BLS12381Pairing::check_chunks(chunks) }
}
⟧

def main (args : List String) : IO Unit := do
  let linesPath := args.headD "crates/aiur/tests/fixtures/bls12-381-pairing-lines.txt"
  let text ← IO.FS.readFile linesPath
  let lines ← (text.splitOn "\n" |>.filter fun line => !line.isEmpty).mapM fun line =>
    (line.splitOn " ").mapM fun value => match value.toNat? with
      | some n => pure n
      | none => throw (IO.userError "invalid prepared-line field")
  let program ← IO.ofExcept (Pairing.program lines)
  let prepared ← IO.ofExcept (Modules.prepare (program.append (source.toField Library.Field.BLS12381.F)) entries)
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept prepared.compileOptimized
  let (exported, trace) ← IO.ofExcept (Trace.exportPlanWide Library.Field.BLS12381.modulus ZMod.val
    compiled.circuit.inlined.program compiled.circuit.artifact exported)
  let bytes ← IO.ofExcept (Artifact.packageWide exported Library.Field.BLS12381.modulus ZMod.val (some trace))
  let path := args[1]?.getD "crates/aiur/tests/fixtures/bls12-381-pairing.ixa"
  if args.contains "--check" then
    let expected ← IO.FS.readBinFile path
    unless bytes.data == expected.data do throw (IO.userError "BLS12-381 pairing fixture differs from its Lean export")
  else Artifact.write path bytes
  IO.println s!"BLS12-381 pairing fixture: {bytes.size} bytes"

end BLS12381PairingFixture

def main : List String → IO Unit := BLS12381PairingFixture.main
