import Aiur.Library.Blake3
import Aiur.Library.U32.Goldilocks
import Aiur.Execution
import Aiur.Artifact

/-! Export the actual source library, including deferred carry checks, for
the Rust circuit-verdict regression in `aiur::hints`. -/

open Aiur

def hashClient : Modules.Program Nat := aiur_library% Library.Blake3.templates ⟦
module HashTest {
  fn hash(x: Field) -> [Field; 32] {
    let [b, _, _, _, _, _, _, _] = UInt64::from_field(x);
    let [w, _, _, _] = UInt32::to_bytes(UInt32::from_field(UInt8::to_field(b)));
    let stream = &Lists::Node::Cons(w, &Lists::Node::Nil);
    Blake3::address_to_fields(Blake3::digest_bytes(Blake3::hash(stream)))
  }
}
⟧

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected the fixture path")
  let source := (Library.Blake3.source.append hashClient).toField Library.U32.Goldilocks.F
  let prepared ← IO.ofExcept (Modules.prepare source ["HashTest::hash"])
  let exported ← IO.ofExcept prepared.exportExecution
  Artifact.write path (← IO.ofExcept (Artifact.package exported Library.U32.Goldilocks.modulus ZMod.val))
