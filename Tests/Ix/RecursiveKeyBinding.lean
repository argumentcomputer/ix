import Aiur.Library.U32.Hints
import Aiur.Library.U64.Hints
import MultiStark.Program
import CertiFriP3.Wire

/-! Cross-check the deployed Aiur key reader against the v6 key writer and digest in CertiFRI. -/

namespace Tests.Ix.RecursiveKeyBinding

open Aiur
open CertiFri.P3.Wire

private def fixtureReader : Modules.Program Nat := aiur⟦
module KeyControl {
  fn bytes(idx: Field, count: Field) -> Bytes::Stream {
    match count {
      0 => (&(Lists::Node::Nil)),
      _ => {
        let b = UInt8::from_field(hint::<Field>("test.vk.byte", idx));
        (&(Lists::Node::Cons(b, bytes(idx + 1, count - 1)))) },
    }
  }
  fn read(count: Field) -> () {
    let (_sys, rest) = SystemDeserialize::read_system(bytes(0, count));
    let Lists::Node::Nil = *rest;
    ()
  }
}
⟧

/-- Exercise the real parser with an honest graph, a mismatched digest, and a graph which
carries its correct reference digest but whose declared prefix excludes a lookup root. -/
def check : IO Unit := do
  let bytes ← IO.FS.readBinFile "Tests/Fixtures/MultiStark/prep_first/system.bin"
  let some key := decodeKey bytes | throw (IO.userError "CertiFRI rejected the honest key fixture")
  unless key.circuits.size > 1 && key.circuits.any (fun c =>
      c.graph.zeros.size > 0 && c.lookupPrefixLen < c.graph.nodes.size) do
    throw (IO.userError "fixture must contain multiple circuits and a nontrivial constraint suffix")
  let some degrees := key.circuits.mapM (KeyCircuit.validate key.params.logBlowup)
    | throw (IO.userError "CertiFRI rejected the honest circuit records")
  let some i := key.circuits.findIdx? (fun c => !c.graph.lookups.isEmpty)
    | throw (IO.userError "key fixture has no lookup roots")
  let shorter := key.circuits.modify i (fun c => { c with lookupPrefixLen := 0 })
  let outside := encodeKey { key with circuits := shorter, vkDigest := vkDigestOf shorter degrees }
  let wrong := bytes.set! 6 (bytes[6]! ^^^ 1)
  let prepared ← IO.ofExcept <| Modules.prepare (MultiStark.withLibraries
    (MultiStark.recursionSource.append fixtureReader)) ["KeyControl::read"]
  let run (bs : ByteArray) :=
    let byte : HintDispatcher MultiStark.F := fun channel arg => do
      if channel != "test.vk.byte" then throw .unavailable
      let .field index := arg | throw (.message "invalid key fixture byte index")
      let some b := bs[index.val]? | throw (.message "key fixture read past end")
      pure (.field (b.toNat : MultiStark.F))
    let hints := Library.U64.hints (·.val) (Library.U32.hints (·.val) byte)
    prepared.run "KeyControl::read" [.field (bs.size : MultiStark.F)] (fuel := 200000)
      (hints := prepared.environment.source.checkedHints hints)
  let _ ← IO.ofExcept (run bytes)
  for (label, bs, reason) in [
      ("header digest", wrong, "canonical circuit digest mismatch"),
      ("lookup prefix", outside, "multiplicity outside lookup prefix")] do
    match run bs with
    | .ok _ => throw (IO.userError s!"key reader accepted invalid {label}")
    | .error msg => unless msg.contains reason do throw (IO.userError s!"{label}: {msg}")

end Tests.Ix.RecursiveKeyBinding
