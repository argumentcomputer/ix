import Aiur.Library.U32.Hints
import Aiur.Library.U64.Hints
import MultiStark.Program
import Cryptix.CertiFRI.P3.Wire

/-! Cross-check the deployed Aiur key reader against the v6 key writer and digest in CertiFRI. -/

namespace Tests.Ix.RecursiveKeyBinding

open Aiur
open Cryptix.CertiFRI.P3.Wire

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
  fn consecutive(i: Field, count: Field) -> Lists::List<Field> {
    match count {
      0 => (&(Lists::Node::Nil)),
      _ => (&(Lists::Node::Cons(i, consecutive(i + 1, count - 1)))),
    }
  }

  fn jump_boundaries() -> [Field; 5] {
    let values = consecutive(0, 258);
    [VkDigest::lookup_jumps(values, 15, 12), VkDigest::lookup_jumps(values, 16, 12),
     VkDigest::lookup_jumps(values, 127, 12), VkDigest::lookup_jumps(values, 256, 12),
     VkDigest::lookup_jumps(values, 257, 12)]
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
    (MultiStark.recursionSource.append fixtureReader)) ["KeyControl::read", "KeyControl::jump_boundaries"]
  let hintsFor (bs : ByteArray) : HintDispatcher MultiStark.F :=
    let byte : HintDispatcher MultiStark.F := fun channel arg => do
      if channel != "test.vk.byte" then throw .unavailable
      let .field index := arg | throw (.message "invalid key fixture byte index")
      let some b := bs[index.val]? | throw (.message "key fixture read past end")
      pure (.field (b.toNat : MultiStark.F))
    Library.U64.hints (·.val) (Library.U32.hints (·.val) byte)
  let run (bs : ByteArray) :=
    prepared.run "KeyControl::read" [.field (bs.size : MultiStark.F)] (fuel := 200000)
      (hints := prepared.environment.source.checkedHints (hintsFor bs))
  let (found, _) ← IO.ofExcept <| prepared.run "KeyControl::jump_boundaries" [] (fuel := 200000)
    (hints := prepared.environment.source.checkedHints (hintsFor .empty))
  unless found == .tuple ([15, 16, 127, 256, 257].map fun (n : Nat) => .field (n : MultiStark.F)) do
    throw (IO.userError s!"wrong degree at jump boundary: {repr found}")
  let _ ← IO.ofExcept (run bytes)
  for (label, bs, reason) in [
      ("header digest", wrong, "canonical circuit digest mismatch"),
      ("lookup prefix", outside, "multiplicity outside lookup prefix")] do
    match run bs with
    | .ok _ => throw (IO.userError s!"key reader accepted invalid {label}")
    | .error msg => unless msg.contains reason do throw (IO.userError s!"{label}: {msg}")

end Tests.Ix.RecursiveKeyBinding
