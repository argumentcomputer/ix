import Ix.Address.Pure

/-! Emit the high-level entry for a fixed-key compression hop. The predecessor key is the exact
serialized VK whose BLAKE3 digest is used by the Rust statement encoder. Only the eight public
digest words vary between generated modules. -/

def main (args : List String) : IO UInt32 := do
  let [keyPath] := args | IO.eprintln "usage: EmitFixedHop <predecessor-vk.bin>"; return 2
  let key ← IO.FS.readBinFile keyPath
  if key.isEmpty then IO.eprintln "empty predecessor verifying key"; return 1
  let digest := (Address.blake3Pure key).hash
  let words := (List.range 8).map fun i =>
    toString <| (List.range 4).foldl (fun n j => n + digest[4*i+j]!.toNat * 256^j) 0
  IO.println "import IxCCAiur.Compression.RecursionEntryCanon"
  IO.println ""
  IO.println "open scoped Ix.Circuit"
  IO.println "open StarkWire"
  IO.println ""
  IO.println "@[circuit_noinline]"
  IO.println "def VerifierEntries.verifyFixedHop (reserved statement : Digest32Words)"
  IO.println "    (vk claims proof : ByteList) : Nat :="
  IO.println s!"  RecursionEntryCanon.verifyFixedHopWithCanon ⟨{String.intercalate ", " words}⟩"
  IO.println "    reserved statement vk claims proof"
  return 0
