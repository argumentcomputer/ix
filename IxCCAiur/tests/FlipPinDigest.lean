import Lean

/-! # Negative-test pin mutator (`IxCCAiur/tests/FlipPinDigest.lean`)

Reads a pin JSON file (such as `tools/ixvm-c.pin.json`), flips the first hex
character of its `"package_blake3"` field (`'0'` ↔ `'1'`, else `'0'`), and writes
the mutated JSON to the output path. Used by CI to verify that
`ixcc-aiur verify-ixvm-pin` rejects a modified package pin.

Usage:
  `lean --run IxCCAiur/tests/FlipPinDigest.lean <in.pin.json> <out.pin.json>`
  `lean --run IxCCAiur/tests/FlipPinDigest.lean --self-test`
-/

namespace FlipPinDigest

private def flipFirstHex (digest : String) : Except String String := do
  match digest.toList with
  | [] => throw "empty package_blake3 digest"
  | c :: rest =>
    let flipped := if c == '0' then '1' else '0'
    return String.ofList (flipped :: rest)

def mutatePinJson (text : String) : Except String String := do
  let json ← (Lean.Json.parse text).mapError fun e => s!"invalid pin JSON: {e}"
  let digest ← (json.getObjValAs? String "package_blake3").mapError fun e =>
    s!"missing string field package_blake3: {e}"
  let mutated ← flipFirstHex digest
  return (json.setObjVal! "package_blake3" (.str mutated)).compress

def selfTest : IO Unit := do
  let s1 ← IO.ofExcept (mutatePinJson "{\"package_blake3\":\"0abcdef\"}")
  let j1 ← IO.ofExcept (Lean.Json.parse s1)
  let d1 ← IO.ofExcept (j1.getObjValAs? String "package_blake3")
  unless d1 == "1abcdef" do
    throw <| IO.userError s!"FlipPinDigest self-test failed: expected 1abcdef, got {d1}"
  let s2 ← IO.ofExcept (mutatePinJson "{\"package_blake3\":\"8892cde\"}")
  let j2 ← IO.ofExcept (Lean.Json.parse s2)
  let d2 ← IO.ofExcept (j2.getObjValAs? String "package_blake3")
  unless d2 == "0892cde" do
    throw <| IO.userError s!"FlipPinDigest self-test failed: expected 0892cde, got {d2}"

end FlipPinDigest

def main (args : List String) : IO UInt32 := do
  FlipPinDigest.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[flip-pin-digest] self-test passed."
    return 0
  | [inPath, outPath] =>
    let text ← IO.FS.readFile inPath
    let mutated ← IO.ofExcept (FlipPinDigest.mutatePinJson text)
    IO.FS.writeFile outPath mutated
    return 0
  | _ =>
    IO.eprintln "usage: FlipPinDigest.lean [--self-test | <in.pin.json> <out.pin.json>]"
    return 2
