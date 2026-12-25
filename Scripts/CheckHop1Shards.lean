import Ix.Cert.MultiStark.PinnedVerifier
import Cryptix.CertiFRI.P3.Blake3

/-!
# Does a key force one shard? (`Scripts/CheckHop1Shards.lean`)

A check on key bytes, no proofs. For the verifying key in a file it prints the BLAKE3 digest of the
bytes, the fields the batch message policy reads, and the Boolean
`Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom`, the disjunct of `messagesOk` that restricts a
key to ONE shard (`shards == 1 || !keyHasUnsegmentedRom k`; the next hop's circuit makes the same
test in `StarkVerifier::assert_unsegmented_rom_shards_ok`).

For hop 1 of the shipped ladder (a segmented batch key) the expected answer is `false`: the next
hop then admits from one to `2 ^ 16` shards, and the per-hop theorem to use is the one at a
profile of `2 ^ 16` shards (`segOuterVerify_pinned_source_sound_bits_124`, which covers both
answers). If the answer is `true`, every accepted batch has one shard
(`messagesOk_unsegmentedRom_one_shard`).

Usage, interpreted against a built tree (no executable is needed):

    lean --run Scripts/CheckHop1Shards.lean <key bytes file> [expected blake3 hex]

Exit code: `0` after printing the answer, `1` if the digest is not the expected one, `2` on a
usage or decoding error.
-/

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark.Pinned

namespace CheckHop1Shards

def hexList (l : List UInt8) : String :=
  String.join (l.map fun x =>
    let s := String.ofList (Nat.toDigits 16 x.toNat)
    if s.length == 1 then "0" ++ s else s)

def run (path : String) (expect : Option String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  let dig := hexList (blake3 bytes).toList
  IO.println s!"file: {path} ({bytes.size} bytes)"
  IO.println s!"blake3: {dig}"
  if let some e := expect then
    if e != dig then
      IO.eprintln s!"digest mismatch: expected {e}"
      return 1
  match decodeKey bytes with
  | none =>
    IO.eprintln "the bytes do not decode as a key (Cryptix.CertiFRI.P3.Wire.decodeKey)"
    return 2
  | some key =>
    let unseg := keyHasUnsegmentedRom key
    IO.println s!"circuits: {key.circuits.size}"
    IO.println s!"stage1Pinning: {key.params.stage1Pinning}"
    IO.println s!"logBlowup: {key.params.logBlowup} numQueries: {key.params.numQueries}"
    IO.println s!"keyRomWidths: {(keyRomWidths key).toList}"
    IO.println s!"keyHasForbiddenMemseg: {keyHasForbiddenMemseg key}"
    IO.println s!"keyHasUnsegmentedRom: {unseg}"
    if unseg then
      IO.println "RESULT one-shard: messagesOk admits only shards = 1 for this key"
    else
      IO.println "RESULT multi-shard: messagesOk does not restrict this key to one shard"
    return 0

end CheckHop1Shards

def main (args : List String) : IO UInt32 :=
  match args with
  | [path] => CheckHop1Shards.run path none
  | [path, expect] => CheckHop1Shards.run path (some expect)
  | _ => do
    IO.eprintln "usage: CheckHop1Shards <key bytes file> [expected blake3 hex]"
    return 2
