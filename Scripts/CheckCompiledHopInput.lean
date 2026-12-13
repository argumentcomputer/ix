import IxCCAiur.Compression.RecursionEntryCanon
import IxCK.Address.Core
import Lean.Data.Json

/-! Check a predecessor against the mathematical fixed-hop entry before compiling its per-key
circuit. The public reserved digest is zero. Both expected digest arguments are hexadecimal in
wire byte order, before little-endian packing into the eight public words. -/

open StarkWire CompressWrapPure RecursionEntryCanon

private def bytesOfFile (path : System.FilePath) : IO ByteList := do
  let bs ← IO.FS.readBinFile path
  return bs.data.foldr (fun b tail => .cons b.toNat tail) .nil

private def digestOfHex (hex : String) : IO Digest32Words := do
  let some bs := bytesOfHex hex | throw <| IO.userError "expected a hexadecimal digest"
  unless bs.size == 32 do throw <| IO.userError "expected a 32-byte digest"
  let word (i : Nat) := (List.range 4).foldl (fun n j => n + bs[4*i+j]!.toNat * 256^j) 0
  return ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

def main (args : List String) : IO UInt32 := do
  let [dir, keyHex, statementHex] := args | do
    IO.eprintln "usage: CheckCompiledHopInput ROOT_DIR EXPECTED_VK_BLAKE3 EXPECTED_STATEMENT_BLAKE3"
    return 2
  let root : System.FilePath := dir
  let pinned ← digestOfHex keyHex
  let statement ← digestOfHex statementHex
  let kb ← bytesOfFile (root / "root-vk.bin")
  let cb ← bytesOfFile (root / "root-claims.bin")
  let pb ← bytesOfFile (root / "root-proof.bin")
  let key := readSystem kb
  let claims := readClaims cb
  let batch := readBatchProof key.val.params.pinning pb
  let checks : List (String × Lean.Json) := [
    ("key_digest", Lean.toJson (packDigest (blake3HashBytes kb) == pinned)),
    ("statement", Lean.toJson (computeStatementDigest kb cb == statement)),
    ("key_decode", Lean.toJson (key.ok == 1)), ("claims_decode", Lean.toJson (claims.ok == 1)),
    ("claim_count", Lean.toJson (u64ListListLen claims.val)),
    ("claim_bound", Lean.toJson (claimsHopOk key.val claims.val == 1)),
    ("proof_decode", Lean.toJson (batch.ok == 1)),
    ("one_shard", Lean.toJson (batchHopShape batch.val == 1)),
    ("fold_schedule", Lean.toJson (batchScheduleCanonical key.val batch.val == 1)),
    ("quotient_domains", Lean.toJson (batchQuotientDomainOk key.val batch.val == 1))]
  let accepted := verifyFixedHopWithCanon pinned ⟨0,0,0,0,0,0,0,0⟩ statement kb cb pb == 1
  IO.println (Lean.Json.mkObj (("accepted", Lean.toJson accepted) :: checks)).compress
  return if accepted then 0 else 1
