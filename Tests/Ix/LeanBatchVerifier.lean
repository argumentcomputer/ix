import Ix.Cert.MultiStark.Verifier
import Ix.MultiStark.Wire

/-! # The compiled Lean batch verifier on the pinned fixtures (`lean-batch-verifier`)

`ix verify` decides acceptance of IxVM and aggregation batch proofs with
`Ix.Cert.MultiStark.verifyBatchBytes` (`Ix.Cli.BatchVerifier`). This entry runs it, compiled, on
the batch proofs `multi-stark` wrote under `Tests/Fixtures/MultiStark`, and prints how long each
run takes:

* the stage-1 pinned fixtures `grouped_prep`, `memseg_two_shard` (two shards) and `prep_first`
  are accepted, and rejected after a flipped byte of the proof or of the claims, and with the
  key in the layout of version `6` (no pinning flag);
* `two_shard`, whose second shard leaves a fixed table inactive, is rejected;
* the claims the command line serializes (`MultiStark.serializeClaims`) are the bytes the
  verifier reads (`Cryptix.CertiFRI.P3.Wire.decodeClaims`) for every fixture;
* the command line's encoding of a public claim (`Aiur.buildClaim`) is Rust's
  (`Backend::claim`) on a small Aiur program.

Further triples `key:claims:proof` in `IX_LEAN_VERIFY_EXTRA` (separated by `,`) are verified and
timed as well; each must be accepted.
-/

namespace Tests.Ix.LeanBatchVerifier

open Ix.Cert.MultiStark

def fixtureDir : System.FilePath := "Tests/Fixtures/MultiStark"

/-- A fixture: its name, its directory, and whether the verifier accepts it. -/
def fixtures : List (String × System.FilePath × Bool) :=
  [("grouped_prep", fixtureDir, true),
   ("memseg_two_shard", fixtureDir / "memseg_two_shard", true),
   ("prep_first", fixtureDir / "prep_first", true),
   ("two_shard", fixtureDir / "two_shard", false)]

/-- The bytes with the low bit of the byte at `i` flipped. -/
def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  if h : i < bs.size then bs.set i (bs[i] ^^^ 1) h else bs

/-- The key in the layout of version `6`: version `6` and seven parameters, without the pinning
flag (bytes `52..54` of a key of layout `7`). -/
def legacyV6Layout (key : ByteArray) : ByteArray :=
  let v6 := (key.set! 0 6).set! 1 0
  v6.extract 0 52 ++ v6.extract 54 v6.size

/-- Run the verifier, and its time in milliseconds. -/
def timed (key claims proof : ByteArray) : IO (Bool × Float) := do
  let t0 ← IO.monoNanosNow
  let ok ← IO.lazyPure fun _ => verifyBatchBytes key claims proof
  let t1 ← IO.monoNanosNow
  return (ok, (t1 - t0).toFloat / 1e6)

/-- The claims re-serialized as the command line serializes them. -/
def reserialized (claims : ByteArray) : Option ByteArray :=
  (Cryptix.CertiFRI.P3.Wire.decodeClaims claims).map fun cs =>
    MultiStark.serializeClaims (cs.map fun c => c.map fun g => .ofNat g.toNat)

/-- The public claim Rust's `Backend::claim` builds for `root(3) = 9` of a small Aiur program,
serialized as the verifiers read it (`crates/aiur/tests/fixtures/fixed-tables-key.claims`). -/
def rustClaimPath : System.FilePath := "crates/aiur/tests/fixtures/fixed-tables-key.claims"

/-- **The claim encoding of the command line**: `MultiStark.serializeClaims
#[Aiur.buildClaim index args output]`, as `ix verify` encodes the claim of an IxVM proof
(`FormalAiur.ixvmClaimsBytes`, with `args` the packed claim digest and no output), is the
encoding of Rust's claim `[CALL, index, args…, output…]`, the entry index taken from it as
`ix verify` takes it from Rust's identity. -/
def claimEncodingOk : IO Bool := do
  let rust ← IO.FS.readBinFile rustClaimPath
  let some #[c] := Cryptix.CertiFRI.P3.Wire.decodeClaims rust | return false
  let some index := c[1]? | return false
  let mine := MultiStark.serializeClaims #[Aiur.buildClaim index.toNat #[.ofNat 3] #[.ofNat 9]]
  return mine == rust

def run : IO UInt32 := do
  let mut failures : Array String := #[]
  unless (← claimEncodingOk) do
    failures := failures.push
      s!"the command line's claim encoding differs from Rust's ({rustClaimPath})"
  for (name, dir, expected) in fixtures do
    let key ← IO.FS.readBinFile (dir / "system.bin")
    let claims ← IO.FS.readBinFile (dir / "claims.bin")
    let proof ← IO.FS.readBinFile (dir / "proof.bin")
    let (ok, ms) ← timed key claims proof
    IO.println s!"[lean-batch-verifier] {name}: {if ok then "accept" else "reject"} in {ms} ms \
      (key {key.size} B, proof {proof.size} B)"
    if ok != expected then failures := failures.push s!"{name}: expected {expected}, got {ok}"
    if reserialized claims != some claims then
      failures := failures.push s!"{name}: the serialized claims differ from the fixture's"
    if expected then
      let tampered :=
        [("a flipped proof byte", verifyBatchBytes key claims (flipByte proof (proof.size / 2))),
         ("a flipped claims byte", verifyBatchBytes key (flipByte claims (claims.size - 1)) proof),
         ("the key in the v6 layout", verifyBatchBytes (legacyV6Layout key) claims proof)]
      for (what, accepted) in tampered do
        if accepted then failures := failures.push s!"{name}: accepts {what}"
  let extra := (← IO.getEnv "IX_LEAN_VERIFY_EXTRA").getD ""
  for spec in (extra.splitOn ",").filter (· != "") do
    let [k, c, p] := spec.splitOn ":"
      | failures := failures.push s!"{spec}: expected key:claims:proof"
    let (ok, ms) ← timed (← IO.FS.readBinFile k) (← IO.FS.readBinFile c) (← IO.FS.readBinFile p)
    IO.println s!"[lean-batch-verifier] {p}: {if ok then "accept" else "reject"} in {ms} ms"
    if !ok then failures := failures.push s!"{p}: rejected"
  for f in failures do IO.eprintln s!"[lean-batch-verifier] {f}"
  return if failures.isEmpty then 0 else 1

end Tests.Ix.LeanBatchVerifier
