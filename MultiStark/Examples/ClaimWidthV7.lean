import Aiur.Library.U32.Hints
import Aiur.Library.U64.Hints
import MultiStark.Modules.V7.AggregateV7Package

/-! Run with `lake env lean --run MultiStark/Examples/ClaimWidthV7.lean`.
The fixture provides only the wire bytes and public arguments. The compact v7 program
supplies both packers, the claim reader, the child checks and the output equality test. -/

open Aiur
open MultiStark (F)

private def fixture : Modules.Program Nat := aiur⟦
module ClaimWidthV7 {
  fn bytes(i: Field, n: Field) -> Bytes::Stream {
    match n {
      0 => (&(Lists::Node::Nil)),
      _ => {
        let b = UInt8::from_field(hint::<Field>("test.byte", i));
        (&(Lists::Node::Cons(b, bytes(i + 1, n - 1)))) },
    }
  }

  fn evidence(n: Field) -> () {
    let (count, s) = AggregationV7::aggr_read_byte(bytes(0, n));
    let rest = AggregationV7::aggr_read_role_entries(s, UInt8::to_field(count), 0);
    let Lists::Node::Nil = *rest;
    ()
  }

  fn child(kind: Field, n: Field, allowed: [Field; 16], expected: [Field; 16]) -> () {
    let (claims, rest) = BatchVerifierV7::read_claims(bytes(0, n));
    let Lists::Node::Nil = *rest;
    let claim = AggregationV7::aggr_only_claim(claims);
    let out = AggregationV7::aggr_checked_child_digest(kind, claim, 7, 11, allowed);
    AggregationV7::aggr_assert_digest(out, expected)
  }

  fn pack(raw: [[Field; 8]; 8], expected: [Field; 16]) -> () {
    let d = [UInt64::from_fields(raw[0]), UInt64::from_fields(raw[1]),
             UInt64::from_fields(raw[2]), UInt64::from_fields(raw[3]),
             UInt64::from_fields(raw[4]), UInt64::from_fields(raw[5]),
             UInt64::from_fields(raw[6]), UInt64::from_fields(raw[7])];
    AggregationV7::aggr_assert_digest(AggregationV7::aggr_pack_digest(d), expected);
    let addr = B2M16::digest64_to_addr(d);
    AggregationV7::aggr_assert_digest(AggregationV7::aggr_pack_address(addr), expected)
  }
}
⟧

private def fields (xs : Array Nat) : SourceValue F :=
  .tuple (xs.toList.map fun n => .field (n : F))

private def bytesLE (n : Nat) : Array Nat :=
  (Array.range 8).map fun i => n >>> (8 * i) % 256

private def hintsFor (bytes : Array Nat) : HintDispatcher F :=
  let byte : HintDispatcher F := fun channel arg => do
    if channel != "test.byte" then throw .unavailable
    let .field i := arg | throw (.message "non-field byte index")
    let some b := bytes[i.val]? | throw (.message "fixture read past end")
    pure (.field (b : F))
  Library.U64.hints (·.val) (Library.U32.hints (·.val) byte)

def main : IO Unit := do
  let p ← IO.ofExcept <| Modules.prepareWithKey (·.val)
    (MultiStark.V7.aggregateV7CompactProgram.append (fixture.toField F))
    ["ClaimWidthV7::child", "ClaimWidthV7::pack", "ClaimWidthV7::evidence"]
  let runEvidence (bs : Array Nat) :=
    p.run "ClaimWidthV7::evidence" [.field (bs.size : F)] (fuel := 200000)
      (hints := p.environment.source.checkedHints (hintsFor bs))
  let proof := Array.range 64
  let mixed := #[2, 0, 2, 0, 1] ++ proof ++ #[107, 0]
  let _ ← IO.ofExcept (runEvidence #[0])
  let _ ← IO.ofExcept (runEvidence mixed)
  for (label, bs) in #[("missing count", #[]), ("trailing byte", mixed.push 0),
      ("unknown role", #[1, 108, 0]), ("duplicate role", #[2, 1, 0, 1, 0]),
      ("unordered roles", #[2, 2, 0, 1, 0]), ("unknown evidence", #[1, 1, 1, 2]),
      ("truncated address", #[1, 3, 1, 1] ++ proof.pop)] do
    if (runEvidence bs).isOk then throw (IO.userError s!"accepted {label}")
  let allowed := (Array.range 16).map fun i => 0x01020304 * (i + 1)
  let out := (Array.range 16).map fun i => 0xffffffff - 0x01234567 * i
  let raw : SourceValue F := .tuple ((List.range 8).map fun i =>
    fields (bytesLE (out[2*i]! + 2^32 * out[2*i+1]!)))
  let _ ← IO.ofExcept <| p.run "ClaimWidthV7::pack" [raw, fields out] (fuel := 200000)
    (hints := p.environment.source.checkedHints (hintsFor #[]))
  let runWire (kind : Nat) (words a b : Array Nat) :=
    let wire := words.flatMap bytesLE
    p.run "ClaimWidthV7::child" [.field (kind : F), .field (wire.size : F), fields a, fields b]
      (fuel := 200000) (hints := p.environment.source.checkedHints (hintsFor wire))
  let run (kind : Nat) (claim a b : Array Nat) := runWire kind (#[1, claim.size] ++ claim) a b
  let rejectWire (label reason : String) (kind : Nat) (words a b : Array Nat) : IO Unit := do
    match runWire kind words a b with
    | .ok _ => throw (IO.userError s!"accepted invalid {label}")
    | .error msg =>
      unless msg.contains reason do
        throw (IO.userError s!"{label} failed outside the expected check: {msg}")
  let reject (label : String) (kind : Nat) (claim a b : Array Nat) :=
    rejectWire label "assertionFailed" kind (#[1, claim.size] ++ claim) a b
  let leaf := #[1, 7] ++ out
  let recursive := #[1, 11] ++ allowed ++ out
  let _ ← IO.ofExcept (run 0 leaf allowed out)
  let _ ← IO.ofExcept (run 1 recursive allowed out)
  rejectWire "non-binary child kind" "noMatchingArm" 2 (#[1, 34] ++ recursive) allowed out
  rejectWire "missing claim" "patternMismatch" 0 #[0] allowed out
  rejectWire "two claims" "patternMismatch" 0 (#[2, 18] ++ leaf ++ #[18] ++ leaf) allowed out
  rejectWire "trailing data" "patternMismatch" 1 (#[1, 34] ++ recursive ++ #[0]) allowed out
  reject "recursive claim for leaf" 0 recursive allowed out
  reject "leaf claim for recursive child" 1 leaf allowed out
  reject "legacy leaf" 0 (leaf.extract 0 10) allowed out
  reject "legacy recursive child" 1 (#[1, 11] ++ allowed.extract 0 8 ++ out.extract 0 8) allowed out
  for (kind, claim) in [(0, leaf), (1, recursive)] do
    reject "wrong channel" kind (claim.set! 0 0) allowed out
    reject "wrong entry" kind (claim.set! 1 13) allowed out
    reject "missing last limb" kind claim.pop allowed out
    reject "extra zero limb" kind (claim.push 0) allowed out
  for i in [:16] do
    let flip (a : Array Nat) := a.modify i (· ^^^ 1)
    reject s!"leaf output limb {i}" 0 leaf allowed (flip out)
    reject s!"recursive allowed limb {i}" 1 recursive (flip allowed) out
    reject s!"recursive output limb {i}" 1 recursive allowed (flip out)
  -- Even matching field elements must be rejected if any digest limb is not a u32.
  let wide := out.set! 15 (2^32)
  rejectWire "wide leaf" "digest limb must fit" 0 (#[1, 18, 1, 7] ++ wide) allowed wide
  rejectWire "wide allowed" "digest limb must fit" 1 (#[1, 34, 1, 11] ++ wide ++ out) wide out
  rejectWire "wide recursive output" "digest limb must fit" 1 (#[1, 34, 1, 11] ++ allowed ++ wide) allowed wide
  IO.println "v7 digest packing, exact child and role evidence checks passed"
