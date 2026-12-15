import IxMP.Curve.Ed25519Proof

/-!
# Certified Ed25519 Twisted Edwards Curve Tests (RFC 8032)

Compile-time `#guard` KATs and axiom fences for `IxMP.Curve.Ed25519` and
`IxMP.Curve.Ed25519Proof`:

- Curve parameter checks: `121666 · d = -121665`, `sqrtM1² = -1`, `edBasepoint` on
  `-x² + y² = 1 + d·x²·y²`.
- RFC 8032 §5.1 basepoint encoding `586666...66` and `decode (encode _)` round-trips (plus
  non-canonical `y ≥ p` and `x = 0 ∧ sign = 1` rejection).
- Complete HWCD08 addition & doubling edge cases: `O + B`, `B + O`, `B + (-B) = O`,
  `B + B = double B`, `2B + 3B = 3B + 2B = 5B`, `decode (encode (7B)) = 7B`.
- Full 253-bit prime-subgroup order test `[L] B = O`.
- `#guard_msgs in #print axioms` fences on `canonical_add`, `add_zero_left`, `add_neg_self`,
  `onCurve_double`, and `powP58_spec`.
-/

set_option autoImplicit false

open IxMP.Fixed
open IxMP.Field
open IxMP.Field.Curve25519
open IxMP.Curve.Ed25519

namespace IxCCTests.IxMP.Ed25519Tests

/-! ## Hex Codec Helpers -/

private def hexDigitVal (c : Char) : UInt8 :=
  if '0' ≤ c && c ≤ '9' then (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c && c ≤ 'f' then (c.toNat - 'a'.toNat + 10).toUInt8
  else if 'A' ≤ c && c ≤ 'F' then (c.toNat - 'A'.toNat + 10).toUInt8
  else 0

private def parseHexPairs : List Char → ByteArray → ByteArray
  | hi :: lo :: rest, acc =>
    let b := (hexDigitVal hi <<< 4) ||| hexDigitVal lo
    parseHexPairs rest (acc.push b)
  | _, acc => acc

private def hexToBytes (s : String) : ByteArray :=
  parseHexPairs s.toList (ByteArray.emptyWithCapacity (s.length / 2))

private def nibbleHex (n : UInt8) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | 9 => '9'
  | 10 => 'a' | 11 => 'b' | 12 => 'c' | 13 => 'd' | 14 => 'e'
  | _ => 'f'

private def bytesToHex (bs : ByteArray) : String :=
  let chars := bs.data.foldl (init := []) fun acc b =>
    nibbleHex (b &&& 0x0f) :: nibbleHex (b >>> 4) :: acc
  String.ofList chars.reverse

/-! ## Curve Constants & Basepoint Equation Checks -/

#guard mul ⟨121666, 0, 0, 0⟩ edD == Curve25519.neg ⟨121665, 0, 0, 0⟩
#guard sqr sqrtM1 == Curve25519.neg Curve25519.one
#guard mul ⟨5, 0, 0, 0⟩ edBaseY == ⟨4, 0, 0, 0⟩
#guard (edBaseX.l0 &&& 1) == 0

#guard
  let x2 := sqr edBaseX
  let y2 := sqr edBaseY
  let lhs := sub y2 x2
  let rhs := Curve25519.add Curve25519.one (mul edD (mul x2 y2))
  lhs == rhs

/-! ## RFC 8032 §5.1 Basepoint Compression & Decompression -/

private def rfcBasepointHex : String :=
  "5866666666666666666666666666666666666666666666666666666666666666"

private def rfcIdentityHex : String :=
  "0100000000000000000000000000000000000000000000000000000000000000"

private def rfcIdentityBadSignHex : String :=
  "0100000000000000000000000000000000000000000000000000000000000080"

private def rfcNonCanonicalYHex : String :=
  "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"

#guard bytesToHex (EdExt.encode edBasepoint) == rfcBasepointHex
#guard bytesToHex (EdExt.encode EdExt.zero) == rfcIdentityHex

#guard
  match EdExt.decode (EdExt.encode edBasepoint) with
  | some P => EdExt.eq P edBasepoint && P == edBasepoint
  | none => false

#guard
  match EdExt.decode (EdExt.encode EdExt.zero) with
  | some P => EdExt.eq P EdExt.zero
  | none => false

#guard (EdExt.decode (hexToBytes rfcIdentityBadSignHex)).isNone
#guard (EdExt.decode (hexToBytes rfcNonCanonicalYHex)).isNone
#guard (EdExt.decode (hexToBytes "5866")).isNone

/-! ## Complete HWCD08 Addition, Doubling & Scalar Multiplication KATs -/

private def b2 : EdExt := EdExt.double edBasepoint
private def b3 : EdExt := EdExt.add b2 edBasepoint
private def b5 : EdExt := EdExt.add b2 b3
private def b7 : EdExt := EdExt.scalarMul ⟨7, 0, 0, 0⟩ edBasepoint

#guard EdExt.eq (EdExt.add EdExt.zero edBasepoint) edBasepoint
#guard EdExt.eq (EdExt.add edBasepoint EdExt.zero) edBasepoint
#guard EdExt.eq (EdExt.add edBasepoint (EdExt.neg edBasepoint)) EdExt.zero
#guard EdExt.eq (EdExt.add edBasepoint edBasepoint) b2
#guard EdExt.eq (EdExt.add b2 b3) (EdExt.add b3 b2)
#guard EdExt.eq b5 (EdExt.scalarMul ⟨5, 0, 0, 0⟩ edBasepoint)
#guard EdExt.eq (EdExt.scalarMul U256.zero edBasepoint) EdExt.zero
#guard EdExt.eq (EdExt.scalarMul U256.one edBasepoint) edBasepoint
#guard EdExt.eq (EdExt.scalarMul ⟨2, 0, 0, 0⟩ edBasepoint) b2
#guard EdExt.eq b7 (EdExt.add b5 b2)

#guard
  match EdExt.decode (EdExt.encode b7) with
  | some P => EdExt.eq P b7
  | none => false

/-! ## Full 253-Bit Prime-Subgroup Order Test (`[L] B = O`) -/

#guard EdExt.eq (EdExt.scalarMul edOrderL edBasepoint) EdExt.zero

/-! ## Axiom Fences -/

/--
info: 'IxMP.Curve.Ed25519.EdExt.canonical_add' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Ed25519.EdExt.canonical_add

/--
info: 'IxMP.Curve.Ed25519.EdExt.add_zero_left' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Ed25519.EdExt.add_zero_left

/--
info: 'IxMP.Curve.Ed25519.EdExt.add_neg_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Ed25519.EdExt.add_neg_self

/--
info: 'IxMP.Curve.Ed25519.EdExt.onCurve_double' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Ed25519.EdExt.onCurve_double

/--
info: 'IxMP.Curve.Ed25519.EdExt.powP58_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Curve.Ed25519.EdExt.powP58_spec

end IxCCTests.IxMP.Ed25519Tests
