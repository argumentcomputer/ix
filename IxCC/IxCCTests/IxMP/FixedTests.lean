import IxMP.Fixed.Proof
import IxCCTests.GuardRunner

/-!
# Edge-case KATs and axiom fences for `IxMP.Fixed` (`IxCCTests.IxMP.FixedTests`)

Compile-time `#guard` tests exercising word-level constant-time primitives, `U128`/`U256`/`U384`/
`U512` limb operations, widening multiplication, 256-bit Montgomery CIOS round-trips, and 256-bit
Barrett reduction across boundary values (`0`, `1`, `2^64-1`, `2^128-1`, `2^192`, `2^256-1`,
`2^512-1`), followed by `#guard_msgs in #print axioms` fences for all core theorems.
-/

set_option autoImplicit false

set_option compiler.extract_closed false

namespace IxCCTests.IxMP.FixedTests

open IxMP.Fixed

/-! ## Word-level constant-time primitives -/

private def _guard_1 (_ : Unit) : Bool :=
  ctMask false == 0
private def _guard_2 (_ : Unit) : Bool :=
  ctMask true == 0xFFFFFFFFFFFFFFFF
private def _guard_3 (_ : Unit) : Bool :=
  ctMaskBit 0 == 0
private def _guard_4 (_ : Unit) : Bool :=
  ctMaskBit 1 == 0xFFFFFFFFFFFFFFFF
private def _guard_5 (_ : Unit) : Bool :=
  ctMaskBit 2 == 0
private def _guard_6 (_ : Unit) : Bool :=
  ctMaskBit 3 == 0xFFFFFFFFFFFFFFFF

private def _guard_7 (_ : Unit) : Bool :=
  ctSelectU64 (ctMask true) 0x123456789ABCDEF0 0xFEDCBA9876543210 == 0x123456789ABCDEF0
private def _guard_8 (_ : Unit) : Bool :=
  ctSelectU64 (ctMask false) 0x123456789ABCDEF0 0xFEDCBA9876543210 == 0xFEDCBA9876543210
private def _guard_9 (_ : Unit) : Bool :=
  ctSwapU64 (ctMask true) 0 0xFFFFFFFFFFFFFFFF == (0xFFFFFFFFFFFFFFFF, 0)
private def _guard_10 (_ : Unit) : Bool :=
  ctSwapU64 (ctMask false) 0 0xFFFFFFFFFFFFFFFF == (0, 0xFFFFFFFFFFFFFFFF)

private def wordEdges : List UInt64 :=
  [0, 1, 2, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF, 0x100000000,
   0x7FFFFFFFFFFFFFFF, 0x8000000000000000, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF]

private def _guard_11 (_ : Unit) : Bool :=
  wordEdges.all fun a => wordEdges.all fun b =>
    (ctEqU64 a b == ctMask (a == b)) &&
    (ctLtU64 a b == ctMask (a.toNat < b.toNat)) &&
    (ctSelectU64 (ctMask true) a b == a) &&
    (ctSelectU64 (ctMask false) a b == b) &&
    (ctSwapU64 (ctMask true) a b == (b, a)) &&
    (ctSwapU64 (ctMask false) a b == (a, b))

private def _guard_12 (_ : Unit) : Bool :=
  wordEdges.all fun a => wordEdges.all fun b =>
    ([0, 1] : List UInt64).all fun c =>
      let (s, co) := adcU64 a b c
      let (d, bo) := sbbU64 a b c
      (s.toNat + co.toNat * 2 ^ 64 == a.toNat + b.toNat + c.toNat) &&
      (d.toNat + b.toNat + c.toNat == a.toNat + bo.toNat * 2 ^ 64)

private def _guard_13 (_ : Unit) : Bool :=
  wordEdges.all fun a => wordEdges.all fun b =>
    let (lo, hi) := macU64 0xFFFFFFFFFFFFFFFF a b 0xFFFFFFFFFFFFFFFF
    lo.toNat + hi.toNat * 2 ^ 64 == 0xFFFFFFFFFFFFFFFF + a.toNat * b.toNat + 0xFFFFFFFFFFFFFFFF

/-! ## `U128` edge cases and widening multiplication -/

private def u128Edges : List U128 :=
  [U128.zero, U128.one, U128.ofNat (2 ^ 64 - 1), U128.ofNat (2 ^ 64),
   U128.ofNat (2 ^ 127 - 1), U128.ofNat (2 ^ 127), U128.maxVal,
   ⟨0x123456789ABCDEF1, 0xFEDCBA9876543210⟩]

private def _guard_14 (_ : Unit) : Bool :=
  u128Edges.all fun a => u128Edges.all fun b =>
    let (s0, c0) := U128.addWithCarry a b 0
    let (s1, c1) := U128.addWithCarry a b 1
    let (d0, b0) := U128.subWithBorrow a b 0
    let (d1, b1) := U128.subWithBorrow a b 1
    (s0.toNat + c0.toNat * 2 ^ 128 == a.toNat + b.toNat) &&
    (s1.toNat + c1.toNat * 2 ^ 128 == a.toNat + b.toNat + 1) &&
    (d0.toNat + b.toNat == a.toNat + b0.toNat * 2 ^ 128) &&
    (d1.toNat + b.toNat + 1 == a.toNat + b1.toNat * 2 ^ 128) &&
    (U128.ctEq a b == ctMask (a == b)) &&
    (U128.ctLt a b == ctMask (a.toNat < b.toNat)) &&
    ((U128.mul a b).toNat == a.toNat * b.toNat)

private def _guard_15 (_ : Unit) : Bool :=
  U128.ctSelect (ctMask true) U128.one U128.maxVal == U128.one
private def _guard_16 (_ : Unit) : Bool :=
  U128.ctSelect (ctMask false) U128.one U128.maxVal == U128.maxVal
private def _guard_17 (_ : Unit) : Bool :=
  U128.ctSwap (ctMask true) U128.one U128.maxVal == (U128.maxVal, U128.one)
private def _guard_18 (_ : Unit) : Bool :=
  U128.ctSwap (ctMask false) U128.one U128.maxVal == (U128.one, U128.maxVal)

private def u128Mod : U128 := U128.ofNat (2 ^ 128 - 159)

private def _guard_19 (_ : Unit) : Bool :=
  u128Edges.all fun a => u128Edges.all fun b =>
    let a' := U128.ofNat (a.toNat % u128Mod.toNat)
    let b' := U128.ofNat (b.toNat % u128Mod.toNat)
    ((U128.addMod a' b' u128Mod).toNat == (a'.toNat + b'.toNat) % u128Mod.toNat) &&
    ((U128.subMod a' b' u128Mod).toNat ==
      if b'.toNat ≤ a'.toNat then a'.toNat - b'.toNat else a'.toNat + u128Mod.toNat - b'.toNat)

/-! ## `U256` edge cases, modular arithmetic, and widening multiplication -/

private def u256Edges : List U256 :=
  [U256.zero,
   U256.one,
   U256.ofNat (2 ^ 64 - 1),
   U256.ofNat (2 ^ 64),
   U256.ofNat (2 ^ 128 - 1),
   U256.ofNat (2 ^ 192 - 1),
   U256.ofNat (2 ^ 192),
   U256.ofNat (2 ^ 255 - 19),
   U256.maxVal,
   ⟨0x0123456789ABCDEF, 0xFEDCBA9876543210, 0xAAAAAAAAAAAAAAAA, 0x5555555555555555⟩]

private def _guard_20 (_ : Unit) : Bool :=
  u256Edges.all fun a => u256Edges.all fun b =>
    let (s0, c0) := U256.addWithCarry a b 0
    let (s1, c1) := U256.addWithCarry a b 1
    let (d0, b0) := U256.subWithBorrow a b 0
    let (d1, b1) := U256.subWithBorrow a b 1
    (s0.toNat + c0.toNat * 2 ^ 256 == a.toNat + b.toNat) &&
    (s1.toNat + c1.toNat * 2 ^ 256 == a.toNat + b.toNat + 1) &&
    (d0.toNat + b.toNat == a.toNat + b0.toNat * 2 ^ 256) &&
    (d1.toNat + b.toNat + 1 == a.toNat + b1.toNat * 2 ^ 256) &&
    (U256.ctEq a b == ctMask (a == b)) &&
    (U256.ctLt a b == ctMask (a.toNat < b.toNat)) &&
    ((U256.mul a b).toNat == a.toNat * b.toNat)

private def _guard_21 (_ : Unit) : Bool :=
  U256.ctSelect (ctMask true) U256.one U256.maxVal == U256.one
private def _guard_22 (_ : Unit) : Bool :=
  U256.ctSelect (ctMask false) U256.one U256.maxVal == U256.maxVal
private def _guard_23 (_ : Unit) : Bool :=
  U256.ctSwap (ctMask true) U256.one U256.maxVal == (U256.maxVal, U256.one)
private def _guard_24 (_ : Unit) : Bool :=
  U256.ctSwap (ctMask false) U256.one U256.maxVal == (U256.one, U256.maxVal)

/-! ## `U384` and `U512` edge cases -/

private def u384A : U384 := U384.ofNat (2 ^ 384 - 1)
private def u384B : U384 := U384.ofNat (2 ^ 256 + 2 ^ 64 + 1)
private def u384M : U384 := U384.ofNat (2 ^ 384 - 317)

private def _guard_25 (_ : Unit) : Bool :=
  (U384.addWithCarry u384A U384.one 0) == (U384.zero, 1)
private def _guard_26 (_ : Unit) : Bool :=
  (U384.subWithBorrow U384.zero U384.one 0) == (u384A, 1)
private def _guard_27 (_ : Unit) : Bool :=
  U384.ctEq u384A u384A == ctMask true
private def _guard_28 (_ : Unit) : Bool :=
  U384.ctEq u384A u384B == ctMask false
private def _guard_29 (_ : Unit) : Bool :=
  U384.ctLt u384B u384A == ctMask true
private def _guard_30 (_ : Unit) : Bool :=
  U384.ctLt u384A u384B == ctMask false
private def _guard_31 (_ : Unit) : Bool :=
  (U384.addMod (U384.ofNat (u384M.toNat - 1)) (U384.ofNat (u384M.toNat - 2)) u384M).toNat ==
    u384M.toNat - 3
private def _guard_32 (_ : Unit) : Bool :=
  (U384.subMod U384.one (U384.ofNat 5) u384M).toNat == u384M.toNat - 4

private def u512A : U512 := U512.maxVal
private def u512B : U512 := U512.ofNat (2 ^ 320 + 2 ^ 192 + 7)
private def u512M : U512 := U512.ofNat (2 ^ 512 - 569)

private def _guard_33 (_ : Unit) : Bool :=
  (U512.addWithCarry u512A U512.one 0) == (U512.zero, 1)
private def _guard_34 (_ : Unit) : Bool :=
  (U512.subWithBorrow U512.zero U512.one 0) == (u512A, 1)
private def _guard_35 (_ : Unit) : Bool :=
  U512.ctEq u512A u512A == ctMask true
private def _guard_36 (_ : Unit) : Bool :=
  U512.ctEq u512A u512B == ctMask false
private def _guard_37 (_ : Unit) : Bool :=
  U512.ctLt u512B u512A == ctMask true
private def _guard_38 (_ : Unit) : Bool :=
  U512.ctLt u512A u512B == ctMask false
private def _guard_39 (_ : Unit) : Bool :=
  (U512.addMod (U512.ofNat (u512M.toNat - 1)) (U512.ofNat (u512M.toNat - 1)) u512M).toNat ==
    u512M.toNat - 2
private def _guard_40 (_ : Unit) : Bool :=
  (U512.subMod U512.zero U512.one u512M).toNat == u512M.toNat - 1

/-! ## Constant-time 256-bit Montgomery KATs -/

/-- Collection of odd 256-bit moduli spanning 193-bit through 256-bit ranges. -/
private def oddModuli256 : List U256 :=
  [U256.ofNat (2 ^ 256 - 2 ^ 32 - 977),
   U256.ofNat (2 ^ 255 - 19),
   U256.ofNat (2 ^ 256 - 189),
   U256.ofNat (2 ^ 192 + 1),
   U256.maxVal]

private def _guard_41 (_ : Unit) : Bool :=
  oddModuli256.all fun m =>
    let n0 := montN0 m.l0
    (m.l0.toNat * n0.toNat + 1) % 2 ^ 64 == 0

private def _guard_42 (_ : Unit) : Bool :=
  oddModuli256.all fun m =>
    let n0 := montN0 m.l0
    let r2 := U256.ofNat (2 ^ 512 % m.toNat)
    let samples : List U256 :=
      [U256.zero, U256.one, U256.ofNat (m.toNat - 1), U256.ofNat (m.toNat - 2),
       U256.ofNat ((2 ^ 128 + 123456789) % m.toNat),
       U256.ofNat ((2 ^ 254 + 0xDEADBEEFCAFEBABE) % m.toNat)]
    samples.all fun a => samples.all fun b =>
      let addOk := (U256.addMod a b m).toNat == (a.toNat + b.toNat) % m.toNat
      let subOk := (U256.subMod a b m).toNat ==
        if b.toNat ≤ a.toNat then a.toNat - b.toNat else a.toNat + m.toNat - b.toNat
      let ma := toMont256 a r2 m n0
      let mb := toMont256 b r2 m n0
      let mp := montMul256 ma mb m n0
      let prod := fromMont256 mp m n0
      let montOk := prod.toNat == (a.toNat * b.toNat) % m.toNat
      let ciosAgree := montMul256 a b m n0 == montReduce256 (U256.mul a b) m n0
      addOk && subOk && montOk && ciosAgree

/-! ## Constant-time 256-bit Barrett reduction KATs -/

private def barrettModuli256 : List U256 :=
  [U256.ofNat (2 ^ 192),
   U256.ofNat (2 ^ 192 + 1),
   U256.ofNat (2 ^ 255 - 19),
   U256.ofNat (2 ^ 256 - 2 ^ 32 - 977),
   U256.maxVal]

private def _guard_43 (_ : Unit) : Bool :=
  barrettModuli256.all fun m =>
    let mu := barrettMu256 m
    let inputs : List U512 :=
      [U512.zero,
       U512.one,
       U512.ofNat (m.toNat - 1),
       U512.ofNat m.toNat,
       U512.ofNat (m.toNat + 1),
       U512.ofNat (2 * m.toNat - 1),
       U512.ofNat (2 * m.toNat),
       U512.ofNat (3 * m.toNat - 1),
       U512.ofNat (m.toNat * m.toNat - 1),
       U256.mul U256.maxVal U256.maxVal,
       U512.maxVal]
    inputs.all fun x =>
      (barrettReduce256 x m mu).toNat == x.toNat % m.toNat

/-! ## Axiom fences (standard axioms only, zero sorry/custom axioms) -/

/-- info: 'IxMP.Fixed.ctSelect_true' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.ctSelect_true

/-- info: 'IxMP.Fixed.ctSelect_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.ctSelect_false

/-- info: 'IxMP.Fixed.ctSwap_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.ctSwap_spec

/-- info: 'IxMP.Fixed.ctEq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.ctEq_iff

/-- info: 'IxMP.Fixed.ctLt_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms IxMP.Fixed.ctLt_iff

/-- info: 'IxMP.Fixed.U128.toNat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.U128.toNat_mul

/-- info: 'IxMP.Fixed.U256.toNat_addMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.U256.toNat_addMod

/-- info: 'IxMP.Fixed.U256.toNat_subMod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.U256.toNat_subMod

/-- info: 'IxMP.Fixed.U256.toNat_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.U256.toNat_mul

/-- info: 'IxMP.Fixed.montN0_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.montN0_spec

/-- info: 'IxMP.Fixed.montReduce256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.montReduce256_spec

/-- info: 'IxMP.Fixed.montMul256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.montMul256_spec

/-- info: 'IxMP.Fixed.montRoundTrip_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.montRoundTrip_spec

/-- info: 'IxMP.Fixed.barrettMu256_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.barrettMu256_toNat

/-- info: 'IxMP.Fixed.barrettReduce256_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxMP.Fixed.barrettReduce256_spec


/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "IxMP.FixedTests"
  r.check "L20" (_guard_1 ())
  r.check "L21" (_guard_2 ())
  r.check "L22" (_guard_3 ())
  r.check "L23" (_guard_4 ())
  r.check "L24" (_guard_5 ())
  r.check "L25" (_guard_6 ())
  r.check "L27" (_guard_7 ())
  r.check "L28" (_guard_8 ())
  r.check "L29" (_guard_9 ())
  r.check "L30" (_guard_10 ())
  r.check "L36" (_guard_11 ())
  r.check "L44" (_guard_12 ())
  r.check "L51" (_guard_13 ())
  r.check "L62" (_guard_14 ())
  r.check "L75" (_guard_15 ())
  r.check "L76" (_guard_16 ())
  r.check "L77" (_guard_17 ())
  r.check "L78" (_guard_18 ())
  r.check "L82" (_guard_19 ())
  r.check "L103" (_guard_20 ())
  r.check "L116" (_guard_21 ())
  r.check "L117" (_guard_22 ())
  r.check "L118" (_guard_23 ())
  r.check "L119" (_guard_24 ())
  r.check "L127" (_guard_25 ())
  r.check "L128" (_guard_26 ())
  r.check "L129" (_guard_27 ())
  r.check "L130" (_guard_28 ())
  r.check "L131" (_guard_29 ())
  r.check "L132" (_guard_30 ())
  r.check "L133" (_guard_31 ())
  r.check "L135" (_guard_32 ())
  r.check "L141" (_guard_33 ())
  r.check "L142" (_guard_34 ())
  r.check "L143" (_guard_35 ())
  r.check "L144" (_guard_36 ())
  r.check "L145" (_guard_37 ())
  r.check "L146" (_guard_38 ())
  r.check "L147" (_guard_39 ())
  r.check "L149" (_guard_40 ())
  r.check "L161" (_guard_41 ())
  r.check "L165" (_guard_42 ())
  r.check "L193" (_guard_43 ())
  r.finish

end IxCCTests.IxMP.FixedTests
