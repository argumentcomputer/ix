import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Sqr
import IxMP.Mpn.Proof.Div
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.MulFast

/-! # Fast IxMP Kernels Axiom Fences & Lean-Oracle Regression Tests

Verifies:
1. Strictly standard axioms (`[propext, Quot.sound]` / `[propext, Classical.choice, Quot.sound]`)
   across all proof-indexed work-buffer kernels (`Work.lean`, `Sqr.lean`), branchless bitmask
   `divRem1NFast` (`Div.lean`), single-pass shared-operand `Natural.add` (`Add.lean`), and
   direct-`ByteArray` `toDecimal` (`Decimal.lean`).
2. Zero mismatches against Lean's `Nat` arithmetic and `Nat.repr` oracle across small, boundary,
   carry-chain, multi-limb, zero-chunk, and D&C (`> decTopBase`) inputs. -/

set_option autoImplicit false

open IxMP IxMP.Mpn IxMP.Natural IxMP.Spec

namespace IxCCTests.IxMP.FastKernelsTests

/-! ## Axiom fences -/

/-- info: 'IxMP.Mpn.addW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addW_eq_loop

/-- info: 'IxMP.Mpn.subW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subW_eq_loop

/-- info: 'IxMP.Mpn.addInW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addInW_eq_loop

/-- info: 'IxMP.Mpn.subInW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subInW_eq_loop

/-- info: 'IxMP.Mpn.mulRowW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mulRowW_eq_loop

/-- info: 'IxMP.Mpn.addMulRowW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMulRowW_eq_loop

/-- info: 'IxMP.Mpn.addMul2RowW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addMul2RowW_eq_loop

/-- info: 'IxMP.Mpn.addDiagW_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addDiagW_eq_loop

/-- info: 'IxMP.Mpn.divRem1NFast_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1NFast_eq_loop

/-- info: 'IxMP.Mpn.divRem1N_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1N_eq_loop

/-- info: 'IxMP.Mpn.divRem1NLoop_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1NLoop_step

/-- info: 'IxMP.Mpn.divRem1NFast_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1NFast_post

/-- info: 'IxMP.Mpn.divRem1N_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.divRem1N_spec

/-- info: 'IxMP.Natural.addLimbs_eq_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.addLimbs_eq_push

/-- info: 'IxMP.Natural.natOfLimbs_addLimbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.natOfLimbs_addLimbs

/-- info: 'IxMP.Natural.toNat_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_add

/-- info: 'IxMP.Natural.toDecimalBytes_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimalBytes_valid

/-- info: 'IxMP.Natural.toDecimalBytes_eq_utf8Encode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimalBytes_eq_utf8Encode

/-- info: 'IxMP.Natural.toDecimal_eq_repr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toDecimal_eq_repr

/-! ## Helpers for Lean `Nat` oracle verification -/

private def ofNat (n : Nat) : Natural := Natural.ofNat n

private def checkDec (n : Nat) : Bool :=
  Natural.toDecimal (ofNat n) == Nat.repr n

private def checkAdd (a b : Nat) : Bool :=
  (Natural.add (ofNat a) (ofNat b)).toNat == a + b

private def checkMul (a b : Nat) : Bool :=
  (Natural.mulFast (ofNat a) (ofNat b)).toNat == a * b

private def checkSqr (a : Nat) : Bool :=
  (Natural.sqrFast (ofNat a)).toNat == a * a

private def checkDivRem1 (n : Nat) (d : UInt64) : Bool :=
  let x := ofNat n
  let buf := x.limbs.push 0
  let res := Mpn.divRem1N buf x.limbs.size d
  let q := natOfWindow res 0 x.limbs.size
  let r := (limbAt res (buf.size - 1)).toNat
  q == n / d.toNat && r == n % d.toNat

/-! ## Direct-`ByteArray` `toDecimal` oracle checks (`Nat.repr`) -/

#guard [0, 1, 7, 9, 10, 11, 99, 100, 999, 1000,
        999999999, 1000000000, 1000000001,
        10 ^ 18 - 1, 10 ^ 18, 10 ^ 19 - 1, 10 ^ 19, 10 ^ 19 + 1,
        2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1,
        10 ^ 38 - 1, 10 ^ 38, 10 ^ 38 + 1,
        2 ^ 128 - 1, 2 ^ 128, 2 ^ 256 - 1, 2 ^ 512 + 123456789,
        10 ^ 100 + 7, 10 ^ 250 + 10 ^ 19 + 42,
        2 ^ 1152 - 1, 2 ^ 1280 + 1, 3 ^ 700, 10 ^ 400 + 9999999999999999999,
        2 ^ 2048 - 1, 2 ^ 2560 + 7, 2 ^ 2560 + 10 ^ 100 + 1, 10 ^ 600 + 1].all checkDec

/-! ## Branchless `divRem1NFast` / `divRem1N` oracle checks -/

private def normDivs : List UInt64 :=
  [0x8000000000000000, 10000000000000000000, 0xABCDEF0123456789,
   0xFFFFFFFFFFFFFFFF, 0x8000000000000001, 0xFEDCBA9876543210]

#guard normDivs.all fun d =>
  [0, 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 - 1, 2 ^ 192 + 7,
   2 ^ 512 - 1, 3 ^ 300, 2 ^ 1024 - 1].all fun n => checkDivRem1 n d

/-! ## Work-buffer `*Fast` kernels (`mulFast`, `sqrFast`, Karatsuba, Toom-3, `addDiagW`) oracle checks -/

#guard
  let vals := [0, 1, 2 ^ 64 - 1, 2 ^ 128 - 1, 2 ^ 512 - 1, 3 ^ 250, 2 ^ 1024 - 1,
               2 ^ 1536 + 2 ^ 512 + 1, 2 ^ 2560 - 1]
  vals.all fun a =>
    checkSqr a && vals.all fun b => checkMul a b && checkAdd a b

/-! ## Direct `*Fast` vs `*Loop` equality spot checks -/

private def sampleWork : Array UInt64 :=
  #[0xFFFFFFFFFFFFFFFF, 0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x0000000000000001,
    0x8000000000000000, 0x7FFFFFFFFFFFFFFF, 0x0123456789ABCDEF, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

#guard Mpn.addW sampleWork 8 0 4 4 1 == Mpn.addWLoop sampleWork 8 0 4 4 1
#guard Mpn.subW sampleWork 8 0 4 4 1 == Mpn.subWLoop sampleWork 8 0 4 4 1
#guard Mpn.addInW sampleWork 8 0 4 14 1 == Mpn.addInWLoop sampleWork 8 0 4 14 1
#guard Mpn.subInW sampleWork 8 0 4 14 1 == Mpn.subInWLoop sampleWork 8 0 4 14 1
#guard Mpn.mulRowW sampleWork 8 0 4 0x9E3779B97F4A7C15 7 ==
       Mpn.mulRowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 7
#guard Mpn.addMulRowW sampleWork 8 0 4 0x9E3779B97F4A7C15 7 ==
       Mpn.addMulRowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 7
#guard Mpn.addMul2RowW sampleWork 8 0 4 0x9E3779B97F4A7C15 0xBF58476D1CE4E5B9 3 5 ==
       Mpn.addMul2RowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 0xBF58476D1CE4E5B9 3 5
#guard Mpn.addDiagW sampleWork 8 0 4 1 == Mpn.addDiagWLoop sampleWork 8 0 4 1

/-! ## Shared-operand single-pass `Natural.add` spot checks -/

#guard
  let x := ofNat (2 ^ 512 - 1)
  let y := ofNat (2 ^ 256 - 1)
  (Natural.add x x).toNat == 2 * (2 ^ 512 - 1) &&
  (Natural.add x y).toNat == (2 ^ 512 - 1) + (2 ^ 256 - 1) &&
  (Natural.add y x).toNat == (2 ^ 512 - 1) + (2 ^ 256 - 1) &&
  (Natural.add x (ofNat 1)).toNat == 2 ^ 512

end IxCCTests.IxMP.FastKernelsTests
