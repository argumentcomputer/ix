import IxMP.Mpn.Proof.Work
import IxMP.Mpn.Proof.Sqr
import IxMP.Mpn.Proof.Div
import IxMP.Mpn.Proof.DivRow
import IxMP.Mpn.Proof.Shift
import IxMP.Mpn.Proof.Barrett
import IxMP.Mpn.Proof.Push
import IxMP.Mpn.Proof.Row
import IxMP.Mpn.Proof.NttFast
import IxMP.Nat.Proof.Add
import IxMP.Nat.Proof.Sub
import IxMP.Nat.Proof.Mul
import IxMP.Nat.Proof.Decimal
import IxMP.Nat.Proof.MulFast
import IxCC.Nat.Proof.Entry
import IxCC.Rt.Rc.Array.Proof.OpsCopy
import IxCCTests.GuardRunner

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

set_option compiler.extract_closed false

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

/-- info: 'IxMP.Mpn.toNat_divTopFast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_divTopFast

/-- info: 'IxMP.Mpn.toNat_barrettDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_barrettDiv

/-- info: 'IxMP.Mpn.barrett2DivModNorm_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.barrett2DivModNorm_ok

/-- info: 'IxMP.Mpn.toNat_barrett2DivNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.toNat_barrett2DivNorm

/-- info: 'IxMP.Mpn.subMulRow_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subMulRow_eq_loop

/-- info: 'IxMP.Mpn.lshiftPush_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.lshiftPush_eq_loop

/-- info: 'IxMP.Mpn.rshiftPush_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.rshiftPush_eq_loop

/-- info: 'IxMP.Natural.appendFrom_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.appendFrom_eq_loop

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttMulFwdHiConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx_spec

/-- info: 'IxMP.Mpn.mul1PushFast4_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.mul1PushFast4_eq_loop

/-- info: 'IxMP.Mpn.addPushFast4_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.addPushFast4_eq_loop

/-- info: 'IxMP.Mpn.subPushFast4_eq_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Mpn.subPushFast4_eq_loop

/-- info: 'IxMP.Natural.toNat_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxMP.Natural.toNat_sub

/-- info: 'IxCC.NatEntry.div_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.NatEntry.div_eq

/-- info: 'IxCC.Rt.Rc.Array.copy_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Rt.Rc.Array.copy_returns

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

private def _guard_1 (_ : Unit) : Bool :=
  [0, 1, 7, 9, 10, 11, 99, 100, 999, 1000,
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

private def _guard_2 (_ : Unit) : Bool :=
  normDivs.all fun d =>
    [0, 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 - 1, 2 ^ 192 + 7,
     2 ^ 512 - 1, 3 ^ 300, 2 ^ 1024 - 1].all fun n => checkDivRem1 n d

/-! ## Work-buffer `*Fast` kernels (`mulFast`, `sqrFast`, Karatsuba, Toom-3, `addDiagW`) oracle checks -/

private def _guard_3 (_ : Unit) : Bool :=
  let vals := [0, 1, 2 ^ 64 - 1, 2 ^ 128 - 1, 2 ^ 512 - 1, 3 ^ 250, 2 ^ 1024 - 1,
               2 ^ 1536 + 2 ^ 512 + 1, 2 ^ 2560 - 1]
  vals.all fun a =>
    checkSqr a && vals.all fun b => checkMul a b && checkAdd a b

/-! ## Direct `*Fast` vs `*Loop` equality spot checks -/

private def sampleWork : Array UInt64 :=
  #[0xFFFFFFFFFFFFFFFF, 0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x0000000000000001,
    0x8000000000000000, 0x7FFFFFFFFFFFFFFF, 0x0123456789ABCDEF, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0]

private def _guard_4 (_ : Unit) : Bool :=
  Mpn.addW sampleWork 8 0 4 4 1 == Mpn.addWLoop sampleWork 8 0 4 4 1
private def _guard_5 (_ : Unit) : Bool :=
  Mpn.subW sampleWork 8 0 4 4 1 == Mpn.subWLoop sampleWork 8 0 4 4 1
private def _guard_6 (_ : Unit) : Bool :=
  Mpn.addInW sampleWork 8 0 4 14 1 == Mpn.addInWLoop sampleWork 8 0 4 14 1
private def _guard_7 (_ : Unit) : Bool :=
  Mpn.subInW sampleWork 8 0 4 14 1 == Mpn.subInWLoop sampleWork 8 0 4 14 1
private def _guard_8 (_ : Unit) : Bool :=
  Mpn.mulRowW sampleWork 8 0 4 0x9E3779B97F4A7C15 7 ==
         Mpn.mulRowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 7
private def _guard_9 (_ : Unit) : Bool :=
  Mpn.addMulRowW sampleWork 8 0 4 0x9E3779B97F4A7C15 7 ==
         Mpn.addMulRowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 7
private def _guard_10 (_ : Unit) : Bool :=
  Mpn.addMul2RowW sampleWork 8 0 4 0x9E3779B97F4A7C15 0xBF58476D1CE4E5B9 3 5 ==
         Mpn.addMul2RowWLoop sampleWork 8 0 4 0x9E3779B97F4A7C15 0xBF58476D1CE4E5B9 3 5
private def _guard_11 (_ : Unit) : Bool :=
  Mpn.addDiagW sampleWork 8 0 4 1 == Mpn.addDiagWLoop sampleWork 8 0 4 1

/-! ## Shared-operand single-pass `Natural.add` spot checks -/

private def _guard_12 (_ : Unit) : Bool :=
  let x := ofNat (2 ^ 512 - 1)
  let y := ofNat (2 ^ 256 - 1)
  (Natural.add x x).toNat == 2 * (2 ^ 512 - 1) &&
  (Natural.add x y).toNat == (2 ^ 512 - 1) + (2 ^ 256 - 1) &&
  (Natural.add y x).toNat == (2 ^ 512 - 1) + (2 ^ 256 - 1) &&
  (Natural.add x (ofNat 1)).toNat == 2 ^ 512

/-! ## `barrettDiv`, `divTopFast`, `mul1PushFast4`, `addPushFast4`, `subPushFast4` oracle checks -/

private def checkBarrettDiv (a b : Nat) : Bool :=
  (Mpn.barrettDiv (ofNat a) (ofNat b)).toNat == a / b

private def checkSub (a b : Nat) : Bool :=
  (Natural.sub (ofNat a) (ofNat b)).toNat == a - b

private def checkMul1 (a : Nat) (m : UInt64) : Bool :=
  let x := ofNat a
  natOfLimbs (Mpn.mul1Push x.limbs m).toList == a * m.toNat

private def _guard_13 (_ : Unit) : Bool :=
  let xs := [0, 1, 2 ^ 64 - 1, 2 ^ 128 - 1, 2 ^ 192 + 7, 2 ^ 256 - 1,
             2 ^ 320 + 17, 2 ^ 512 - 1, 3 ^ 250, 2 ^ 768 - 1, 2 ^ 1024 + 99]
  let ys := [0, 1, 2, 10, 2 ^ 64 - 1, 2 ^ 64 + 1, 2 ^ 128 - 1, 2 ^ 192 + 3,
             2 ^ 256 - 1, 2 ^ 384 + 13, 2 ^ 512 - 1, 3 ^ 200]
  xs.all fun a =>
    ys.all fun b =>
      checkBarrettDiv a b && checkSub a b && checkAdd a b

-- `divTopFast` boundary cases: same-size and +1-limb quotient across 0..10 and near-2^64 top limbs
private def _guard_14 (_ : Unit) : Bool :=
  let pairs : List (Nat × Nat) :=
    [ (2 ^ 128 + 5, 2 ^ 128 + 3),
      (10 * (2 ^ 256 + 17) + 9, 2 ^ 256 + 17),
      (9 * (2 ^ 320 - 1) + 7, 2 ^ 320 - 1),
      ((2 ^ 64 - 1) * (2 ^ 512 + 12345) + 2 ^ 511, 2 ^ 512 + 12345),
      (2 ^ 576 - 1, 2 ^ 512 + 1),
      (2 ^ 512 + 2 ^ 448, 2 ^ 512 + 2 ^ 448 + 1) ]
  pairs.all fun (a, b) => checkBarrettDiv a b

/-! ## `UInt32`-indexed fast NTT (`NttFast`, certified `mulmod_bnm1` & half-slice Garner),
`barrett2DivNorm`/`barrett2DivModNorm`, `UInt32` schoolbook `Work`/`Row`, `subMulRow`,
`lshiftPush`/`rshiftPush`, and `appendFrom` oracle checks -/

private def mkTestLimbsAux (n : Nat) (x : UInt64) (acc : Array UInt64) : Array UInt64 :=
  match n with
  | 0 => acc
  | n' + 1 =>
    let x' := x * 6364136223846793005 + 1442695040888963407
    let v := if n' == 0 then x' ||| ((1 : UInt64) <<< 63) else x'
    mkTestLimbsAux n' x' (acc.push v)

private def mkTestLimbs (n : Nat) (seed : UInt64) : Array UInt64 :=
  mkTestLimbsAux n seed (Array.emptyWithCapacity n)

private def checkNttFastSize (sz : Nat) : Bool :=
  let a := mkTestLimbs sz (12345 + sz.toUInt64)
  let b := mkTestLimbs sz (67890 + sz.toUInt64)
  let ea := natOfLimbs a.toList
  let eb := natOfLimbs b.toList
  let p := Mpn.NttFast.nttFastMulLimbs a b
  let s := Mpn.NttFast.nttFastSqrLimbs a
  let k := Mpn.NttFast.nextLog2 (a.size + b.size)
  let ctx := Mpn.NttFast.makeNttCtx k
  let fa := Mpn.NttFast.nttFwdWithCtx ctx a
  let fb := Mpn.NttFast.nttFwdWithCtx ctx b
  let pc := Mpn.NttFast.nttMulFwdWithCtx ctx fa fb
  let pi := Mpn.NttFast.nttMulFwdConsumeWithCtx ctx fa fb
  natOfLimbs p.toList == ea * eb &&
  natOfLimbs s.toList == ea * ea &&
  natOfLimbs pc.toList == ea * eb &&
  natOfLimbs pi.toList == ea * eb

private def checkNttFastHi (sz start : Nat) : Bool :=
  let a := mkTestLimbs sz (12345 + sz.toUInt64)
  let b := mkTestLimbs sz (67890 + sz.toUInt64)
  let prod := natOfLimbs a.toList * natOfLimbs b.toList
  let k := Mpn.NttFast.nextLog2 (a.size + b.size)
  let ctx := Mpn.NttFast.makeNttCtx k
  let fa := Mpn.NttFast.nttFwdWithCtx ctx a
  let fb := Mpn.NttFast.nttFwdWithCtx ctx b
  let hi := Mpn.NttFast.nttMulFwdHiConsumeWithCtx ctx fa fb start
  let bS := (2 ^ 64) ^ start
  let bS2 := (2 ^ 64) ^ (start + 2)
  let v := natOfLimbs hi.toList * bS
  hi.size == a.size + b.size - start && v <= prod && prod < v + bS2

private def checkCyclicModBnm1 (k : Nat) : Bool :=
  let n := Mpn.NttFast.pow2Nat k
  let a := mkTestLimbs n (13579 + k.toUInt64)
  let b := mkTestLimbs n (24680 + k.toUInt64)
  let ctx := Mpn.NttFast.makeNttCtx k
  let fa := Mpn.NttFast.nttFwdWithCtx ctx a
  let fb := Mpn.NttFast.nttFwdWithCtx ctx b
  let g := Mpn.NttFast.nttCyclicModBnm1ConsumeWithCtx ctx fa fb
  let M := (2 ^ 64) ^ n - 1
  g.out.size == n &&
  (natOfLimbs g.out.toList + g.cy0.toNat + g.cy1.toNat * 2 ^ 64) % M ==
    (natOfLimbs a.toList * natOfLimbs b.toList) % M

private def checkBarrett2Norm (n : Nat) : Bool :=
  let y := Natural.ofLimbs (mkTestLimbs n (4242 + n.toUInt64))
  let x := Natural.ofLimbs (mkTestLimbs (2 * n + 1) (7777 + n.toUInt64))
  let q := Mpn.barrett2DivNorm x y
  let qr := Mpn.barrett2DivModNorm x y
  q.toNat == x.toNat / y.toNat &&
  qr.q.toNat == x.toNat / y.toNat &&
  qr.r.toNat == x.toNat % y.toNat

-- Combined check (migrated to `tests-guards`): `mul1Push` (0..11 limbs), `NttFast` (k = 1..7,
-- high-slice, `mulmod_bnm1`), `barrett2DivNorm`/`barrett2DivModNorm`, `UInt32` schoolbook
-- `Work`/`Row` (odd & even lengths), `lshiftPush`/`rshiftPush`, `subMulRow`, `appendFrom`.
private def _guard_15 (_ : Unit) : Bool :=
  let ms : List UInt64 := [0, 1, 2, 10, 0x8000000000000000, 0xFFFFFFFFFFFFFFFF]
  let vals := (List.range 12).map fun k => 2 ^ (64 * k) - 1
  let okMul1 := vals.all fun a => ms.all fun m => checkMul1 a m
  let okNtt := [1, 2, 3, 5, 9, 17, 33].all checkNttFastSize
  let okNttHi := [(4, 0), (4, 3), (8, 5), (17, 13), (33, 29)].all fun (sz, st) => checkNttFastHi sz st
  let okCyc := [1, 2, 3, 4, 5, 6].all checkCyclicModBnm1
  let okBar2 := [8, 9, 16, 17].all checkBarrett2Norm
  let aSh := mkTestLimbs 11 98765
  let eaSh := natOfLimbs aSh.toList
  let okSh := ([0, 1, 17, 63] : List UInt64).all fun s =>
    natOfLimbs (Mpn.lshiftPush aSh s).toList == eaSh * 2 ^ s.toNat &&
    natOfLimbs (Mpn.rshiftPush aSh s).toList == eaSh / 2 ^ s.toNat
  let dst := mkTestLimbs 16 11111
  let a7 := mkTestLimbs 7 22222
  let m0 : UInt64 := 0x9E3779B97F4A7C15
  let m1 : UInt64 := 0xBF58476D1CE4E5B9
  let m2 : UInt64 := 0x94D049BB133111EB
  let m3 : UInt64 := 0x517CC1B727220A95
  let okRow :=
    Mpn.subMulRow dst 2 a7 m0 == Mpn.subMulRowLoop dst 2 a7 m0 0 0 &&
    Mpn.mulRow dst a7 m0 == Mpn.mulRowLoop dst a7 m0 0 0 &&
    Mpn.addMulRow dst 2 a7 m0 == Mpn.addMulRowLoop dst 2 a7 m0 0 0 &&
    Mpn.addMul2Row dst 2 a7 m0 m1 == Mpn.addMul2RowLoop dst 2 a7 m0 m1 0 0 0 &&
    Mpn.addMul4Row dst 2 a7 m0 m1 m2 m3 == Mpn.addMul4RowLoop dst 2 a7 m0 m1 m2 m3 0 0 0 0 0 &&
    Mpn.addMul2RowW sampleWork 8 0 5 m0 m1 3 5 == Mpn.addMul2RowWLoop sampleWork 8 0 5 m0 m1 3 5 &&
    Mpn.addMul2RowW sampleWork 8 0 1 m0 m1 3 5 == Mpn.addMul2RowWLoop sampleWork 8 0 1 m0 m1 3 5
  let acc := mkTestLimbs 5 33333
  let b11 := mkTestLimbs 11 44444
  let okApp := Natural.appendFrom acc b11 2 == Natural.appendFromLoop acc b11 2
  okMul1 && okNtt && okNttHi && okCyc && okBar2 && okSh && okRow && okApp

/-- Compiled entry point for `tests-guards` (replaces elaboration-time `#guard`s). -/
def runChecks : IO (Nat × Nat) := do
  let r ← IxCCTests.GuardRunner.Runner.new "IxMP.FastKernelsTests"
  r.check "L109" (_guard_1 ())
  r.check "L125" (_guard_2 ())
  r.check "L131" (_guard_3 ())
  r.check "L144" (_guard_4 ())
  r.check "L145" (_guard_5 ())
  r.check "L146" (_guard_6 ())
  r.check "L147" (_guard_7 ())
  r.check "L148" (_guard_8 ())
  r.check "L150" (_guard_9 ())
  r.check "L152" (_guard_10 ())
  r.check "L154" (_guard_11 ())
  r.check "L158" (_guard_12 ())
  r.check "L225" (_guard_13 ())
  r.check "L235" (_guard_14 ())
  r.check "L246" (_guard_15 ())
  r.finish

end IxCCTests.IxMP.FastKernelsTests
