import IxCCAiur.Compression.KzgPairingSpec
import Ix.Cert.Compression.NativeCurveMsm

/-! # The Executable Optimal Ate Pairing as a Bilinear Map

`PairingPure.millerLoop2` evaluates the product of two Miller functions in one interleaved loop:
every iteration squares the shared accumulator once and multiplies in the doubling (and, on a
nonzero digit, addition) lines of both pairs, and the finalisation conjugates the shared
accumulator (negative seed) and multiplies in the two BN Frobenius lines of each pair.

This file proves, in the ring model `fp12ToZMod q xi0 : Fp12 → ZModFp12 q xi0`, that the joint
loop is exactly the product of two single-pair loops run on the same code path
(`millerLoop2_factor`, `millerLoop2Binary_factor`), and that the single-pair loop *is* the joint
loop with the second pair at infinity (`millerLoop1_eq_millerLoop2`). Composing with the
residue-witnessed final exponentiation soundness of `KzgPairingSpec`, an accepted
`pairingCheckAffineBN254` yields `e(P0, Q0) · e(P1, Q1) = 1` for the executable pairing
`ateExec φ P Q = (φ (millerLoop1 P Q))^((q¹² - 1)/r)` on the decoded curve points
(`pairingCheckAffineBN254_ate_product`).

Bilinearity of `ateExec` in the `G1` argument is the classical theorem that the reduced optimal
Ate pairing is bilinear; its proof goes through divisors of Miller functions and Weil
reciprocity, none of which is available in Mathlib. It is stated as the named hypothesis
`OptimalAteBilinearBN254` and used only to build the `BilinearPairing` instance
`ateBilinearPairing`; the check theorem itself does not depend on it. -/

set_option autoImplicit false

namespace IxCCAiur.Compression.PairingBilinear

open KzgWire PairingPure
open IxCCAiur.Compression.KzgPairingSpec

/-! ## 1. Single-pair Miller loop and the two-pair factorisation -/

section Factorisation

/-- Single-pair Miller-loop walk over signed digits, using the same step functions
(`doubleAndEval`, `addAndEval`) as one lane of `millerLoop2Walk`. -/
def millerLoop1Walk (p : PairingParams) (digits : BitList) (P : G1Point) (Q negQ : G2Point)
    (o : SingleMillerOut) : SingleMillerOut :=
  match digits with
  | .nil => o
  | .cons digit rest =>
    let q := p.curve.fqMod
    let d := doubleAndEval q p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P o.t (fp12Sqr q p.xi0 o.f)
    if digit == 1 then
      millerLoop1Walk p rest P Q negQ (addAndEval q p.xi0 p.isBn P Q d.t d.f)
    else if digit == 2 then
      millerLoop1Walk p rest P Q negQ (addAndEval q p.xi0 p.isBn P negQ d.t d.f)
    else
      millerLoop1Walk p rest P Q negQ d
termination_by structural digits

/-- Single-pair binary Miller-loop walk over the bits of `p.loopExp`, one lane of
`millerLoop2BinaryWalk`. -/
def millerLoop1BinaryWalk (p : PairingParams) : Nat → Nat → G1Point → G2Point →
    SingleMillerOut → SingleMillerOut
  | 0, _, _, _, o => o
  | fuel + 1, bitMask, P, Q, o =>
    let q := p.curve.fqMod
    let d := doubleAndEval q p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P o.t (fp12Sqr q p.xi0 o.f)
    if (p.loopExp / bitMask) % 2 == 1 then
      millerLoop1BinaryWalk p fuel (bitMask / 2) P Q (addAndEval q p.xi0 p.isBn P Q d.t d.f)
    else
      millerLoop1BinaryWalk p fuel (bitMask / 2) P Q d
termination_by structural fuel => fuel

/-- Single-pair finalisation: negative-seed conjugation, then (on BN curves) the two Frobenius
adjustment lines of the pair. -/
def millerLoop1Finalize (p : PairingParams) (P : G1Point) (Q : G2Point) (o : SingleMillerOut) :
    Fp12 :=
  let f1 := if p.isNegSeed == 1 then fp12Conj p.curve.fqMod o.f else o.f
  if p.isBn == 1 then
    applyBnFrobLines p.curve.fqMod p.xi0 p.twistMulByQX p.twistMulByQY f1 o.t P Q
  else f1

/-- Single-pair optimal Ate Miller loop `f_{P,Q}` on signed `digits`. -/
def millerLoop1 (p : PairingParams) (digits : BitList) (P : G1Point) (Q : G2Point) : Fp12 :=
  millerLoop1Finalize p P Q
    (millerLoop1Walk p digits P Q (g2Neg p.curve.fqMod Q)
      { f := fp12One, t := { x := Q.x, y := Q.y, z := fp2One } })

/-- Single-pair binary optimal Ate Miller loop on the bits of `p.loopExp`. -/
def millerLoop1Binary (p : PairingParams) (P : G1Point) (Q : G2Point) : Fp12 :=
  millerLoop1Finalize p P Q
    (millerLoop1BinaryWalk p (p.loopBits - 1) (p.loopTopPow2 / 2) P Q
      { f := fp12One, t := { x := Q.x, y := Q.y, z := fp2One } })

/-! ### Step factors

Each step multiplies the accumulator by a factor that does not depend on the accumulator. The
factors are named by running the step on `1`. -/

/-- Ring value of one sparse line evaluated at `P`. -/
def lineVal (q xi0 isBn : Nat) (coeff : EllCoeff) (P : G1Point) : ZModFp12 q xi0 :=
  fp12ToZMod q xi0 (evalLine q xi0 isBn fp12One coeff P)

/-- Ring value of the doubling-step factor. -/
def dblVal (q xi0 twoInv isBn qIsInf : Nat) (bTwist : Fp2) (P : G1Point) (T : G2Proj) :
    ZModFp12 q xi0 :=
  fp12ToZMod q xi0 (doubleAndEval q xi0 twoInv isBn qIsInf bTwist P T fp12One).f

/-- Next `G2` accumulator of the doubling step. -/
def dblNext (q xi0 twoInv isBn qIsInf : Nat) (bTwist : Fp2) (P : G1Point) (T : G2Proj) : G2Proj :=
  (doubleAndEval q xi0 twoInv isBn qIsInf bTwist P T fp12One).t

/-- Ring value of the addition-step factor. -/
def addVal (q xi0 isBn : Nat) (P : G1Point) (Q : G2Point) (T : G2Proj) : ZModFp12 q xi0 :=
  fp12ToZMod q xi0 (addAndEval q xi0 isBn P Q T fp12One).f

/-- Next `G2` accumulator of the addition step. -/
def addNext (q xi0 isBn : Nat) (P : G1Point) (Q : G2Point) (T : G2Proj) : G2Proj :=
  (addAndEval q xi0 isBn P Q T fp12One).t

/-- Ring value of the two BN Frobenius adjustment lines of one pair. -/
def frobVal (q xi0 : Nat) (twistQX twistQY : Fp2) (T : G2Proj) (P : G1Point) (Q : G2Point) :
    ZModFp12 q xi0 :=
  fp12ToZMod q xi0 (applyBnFrobLines q xi0 twistQX twistQY fp12One T P Q)

theorem evalLine_hom {q : Nat} (hq : 0 < q) (xi0 isBn : Nat) (f : Fp12) (coeff : EllCoeff)
    (P : G1Point) :
    fp12ToZMod q xi0 (evalLine q xi0 isBn f coeff P) =
      fp12ToZMod q xi0 f * lineVal q xi0 isBn coeff P := by
  unfold lineVal evalLine
  split_ifs
  · rw [fp12ToZMod_one, mul_one]
  · rw [fp12MulBy034_hom hq, fp12MulBy034_hom hq, fp12ToZMod_one, one_mul]
  · rw [fp12MulBy014_hom hq, fp12MulBy014_hom hq, fp12ToZMod_one, one_mul]

theorem doubleAndEval_f_hom {q : Nat} (hq : 0 < q) (xi0 twoInv isBn qIsInf : Nat) (bTwist : Fp2)
    (P : G1Point) (T : G2Proj) (f : Fp12) :
    fp12ToZMod q xi0 (doubleAndEval q xi0 twoInv isBn qIsInf bTwist P T f).f =
      fp12ToZMod q xi0 f * dblVal q xi0 twoInv isBn qIsInf bTwist P T := by
  unfold dblVal doubleAndEval
  split_ifs
  · dsimp only
    rw [evalLine_hom hq, evalLine_hom hq, fp12ToZMod_one, one_mul]
  · rw [fp12ToZMod_one, mul_one]
  · rw [fp12ToZMod_one, mul_one]

theorem doubleAndEval_t_eq (q xi0 twoInv isBn qIsInf : Nat) (bTwist : Fp2)
    (P : G1Point) (T : G2Proj) (f : Fp12) :
    (doubleAndEval q xi0 twoInv isBn qIsInf bTwist P T f).t =
      dblNext q xi0 twoInv isBn qIsInf bTwist P T := by
  unfold dblNext doubleAndEval
  split_ifs <;> rfl

theorem addAndEval_f_hom {q : Nat} (hq : 0 < q) (xi0 isBn : Nat) (P : G1Point) (Q : G2Point)
    (T : G2Proj) (f : Fp12) :
    fp12ToZMod q xi0 (addAndEval q xi0 isBn P Q T f).f =
      fp12ToZMod q xi0 f * addVal q xi0 isBn P Q T := by
  unfold addVal addAndEval
  split_ifs
  · dsimp only
    rw [evalLine_hom hq, evalLine_hom hq, fp12ToZMod_one, one_mul]
  · rw [fp12ToZMod_one, mul_one]
  · rw [fp12ToZMod_one, mul_one]

theorem addAndEval_t_eq (q xi0 isBn : Nat) (P : G1Point) (Q : G2Point) (T : G2Proj) (f : Fp12) :
    (addAndEval q xi0 isBn P Q T f).t = addNext q xi0 isBn P Q T := by
  unfold addNext addAndEval
  split_ifs <;> rfl

theorem applyBnFrobLines_hom {q : Nat} (hq : 0 < q) (xi0 : Nat) (twistQX twistQY : Fp2)
    (f : Fp12) (T : G2Proj) (P : G1Point) (Q : G2Point) :
    fp12ToZMod q xi0 (applyBnFrobLines q xi0 twistQX twistQY f T P Q) =
      fp12ToZMod q xi0 f * frobVal q xi0 twistQX twistQY T P Q := by
  unfold frobVal applyBnFrobLines
  split_ifs
  · dsimp only
    rw [evalLine_hom hq, evalLine_hom hq, evalLine_hom hq, evalLine_hom hq (f := fp12One),
      fp12ToZMod_one, one_mul, mul_assoc]
  · rw [fp12ToZMod_one, mul_one]
  · rw [fp12ToZMod_one, mul_one]

/-- Conjugation `w ↦ -w` is multiplicative on `ZModFp12`. -/
theorem zmodFp12_conj_mul {q xi0 : Nat} (a b : ZModFp12 q xi0) :
    ZModFp12.conj (a * b) = ZModFp12.conj a * ZModFp12.conj b := by
  apply ZModFp12.ext <;>
    simp only [ZModFp12.conj, ZModFp12.mul_c0, ZModFp12.mul_c1, ZModFp6.mulV_eq_mul] <;> ring

/-! ### Canonicality of the single-pair loop -/

theorem millerLoop1Walk_canonical (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P : G1Point) (Q negQ : G2Point) :
    ∀ (digits : BitList) (o : SingleMillerOut),
      fp12Canonical p.curve.fqMod o.f = true →
      fp12Canonical p.curve.fqMod (millerLoop1Walk p digits P Q negQ o).f = true
  | .nil, _, hf => hf
  | .cons digit rest, o, hf => by
    unfold millerLoop1Walk
    dsimp only
    have hd := doubleAndEval_canonical hq p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P o.t
      (fp12Sqr_canonical hq p.xi0 o.f)
    split_ifs
    · exact millerLoop1Walk_canonical p hq P Q negQ rest _ (addAndEval_canonical hq _ _ _ _ _ hd)
    · exact millerLoop1Walk_canonical p hq P Q negQ rest _ (addAndEval_canonical hq _ _ _ _ _ hd)
    · exact millerLoop1Walk_canonical p hq P Q negQ rest _ hd

theorem millerLoop1BinaryWalk_canonical (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P : G1Point) (Q : G2Point) :
    ∀ (fuel bitMask : Nat) (o : SingleMillerOut),
      fp12Canonical p.curve.fqMod o.f = true →
      fp12Canonical p.curve.fqMod (millerLoop1BinaryWalk p fuel bitMask P Q o).f = true
  | 0, _, _, hf => hf
  | fuel + 1, bitMask, o, hf => by
    unfold millerLoop1BinaryWalk
    dsimp only
    have hd := doubleAndEval_canonical hq p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P o.t
      (fp12Sqr_canonical hq p.xi0 o.f)
    split_ifs
    · exact millerLoop1BinaryWalk_canonical p hq P Q fuel _ _
        (addAndEval_canonical hq _ _ _ _ _ hd)
    · exact millerLoop1BinaryWalk_canonical p hq P Q fuel _ _ hd

theorem millerLoop1Finalize_canonical (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P : G1Point) (Q : G2Point) {o : SingleMillerOut}
    (hf : fp12Canonical p.curve.fqMod o.f = true) :
    fp12Canonical p.curve.fqMod (millerLoop1Finalize p P Q o) = true := by
  have hf1 : fp12Canonical p.curve.fqMod
      (if p.isNegSeed == 1 then fp12Conj p.curve.fqMod o.f else o.f) = true := by
    split_ifs
    · exact fp12Conj_canonical hq hf
    · exact hf
  unfold millerLoop1Finalize
  dsimp only
  by_cases hb : p.isBn = 1
  · simp only [hb, beq_self_eq_true, ↓reduceIte]
    exact applyBnFrobLines_canonical hq p.xi0 p.twistMulByQX p.twistMulByQY hf1 o.t P Q
  · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]
    exact hf1

theorem millerLoop1_canonical (p : PairingParams) (hq : 1 < p.curve.fqMod) (digits : BitList)
    (P : G1Point) (Q : G2Point) :
    fp12Canonical p.curve.fqMod (millerLoop1 p digits P Q) = true :=
  millerLoop1Finalize_canonical p (by omega) P Q
    (millerLoop1Walk_canonical p (by omega) P Q _ digits _ (fp12One_canonical hq))

theorem millerLoop1Binary_canonical (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (P : G1Point) (Q : G2Point) :
    fp12Canonical p.curve.fqMod (millerLoop1Binary p P Q) = true :=
  millerLoop1Finalize_canonical p (by omega) P Q
    (millerLoop1BinaryWalk_canonical p (by omega) P Q _ _ _ (fp12One_canonical hq))

/-! ### Lane factorisation of the joint walks -/

/-- Invariant of the joint walk against two single-pair walks: the joint accumulator is the
product of the two single accumulators and each joint `G2` lane equals its single walk. -/
theorem millerLoop2Walk_factor (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P0 P1 : G1Point) (Q0 negQ0 Q1 negQ1 : G2Point) :
    ∀ (digits : BitList) (st : MillerState) (o0 o1 : SingleMillerOut),
      fp12Canonical p.curve.fqMod st.f = true →
      fp12Canonical p.curve.fqMod o0.f = true →
      fp12Canonical p.curve.fqMod o1.f = true →
      st.t0 = o0.t → st.t1 = o1.t →
      fp12ToZMod p.curve.fqMod p.xi0 st.f =
        fp12ToZMod p.curve.fqMod p.xi0 o0.f * fp12ToZMod p.curve.fqMod p.xi0 o1.f →
      (millerLoop2Walk p digits P0 P1 Q0 negQ0 Q1 negQ1 st).t0 =
          (millerLoop1Walk p digits P0 Q0 negQ0 o0).t ∧
        (millerLoop2Walk p digits P0 P1 Q0 negQ0 Q1 negQ1 st).t1 =
          (millerLoop1Walk p digits P1 Q1 negQ1 o1).t ∧
        fp12ToZMod p.curve.fqMod p.xi0 (millerLoop2Walk p digits P0 P1 Q0 negQ0 Q1 negQ1 st).f =
          fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Walk p digits P0 Q0 negQ0 o0).f *
            fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Walk p digits P1 Q1 negQ1 o1).f
  | .nil, _, _, _, _, _, _, ht0, ht1, hZ => ⟨ht0, ht1, hZ⟩
  | .cons digit rest, ⟨f, t0, t1⟩, ⟨g0, s0⟩, ⟨g1, s1⟩, hs, h0, h1, ht0, ht1, hZ => by
    dsimp only at hs h0 h1 ht0 ht1 hZ
    subst ht0 ht1
    unfold millerLoop2Walk millerLoop1Walk
    dsimp only
    have hsq := fp12Sqr_hom hq p.xi0 hs
    have hsq0 := fp12Sqr_hom hq p.xi0 h0
    have hsq1 := fp12Sqr_hom hq p.xi0 h1
    have cS := fp12Sqr_canonical hq p.xi0 f
    have cS0 := fp12Sqr_canonical hq p.xi0 g0
    have cS1 := fp12Sqr_canonical hq p.xi0 g1
    have cD := fun (P : G1Point) (Q : G2Point) T {x : Fp12} (hx : fp12Canonical p.curve.fqMod x = true) =>
      doubleAndEval_canonical hq p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P T hx
    have cA := fun (P : G1Point) (Q : G2Point) T {x : Fp12} (hx : fp12Canonical p.curve.fqMod x = true) =>
      addAndEval_canonical hq p.xi0 p.isBn P Q T hx
    split_ifs
    · refine millerLoop2Walk_factor p hq P0 P1 Q0 negQ0 Q1 negQ1 rest _ _ _
        (cA P1 Q1 _ (cA P0 Q0 _ (cD P1 Q1 _ (cD P0 Q0 _ cS))))
        (cA P0 Q0 _ (cD P0 Q0 _ cS0)) (cA P1 Q1 _ (cD P1 Q1 _ cS1)) ?_ ?_ ?_
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_f_hom hq, doubleAndEval_f_hom hq,
          doubleAndEval_t_eq, hsq, hsq0, hsq1, hZ]
        ring
    · refine millerLoop2Walk_factor p hq P0 P1 Q0 negQ0 Q1 negQ1 rest _ _ _
        (cA P1 negQ1 _ (cA P0 negQ0 _ (cD P1 Q1 _ (cD P0 Q0 _ cS))))
        (cA P0 negQ0 _ (cD P0 Q0 _ cS0)) (cA P1 negQ1 _ (cD P1 Q1 _ cS1)) ?_ ?_ ?_
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_f_hom hq, doubleAndEval_f_hom hq,
          doubleAndEval_t_eq, hsq, hsq0, hsq1, hZ]
        ring
    · refine millerLoop2Walk_factor p hq P0 P1 Q0 negQ0 Q1 negQ1 rest _ _ _
        (cD P1 Q1 _ (cD P0 Q0 _ cS)) (cD P0 Q0 _ cS0) (cD P1 Q1 _ cS1) ?_ ?_ ?_
      · simp only [doubleAndEval_t_eq]
      · simp only [doubleAndEval_t_eq]
      · simp only [doubleAndEval_f_hom hq, hsq, hsq0, hsq1, hZ]
        ring

/-- Binary-walk analogue of `millerLoop2Walk_factor`. -/
theorem millerLoop2BinaryWalk_factor (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P0 P1 : G1Point) (Q0 Q1 : G2Point) :
    ∀ (fuel bitMask : Nat) (st : MillerState) (o0 o1 : SingleMillerOut),
      fp12Canonical p.curve.fqMod st.f = true →
      fp12Canonical p.curve.fqMod o0.f = true →
      fp12Canonical p.curve.fqMod o1.f = true →
      st.t0 = o0.t → st.t1 = o1.t →
      fp12ToZMod p.curve.fqMod p.xi0 st.f =
        fp12ToZMod p.curve.fqMod p.xi0 o0.f * fp12ToZMod p.curve.fqMod p.xi0 o1.f →
      (millerLoop2BinaryWalk p fuel bitMask P0 P1 Q0 Q1 st).t0 =
          (millerLoop1BinaryWalk p fuel bitMask P0 Q0 o0).t ∧
        (millerLoop2BinaryWalk p fuel bitMask P0 P1 Q0 Q1 st).t1 =
          (millerLoop1BinaryWalk p fuel bitMask P1 Q1 o1).t ∧
        fp12ToZMod p.curve.fqMod p.xi0 (millerLoop2BinaryWalk p fuel bitMask P0 P1 Q0 Q1 st).f =
          fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1BinaryWalk p fuel bitMask P0 Q0 o0).f *
            fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1BinaryWalk p fuel bitMask P1 Q1 o1).f
  | 0, _, _, _, _, _, _, _, ht0, ht1, hZ => ⟨ht0, ht1, hZ⟩
  | fuel + 1, bitMask, ⟨f, t0, t1⟩, ⟨g0, s0⟩, ⟨g1, s1⟩, hs, h0, h1, ht0, ht1, hZ => by
    dsimp only at hs h0 h1 ht0 ht1 hZ
    subst ht0 ht1
    unfold millerLoop2BinaryWalk millerLoop1BinaryWalk
    dsimp only
    have hsq := fp12Sqr_hom hq p.xi0 hs
    have hsq0 := fp12Sqr_hom hq p.xi0 h0
    have hsq1 := fp12Sqr_hom hq p.xi0 h1
    have cS := fp12Sqr_canonical hq p.xi0 f
    have cS0 := fp12Sqr_canonical hq p.xi0 g0
    have cS1 := fp12Sqr_canonical hq p.xi0 g1
    have cD := fun (P : G1Point) (Q : G2Point) T {x : Fp12} (hx : fp12Canonical p.curve.fqMod x = true) =>
      doubleAndEval_canonical hq p.xi0 p.twoInv p.isBn Q.isInf p.bTwist P T hx
    have cA := fun (P : G1Point) (Q : G2Point) T {x : Fp12} (hx : fp12Canonical p.curve.fqMod x = true) =>
      addAndEval_canonical hq p.xi0 p.isBn P Q T hx
    split_ifs
    · refine millerLoop2BinaryWalk_factor p hq P0 P1 Q0 Q1 fuel _ _ _ _
        (cA P1 Q1 _ (cA P0 Q0 _ (cD P1 Q1 _ (cD P0 Q0 _ cS))))
        (cA P0 Q0 _ (cD P0 Q0 _ cS0)) (cA P1 Q1 _ (cD P1 Q1 _ cS1)) ?_ ?_ ?_
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_t_eq, doubleAndEval_t_eq]
      · simp only [addAndEval_f_hom hq, doubleAndEval_f_hom hq,
          doubleAndEval_t_eq, hsq, hsq0, hsq1, hZ]
        ring
    · refine millerLoop2BinaryWalk_factor p hq P0 P1 Q0 Q1 fuel _ _ _ _
        (cD P1 Q1 _ (cD P0 Q0 _ cS)) (cD P0 Q0 _ cS0) (cD P1 Q1 _ cS1) ?_ ?_ ?_
      · simp only [doubleAndEval_t_eq]
      · simp only [doubleAndEval_t_eq]
      · simp only [doubleAndEval_f_hom hq, hsq, hsq0, hsq1, hZ]
        ring

/-- The joint finalisation splits into the two single-pair finalisations. -/
theorem millerLoop2Finalize_factor (p : PairingParams) (hq : 0 < p.curve.fqMod)
    (P0 P1 : G1Point) (Q0 Q1 : G2Point) (st : MillerState) (o0 o1 : SingleMillerOut)
    (hs : fp12Canonical p.curve.fqMod st.f = true)
    (h0 : fp12Canonical p.curve.fqMod o0.f = true)
    (h1 : fp12Canonical p.curve.fqMod o1.f = true)
    (ht0 : st.t0 = o0.t) (ht1 : st.t1 = o1.t)
    (hZ : fp12ToZMod p.curve.fqMod p.xi0 st.f =
      fp12ToZMod p.curve.fqMod p.xi0 o0.f * fp12ToZMod p.curve.fqMod p.xi0 o1.f) :
    fp12ToZMod p.curve.fqMod p.xi0 (millerLoop2Finalize p P0 P1 Q0 Q1 st) =
      fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Finalize p P0 Q0 o0) *
        fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Finalize p P1 Q1 o1) := by
  have hConj : fp12ToZMod p.curve.fqMod p.xi0
      (if p.isNegSeed == 1 then fp12Conj p.curve.fqMod st.f else st.f) =
      fp12ToZMod p.curve.fqMod p.xi0
          (if p.isNegSeed == 1 then fp12Conj p.curve.fqMod o0.f else o0.f) *
        fp12ToZMod p.curve.fqMod p.xi0
          (if p.isNegSeed == 1 then fp12Conj p.curve.fqMod o1.f else o1.f) := by
    split_ifs
    · rw [fp12Conj_hom hs, fp12Conj_hom h0, fp12Conj_hom h1, hZ, zmodFp12_conj_mul]
    · exact hZ
  unfold millerLoop2Finalize millerLoop2FinishBn millerLoop1Finalize
  dsimp only
  rw [ht0, ht1] at *
  by_cases hneg : p.isNegSeed = 1
  · simp only [hneg, beq_self_eq_true, ↓reduceIte] at hConj ⊢
    split_ifs
    · simp only [applyBnFrobLines_hom hq, hConj]
      ring
    · exact hConj
  · simp only [beq_false_of_ne hneg, Bool.false_eq_true, ↓reduceIte] at hConj ⊢
    split_ifs
    · simp only [applyBnFrobLines_hom hq, hConj]
      ring
    · exact hConj

/-- **Two-pair factorisation.** In the ring model, the joint optimal Ate Miller loop is the
product of the two single-pair Miller loops, including the negative-seed conjugation and the
BN Frobenius adjustment lines. No hypothesis on the points is needed. -/
theorem millerLoop2_factor (p : PairingParams) (hq : 1 < p.curve.fqMod) (digits : BitList)
    (P0 : G1Point) (Q0 : G2Point) (P1 : G1Point) (Q1 : G2Point) :
    fp12ToZMod p.curve.fqMod p.xi0 (millerLoop2 p digits P0 Q0 P1 Q1) =
      fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1 p digits P0 Q0) *
        fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1 p digits P1 Q1) := by
  have hqPos : 0 < p.curve.fqMod := by omega
  have c1 := fp12One_canonical hq
  obtain ⟨ht0, ht1, hZ⟩ := millerLoop2Walk_factor p hqPos P0 P1 Q0 (g2Neg p.curve.fqMod Q0)
    Q1 (g2Neg p.curve.fqMod Q1) digits
    { f := fp12One, t0 := { x := Q0.x, y := Q0.y, z := fp2One },
      t1 := { x := Q1.x, y := Q1.y, z := fp2One } }
    { f := fp12One, t := { x := Q0.x, y := Q0.y, z := fp2One } }
    { f := fp12One, t := { x := Q1.x, y := Q1.y, z := fp2One } } c1 c1 c1 rfl rfl
    (by rw [fp12ToZMod_one, one_mul])
  exact millerLoop2Finalize_factor p hqPos P0 P1 Q0 Q1 _ _ _
    (millerLoop2Walk_canonical p hqPos _ _ _ _ _ _ digits _ c1)
    (millerLoop1Walk_canonical p hqPos _ _ _ digits _ c1)
    (millerLoop1Walk_canonical p hqPos _ _ _ digits _ c1) ht0 ht1 hZ

/-- **Two-pair factorisation (binary loop).** -/
theorem millerLoop2Binary_factor (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (P0 : G1Point) (Q0 : G2Point) (P1 : G1Point) (Q1 : G2Point) :
    fp12ToZMod p.curve.fqMod p.xi0 (millerLoop2Binary p P0 Q0 P1 Q1) =
      fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Binary p P0 Q0) *
        fp12ToZMod p.curve.fqMod p.xi0 (millerLoop1Binary p P1 Q1) := by
  have hqPos : 0 < p.curve.fqMod := by omega
  have c1 := fp12One_canonical hq
  obtain ⟨ht0, ht1, hZ⟩ := millerLoop2BinaryWalk_factor p hqPos P0 P1 Q0 Q1
    (p.loopBits - 1) (p.loopTopPow2 / 2)
    { f := fp12One, t0 := { x := Q0.x, y := Q0.y, z := fp2One },
      t1 := { x := Q1.x, y := Q1.y, z := fp2One } }
    { f := fp12One, t := { x := Q0.x, y := Q0.y, z := fp2One } }
    { f := fp12One, t := { x := Q1.x, y := Q1.y, z := fp2One } } c1 c1 c1 rfl rfl
    (by rw [fp12ToZMod_one, one_mul])
  exact millerLoop2Finalize_factor p hqPos P0 P1 Q0 Q1 _ _ _
    (millerLoop2BinaryWalk_canonical p hqPos _ _ _ _ _ _ _ c1)
    (millerLoop1BinaryWalk_canonical p hqPos _ _ _ _ _ c1)
    (millerLoop1BinaryWalk_canonical p hqPos _ _ _ _ _ c1) ht0 ht1 hZ

/-! ### The single-pair loop is the joint loop with the second pair at infinity -/

private theorem millerLoop1Walk_inf (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (Q negQ : G2Point) :
    ∀ (digits : BitList) (t : G2Proj),
      (millerLoop1Walk p digits g1Inf Q negQ { f := fp12One, t }).f = fp12One
  | .nil, _ => rfl
  | .cons digit rest, t => by
    unfold millerLoop1Walk
    dsimp only
    rw [fp12Sqr_one hq p.xi0]
    have hD : doubleAndEval p.curve.fqMod p.xi0 p.twoInv p.isBn Q.isInf p.bTwist g1Inf t fp12One =
        { f := fp12One, t } := by simp [doubleAndEval, g1Inf]
    have hA : ∀ Q' T, addAndEval p.curve.fqMod p.xi0 p.isBn g1Inf Q' T fp12One =
        { f := fp12One, t := T } := fun Q' T => by simp [addAndEval, g1Inf]
    rw [hD]
    split_ifs
    · rw [hA]; exact millerLoop1Walk_inf p hq Q negQ rest t
    · rw [hA]; exact millerLoop1Walk_inf p hq Q negQ rest t
    · exact millerLoop1Walk_inf p hq Q negQ rest t

private theorem millerLoop1BinaryWalk_inf (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (Q : G2Point) :
    ∀ (fuel bitMask : Nat) (t : G2Proj),
      (millerLoop1BinaryWalk p fuel bitMask g1Inf Q { f := fp12One, t }).f = fp12One
  | 0, _, _ => rfl
  | fuel + 1, bitMask, t => by
    unfold millerLoop1BinaryWalk
    dsimp only
    rw [fp12Sqr_one hq p.xi0]
    have hD : doubleAndEval p.curve.fqMod p.xi0 p.twoInv p.isBn Q.isInf p.bTwist g1Inf t fp12One =
        { f := fp12One, t } := by simp [doubleAndEval, g1Inf]
    have hA : ∀ T, addAndEval p.curve.fqMod p.xi0 p.isBn g1Inf Q T fp12One =
        { f := fp12One, t := T } := fun T => by simp [addAndEval, g1Inf]
    rw [hD]
    split_ifs
    · rw [hA]; exact millerLoop1BinaryWalk_inf p hq Q fuel _ t
    · exact millerLoop1BinaryWalk_inf p hq Q fuel _ t

private theorem millerLoop1Finalize_inf (p : PairingParams) (Q : G2Point) (o : SingleMillerOut)
    (ho : o.f = fp12One) : millerLoop1Finalize p g1Inf Q o = fp12One := by
  unfold millerLoop1Finalize
  dsimp only
  rw [ho, fp12Conj_one]
  split_ifs <;> simp [applyBnFrobLines, g1Inf]

/-- The single-pair Miller loop at `P = O` is `1`. -/
theorem millerLoop1_inf (p : PairingParams) (hq : 1 < p.curve.fqMod) (digits : BitList)
    (Q : G2Point) : millerLoop1 p digits g1Inf Q = fp12One :=
  millerLoop1Finalize_inf p Q _ (millerLoop1Walk_inf p hq Q _ digits _)

theorem millerLoop1Binary_inf (p : PairingParams) (hq : 1 < p.curve.fqMod) (Q : G2Point) :
    millerLoop1Binary p g1Inf Q = fp12One :=
  millerLoop1Finalize_inf p Q _ (millerLoop1BinaryWalk_inf p hq Q _ _ _)

/-- `millerLoop1` runs on the production code path: it equals `millerLoop2` with the second
pair at infinity, bit for bit. -/
theorem millerLoop1_eq_millerLoop2 (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (digits : BitList) (P : G1Point) (Q Q' : G2Point) :
    millerLoop1 p digits P Q = millerLoop2 p digits P Q g1Inf Q' := by
  have : NeZero p.curve.fqMod := ⟨by omega⟩
  apply fp12ToZMod_inj (xi0 := p.xi0) (millerLoop1_canonical p hq digits P Q)
    (millerLoop2_canonical p hq digits P Q g1Inf Q')
  rw [millerLoop2_factor p hq, millerLoop1_inf p hq, fp12ToZMod_one, mul_one]

theorem millerLoop1Binary_eq_millerLoop2Binary (p : PairingParams) (hq : 1 < p.curve.fqMod)
    (P : G1Point) (Q Q' : G2Point) :
    millerLoop1Binary p P Q = millerLoop2Binary p P Q g1Inf Q' := by
  have : NeZero p.curve.fqMod := ⟨by omega⟩
  apply fp12ToZMod_inj (xi0 := p.xi0) (millerLoop1Binary_canonical p hq P Q)
    (millerLoop2Binary_canonical p hq P Q g1Inf Q')
  rw [millerLoop2Binary_factor p hq, millerLoop1Binary_inf p hq, fp12ToZMod_one, mul_one]

end Factorisation

/-! ## 2. The executable BN254 pairing on the Mathlib curve group -/

section Bn254Pairing

open Ix.Cert.Compression.NativeField
open Ix.Cert.Compression.Foreign
open Ix.Cert.Compression.NativeCurveMsm
open Ix.Cert.Compression.OuterRelation

/-- Final-exponentiation exponent `(q¹² - 1) / r` of BN254. -/
def bn254FinalExp : Nat := (bn254Fp ^ 12 - 1) / bn254Fr

/-- Executable encoding of a Mathlib `BN254` curve point as a canonical affine `G1Point`. -/
def g1OfPoint : bn254Curve.Point → G1Point
  | .zero => g1Inf
  | .some x y _ => { x := x.val, y := y.val, isInf := 0 }

theorem g1OfPoint_zero : g1OfPoint 0 = g1Inf := rfl

variable {K : Type} [Field K]

/-- Image in `K` of the executable single-pair Miller value `f_{P,Q}`. -/
noncomputable def ateMillerValue (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (P : G1Point) (Q : G2Point) : K :=
  φ (fp12ToZMod bn254Fp 9 (millerLoop1 bn254PairingParams digits P Q))

/-- **The executable reduced pairing** `f_{P,Q}^{(q¹² - 1)/r}` in `K`. -/
noncomputable def ateExec (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (P : G1Point) (Q : G2Point) : K :=
  ateMillerValue φ digits P Q ^ bn254FinalExp

theorem millerLoop1_bn254_canonical (digits : BitList) (P : G1Point) (Q : G2Point) :
    fp12Canonical bn254Fp (millerLoop1 bn254PairingParams digits P Q) = true :=
  millerLoop1_canonical bn254PairingParams (by decide) digits P Q

/-- `x^{q¹²} = x` for the image of every canonical `Fp12` element. -/
theorem phi_pow_q12 (φ : ZModFp12 bn254Fp 9 →+* K) {a : Fp12}
    (ha : fp12Canonical bn254Fp a = true) :
    (φ (fp12ToZMod bn254Fp 9 a)) ^ (bn254Fp ^ 12) = φ (fp12ToZMod bn254Fp 9 a) := by
  have : Fact (Nat.Prime bn254PairingParams.curve.fqMod) :=
    inferInstanceAs (Fact (Nat.Prime bn254FqModulus))
  exact (fp12Frob_field_sound bn254_frobConstantsValid φ).2.2.2.2.1 a ha

/-- A nonzero image of a canonical `Fp12` element raised to `(q¹² - 1)/r` is an `r`-th root of
unity. -/
theorem phi_finalExp_pow_r (φ : ZModFp12 bn254Fp 9 →+* K) {a : Fp12}
    (ha : fp12Canonical bn254Fp a = true) (hne : φ (fp12ToZMod bn254Fp 9 a) ≠ 0) :
    ((φ (fp12ToZMod bn254Fp 9 a)) ^ bn254FinalExp) ^ bn254FrModulus = 1 := by
  have h1q12 : 1 ≤ bn254Fp ^ 12 := Nat.one_le_pow 12 bn254Fp (by decide)
  have hrE : bn254FinalExp * bn254Fr = bn254Fp ^ 12 - 1 := by
    unfold bn254FinalExp
    exact Nat.div_mul_cancel bn254Fr_dvd_fp12_sub_one
  rw [← pow_mul, show bn254FrModulus = bn254Fr from rfl, hrE]
  apply mul_left_cancel₀ hne
  rw [← pow_succ', Nat.sub_add_cancel h1q12, mul_one]
  exact phi_pow_q12 φ ha

/-- `GT`: the `r`-th roots of unity of `K`. -/
abbrev AteGT (K : Type) [Field K] : Type := rootsOfUnity bn254FrModulus K

open Classical in
/-- The executable reduced pairing as an element of `GT`. A vanishing Miller value (excluded
for valid inputs by `OptimalAteBilinearBN254.nonvanishing`) is sent to `1`. -/
noncomputable def ateExecGT (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (P : G1Point) (Q : G2Point) : AteGT K :=
  if h : ateMillerValue φ digits P Q = 0 then 1
  else
    ⟨Units.mk0 _ h ^ bn254FinalExp, by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact phi_finalExp_pow_r φ (millerLoop1_bn254_canonical digits P Q) h⟩

theorem ateExecGT_val (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (P : G1Point) (Q : G2Point) (h : ateMillerValue φ digits P Q ≠ 0) :
    (((ateExecGT φ digits P Q : AteGT K) : Kˣ) : K) = ateExec φ digits P Q := by
  unfold ateExecGT ateExec
  simp [h]

/-! ## 3. Named residual: bilinearity of the reduced optimal Ate pairing -/

/-- **Residual mathematics (not proved here).** For the fixed `G2` anchor `Q` and the embedding
`φ`, the executable reduced pairing `P ↦ ateExec φ digits P Q` on `E(𝔽_q) = bn254Curve.Point`
(of prime order `r`, cofactor `1`):

* `nonvanishing`: the Miller value `f_{P,Q}` never maps to `0`. Mathematically every line
  `ℓ_{T,T'}` of the loop, built from multiples `T = [k]Q'` of the untwisted anchor
  `Q' ∈ E(𝔽_{q¹²})` with `0 < k < r`, does not vanish at `P ∈ E(𝔽_q)`, since `P` is not on a
  line through points of the trace-zero subgroup.
* `additive`: `ateExec (P₁ + P₂) = ateExec P₁ · ateExec P₂`. This is bilinearity of the reduced
  optimal Ate pairing `a_opt(Q, P) = (f_{6x+2,Q}(P) · ℓ_{[6x+2]Q,πQ}(P) ·
  ℓ_{[6x+2]Q+πQ,-π²Q}(P))^{(q¹²-1)/r}` in `P`.

Both hold when `digits` are the BN254 optimal Ate NAF digits, `Q` lies in the order-`r`
subgroup of the sextic twist, and `φ` is a ring embedding of the tower into a field. The proof
needs: (i) the untwisting isomorphism and that `g2DoubleStep`/`g2AddStep` coefficients are the
tangent/chord lines through the untwisted accumulator (projective formulas on the D-type twist),
(ii) that the accumulator tracks `[k]Q`, (iii) the divisor of the Miller function
`div(f_{k,Q}) = k(Q) - ([k]Q) - (k-1)(O)` and (iv) Weil reciprocity / the Frey–Rück
characterisation of the reduced Tate pairing to transfer linearity from divisors to values.
Divisors of rational functions on elliptic curves and Weil reciprocity are not in Mathlib. -/
structure OptimalAteBilinearBN254 (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (Q : G2Point) : Prop where
  nonvanishing : ∀ P : bn254Curve.Point, ateMillerValue φ digits (g1OfPoint P) Q ≠ 0
  additive : ∀ P₁ P₂ : bn254Curve.Point,
    ateExec φ digits (g1OfPoint (P₁ + P₂)) Q =
      ateExec φ digits (g1OfPoint P₁) Q * ateExec φ digits (g1OfPoint P₂) Q

/-- **Residual mathematics (not proved, not used by any theorem here).** Non-degeneracy of the
executable reduced pairing at the anchor `Q`: some curve point pairs nontrivially with `Q`.
For `Q ≠ O` in the order-`r` subgroup of the twist this is non-degeneracy of the reduced
optimal Ate pairing, which rests on the same divisor theory as `OptimalAteBilinearBN254` plus
the fact that `r ∤ 6x + 2` (Vercauteren's optimal-pairing criterion). -/
def OptimalAteNondegenerateBN254 (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (Q : G2Point) : Prop :=
  ∃ P : bn254Curve.Point, ateExec φ digits (g1OfPoint P) Q ≠ 1

/-- The Miller value at `P = O` is `1`, so the nonvanishing residual holds there. -/
theorem ateMillerValue_zero (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList) (Q : G2Point) :
    ateMillerValue φ digits (g1OfPoint 0) Q = 1 := by
  unfold ateMillerValue
  rw [g1OfPoint_zero, millerLoop1_inf bn254PairingParams (by decide), fp12ToZMod_one, map_one]

theorem ateExecGT_add (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList) {Q : G2Point}
    (hQ : OptimalAteBilinearBN254 φ digits Q) (P₁ P₂ : bn254Curve.Point) :
    ateExecGT φ digits (g1OfPoint (P₁ + P₂)) Q =
      ateExecGT φ digits (g1OfPoint P₁) Q * ateExecGT φ digits (g1OfPoint P₂) Q := by
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, ateExecGT_val _ _ _ _ (hQ.nonvanishing _),
    ateExecGT_val _ _ _ _ (hQ.nonvanishing _), ateExecGT_val _ _ _ _ (hQ.nonvanishing _)]
  exact hQ.additive P₁ P₂

private theorem map_nsmul_of_add {G : Type} [AddCommGroup G] {H : Type} [CommGroup H]
    (e : G → H) (he : ∀ a b, e (a + b) = e a * e b) (P : G) :
    ∀ n : Nat, e (n • P) = e P ^ n
  | 0 => by
    have h0 := he 0 0
    rw [add_zero] at h0
    rw [zero_smul, pow_zero]
    exact (mul_eq_left.mp h0.symm)
  | n + 1 => by rw [succ_nsmul, he, map_nsmul_of_add e he P n, pow_succ]

/-! ## 4. A `BilinearPairing` whose pairing is the executable code -/

/-- **`BilinearPairing` derived from the executable Miller loop.** `G1` is the Mathlib curve
group `E(𝔽_q)`, `G2` the anchors satisfying a predicate `S`, `GT` the `r`-th roots of unity of
`K`, and `e P Q = ateExecGT φ digits (g1OfPoint P) Q`. The bilinearity residual is assumed for
every anchor in `S`. -/
noncomputable def ateBilinearPairing (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (S : G2Point → Prop) (hS : ∀ Q, S Q → OptimalAteBilinearBN254 φ digits Q) :
    BilinearPairing where
  G1 := bn254Curve.Point
  G2 := {Q : G2Point // S Q}
  GT := AteGT K
  g1AddCommGroup := inferInstance
  gtCommGroup := inferInstance
  g2DecEq := Classical.decEq _
  gtDecEq := Classical.decEq _
  smul ρ P := ρ.val • P
  e P Q := ateExecGT φ digits (g1OfPoint P) Q.1
  e_add P₁ P₂ Q := ateExecGT_add φ digits (hS Q.1 Q.2) P₁ P₂
  e_smul ρ P Q :=
    map_nsmul_of_add (fun P => ateExecGT φ digits (g1OfPoint P) Q.1)
      (ateExecGT_add φ digits (hS Q.1 Q.2)) P ρ.val
  gt_pow_order x := by
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity _ _).mp x.2

theorem ateBilinearPairing_e (φ : ZModFp12 bn254Fp 9 →+* K) (digits : BitList)
    (S : G2Point → Prop) (hS : ∀ Q, S Q → OptimalAteBilinearBN254 φ digits Q)
    (P : bn254Curve.Point) (Q : {Q : G2Point // S Q}) :
    (ateBilinearPairing φ digits S hS).e P Q = ateExecGT φ digits (g1OfPoint P) Q.1 := rfl

/-! ## 5. The accepted pairing check is `e(P0, Q0) · e(P1, Q1) = 1` -/

private theorem bn254Curve_nonsingular {x y : BN254Fq} (h : y ^ 2 = x ^ 3 + 3) :
    bn254Curve.Nonsingular x y := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero bn254Curve_Δ_ne_zero).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa [bn254Curve] using h

/-- Every `G1Point` accepted by `g1Validate` for BN254 encodes a Mathlib curve point. -/
theorem exists_point_of_g1Validate {P : G1Point}
    (h : g1Validate bn254PairingParams P = true) :
    ∃ A : bn254Curve.Point, g1OfPoint A = P := by
  rcases (g1Validate_iff P).mp h with hinf | ⟨hi, hx, hy, _, heq, _⟩
  · exact ⟨0, hinf.symm⟩
  · have hx' : P.x < bn254FqModulus := hx
    have hy' : P.y < bn254FqModulus := hy
    have heq' : (P.y * P.y) % bn254FqModulus = (P.x * P.x * P.x + 3) % bn254FqModulus := heq
    have hcast : ((P.y : BN254Fq)) ^ 2 = (P.x : BN254Fq) ^ 3 + 3 := by
      have := (ZMod.natCast_eq_natCast_iff' (P.y * P.y) (P.x * P.x * P.x + 3) bn254FqModulus).mpr
        heq'
      push_cast at this
      linear_combination this
    refine ⟨.some (P.x : BN254Fq) (P.y : BN254Fq) (bn254Curve_nonsingular hcast), ?_⟩
    cases P
    simp only [g1OfPoint, ZMod.val_natCast, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
    simp_all

/-- **BN254 check theorem (no residual).** If `pairingCheckAffineBN254` accepts, the two
decoded words encode Mathlib curve points `P0, P1`, and for every field `K` and ring hom
`φ` under which the Miller output and the witness `c` do not vanish, the executable reduced
pairing satisfies `ateExec(P0, Q0) · ateExec(P1, Q1) = 1` in `K` and in `GT`. -/
theorem pairingCheckAffineBN254_ate_product {digits : BitList} {pair : AffinePairBN254}
    {Q0 Q1 : G2Point} {c : Fp12}
    (h : pairingCheckAffineBN254 bn254PairingParams digits pair Q0 Q1 c = 1) :
    ∃ P0 P1 : bn254Curve.Point,
      g1OfPoint P0 = (decodeAffineG1BN254 bn254PairingParams pair.a).point ∧
      g1OfPoint P1 = (decodeAffineG1BN254 bn254PairingParams pair.b).point ∧
      ∀ {K : Type} [Field K] (φ : ZModFp12 bn254Fp 9 →+* K),
        φ (fp12ToZMod bn254Fp 9 (millerLoop2 bn254PairingParams digits
          (decodeAffineG1BN254 bn254PairingParams pair.a).point Q0
          (decodeAffineG1BN254 bn254PairingParams pair.b).point Q1)) ≠ 0 →
        φ (fp12ToZMod bn254Fp 9 c) ≠ 0 →
        ateExec φ digits (g1OfPoint P0) Q0 * ateExec φ digits (g1OfPoint P1) Q1 = 1 ∧
        ateExecGT φ digits (g1OfPoint P0) Q0 * ateExecGT φ digits (g1OfPoint P1) Q1 = 1 := by
  obtain ⟨_, _, hv0, hv1, _, _, hfCan, _, _, _, hFinal⟩ := pairingCheckAffineBN254_sound h
  obtain ⟨P0, hP0⟩ := exists_point_of_g1Validate hv0
  obtain ⟨P1, hP1⟩ := exists_point_of_g1Validate hv1
  refine ⟨P0, P1, hP0, hP1, ?_⟩
  intro K _ φ hφf hφc
  have hfac := millerLoop2_factor bn254PairingParams (by decide) digits
    (decodeAffineG1BN254 bn254PairingParams pair.a).point Q0
    (decodeAffineG1BN254 bn254PairingParams pair.b).point Q1
  have hfacK : φ (fp12ToZMod bn254Fp 9 (millerLoop2 bn254PairingParams digits
      (decodeAffineG1BN254 bn254PairingParams pair.a).point Q0
      (decodeAffineG1BN254 bn254PairingParams pair.b).point Q1)) =
      ateMillerValue φ digits (g1OfPoint P0) Q0 * ateMillerValue φ digits (g1OfPoint P1) Q1 := by
    unfold ateMillerValue
    rw [hP0, hP1, ← map_mul]
    exact congrArg φ hfac
  have hProdK : ateExec φ digits (g1OfPoint P0) Q0 * ateExec φ digits (g1OfPoint P1) Q1 = 1 := by
    unfold ateExec
    rw [← mul_pow, ← hfacK]
    exact hFinal φ hφf hφc
  have hm0 : ateMillerValue φ digits (g1OfPoint P0) Q0 ≠ 0 := by
    intro h0; rw [hfacK, h0, zero_mul] at hφf; exact hφf rfl
  have hm1 : ateMillerValue φ digits (g1OfPoint P1) Q1 ≠ 0 := by
    intro h1; rw [hfacK, h1, mul_zero] at hφf; exact hφf rfl
  refine ⟨hProdK, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, ateExecGT_val _ _ _ _ hm0, ateExecGT_val _ _ _ _ hm1]
  exact hProdK

/-- **BN254 check theorem for the derived `BilinearPairing`.** For an injective `φ` (a field
embedding of the tower), an accepted `pairingCheckAffineBN254` against anchors `Q0, Q1 ∈ S`
yields `bp.e P0 Q0 · bp.e P1 Q1 = 1` for the decoded points, where
`bp = ateBilinearPairing φ digits S hS`. The proof uses only the executable code and the
final-exponentiation soundness; `hS` is needed only to form `bp`. -/
theorem pairingCheckAffineBN254_bilinear {K : Type} [Field K] (φ : ZModFp12 bn254Fp 9 →+* K)
    (hφ : Function.Injective φ) {digits : BitList} (S : G2Point → Prop)
    (hS : ∀ Q, S Q → OptimalAteBilinearBN254 φ digits Q)
    {pair : AffinePairBN254} (Q0 Q1 : {Q : G2Point // S Q}) {c : Fp12}
    (h : pairingCheckAffineBN254 bn254PairingParams digits pair Q0.1 Q1.1 c = 1) :
    ∃ P0 P1 : bn254Curve.Point,
      g1OfPoint P0 = (decodeAffineG1BN254 bn254PairingParams pair.a).point ∧
      g1OfPoint P1 = (decodeAffineG1BN254 bn254PairingParams pair.b).point ∧
      (ateBilinearPairing φ digits S hS).e P0 Q0 *
        (ateBilinearPairing φ digits S hS).e P1 Q1 = 1 := by
  obtain ⟨_, _, _, _, _, _, hfCan, hfNe, hcCan, hcNe, _⟩ := pairingCheckAffineBN254_sound.{0} h
  obtain ⟨P0, P1, hP0, hP1, hK⟩ := pairingCheckAffineBN254_ate_product h
  have : NeZero bn254Fp := ⟨by decide⟩
  have hz : ∀ {a : Fp12}, fp12Canonical bn254Fp a = true → a ≠ fp12Zero →
      φ (fp12ToZMod bn254Fp 9 a) ≠ 0 := by
    intro a ha hne h0
    apply hne
    apply fp12ToZMod_inj (xi0 := 9) ha (fp12Zero_canonical (by decide))
    rw [fp12ToZMod_zero]
    exact hφ (by rw [h0, map_zero])
  exact ⟨P0, P1, hP0, hP1, (hK φ (hz hfCan hfNe) (hz hcCan hcNe)).2⟩

end Bn254Pairing

/-! ## 6. BLS12-381: the same construction on the binary loop -/

section Bls12381Pairing

open Ix.Cert.Compression.Bls12381.Field
open Ix.Cert.Compression.Bls12381.OuterRelation

/-- The BLS12-381 curve `y² = x³ + 4` over `𝔽_q` as a Mathlib Weierstrass curve. -/
abbrev blsCurve : WeierstrassCurve.Affine (ZMod bls12381FqModulus) :=
  bls12381CurveAt bls12381FqModulus

/-- Final-exponentiation exponent `(q¹² - 1) / r` of BLS12-381. -/
def bls12381FinalExp : Nat := (bls12381Fp ^ 12 - 1) / bls12381Fr

/-- Executable encoding of a Mathlib BLS12-381 curve point as a canonical affine `G1Point`. -/
def g1OfPointBls : blsCurve.Point → G1Point
  | .zero => g1Inf
  | .some x y _ => { x := x.val, y := y.val, isInf := 0 }

variable {K : Type} [Field K]

/-- Image in `K` of the executable single-pair binary Miller value `f_{P,Q}`. -/
noncomputable def ateMillerValueBls (φ : ZModFp12 bls12381Fp 1 →+* K)
    (P : G1Point) (Q : G2Point) : K :=
  φ (fp12ToZMod bls12381Fp 1 (millerLoop1Binary bls12381PairingParams P Q))

/-- **The executable reduced BLS12-381 pairing** `f_{P,Q}^{(q¹² - 1)/r}` in `K`. -/
noncomputable def ateExecBls (φ : ZModFp12 bls12381Fp 1 →+* K) (P : G1Point) (Q : G2Point) : K :=
  ateMillerValueBls φ P Q ^ bls12381FinalExp

theorem phi_finalExp_pow_r_bls (φ : ZModFp12 bls12381Fp 1 →+* K) {a : Fp12}
    (ha : fp12Canonical bls12381Fp a = true) (hne : φ (fp12ToZMod bls12381Fp 1 a) ≠ 0) :
    ((φ (fp12ToZMod bls12381Fp 1 a)) ^ bls12381FinalExp) ^ bls12381FrModulus = 1 := by
  have : Fact (Nat.Prime bls12381PairingParams.curve.fqMod) :=
    inferInstanceAs (Fact (Nat.Prime bls12381FqModulus))
  have hq12 := (fp12Frob_field_sound bls12381_frobConstantsValid φ).2.2.2.2.1 a ha
  have h1q12 : 1 ≤ bls12381Fp ^ 12 := Nat.one_le_pow 12 bls12381Fp (by decide)
  have hrE : bls12381FinalExp * bls12381Fr = bls12381Fp ^ 12 - 1 := by
    unfold bls12381FinalExp
    exact Nat.div_mul_cancel bls12381Fr_dvd_fp12_sub_one
  rw [← pow_mul, show bls12381FrModulus = bls12381Fr from rfl, hrE]
  apply mul_left_cancel₀ hne
  rw [← pow_succ', Nat.sub_add_cancel h1q12, mul_one]
  exact hq12

/-- `GT` for BLS12-381: the `r`-th roots of unity of `K`. -/
abbrev AteGTBls (K : Type) [Field K] : Type := rootsOfUnity bls12381FrModulus K

open Classical in
/-- The executable reduced BLS12-381 pairing as an element of `GT` (a vanishing Miller value is
sent to `1`). -/
noncomputable def ateExecGTBls (φ : ZModFp12 bls12381Fp 1 →+* K) (P : G1Point) (Q : G2Point) :
    AteGTBls K :=
  if h : ateMillerValueBls φ P Q = 0 then 1
  else
    ⟨Units.mk0 _ h ^ bls12381FinalExp, by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      exact phi_finalExp_pow_r_bls φ
        (millerLoop1Binary_canonical bls12381PairingParams (by decide) P Q) h⟩

theorem ateExecGTBls_val (φ : ZModFp12 bls12381Fp 1 →+* K) (P : G1Point) (Q : G2Point)
    (h : ateMillerValueBls φ P Q ≠ 0) :
    (((ateExecGTBls φ P Q : AteGTBls K) : Kˣ) : K) = ateExecBls φ P Q := by
  unfold ateExecGTBls ateExecBls
  simp [h]

/-- **Residual mathematics (not proved here), BLS12-381.** For the anchor `Q` and embedding
`φ`, on the prime-order subgroup `{P | r • P = 0}` of `E(𝔽_q)`: the binary Miller value never
maps to `0`, and `P ↦ ateExecBls φ P Q` is additive. This is bilinearity of the reduced
optimal Ate pairing `(f_{|x|,Q}(P))^{(q¹²-1)/r}` (conjugated for the negative seed); the
obstruction is the same divisor / Weil-reciprocity theory described at
`OptimalAteBilinearBN254`, which is not in Mathlib. -/
structure OptimalAteBilinearBLS12381 (φ : ZModFp12 bls12381Fp 1 →+* K) (Q : G2Point) : Prop where
  nonvanishing : ∀ P : blsCurve.Point, bls12381FrModulus • P = 0 →
    ateMillerValueBls φ (g1OfPointBls P) Q ≠ 0
  additive : ∀ P₁ P₂ : blsCurve.Point, bls12381FrModulus • P₁ = 0 → bls12381FrModulus • P₂ = 0 →
    ateExecBls φ (g1OfPointBls (P₁ + P₂)) Q =
      ateExecBls φ (g1OfPointBls P₁) Q * ateExecBls φ (g1OfPointBls P₂) Q

private theorem nsmul_add_eq_zero {G : Type} [AddCommGroup G] (r : Nat) {a b : G}
    (ha : r • a = 0) (hb : r • b = 0) : r • (a + b) = 0 := by
  rw [nsmul_add, ha, hb, add_zero]

private theorem nsmul_neg_eq_zero {G : Type} [AddCommGroup G] (r : Nat) {a : G}
    (ha : r • a = 0) : r • (-a) = 0 := by
  rw [smul_neg, ha, neg_zero]

private theorem nsmul_nsmul_eq_zero {G : Type} [AddCommGroup G] (r n : Nat) {a : G}
    (ha : r • a = 0) : r • (n • a) = 0 := by
  rw [smul_comm, ha, smul_zero]

private theorem map_nsmul_of_add_torsion {G : Type} [AddCommGroup G] {H : Type} [CommGroup H]
    (r : Nat) (e : G → H) (he : ∀ {a b : G}, r • a = 0 → r • b = 0 → e (a + b) = e a * e b)
    {P : G} (hP : r • P = 0) : ∀ n : Nat, e (n • P) = e P ^ n
  | 0 => by
    have h := he (smul_zero r) (smul_zero r)
    rw [add_zero] at h
    rw [zero_smul, pow_zero]
    exact mul_eq_left.mp h.symm
  | n + 1 => by
    rw [succ_nsmul, he (nsmul_nsmul_eq_zero r n hP) hP, map_nsmul_of_add_torsion r e he hP n,
      pow_succ]

theorem ateExecGTBls_add (φ : ZModFp12 bls12381Fp 1 →+* K) {Q : G2Point}
    (hQ : OptimalAteBilinearBLS12381 φ Q) {P₁ P₂ : blsCurve.Point}
    (h₁ : bls12381FrModulus • P₁ = 0) (h₂ : bls12381FrModulus • P₂ = 0) :
    ateExecGTBls φ (g1OfPointBls (P₁ + P₂)) Q =
      ateExecGTBls φ (g1OfPointBls P₁) Q * ateExecGTBls φ (g1OfPointBls P₂) Q := by
  have h₁₂ : bls12381FrModulus • (P₁ + P₂) = 0 := nsmul_add_eq_zero _ h₁ h₂
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, ateExecGTBls_val _ _ _ (hQ.nonvanishing _ h₁₂),
    ateExecGTBls_val _ _ _ (hQ.nonvanishing _ h₁), ateExecGTBls_val _ _ _ (hQ.nonvanishing _ h₂)]
  exact hQ.additive P₁ P₂ h₁ h₂

private theorem ateExecGTBls_nsmul (φ : ZModFp12 bls12381Fp 1 →+* K) {Q : G2Point}
    (hQ : OptimalAteBilinearBLS12381 φ Q) {P : blsCurve.Point} (hP : bls12381FrModulus • P = 0)
    (n : Nat) :
    ateExecGTBls φ (g1OfPointBls (n • P)) Q = ateExecGTBls φ (g1OfPointBls P) Q ^ n :=
  map_nsmul_of_add_torsion bls12381FrModulus (fun P => ateExecGTBls φ (g1OfPointBls P) Q)
    (fun h₁ h₂ => ateExecGTBls_add φ hQ h₁ h₂) hP n

/-- **`Bls12381BilinearPairing` derived from the executable binary Miller loop**, with the
prime-order subgroup predicate `r • P = 0` on the Mathlib curve group. -/
noncomputable def ateBilinearPairingBls (φ : ZModFp12 bls12381Fp 1 →+* K)
    (S : G2Point → Prop) (hS : ∀ Q, S Q → OptimalAteBilinearBLS12381 φ Q) :
    Bls12381BilinearPairing where
  G1 := blsCurve.Point
  G2 := {Q : G2Point // S Q}
  GT := AteGTBls K
  g1AddCommGroup := inferInstance
  gtCommGroup := inferInstance
  g2DecEq := Classical.decEq _
  gtDecEq := Classical.decEq _
  InPrimeSubgroupG1 P := bls12381FrModulus • P = 0
  inSubgroupDec := Classical.decPred _
  inSubgroup_zero := smul_zero _
  inSubgroup_add hP hQ := nsmul_add_eq_zero _ hP hQ
  inSubgroup_neg hP := nsmul_neg_eq_zero _ hP
  smul ρ P := ρ.val • P
  inSubgroup_smul ρ P hP := nsmul_nsmul_eq_zero _ ρ.val hP
  e P Q := ateExecGTBls φ (g1OfPointBls P) Q.1
  e_add Q hP hQ := ateExecGTBls_add φ (hS Q.1 Q.2) hP hQ
  e_smul ρ P Q hP := ateExecGTBls_nsmul φ (hS Q.1 Q.2) hP ρ.val
  gt_pow_order x := by
    apply Subtype.ext
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
    exact (mem_rootsOfUnity _ _).mp x.2

/-- Every `G1Point` accepted by the BLS12-381 `g1Validate` encodes a Mathlib curve point of
order dividing `r`. -/
theorem exists_point_of_g1Validate_bls {P : G1Point}
    (h : g1Validate bls12381PairingParams P = true) :
    ∃ A : blsCurve.Point, g1OfPointBls A = P ∧ bls12381FrModulus • A = 0 := by
  obtain ⟨hdisj, A, hinf, hfin, _, hord⟩ := bls12381_g1Validate_prime_order h
  refine ⟨A, ?_, hord⟩
  rcases hdisj with hi | ⟨hi, hx, hy, _, _⟩
  · rw [hinf hi, hi]; rfl
  · obtain ⟨hns, hA⟩ := hfin hi
    rw [hA]
    cases P
    simp only [g1OfPointBls, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
    simp_all

/-- **BLS12-381 check theorem (no residual).** If `pairingCheckAffineBLS12381` accepts, the two
decoded words encode curve points `P0, P1` of the prime-order subgroup, and for every field `K`
and ring hom `φ` under which the Miller output and the witness do not vanish,
`ateExecBls(P0, Q0) · ateExecBls(P1, Q1) = 1` in `K` and in `GT`. -/
theorem pairingCheckAffineBLS12381_ate_product {pair : AffinePairBLS12381}
    {Q0 Q1 : G2Point} {c : Fp12}
    (h : pairingCheckAffineBLS12381 bls12381PairingParams pair Q0 Q1 c = 1) :
    ∃ P0 P1 : blsCurve.Point,
      g1OfPointBls P0 = (decodeAffineG1BLS12381 bls12381PairingParams pair.a).point ∧
      g1OfPointBls P1 = (decodeAffineG1BLS12381 bls12381PairingParams pair.b).point ∧
      bls12381FrModulus • P0 = 0 ∧ bls12381FrModulus • P1 = 0 ∧
      ∀ {K : Type} [Field K] (φ : ZModFp12 bls12381Fp 1 →+* K),
        φ (fp12ToZMod bls12381Fp 1 (millerLoop2Binary bls12381PairingParams
          (decodeAffineG1BLS12381 bls12381PairingParams pair.a).point Q0
          (decodeAffineG1BLS12381 bls12381PairingParams pair.b).point Q1)) ≠ 0 →
        φ (fp12ToZMod bls12381Fp 1 c) ≠ 0 →
        ateExecBls φ (g1OfPointBls P0) Q0 * ateExecBls φ (g1OfPointBls P1) Q1 = 1 ∧
        ateExecGTBls φ (g1OfPointBls P0) Q0 * ateExecGTBls φ (g1OfPointBls P1) Q1 = 1 := by
  obtain ⟨hd0, hd1, _, _, _, _, _, _, _, _, hFinal⟩ := pairingCheckAffineBLS12381_sound h
  have hv0 := (decodeAffineG1BLS12381_sound hd0).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv1 := (decodeAffineG1BLS12381_sound hd1).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P0, hP0, hr0⟩ := exists_point_of_g1Validate_bls hv0
  obtain ⟨P1, hP1, hr1⟩ := exists_point_of_g1Validate_bls hv1
  refine ⟨P0, P1, hP0, hP1, hr0, hr1, ?_⟩
  intro K _ φ hφf hφc
  have hfac := millerLoop2Binary_factor bls12381PairingParams (by decide)
    (decodeAffineG1BLS12381 bls12381PairingParams pair.a).point Q0
    (decodeAffineG1BLS12381 bls12381PairingParams pair.b).point Q1
  have hfacK : φ (fp12ToZMod bls12381Fp 1 (millerLoop2Binary bls12381PairingParams
      (decodeAffineG1BLS12381 bls12381PairingParams pair.a).point Q0
      (decodeAffineG1BLS12381 bls12381PairingParams pair.b).point Q1)) =
      ateMillerValueBls φ (g1OfPointBls P0) Q0 * ateMillerValueBls φ (g1OfPointBls P1) Q1 := by
    unfold ateMillerValueBls
    rw [hP0, hP1, ← map_mul]
    exact congrArg φ hfac
  have hProdK :
      ateExecBls φ (g1OfPointBls P0) Q0 * ateExecBls φ (g1OfPointBls P1) Q1 = 1 := by
    unfold ateExecBls
    rw [← mul_pow, ← hfacK]
    exact hFinal φ hφf hφc
  have hm0 : ateMillerValueBls φ (g1OfPointBls P0) Q0 ≠ 0 := by
    intro h0; rw [hfacK, h0, zero_mul] at hφf; exact hφf rfl
  have hm1 : ateMillerValueBls φ (g1OfPointBls P1) Q1 ≠ 0 := by
    intro h1; rw [hfacK, h1, mul_zero] at hφf; exact hφf rfl
  refine ⟨hProdK, ?_⟩
  apply Subtype.ext
  apply Units.ext
  rw [Subgroup.coe_mul, Units.val_mul, ateExecGTBls_val _ _ _ hm0, ateExecGTBls_val _ _ _ hm1]
  exact hProdK

/-- **BLS12-381 check theorem for the derived `Bls12381BilinearPairing`** (injective `φ`). -/
theorem pairingCheckAffineBLS12381_bilinear {K : Type} [Field K]
    (φ : ZModFp12 bls12381Fp 1 →+* K) (hφ : Function.Injective φ) (S : G2Point → Prop)
    (hS : ∀ Q, S Q → OptimalAteBilinearBLS12381 φ Q)
    {pair : AffinePairBLS12381} (Q0 Q1 : {Q : G2Point // S Q}) {c : Fp12}
    (h : pairingCheckAffineBLS12381 bls12381PairingParams pair Q0.1 Q1.1 c = 1) :
    ∃ P0 P1 : blsCurve.Point,
      g1OfPointBls P0 = (decodeAffineG1BLS12381 bls12381PairingParams pair.a).point ∧
      g1OfPointBls P1 = (decodeAffineG1BLS12381 bls12381PairingParams pair.b).point ∧
      (ateBilinearPairingBls φ S hS).InPrimeSubgroupG1 P0 ∧
      (ateBilinearPairingBls φ S hS).InPrimeSubgroupG1 P1 ∧
      (ateBilinearPairingBls φ S hS).e P0 Q0 * (ateBilinearPairingBls φ S hS).e P1 Q1 = 1 := by
  obtain ⟨_, _, _, _, _, _, hfCan, hfNe, hcCan, hcNe, _⟩ := pairingCheckAffineBLS12381_sound.{0} h
  obtain ⟨P0, P1, hP0, hP1, hr0, hr1, hK⟩ := pairingCheckAffineBLS12381_ate_product h
  have : NeZero bls12381Fp := ⟨by decide⟩
  have hz : ∀ {a : Fp12}, fp12Canonical bls12381Fp a = true → a ≠ fp12Zero →
      φ (fp12ToZMod bls12381Fp 1 a) ≠ 0 := by
    intro a ha hne h0
    apply hne
    apply fp12ToZMod_inj (xi0 := 1) ha (fp12Zero_canonical (by decide))
    rw [fp12ToZMod_zero]
    exact hφ (by rw [h0, map_zero])
  exact ⟨P0, P1, hP0, hP1, hr0, hr1, (hK φ (hz hfCan hfNe) (hz hcCan hcNe)).2⟩

end Bls12381Pairing

end IxCCAiur.Compression.PairingBilinear
