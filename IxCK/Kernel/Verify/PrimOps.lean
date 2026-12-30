module

public import IxCK.Kernel.Checker.PrimOps
public import IxCK.Kernel.Verify.IndexedEnv
public import IxCK.Kernel.Verify.StrLitExpr

set_option linter.unusedSimpArgs false

public section

/-!
# Correctness proofs for pure first-order non-`Nat` primitive operations

Proves exact semantic agreement between the pure first-order helpers in
`IxCK/Kernel/Checker/PrimOps.lean` and Lean's `Int`, `BitVec`, `String`, and
`Char` specifications, plus `EnvAgree`/monotonicity lemmas for the four
output-constructor capability predicates and the non-circularity key guard.
-/

namespace Ix.Kernel

/-! ## Elementary `Nat.beq` / `Nat.ble` / `Nat.blt` helpers -/

private theorem ble_iff_le {a b : Nat} : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem blt_iff_lt {a b : Nat} : Nat.blt a b = true ↔ a < b :=
  ble_iff_le

private theorem ble_eq_false_of_not_le {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true hb) h

private theorem blt_eq_false_of_not_lt {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false :=
  ble_eq_false_of_not_le h

private theorem natBeq_iff_eq {a b : Nat} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

private theorem primNatBeq_eq_false_of_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! ## `SignedNat` and `mkIntExpr` lemmas -/

theorem SignedNat.toInt_zero (neg : Bool) : (SignedNat.mk neg 0).toInt = 0 := by
  simp [SignedNat.toInt]

theorem SignedNat.toInt_false (n : Nat) : (SignedNat.mk false n).toInt = Int.ofNat n := by
  by_cases hn : n = 0
  · subst hn; simp [SignedNat.toInt]
  · simp [SignedNat.toInt, hn]

theorem SignedNat.toInt_true (n : Nat) : (SignedNat.mk true n).toInt = -(Int.ofNat n) := by
  by_cases hn : n = 0
  · subst hn; simp [SignedNat.toInt]
  · simp [SignedNat.toInt, hn]

theorem SignedNat.toInt_norm (neg : Bool) (mag : Nat) :
    (SignedNat.norm neg mag).toInt = (SignedNat.mk neg mag).toInt := by
  unfold SignedNat.norm
  by_cases h0 : mag = 0
  · subst h0; simp [SignedNat.toInt]
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]

theorem SignedNat.toInt_ofInt (z : Int) : (SignedNat.ofInt z).toInt = z := by
  cases z with
  | ofNat n => exact SignedNat.toInt_false n
  | negSucc k =>
    rw [SignedNat.ofInt, SignedNat.toInt_true]
    rfl

theorem mkIntExpr_eq (s : SignedNat) : mkIntExpr (md := md) s = intLitExpr s.toInt := by
  unfold mkIntExpr
  by_cases h0 : s.mag = 0
  · rw [if_pos (natBeq_iff_eq.mpr h0)]
    have hti : s.toInt = 0 := by simp [SignedNat.toInt, h0]
    rw [hti]; rfl
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    cases hs : s.neg with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hti : s.toInt = Int.ofNat s.mag := by
        cases s with | mk ng mg =>
          simp only at hs h0; subst hs; exact SignedNat.toInt_false mg
      rw [hti]; rfl
    | true =>
      simp only [↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, s.mag = k + 1 := ⟨s.mag - 1, by omega⟩
      have hti : s.toInt = Int.negSucc k := by
        cases s with | mk ng mg =>
          simp only at hs hk; subst hs; subst hk
          rw [SignedNat.toInt_true]; rfl
      rw [hti, hk, Nat.add_sub_cancel]; rfl

private theorem isSome_of_natIndOk {o : Option (ConstantInfo md)} (h : natIndOk o = true) :
    o.isSome = true := by cases o with | none => exact nomatch h | some _ => rfl

private theorem isSome_of_natZeroOk {o : Option (ConstantInfo md)} (h : natZeroOk o = true) :
    o.isSome = true := by cases o with | none => exact nomatch h | some _ => rfl

private theorem isSome_of_natSuccOk {o : Option (ConstantInfo md)} (h : natSuccOk o = true) :
    o.isSome = true := by cases o with | none => exact nomatch h | some _ => rfl

theorem mkIntExpr_constsResolve {env : Env md} (s : SignedNat)
    (h : intCtorsSupported env = true) :
    (mkIntExpr s).constsResolve env = true := by
  unfold intCtorsSupported natLitSupported at h
  simp only [Bool.and_eq_true] at h
  have hn := isSome_of_natIndOk h.1.1.1.1
  have hnz := isSome_of_natZeroOk h.1.1.1.2
  have hns := isSome_of_natSuccOk h.1.1.2
  unfold mkIntExpr
  split
  · simp [Expr.constsResolve, hn, hnz, hns, h.1.2]
  · split
    · simp [Expr.constsResolve, hn, hnz, hns, h.2]
    · simp [Expr.constsResolve, hn, hnz, hns, h.1.2]

/-! ## All 10 `Int` primitive operation correctness proofs -/

theorem primIntNeg_toInt (a : SignedNat) : (primIntNeg a).toInt = -a.toInt := by
  unfold primIntNeg
  rw [SignedNat.toInt_norm]
  cases a with | mk ng mg =>
    cases ng
    · simp [SignedNat.toInt_true, SignedNat.toInt_false]
    · simp [SignedNat.toInt_true, SignedNat.toInt_false]

theorem primIntNatAbs_eq (a : SignedNat) : primIntNatAbs a = a.toInt.natAbs := by
  unfold primIntNatAbs
  cases a with | mk ng mg =>
    cases ng
    · rw [SignedNat.toInt_false]; rfl
    · rw [SignedNat.toInt_true, Int.natAbs_neg]; rfl

theorem primIntAdd_toInt (a b : SignedNat) : (primIntAdd a b).toInt = a.toInt + b.toInt := by
  unfold primIntAdd
  cases a with | mk sa na =>
  cases b with | mk sb nb =>
  dsimp only
  have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
      (SignedNat.mk sa na).toInt := by
    by_cases h0 : na = 0
    · subst h0; simp [SignedNat.toInt]
    · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
  have hsb : (SignedNat.mk (if Nat.beq nb 0 then false else sb) nb).toInt =
      (SignedNat.mk sb nb).toInt := by
    by_cases h0 : nb = 0
    · subst h0; simp [SignedNat.toInt]
    · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
  rw [← hsa, ← hsb]
  generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
  generalize hb' : (if Nat.beq nb 0 then false else sb) = sb'
  cases sa' <;> cases sb'
  · simp [boolEqFO, SignedNat.toInt_norm, SignedNat.toInt_false]
  · rw [if_neg (by decide)]
    by_cases hle : na ≤ nb
    · rw [if_pos (Nat.ble_eq_true_of_le hle), SignedNat.toInt_norm,
        SignedNat.toInt_true, SignedNat.toInt_false, SignedNat.toInt_true]
      simp only [Int.ofNat_eq_natCast]; omega
    · rw [if_neg (by rw [ble_eq_false_of_not_le hle]; decide), SignedNat.toInt_norm,
        SignedNat.toInt_false, SignedNat.toInt_false, SignedNat.toInt_true]
      simp only [Int.ofNat_eq_natCast]; omega
  · rw [if_neg (by decide)]
    by_cases hle : na ≤ nb
    · rw [if_pos (Nat.ble_eq_true_of_le hle), SignedNat.toInt_norm,
        SignedNat.toInt_false, SignedNat.toInt_true, SignedNat.toInt_false]
      simp only [Int.ofNat_eq_natCast]; omega
    · rw [if_neg (by rw [ble_eq_false_of_not_le hle]; decide), SignedNat.toInt_norm,
        SignedNat.toInt_true, SignedNat.toInt_true, SignedNat.toInt_false]
      simp only [Int.ofNat_eq_natCast]; omega
  · simp [boolEqFO, SignedNat.toInt_norm, SignedNat.toInt_true]
    omega

theorem primIntSub_toInt (a b : SignedNat) : (primIntSub a b).toInt = a.toInt - b.toInt := by
  unfold primIntSub
  rw [primIntAdd_toInt, primIntNeg_toInt]
  omega

theorem primIntMul_toInt (a b : SignedNat) : (primIntMul a b).toInt = a.toInt * b.toInt := by
  unfold primIntMul
  cases a with | mk sa na =>
  cases b with | mk sb nb =>
  dsimp only
  have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
      (SignedNat.mk sa na).toInt := by
    by_cases h0 : na = 0
    · subst h0; simp [SignedNat.toInt]
    · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
  have hsb : (SignedNat.mk (if Nat.beq nb 0 then false else sb) nb).toInt =
      (SignedNat.mk sb nb).toInt := by
    by_cases h0 : nb = 0
    · subst h0; simp [SignedNat.toInt]
    · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
  rw [← hsa, ← hsb]
  generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
  generalize hb' : (if Nat.beq nb 0 then false else sb) = sb'
  rw [SignedNat.toInt_norm]
  cases sa' <;> cases sb'
  · simp only [boolEqFO, Bool.not_true, Bool.not_false, SignedNat.toInt_false]; rfl
  · simp only [boolEqFO, Bool.not_true, Bool.not_false, SignedNat.toInt_true,
      SignedNat.toInt_false, Int.mul_neg]; rfl
  · simp only [boolEqFO, Bool.not_true, Bool.not_false, SignedNat.toInt_true,
      SignedNat.toInt_false, Int.neg_mul]; rfl
  · simp only [boolEqFO, Bool.not_true, Bool.not_false, SignedNat.toInt_false,
      SignedNat.toInt_true, Int.neg_mul, Int.mul_neg, Int.neg_neg]; rfl

private theorem int_divmod_unique_core {a b q r : Int}
    (h : a = b * q + r) (hr0 : 0 ≤ r) (hrb : r < b) :
    a.ediv b = q ∧ a.emod b = r := by
  have hbnz : b ≠ 0 := by omega
  have hmod : a.emod b = r := by
    change a % b = r
    rw [h, Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrb]
  have hdiv : a.ediv b = q := by
    change a / b = q
    rw [h, Int.mul_add_ediv_left _ _ hbnz, Int.ediv_eq_zero_of_lt hr0 hrb, Int.add_zero]
  exact ⟨hdiv, hmod⟩

private theorem int_neg_divmod_core {na nb : Nat} (hb : nb ≠ 0) :
    let r : Nat := if na % nb = 0 then 0 else nb - na % nb
    let q : Int := if na % nb = 0 then -(Int.ofNat (na / nb)) else -(Int.ofNat (na / nb + 1))
    (-(Int.ofNat na)).ediv (Int.ofNat nb) = q ∧
    (-(Int.ofNat na)).emod (Int.ofNat nb) = Int.ofNat r := by
  intro r q
  have hpos : 0 < nb := Nat.pos_of_ne_zero hb
  have hdm : na = nb * (na / nb) + na % nb := (Nat.div_add_mod na nb).symm
  have hlt : na % nb < nb := Nat.mod_lt na hpos
  have hdmZ : Int.ofNat na = Int.ofNat nb * Int.ofNat (na / nb) + Int.ofNat (na % nb) := by
    have hmul : Int.ofNat (nb * (na / nb)) = Int.ofNat nb * Int.ofNat (na / nb) := rfl
    have hadd : Int.ofNat (nb * (na / nb) + na % nb) =
        Int.ofNat (nb * (na / nb)) + Int.ofNat (na % nb) := rfl
    rw [← hmul, ← hadd, ← hdm]
  by_cases hr : na % nb = 0
  · simp only [r, q, hr, ↓reduceIte]
    have hmul : -(Int.ofNat na) = Int.ofNat nb * (-(Int.ofNat (na / nb))) + Int.ofNat 0 := by
      rw [Int.mul_neg, hdmZ, hr]; simp only [Int.ofNat_eq_natCast]; omega
    exact int_divmod_unique_core hmul
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)
  · simp only [r, q, hr, ↓reduceIte]
    have hmul : -(Int.ofNat na) =
        Int.ofNat nb * (-(Int.ofNat (na / nb + 1))) + Int.ofNat (nb - na % nb) := by
      rw [Int.mul_neg]
      have h1 : Int.ofNat nb * Int.ofNat (na / nb + 1) =
          Int.ofNat nb * Int.ofNat (na / nb) + Int.ofNat nb := by
        change Int.ofNat (nb * (na / nb + 1)) = Int.ofNat (nb * (na / nb) + nb)
        rw [Nat.mul_add, Nat.mul_one]
      simp only [Int.ofNat_eq_natCast] at h1 hdmZ ⊢
      omega
    exact int_divmod_unique_core hmul
      (by simp only [Int.ofNat_eq_natCast]; omega)
      (by simp only [Int.ofNat_eq_natCast]; omega)

theorem primIntEdiv_toInt (a b : SignedNat) :
    (primIntEdiv a b).toInt = a.toInt.ediv b.toInt := by
  unfold primIntEdiv
  cases a with | mk sa na =>
  cases b with | mk sb nb =>
  dsimp only
  by_cases hbz : nb = 0
  · subst hbz
    rw [if_pos (natBeq_iff_eq.mpr rfl), SignedNat.toInt_zero, SignedNat.toInt_zero]
    exact (Int.ediv_zero _).symm
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne hbz]; decide)]
    have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
        (SignedNat.mk sa na).toInt := by
      by_cases h0 : na = 0
      · subst h0; simp [SignedNat.toInt]
      · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    rw [← hsa]
    generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
    rw [SignedNat.toInt_norm]
    have hneg_ediv := (int_neg_divmod_core (na := na) hbz).1
    cases sb
    · rw [SignedNat.toInt_false]
      cases sa'
      · simp [boolEqFO, SignedNat.toInt_false]; rfl
      · simp only [boolEqFO, Bool.not_true, Bool.not_false, Bool.true_and, SignedNat.toInt_true]
        rw [hneg_ediv]
        by_cases hr : na % nb = 0
        · rw [if_neg (by rw [natBeq_iff_eq.mpr hr]; decide), if_pos hr]
        · rw [if_pos (by rw [primNatBeq_eq_false_of_ne hr]; decide), if_neg hr]
    · rw [SignedNat.toInt_true]
      have hedNeg : (SignedNat.mk sa' na).toInt.ediv (-(Int.ofNat nb)) =
          -((SignedNat.mk sa' na).toInt.ediv (Int.ofNat nb)) := Int.ediv_neg _ _
      rw [hedNeg]
      cases sa'
      · simp [boolEqFO, SignedNat.toInt_true, SignedNat.toInt_false]; rfl
      · simp only [boolEqFO, Bool.not_true, Bool.not_false, Bool.true_and,
          SignedNat.toInt_false, SignedNat.toInt_true]
        rw [hneg_ediv]
        by_cases hr : na % nb = 0
        · rw [if_neg (by rw [natBeq_iff_eq.mpr hr]; decide), if_pos hr, Int.neg_neg]
        · rw [if_pos (by rw [primNatBeq_eq_false_of_ne hr]; decide), if_neg hr, Int.neg_neg]

theorem primIntEmod_toInt (a b : SignedNat) :
    (primIntEmod a b).toInt = a.toInt.emod b.toInt := by
  unfold primIntEmod
  cases a with | mk sa na =>
  cases b with | mk sb nb =>
  dsimp only
  by_cases hbz : nb = 0
  · subst hbz
    rw [if_pos (natBeq_iff_eq.mpr rfl), SignedNat.toInt_norm, SignedNat.toInt_zero]
    exact (Int.emod_zero _).symm
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne hbz]; decide)]
    have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
        (SignedNat.mk sa na).toInt := by
      by_cases h0 : na = 0
      · subst h0; simp [SignedNat.toInt]
      · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    rw [← hsa]
    generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
    have hsb_indep : (SignedNat.mk sa' na).toInt.emod (SignedNat.mk sb nb).toInt =
        (SignedNat.mk sa' na).toInt.emod (Int.ofNat nb) := by
      cases sb
      · rw [SignedNat.toInt_false]
      · rw [SignedNat.toInt_true]; exact Int.emod_neg _ _
    rw [hsb_indep]
    have hneg_emod := (int_neg_divmod_core (na := na) hbz).2
    cases sa'
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, SignedNat.toInt_false]; rfl
    · simp only [Bool.true_and, SignedNat.toInt_true]
      rw [hneg_emod]
      by_cases hr : na % nb = 0
      · rw [if_neg (by rw [natBeq_iff_eq.mpr hr]; decide), if_pos hr, hr, SignedNat.toInt_false]
      · rw [if_pos (by rw [primNatBeq_eq_false_of_ne hr]; decide), if_neg hr, SignedNat.toInt_false]

private theorem int_bmod_bdiv_core (x : Int) (m r : Nat) (hm : m ≠ 0)
    (hr_eq : x % (m : Int) = (r : Int)) (hr_lt : r < m) :
    (x.bmod m = if (m + 1) / 2 ≤ r then -(Int.ofNat (m - r)) else Int.ofNat r) ∧
    (x.bdiv m = if (m + 1) / 2 ≤ r then x / (m : Int) + 1 else x / (m : Int)) := by
  have hdiv : ((m : Int) + 1) / 2 = Int.ofNat ((m + 1) / 2) := by
    simp only [Int.ofNat_eq_natCast]; omega
  constructor
  · simp only [Int.bmod, hr_eq, hdiv]
    by_cases hle : (m + 1) / 2 ≤ r
    · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_pos hle]
      simp only [Int.ofNat_eq_natCast]; omega
    · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega), if_neg hle]; rfl
  · simp only [Int.bdiv, hm, ↓reduceIte, hr_eq, hdiv]
    by_cases hle : (m + 1) / 2 ≤ r
    · rw [if_neg (by simp only [Int.ofNat_eq_natCast]; omega), if_pos hle]
    · rw [if_pos (by simp only [Int.ofNat_eq_natCast]; omega), if_neg hle]

theorem primIntBmod_toInt (a : SignedNat) (m : Nat) :
    (primIntBmod a m).toInt = a.toInt.bmod m := by
  unfold primIntBmod
  cases a with | mk sa na =>
  dsimp only
  by_cases hm : m = 0
  · subst hm
    rw [if_pos (natBeq_iff_eq.mpr rfl), SignedNat.toInt_norm]
    unfold Int.bmod
    simp only [Int.natCast_zero, Int.emod_zero, Int.sub_zero]
    split <;> rfl
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne hm]; decide)]
    have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
        (SignedNat.mk sa na).toInt := by
      by_cases h0 : na = 0
      · subst h0; simp [SignedNat.toInt]
      · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    rw [← hsa]
    generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
    let r : Nat := if sa' && !Nat.beq (na % m) 0 then m - na % m else na % m
    have hr_eq : (SignedNat.mk sa' na).toInt % (m : Int) = (r : Int) := by
      have hem := primIntEmod_toInt ⟨sa', na⟩ ⟨false, m⟩
      unfold primIntEmod at hem
      dsimp only at hem
      rw [if_neg (by rw [primNatBeq_eq_false_of_ne hm]; decide), SignedNat.toInt_false] at hem
      have hna0 : (if Nat.beq na 0 then false else sa') = sa' := by
        by_cases h0 : na = 0
        · subst h0; subst ha'; simp
        · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
      rw [hna0] at hem
      change (SignedNat.mk sa' na).toInt.emod (Int.ofNat m) = Int.ofNat r
      rw [← hem]
      by_cases hc : (sa' && !Nat.beq (na % m) 0) = true
      · simp only [r, hc, ↓reduceIte, SignedNat.toInt_false]
      · simp only [r, hc, Bool.false_eq_true, ↓reduceIte, SignedNat.toInt_false]
    have hr_lt : r < m := by
      have hlt := Nat.mod_lt na (Nat.pos_of_ne_zero hm)
      by_cases hc : (sa' && !Nat.beq (na % m) 0) = true
      · simp only [r, hc, ↓reduceIte]
        have hnz : na % m ≠ 0 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          intro hz; rw [natBeq_iff_eq.mpr hz] at hc; exact nomatch hc.2
        omega
      · simp only [r, hc, Bool.false_eq_true, ↓reduceIte]; exact hlt
    have hbm := (int_bmod_bdiv_core (SignedNat.mk sa' na).toInt m r hm hr_eq hr_lt).1
    rw [hbm]
    by_cases hle : (m + 1) / 2 ≤ r
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle, SignedNat.toInt_norm, SignedNat.toInt_true]
    · rw [if_neg (by rw [ble_eq_false_of_not_le hle]; decide), if_neg hle, SignedNat.toInt_false]

theorem primIntBdiv_toInt (a : SignedNat) (m : Nat) :
    (primIntBdiv a m).toInt = a.toInt.bdiv m := by
  unfold primIntBdiv
  cases a with | mk sa na =>
  dsimp only
  by_cases hm : m = 0
  · subst hm
    rw [if_pos (natBeq_iff_eq.mpr rfl), SignedNat.toInt_zero]
    simp [Int.bdiv]
  · rw [if_neg (by rw [primNatBeq_eq_false_of_ne hm]; decide)]
    have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
        (SignedNat.mk sa na).toInt := by
      by_cases h0 : na = 0
      · subst h0; simp [SignedNat.toInt]
      · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    rw [← hsa]
    generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
    have hna0 : (if Nat.beq na 0 then false else sa') = sa' := by
      by_cases h0 : na = 0
      · subst h0; subst ha'; simp
      · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
    let r : Nat := if sa' && !Nat.beq (na % m) 0 then m - na % m else na % m
    let q0 : Nat := if sa' && !Nat.beq (na % m) 0 then na / m + 1 else na / m
    have hr_eq : (SignedNat.mk sa' na).toInt % (m : Int) = (r : Int) := by
      have hem := primIntEmod_toInt ⟨sa', na⟩ ⟨false, m⟩
      unfold primIntEmod at hem; dsimp only at hem
      rw [if_neg (by rw [primNatBeq_eq_false_of_ne hm]; decide), SignedNat.toInt_false, hna0] at hem
      change (SignedNat.mk sa' na).toInt.emod (Int.ofNat m) = Int.ofNat r
      rw [← hem]
      by_cases hc : (sa' && !Nat.beq (na % m) 0) = true <;> simp [r, hc, SignedNat.toInt_false]
    have hq_eq : (SignedNat.norm sa' q0).toInt = (SignedNat.mk sa' na).toInt / (m : Int) := by
      have hed := primIntEdiv_toInt ⟨sa', na⟩ ⟨false, m⟩
      unfold primIntEdiv at hed; dsimp only at hed
      rw [if_neg (by rw [primNatBeq_eq_false_of_ne hm]; decide), SignedNat.toInt_false, hna0] at hed
      have hbool : (!boolEqFO sa' false) = sa' := by cases sa' <;> rfl
      rw [hbool] at hed
      exact hed
    have hr_lt : r < m := by
      have hlt := Nat.mod_lt na (Nat.pos_of_ne_zero hm)
      by_cases hc : (sa' && !Nat.beq (na % m) 0) = true
      · simp only [r, hc, ↓reduceIte]
        have hnz : na % m ≠ 0 := by
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
          intro hz; rw [natBeq_iff_eq.mpr hz] at hc; exact nomatch hc.2
        omega
      · simp only [r, hc, Bool.false_eq_true, ↓reduceIte]; exact hlt
    have hbd := (int_bmod_bdiv_core (SignedNat.mk sa' na).toInt m r hm hr_eq hr_lt).2
    rw [hbd]
    by_cases hle : (m + 1) / 2 ≤ r
    · rw [if_pos (Nat.ble_eq_true_of_le hle), if_pos hle, primIntAdd_toInt, hq_eq,
        SignedNat.toInt_false]; rfl
    · rw [if_neg (by rw [ble_eq_false_of_not_le hle]; decide), if_neg hle, hq_eq]

private theorem int_ofNat_pow (n e : Nat) : (Int.ofNat n) ^ e = Int.ofNat (n ^ e) := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, Nat.pow_succ, ih]; rfl

private theorem int_neg_pow_even (n k : Nat) : (-(Int.ofNat n)) ^ (2 * k) = Int.ofNat (n ^ (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, Int.pow_succ, Int.pow_succ, Nat.pow_succ, Nat.pow_succ, ih,
      Int.mul_neg, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rfl

theorem primIntPow_toInt (a : SignedNat) (e : Nat) : (primIntPow a e).toInt = a.toInt ^ e := by
  unfold primIntPow
  cases a with | mk sa na =>
  dsimp only
  have hsa : (SignedNat.mk (if Nat.beq na 0 then false else sa) na).toInt =
      (SignedNat.mk sa na).toInt := by
    by_cases h0 : na = 0
    · subst h0; simp [SignedNat.toInt]
    · rw [if_neg (by rw [primNatBeq_eq_false_of_ne h0]; decide)]
  rw [← hsa]
  generalize ha' : (if Nat.beq na 0 then false else sa) = sa'
  rw [SignedNat.toInt_norm]
  cases sa'
  · simp only [Bool.false_and, SignedNat.toInt_false]
    exact (int_ofNat_pow na e).symm
  · simp only [Bool.true_and, SignedNat.toInt_true]
    by_cases hodd : e % 2 = 1
    · rw [natBeq_iff_eq.mpr hodd, SignedNat.toInt_true]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      rw [Int.pow_succ, Nat.pow_succ, int_neg_pow_even, Int.mul_neg]; rfl
    · rw [primNatBeq_eq_false_of_ne hodd, SignedNat.toInt_false]
      obtain ⟨k, rfl⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      exact (int_neg_pow_even na k).symm

/-! ## `BitVec` primitive operation correctness proofs -/

theorem primBitVecToNat_eq (w n : Nat) : primBitVecToNat w n = n % 2 ^ w := rfl

theorem primBitVecUlt_eq (w l r : Nat) :
    primBitVecUlt w l r = decide (l % 2 ^ w < r % 2 ^ w) := by
  unfold primBitVecUlt
  dsimp only
  by_cases h : l % 2 ^ w < r % 2 ^ w
  · rw [blt_iff_lt.mpr h, decide_eq_true h]
  · rw [blt_eq_false_of_not_lt h, decide_eq_false h]

/-! ## `String` / `Char` primitive operation correctness proofs -/

theorem primBytesEq_eq (a b : String) :
    primBytesEq a.toByteArray.data.toList b.toByteArray.data.toList = (a == b) := by
  exact stringEqFO_eq a b

theorem primBytesLen_list : ∀ bs : List UInt8, primBytesLen bs = bs.length
  | [] => rfl
  | _ :: xs => by simp only [primBytesLen, List.length_cons, primBytesLen_list xs]

theorem primBytesLen_eq (s : String) :
    primBytesLen s.toByteArray.data.toList = s.utf8ByteSize := by
  rw [primBytesLen_list, Array.length_toList]
  rfl

theorem primBytesIsEmpty_eq (s : String) :
    primBytesIsEmpty s.toByteArray.data.toList = true ↔ s = "" := by
  constructor
  · intro h
    cases hbl : s.toByteArray.data.toList with
    | cons _ _ => rw [hbl] at h; exact nomatch h
    | nil =>
      apply String.toByteArray_inj.mp
      have h1 : (⟨s.toByteArray.data.toList.toArray⟩ : ByteArray) = s.toByteArray := by
        cases s.toByteArray; simp
      rw [← h1, hbl]; rfl
  · intro h; subst h; rfl

theorem primStringAppend_eq (s₁ s₂ : String) : primStringAppend s₁ s₂ = s₁ ++ s₂ := by
  apply String.toByteArray_inj.mp
  unfold primStringAppend
  have hL : (String.fromUTF8
      (ByteArray.mk (Array.mk
        (primBytesAppend s₁.toByteArray.data.toList s₂.toByteArray.data.toList)))
      (primStringAppend_valid s₁ s₂)).toByteArray =
      (primBytesAppend s₁.toByteArray.data.toList s₂.toByteArray.data.toList).toByteArray := by
    exact byteArray_mk_eq_toByteArray _
  rw [hL, primBytesAppend_eq, string_toByteArray_data_toList s₁, string_toByteArray_data_toList s₂,
    ← List.flatMap_append]
  have hR : (s₁ ++ s₂).toByteArray =
      ((s₁.toList ++ s₂.toList).flatMap String.utf8EncodeChar).toByteArray := by
    have h1 : s₁ ++ s₂ = String.ofList (s₁.toList ++ s₂.toList) := by
      have h2 : String.ofList (s₁ ++ s₂).toList = s₁ ++ s₂ := String.ofList_toList
      rw [String.toList_append] at h2
      exact h2.symm
    conv => lhs; rw [h1]
    rw [String.toByteArray_ofList, List.utf8Encode, ← byteArray_mk_eq_toByteArray]
  exact hR.symm

theorem primCharUtf8Size_eq (c : Char) : primCharUtf8Size c.toNat = c.utf8Size := by
  unfold primCharUtf8Size
  have hsz : c.utf8Size =
      if c.toNat ≤ 127 then 1
      else if c.toNat ≤ 2047 then 2
      else if c.toNat ≤ 65535 then 3
      else 4 := by
    simp only [Char.utf8Size, UInt32.le_iff_toNat_le, UInt32.toNat_ofNatLT]; rfl
  rw [hsz]
  by_cases h1 : c.toNat ≤ 127
  · rw [if_pos (Nat.ble_eq_true_of_le h1), if_pos h1]
  · rw [if_neg (by rw [ble_eq_false_of_not_le h1]; decide), if_neg h1]
    by_cases h2 : c.toNat ≤ 2047
    · rw [if_pos (Nat.ble_eq_true_of_le h2), if_pos h2]
    · rw [if_neg (by rw [ble_eq_false_of_not_le h2]; decide), if_neg h2]
      by_cases h3 : c.toNat ≤ 65535
      · rw [if_pos (Nat.ble_eq_true_of_le h3), if_pos h3]
      · rw [if_neg (by rw [ble_eq_false_of_not_le h3]; decide), if_neg h3]

private theorem char_toNat_lt_max (c : Char) : c.toNat < 1114112 := by
  have hv : c.val.toNat.isValidChar := c.valid
  change c.val.toNat < 1114112
  rcases hv with h1 | ⟨_, h2⟩ <;> omega

private theorem uint8_ofNat_toNat_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  rw [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

private theorem primUtf8LastGo_char_step (prev : Nat) (c : Char) (rest : List UInt8) :
    primUtf8LastGo prev (String.utf8EncodeChar c ++ rest) = primUtf8LastGo c.toNat rest := by
  have hmax : c.toNat < 1114112 := char_toNat_lt_max c
  have heq : String.utf8EncodeChar c =
      if c.toNat ≤ 127 then [UInt8.ofNat c.toNat]
      else if c.toNat ≤ 2047 then
        [UInt8.ofNat (c.toNat / 64 % 32 + 192), UInt8.ofNat (c.toNat % 64 + 128)]
      else if c.toNat ≤ 65535 then
        [UInt8.ofNat (c.toNat / 4096 % 16 + 224), UInt8.ofNat (c.toNat / 64 % 64 + 128),
         UInt8.ofNat (c.toNat % 64 + 128)]
      else
        [UInt8.ofNat (c.toNat / 262144 % 8 + 240), UInt8.ofNat (c.toNat / 4096 % 64 + 128),
         UInt8.ofNat (c.toNat / 64 % 64 + 128), UInt8.ofNat (c.toNat % 64 + 128)] := rfl
  rw [heq]
  generalize c.toNat = n at hmax ⊢
  by_cases h1 : n ≤ 127
  · rw [if_pos h1]
    simp only [List.cons_append, List.nil_append]
    conv => lhs; unfold primUtf8LastGo
    dsimp only
    rw [uint8_ofNat_toNat_lt (by omega), if_pos (blt_iff_lt.mpr (by omega))]
  · rw [if_neg h1]
    by_cases h2 : n ≤ 2047
    · rw [if_pos h2]
      simp only [List.cons_append, List.nil_append]
      conv => lhs; unfold primUtf8LastGo
      dsimp only
      have hb0 : (UInt8.ofNat (n / 64 % 32 + 192)).toNat = n / 64 % 32 + 192 :=
        uint8_ofNat_toNat_lt (by omega)
      have hb1 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
        uint8_ofNat_toNat_lt (by omega)
      rw [hb0, hb1,
        if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide),
        if_pos (blt_iff_lt.mpr (by omega))]
      have hmod : n / 64 % 32 = n / 64 := Nat.mod_eq_of_lt (by omega)
      have hcp : (n / 64 % 32 + 192 - 192) * 64 + (n % 64 + 128 - 128) = n := by
        rw [Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]; omega
      rw [hcp]
    · rw [if_neg h2]
      by_cases h3 : n ≤ 65535
      · rw [if_pos h3]
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold primUtf8LastGo
        dsimp only
        have hb0 : (UInt8.ofNat (n / 4096 % 16 + 224)).toNat = n / 4096 % 16 + 224 :=
          uint8_ofNat_toNat_lt (by omega)
        have hb1 : (UInt8.ofNat (n / 64 % 64 + 128)).toNat = n / 64 % 64 + 128 :=
          uint8_ofNat_toNat_lt (by omega)
        have hb2 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
          uint8_ofNat_toNat_lt (by omega)
        rw [hb0, hb1, hb2,
          if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide),
          if_pos (blt_iff_lt.mpr (by omega))]
        have hmod : n / 4096 % 16 = n / 4096 := Nat.mod_eq_of_lt (by omega)
        have hd1 : n / 64 = (n / 4096) * 64 + n / 64 % 64 := by
          have h := (Nat.div_add_mod (n / 64) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 64 = 64 * (n / 4096) + n / 64 % 64 at h
          omega
        have hd0 : n = (n / 64) * 64 + n % 64 := by
          have h := (Nat.div_add_mod n 64).symm; omega
        have hcp : (n / 4096 % 16 + 224 - 224) * 4096 + (n / 64 % 64 + 128 - 128) * 64 +
            (n % 64 + 128 - 128) = n := by
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]; omega
        rw [hcp]
      · rw [if_neg h3]
        simp only [List.cons_append, List.nil_append]
        conv => lhs; unfold primUtf8LastGo
        dsimp only
        have hb0 : (UInt8.ofNat (n / 262144 % 8 + 240)).toNat = n / 262144 % 8 + 240 :=
          uint8_ofNat_toNat_lt (by omega)
        have hb1 : (UInt8.ofNat (n / 4096 % 64 + 128)).toNat = n / 4096 % 64 + 128 :=
          uint8_ofNat_toNat_lt (by omega)
        have hb2 : (UInt8.ofNat (n / 64 % 64 + 128)).toNat = n / 64 % 64 + 128 :=
          uint8_ofNat_toNat_lt (by omega)
        have hb3 : (UInt8.ofNat (n % 64 + 128)).toNat = n % 64 + 128 :=
          uint8_ofNat_toNat_lt (by omega)
        rw [hb0, hb1, hb2, hb3,
          if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide),
          if_neg (by rw [blt_eq_false_of_not_lt (by omega)]; decide)]
        have hmod : n / 262144 % 8 = n / 262144 := Nat.mod_eq_of_lt (by omega)
        have hd2 : n / 4096 = (n / 262144) * 64 + n / 4096 % 64 := by
          have h := (Nat.div_add_mod (n / 4096) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 4096 = 64 * (n / 262144) + n / 4096 % 64 at h
          omega
        have hd1 : n / 64 = (n / 4096) * 64 + n / 64 % 64 := by
          have h := (Nat.div_add_mod (n / 64) 64).symm
          rw [Nat.div_div_eq_div_mul] at h
          change n / 64 = 64 * (n / 4096) + n / 64 % 64 at h
          omega
        have hd0 : n = (n / 64) * 64 + n % 64 := by
          have h := (Nat.div_add_mod n 64).symm; omega
        have hcp : (n / 262144 % 8 + 240 - 240) * 262144 + (n / 4096 % 64 + 128 - 128) * 4096 +
            (n / 64 % 64 + 128 - 128) * 64 + (n % 64 + 128 - 128) = n := by
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, hmod]
          omega
        rw [hcp]

private theorem primUtf8LastGo_flatMap :
    ∀ (cs : List Char) (prev : Nat),
      primUtf8LastGo prev (cs.flatMap String.utf8EncodeChar) =
        match cs.getLast? with
        | some c => c.toNat
        | none => prev
  | [], prev => rfl
  | c :: cs, prev => by
    rw [List.flatMap_cons, primUtf8LastGo_char_step prev c, primUtf8LastGo_flatMap cs c.toNat]
    cases cs with
    | nil => rfl
    | cons d ds => rfl

private theorem getLast?_toNat_eq_getLastD :
    ∀ (cs : List Char),
      (match cs.getLast? with | some c => c.toNat | none => 65) = (cs.getLastD 'A').toNat
  | [] => rfl
  | [_] => rfl
  | _ :: d :: ds => getLast?_toNat_eq_getLastD (d :: ds)

theorem primUtf8LastChar_eq (s : String) :
    primUtf8LastChar s.toByteArray.data.toList = (s.toList.getLastD 'A').toNat := by
  unfold primUtf8LastChar
  rw [string_toByteArray_data_toList, primUtf8LastGo_flatMap]
  exact getLast?_toNat_eq_getLastD s.toList

theorem utf8Buf_toString_of_chars (buf : Utf8Buf) (cs : List Char)
    (h : buf.bytes = cs.flatMap String.utf8EncodeChar) :
    buf.toString = String.ofList cs := by
  apply String.toByteArray_inj.mp
  unfold Utf8Buf.toString
  have hL : (String.fromUTF8 (ByteArray.mk (Array.mk buf.bytes)) buf.valid).toByteArray =
      buf.bytes.toByteArray :=
    byteArray_mk_eq_toByteArray buf.bytes
  rw [hL, h, String.toByteArray_ofList]; rw [List.utf8Encode, ← byteArray_mk_eq_toByteArray]

/-! ## Output-constructor capability agreement and monotonicity -/

theorem intCtorsSupportedIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    intCtorsSupportedIdx final limit = intCtorsSupported env := by
  unfold intCtorsSupportedIdx intCtorsSupported
  rw [natLitSupportedIdx_eq hag, hag intOfNatName, hag intNegSuccName]

theorem boolCtorsSupportedIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    boolCtorsSupportedIdx final limit = boolCtorsSupported env := by
  unfold boolCtorsSupportedIdx boolCtorsSupported
  rw [hag boolTrueName, hag boolFalseName]

theorem strToBASupportedIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    strToBASupportedIdx final limit = strToBASupported env := by
  unfold strToBASupportedIdx strToBASupported
  rw [strLitSupportedIdx_eq hag, hag byteArrayEmptyName]

theorem strDecEqSupportedIdx_eq {final : FinalTrie md} {limit : Nat} {env : Env md}
    (hag : EnvAgree final limit env) :
    strDecEqSupportedIdx final limit = strDecEqSupported env := by
  unfold strDecEqSupportedIdx strDecEqSupported
  rw [strLitSupportedIdx_eq hag, hag decidableIsTrueName, hag eqName, hag eqReflName]

private theorem isSome_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    {k : Key md} (h : (env.find? k).isSome = true) :
    (env'.find? k).isSome = true := by
  cases hf : env.find? k with
  | none => rw [hf] at h; exact nomatch h
  | some ci => rw [hext k ci hf]; rfl

theorem intCtorsSupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (hNat : natLitSupported env = true → natLitSupported env' = true)
    (h : intCtorsSupported env = true) : intCtorsSupported env' = true := by
  unfold intCtorsSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨hNat h.1.1, isSome_mono hext h.1.2⟩, isSome_mono hext h.2⟩

theorem boolCtorsSupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (h : boolCtorsSupported env = true) : boolCtorsSupported env' = true := by
  unfold boolCtorsSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨isSome_mono hext h.1, isSome_mono hext h.2⟩

theorem strToBASupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (hStr : strLitSupported env = true → strLitSupported env' = true)
    (h : strToBASupported env = true) : strToBASupported env' = true := by
  unfold strToBASupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨hStr h.1, isSome_mono hext h.2⟩

theorem strDecEqSupported_mono {env env' : Env md}
    (hext : ∀ k ci, env.find? k = some ci → env'.find? k = some ci)
    (hStr : strLitSupported env = true → strLitSupported env' = true)
    (h : strDecEqSupported env = true) : strDecEqSupported env' = true := by
  unfold strDecEqSupported at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨hStr h.1.1.1, isSome_mono hext h.1.1.2⟩, isSome_mono hext h.1.2⟩, isSome_mono hext h.2⟩

/-! ## Non-circularity key guard specifications -/

theorem keyIsEnabledPrimOpFO_none (k : Key md) :
    keyIsEnabledPrimOpFO PrimEnable.none k = false := by
  cases k <;> rfl

theorem keyIsEnabledPrimOpFO_not_int {p : PrimEnable} {k : Key md}
    (h : keyIsEnabledPrimOpFO p k = false) (hp : p.int = true) :
    k ∉ (intPrimOpNames : List (Key md)) := by
  intro hmem
  simp only [intPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [keyIsEnabledPrimOpFO, roleKey, Role.toIdx, hp] at h

theorem keyIsEnabledPrimOpFO_not_bitVec {p : PrimEnable} {k : Key md}
    (h : keyIsEnabledPrimOpFO p k = false) (hp : p.bitVec = true) :
    k ∉ (bitVecPrimOpNames : List (Key md)) := by
  intro hmem
  simp only [bitVecPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;>
    simp [keyIsEnabledPrimOpFO, roleKey, Role.toIdx, hp] at h

theorem keyIsEnabledPrimOpFO_not_str {p : PrimEnable} {k : Key md}
    (h : keyIsEnabledPrimOpFO p k = false) (hp : p.str = true) :
    k ∉ (strPrimOpNames : List (Key md)) := by
  intro hmem
  simp only [strPrimOpNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [keyIsEnabledPrimOpFO, roleKey, Role.toIdx, hp] at h

theorem constListTouchesPrimOpFO_false {p : PrimEnable} :
    ∀ {cis : List (ConstantInfo md)},
      constListTouchesPrimOpFO p cis = false →
      ∀ ci ∈ cis, keyIsEnabledPrimOpFO p ci.name = false
  | [], _, _, hm => nomatch hm
  | ci :: rest, h, ci', hm => by
    unfold constListTouchesPrimOpFO at h
    rw [Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact h.1
    · exact constListTouchesPrimOpFO_false h.2 ci' hrest

theorem isPrimArity1Role_none (r : Role) : isPrimArity1Role PrimEnable.none r = false := by
  unfold isPrimArity1Role PrimEnable.none
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem isPrimArity2Role_none (r : Role) : isPrimArity2Role PrimEnable.none r = false := by
  unfold isPrimArity2Role PrimEnable.none
  dsimp only
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

theorem isPrimArity3Role_none (r : Role) : isPrimArity3Role PrimEnable.none r = false := by
  unfold isPrimArity3Role PrimEnable.none
  split <;> rfl

theorem isPrimRedCandidate_none (e : Expr md) :
    isPrimRedCandidate PrimEnable.none e = false := by
  cases e <;> try rfl
  rename_i f _
  cases f <;> try rfl
  · rename_i c us
    cases us <;> try rfl
    cases c <;> try rfl
    exact isPrimArity1Role_none _
  · rename_i f₁ _
    cases f₁ <;> try rfl
    · rename_i c us
      cases us <;> try rfl
      cases c <;> try rfl
      exact isPrimArity2Role_none _
    · rename_i f₂ _
      cases f₂ <;> try rfl
      rename_i c us
      cases us <;> try rfl
      cases c <;> try rfl
      exact isPrimArity3Role_none _

theorem classifyPrimRedFO_none (e : Expr md) :
    classifyPrimRedFO PrimEnable.none e = .none := by
  cases e <;> try rfl
  rename_i f _
  cases f <;> try rfl
  · rename_i c us
    cases us <;> try rfl
    cases c <;> try rfl
    simp only [classifyPrimRedFO, isPrimArity1Role_none]; rfl
  · rename_i f₁ _
    cases f₁ <;> try rfl
    · rename_i c us
      cases us <;> try rfl
      cases c <;> try rfl
      simp only [classifyPrimRedFO, isPrimArity2Role_none]; rfl
    · rename_i f₂ _
      cases f₂ <;> try rfl
      rename_i c us
      cases us <;> try rfl
      cases c <;> try rfl
      simp only [classifyPrimRedFO, isPrimArity3Role_none]; rfl

/-! ## Shallow syntactic matcher specifications -/

theorem classifyPrimRedFO_un1 {p : PrimEnable} {e a : Expr md} {r : Role}
    (h : classifyPrimRedFO p e = .un1 r a) :
    e = .app (.const (.role r) []) a ∧ isPrimArity1Role p r = true := by
  cases e with
  | app f a₀ =>
    cases f with
    | const k us =>
      cases us with
      | nil =>
        cases k with
        | role r₀ =>
          unfold classifyPrimRedFO at h; dsimp only at h
          split at h
          · rename_i hok
            obtain ⟨rfl, rfl⟩ := PrimRedClass.un1.inj h
            exact ⟨rfl, hok⟩
          · exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | app f₁ a₁ =>
      cases f₁ with
      | const k us =>
        cases us with
        | nil =>
          cases k with
          | role _ =>
            unfold classifyPrimRedFO at h; dsimp only at h
            split at h <;> exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | app f₂ a₂ =>
        cases f₂ with
        | const k us =>
          cases us with
          | nil =>
            cases k with
            | role _ =>
              unfold classifyPrimRedFO at h; dsimp only at h
              split at h <;> exact nomatch h
            | _ => exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem classifyPrimRedFO_bin2 {p : PrimEnable} {e a b : Expr md} {r : Role}
    (h : classifyPrimRedFO p e = .bin2 r a b) :
    e = .app (.app (.const (.role r) []) a) b ∧ isPrimArity2Role p r = true := by
  cases e with
  | app f b₀ =>
    cases f with
    | const k us =>
      cases us with
      | nil =>
        cases k with
        | role _ =>
          unfold classifyPrimRedFO at h; dsimp only at h
          split at h <;> exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | app f₁ a₀ =>
      cases f₁ with
      | const k us =>
        cases us with
        | nil =>
          cases k with
          | role r₀ =>
            unfold classifyPrimRedFO at h; dsimp only at h
            split at h
            · rename_i hok
              obtain ⟨rfl, rfl, rfl⟩ := PrimRedClass.bin2.inj h
              exact ⟨rfl, hok⟩
            · exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | app f₂ a₂ =>
        cases f₂ with
        | const k us =>
          cases us with
          | nil =>
            cases k with
            | role _ =>
              unfold classifyPrimRedFO at h; dsimp only at h
              split at h <;> exact nomatch h
            | _ => exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem classifyPrimRedFO_tri3 {p : PrimEnable} {e a b c : Expr md} {r : Role}
    (h : classifyPrimRedFO p e = .tri3 r a b c) :
    e = .app (.app (.app (.const (.role r) []) a) b) c ∧ isPrimArity3Role p r = true := by
  cases e with
  | app f c₀ =>
    cases f with
    | const k us =>
      cases us with
      | nil =>
        cases k with
        | role _ =>
          unfold classifyPrimRedFO at h; dsimp only at h
          split at h <;> exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | app f₁ b₀ =>
      cases f₁ with
      | const k us =>
        cases us with
        | nil =>
          cases k with
          | role _ =>
            unfold classifyPrimRedFO at h; dsimp only at h
            split at h <;> exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | app f₂ a₀ =>
        cases f₂ with
        | const k us =>
          cases us with
          | nil =>
            cases k with
            | role r₀ =>
              unfold classifyPrimRedFO at h; dsimp only at h
              split at h
              · rename_i hok
                obtain ⟨rfl, rfl, rfl, rfl⟩ := PrimRedClass.tri3.inj h
                exact ⟨rfl, hok⟩
              · exact nomatch h
            | _ => exact nomatch h
          | _ => exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchIntCtorFO_ofNat {e a : Expr md} (h : matchIntCtorFO e = .ofNat a) :
    e = .app (.const intOfNatName []) a := by
  cases e with
  | app f a₀ =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold matchIntCtorFO at h; dsimp only at h
        split at h
        · rename_i hk
          rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
          obtain rfl := IntCtorShape.ofNat.inj h; rfl
        · split at h <;> exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchIntCtorFO_negSucc {e a : Expr md} (h : matchIntCtorFO e = .negSucc a) :
    e = .app (.const intNegSuccName []) a := by
  cases e with
  | app f a₀ =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold matchIntCtorFO at h; dsimp only at h
        split at h
        · exact nomatch h
        · split at h
          · rename_i _ hk
            rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
            obtain rfl := IntCtorShape.negSucc.inj h; rfl
          · exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchBvOfNatFO_some {e : Expr md} {p : BvOfNatParts md}
    (h : matchBvOfNatFO e = some p) :
    e = .app (.app (.const bitVecOfNatName []) p.width) p.val := by
  cases e with
  | app f₁ nE =>
    cases f₁ with
    | app f₀ wE =>
      cases f₀ with
      | const c us =>
        cases us with
        | nil =>
          unfold matchBvOfNatFO at h; dsimp only at h
          split at h
          · rename_i hk
            rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
            obtain rfl := Option.some.inj h; rfl
          · exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchCharOfNatFO_some {e a : Expr md} (h : matchCharOfNatFO e = some a) :
    e = .app (.const charOfNatName []) a := by
  cases e with
  | app f a₀ =>
    cases f with
    | const c us =>
      cases us with
      | nil =>
        unfold matchCharOfNatFO at h; dsimp only at h
        split at h
        · rename_i hk
          rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
          obtain rfl := Option.some.inj h; rfl
        · exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem isLevelZero1FO_eq_true {us : List Level} (h : isLevelZero1FO us = true) :
    us = [.zero] := by
  cases us with
  | nil => exact nomatch h
  | cons u rest =>
    cases rest with
    | cons _ _ => exact nomatch h
    | nil =>
      cases u with
      | zero => rfl
      | _ => exact nomatch h

theorem isCharConstFO_eq_true {e : Expr md} (h : isCharConstFO e = true) :
    e = .const charName [] := by
  cases e with
  | const c us =>
    cases us with
    | nil =>
      unfold isCharConstFO at h; dsimp only at h
      rw [keyEqFO_eq, beq_iff_eq] at h; subst h; rfl
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchCharListHeadFO_nil {e tyE : Expr md}
    (h : matchCharListHeadFO e = .nil tyE) :
    e = .app (.const listNilName [.zero]) tyE := by
  cases e with
  | app f₁ lastArg =>
    cases f₁ with
    | const c us =>
      unfold matchCharListHeadFO at h; dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨hu, hk⟩ := Bool.and_eq_true _ _ |>.mp hc
        obtain rfl := isLevelZero1FO_eq_true hu
        rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
        obtain rfl := CharListStep.nil.inj h; rfl
      · exact nomatch h
    | app f₂ chE =>
      cases f₂ with
      | app head tyE' =>
        cases head with
        | const _ _ =>
          unfold matchCharListHeadFO at h; dsimp only at h
          split at h <;> exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem matchCharListHeadFO_cons {e tyE chE tlE : Expr md}
    (h : matchCharListHeadFO e = .cons tyE chE tlE) :
    e = .app (.app (.app (.const listConsName [.zero]) tyE) chE) tlE := by
  cases e with
  | app f₁ lastArg =>
    cases f₁ with
    | const c us =>
      unfold matchCharListHeadFO at h; dsimp only at h
      split at h <;> exact nomatch h
    | app f₂ chE₀ =>
      cases f₂ with
      | app head tyE₀ =>
        cases head with
        | const c us =>
          unfold matchCharListHeadFO at h; dsimp only at h
          split at h
          · rename_i hc
            obtain ⟨hu, hk⟩ := Bool.and_eq_true _ _ |>.mp hc
            obtain rfl := isLevelZero1FO_eq_true hu
            rw [keyEqFO_eq, beq_iff_eq] at hk; subst hk
            obtain ⟨rfl, rfl, rfl⟩ := CharListStep.cons.inj h; rfl
          · exact nomatch h
        | _ => exact nomatch h
      | _ => exact nomatch h
    | _ => exact nomatch h
  | _ => exact nomatch h

theorem natLitSupported_of_intCtorsSupported {env : Env md}
    (h : intCtorsSupported env = true) : natLitSupported env = true := by
  unfold intCtorsSupported at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem natLitSupported_of_strLitSupported {env : Env md}
    (h : strLitSupported env = true) : natLitSupported env = true := by
  unfold strLitSupported at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem strLitSupported_of_strToBASupported {env : Env md}
    (h : strToBASupported env = true) : strLitSupported env = true := by
  unfold strToBASupported at h
  exact (Bool.and_eq_true _ _ |>.mp h).1

theorem strLitSupported_of_strDecEqSupported {env : Env md}
    (h : strDecEqSupported env = true) : strLitSupported env = true := by
  unfold strDecEqSupported at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

end Ix.Kernel
