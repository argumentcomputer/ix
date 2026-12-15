import IxMP.Curve.Ed25519
import IxMP.Field.Curve25519Proof

/-!
# Soundness Proofs for Ed25519 Twisted Edwards Curve (`IxMP.Curve.Ed25519Proof`)

Formal group-law, canonicality, curve-invariant, and exponentiation proofs for
`IxMP.Curve.Ed25519` via an exact `Int`-mod-`p25519Nat` algebraic bridge:

- **Canonicality**: `canonical_zero`, `canonical_neg`, `canonical_ctSelect`, `canonical_add`,
  `canonical_double`, `canonical_scalarMul`.
- **Group & projective laws**: `eq_iff_projEq`, `neg_neg`, `add_comm`, `add_zero_left`,
  `add_zero_right`, `double_zero`, `add_neg_self`.
- **Curve invariants**: `onCurve_zero`, `onCurve_neg`, `onCurve_quartic`, `onCurve_double`.
- **RFC 8032 decompression exponentiation**: `powP58_spec` certifying
  `z^((p - 5) / 8) mod (2^255 - 19)`.
-/

set_option autoImplicit false

namespace IxMP.Curve.Ed25519

open IxMP.Fixed
open IxMP.Field
open IxMP.Field.Curve25519

/-! ## `Int`-mod-`p25519Nat` Algebraic Bridge -/

private abbrev pI : Int := (p25519Nat : Int)

private def iVal (x : U256) : Int := (x.toNat : Int)

private theorem pI_pos : (0 : Int) < pI :=
  Int.ofNat_lt.mpr p25519_pos

private theorem pI_ne_zero : pI ≠ 0 :=
  Int.ne_of_gt pI_pos

theorem edD_lt_p : edD.toNat < p25519Nat := by
  unfold edD p25519Nat U256.toNat
  decide

private theorem natMod_iff_intMod {a b : Nat} :
    a % p25519Nat = b % p25519Nat ↔ (a : Int) % pI = (b : Int) % pI := by
  constructor
  · intro h; exact congrArg Int.ofNat h
  · intro h; exact Int.ofNat.inj h

private theorem natMod_mul_iff_intMod {a b c d : U256} :
    (a.toNat * b.toNat) % p25519Nat = (c.toNat * d.toNat) % p25519Nat ↔
      (iVal a * iVal b) % pI = (iVal c * iVal d) % pI := by
  rw [natMod_iff_intMod, Int.natCast_mul, Int.natCast_mul]
  rfl

private theorem modI_eq_iff_sub_zero (a b : Int) :
    a % pI = b % pI ↔ (a - b) % pI = 0 := by
  constructor
  · intro h
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  · intro h
    have h1 : (a % pI - b % pI) % pI = 0 := by
      rw [← Int.sub_emod]; exact h
    have ha0 := Int.emod_nonneg a pI_ne_zero
    have hb0 := Int.emod_nonneg b pI_ne_zero
    have haLt := Int.emod_lt_of_pos a pI_pos
    have hbLt := Int.emod_lt_of_pos b pI_pos
    by_cases hle : b % pI ≤ a % pI
    · have hEq := Int.emod_eq_of_lt (a := a % pI - b % pI) (b := pI) (by omega) (by omega)
      rw [hEq] at h1
      omega
    · have h2 : (a % pI - b % pI + pI) % pI = 0 := by
        rw [Int.add_emod_right]; exact h1
      have hEq := Int.emod_eq_of_lt (a := a % pI - b % pI + pI) (b := pI) (by omega) (by omega)
      rw [hEq] at h2
      omega

private theorem modI_add {a1 a2 b1 b2 : Int}
    (h1 : a1 % pI = a2 % pI) (h2 : b1 % pI = b2 % pI) :
    (a1 + b1) % pI = (a2 + b2) % pI := by
  rw [Int.add_emod, h1, h2, ← Int.add_emod]

private theorem modI_sub {a1 a2 b1 b2 : Int}
    (h1 : a1 % pI = a2 % pI) (h2 : b1 % pI = b2 % pI) :
    (a1 - b1) % pI = (a2 - b2) % pI := by
  rw [Int.sub_emod, h1, h2, ← Int.sub_emod]

private theorem modI_neg {a1 a2 : Int} (h1 : a1 % pI = a2 % pI) :
    (-a1) % pI = (-a2) % pI := by
  rw [← Int.zero_sub a1, ← Int.zero_sub a2]
  exact modI_sub rfl h1

private theorem modI_mul {a1 a2 b1 b2 : Int}
    (h1 : a1 % pI = a2 % pI) (h2 : b1 % pI = b2 % pI) :
    (a1 * b1) % pI = (a2 * b2) % pI := by
  rw [Int.mul_emod, h1, h2, ← Int.mul_emod]

private theorem iVal_zero : iVal Curve25519.zero = 0 := rfl

private theorem iVal_one : iVal Curve25519.one = 1 := rfl

private theorem iVal_add {a b : U256} (ha : a.toNat < p25519Nat) (hb : b.toNat < p25519Nat) :
    iVal (Curve25519.add a b) % pI = (iVal a + iVal b) % pI := by
  unfold iVal pI
  rw [(add_spec ha hb).1, Int.natCast_emod, Int.natCast_add, Int.emod_emod]

private theorem iVal_sub {a b : U256} (ha : a.toNat < p25519Nat) (hb : b.toNat < p25519Nat) :
    iVal (Curve25519.sub a b) % pI = (iVal a - iVal b) % pI := by
  unfold iVal pI
  rw [(sub_spec ha hb).1, Int.natCast_emod]
  have hcast :
      ((a.toNat + p25519Nat - b.toNat : Nat) : Int) =
        (a.toNat : Int) - (b.toNat : Int) + (p25519Nat : Int) := by
    omega
  rw [hcast, Int.add_emod_right, Int.emod_emod]

private theorem iVal_neg {a : U256} (ha : a.toNat < p25519Nat) :
    iVal (Curve25519.neg a) % pI = (-iVal a) % pI := by
  have h := iVal_sub zero_lt_p ha
  unfold Curve25519.neg
  change iVal (Curve25519.sub Curve25519.zero a) % pI = _
  rw [h, iVal_zero, Int.zero_sub]

private theorem iVal_mul (a b : U256) :
    iVal (Curve25519.mul a b) % pI = (iVal a * iVal b) % pI := by
  unfold iVal pI
  rw [(mul_spec a b).1, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem iVal_sqr (a : U256) :
    iVal (Curve25519.sqr a) % pI = (iVal a * iVal a) % pI := by
  unfold iVal pI
  rw [(sqr_spec a).1, Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

private theorem iVal_edK : iVal edK % pI = (2 * iVal edD) % pI := by
  unfold edK
  rw [iVal_add edD_lt_p edD_lt_p]
  have h2 : iVal edD + iVal edD = 2 * iVal edD := by omega
  rw [h2]

private theorem fe_neg_neg {a : U256} (ha : a.toNat < p25519Nat) :
    Curve25519.neg (Curve25519.neg a) = a := by
  apply U256.toNat_inj
  have h1 := neg_spec ha
  have h2 := neg_spec h1.2
  rw [h2.1, h1.1]
  by_cases ha0 : a.toNat = 0
  · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · have hlt : p25519Nat - a.toNat < p25519Nat := by omega
    rw [Nat.mod_eq_of_lt hlt, show p25519Nat - (p25519Nat - a.toNat) = a.toNat by omega,
      Nat.mod_eq_of_lt ha]

private theorem fe_mul_comm (a b : U256) :
    Curve25519.mul a b = Curve25519.mul b a := by
  apply U256.toNat_inj
  rw [(mul_spec a b).1, (mul_spec b a).1, Nat.mul_comm]

private theorem fe_mul_assoc_swap (a k b : U256) :
    Curve25519.mul (Curve25519.mul a k) b = Curve25519.mul (Curve25519.mul b k) a := by
  apply U256.toNat_inj
  rw [(mul_spec _ b).1, (mul_spec a k).1, (mul_spec _ a).1, (mul_spec b k).1,
    Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_right_comm a.toNat k.toNat b.toNat,
    Nat.mul_comm a.toNat b.toNat, Nat.mul_right_comm b.toNat a.toNat k.toNat]

private theorem getBitU256_zero_or_one_ed (k : U256) (idx : Nat) :
    getBitU256 k idx = 0 ∨ getBitU256 k idx = 1 := by
  have h : (getBitU256 k idx).toNat ≤ 1 := by
    unfold getBitU256; dsimp only
    rw [UInt64.toNat_and, UInt64.toNat_one, Nat.and_one_is_mod]
    omega
  by_cases h0 : (getBitU256 k idx).toNat = 0
  · left; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; exact h0)
  · right; exact UInt64.toNat_inj.mp (by rw [UInt64.toNat_one]; omega)

namespace EdExt

/-! ## Canonicality Preservation -/

theorem canonical_zero : zero.Canonical :=
  ⟨zero_lt_p, one_lt_p, one_lt_p, zero_lt_p⟩

theorem canonical_neg {P : EdExt} (hP : P.Canonical) : (neg P).Canonical :=
  ⟨(neg_spec hP.1).2, hP.2.1, hP.2.2.1, (neg_spec hP.2.2.2).2⟩

theorem canonical_ctSelect {c : Bool} {a b : EdExt}
    (ha : a.Canonical) (hb : b.Canonical) : (ctSelect (ctMask c) a b).Canonical := by
  cases c with
  | false =>
    unfold ctSelect
    rw [U256.ctSelect_false, U256.ctSelect_false, U256.ctSelect_false, U256.ctSelect_false]
    exact hb
  | true =>
    unfold ctSelect
    rw [U256.ctSelect_true, U256.ctSelect_true, U256.ctSelect_true, U256.ctSelect_true]
    exact ha

theorem canonical_add (P Q : EdExt) : (add P Q).Canonical := by
  unfold add
  dsimp only
  exact ⟨(mul_spec _ _).2, (mul_spec _ _).2, (mul_spec _ _).2, (mul_spec _ _).2⟩

theorem canonical_double (P : EdExt) : (double P).Canonical := by
  unfold double
  dsimp only
  exact ⟨(mul_spec _ _).2, (mul_spec _ _).2, (mul_spec _ _).2, (mul_spec _ _).2⟩

private theorem canonical_scalarMulLoop (k : U256) (P : EdExt) :
    ∀ (rem : Nat) (acc : EdExt), acc.Canonical → (scalarMulLoop k P rem acc).Canonical
  | 0, _, hacc => hacc
  | rem + 1, acc, _ => by
    unfold scalarMulLoop
    dsimp only
    apply canonical_scalarMulLoop k P rem
    rcases getBitU256_zero_or_one_ed k rem with hb | hb
    · rw [hb, ctMaskBit_zero, ← ctMask_false]
      exact canonical_ctSelect (canonical_add _ _) (canonical_double _)
    · rw [hb, ctMaskBit_one, ← ctMask_true]
      exact canonical_ctSelect (canonical_add _ _) (canonical_double _)

theorem canonical_scalarMul (k : U256) (P : EdExt) : (scalarMul k P).Canonical :=
  canonical_scalarMulLoop k P 256 zero canonical_zero

/-! ## Projective Equality, Negation & Complete Addition Laws -/

theorem eq_iff_projEq (P Q : EdExt) : eq P Q = true ↔ ProjEq P Q := by
  unfold eq ProjEq
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · intro ⟨h1, h2⟩
    have e1 := congrArg U256.toNat h1
    have e2 := congrArg U256.toNat h2
    rw [(mul_spec _ _).1, (mul_spec _ _).1] at e1
    rw [(mul_spec _ _).1, (mul_spec _ _).1] at e2
    exact ⟨e1, e2⟩
  · intro ⟨h1, h2⟩
    refine ⟨U256.toNat_inj ?_, U256.toNat_inj ?_⟩
    · rw [(mul_spec _ _).1, (mul_spec _ _).1]; exact h1
    · rw [(mul_spec _ _).1, (mul_spec _ _).1]; exact h2

theorem neg_neg {P : EdExt} (hP : P.Canonical) : neg (neg P) = P := by
  cases P with | mk x y z t =>
    unfold neg
    dsimp only
    rw [fe_neg_neg hP.1, fe_neg_neg hP.2.2.2]

theorem add_comm (P Q : EdExt) : add P Q = add Q P := by
  unfold add
  dsimp only
  have ha : mul (sub P.y P.x) (sub Q.y Q.x) = mul (sub Q.y Q.x) (sub P.y P.x) :=
    fe_mul_comm _ _
  have hb : mul (Curve25519.add P.y P.x) (Curve25519.add Q.y Q.x) =
      mul (Curve25519.add Q.y Q.x) (Curve25519.add P.y P.x) := fe_mul_comm _ _
  have hc : mul (mul P.t edK) Q.t = mul (mul Q.t edK) P.t := fe_mul_assoc_swap _ _ _
  have hzz : mul P.z Q.z = mul Q.z P.z := fe_mul_comm _ _
  rw [ha, hb, hc, hzz]

theorem add_zero_left {P : EdExt} (hP : P.Canonical) : ProjEq (add zero P) P := by
  unfold ProjEq add zero
  dsimp only
  let a := mul (sub Curve25519.one Curve25519.zero) (sub P.y P.x)
  let b := mul (Curve25519.add Curve25519.one Curve25519.zero) (Curve25519.add P.y P.x)
  let c := mul (mul Curve25519.zero edK) P.t
  let zz := mul Curve25519.one P.z
  let d := Curve25519.add zz zz
  let e := sub b a
  let f := sub d c
  let g := Curve25519.add d c
  let h := Curve25519.add b a
  have hA : iVal a % pI = (iVal P.y - iVal P.x) % pI := by
    rw [iVal_mul, modI_mul (iVal_sub one_lt_p zero_lt_p) (iVal_sub hP.2.1 hP.1),
      iVal_one, iVal_zero, Int.sub_zero, Int.one_mul]
  have hB : iVal b % pI = (iVal P.y + iVal P.x) % pI := by
    rw [iVal_mul, modI_mul (iVal_add one_lt_p zero_lt_p) (iVal_add hP.2.1 hP.1),
      iVal_one, iVal_zero, Int.add_zero, Int.one_mul]
  have hC : iVal c % pI = (0 : Int) % pI := by
    rw [iVal_mul, modI_mul (iVal_mul Curve25519.zero edK) rfl,
      iVal_zero, Int.zero_mul, Int.zero_mul]
  have hD : iVal d % pI = (2 * iVal P.z) % pI := by
    rw [iVal_add (mul_spec _ _).2 (mul_spec _ _).2]
    have hz : iVal zz % pI = iVal P.z % pI := by rw [iVal_mul, iVal_one, Int.one_mul]
    rw [modI_add hz hz, show iVal P.z + iVal P.z = 2 * iVal P.z by omega]
  have hE : iVal e % pI = (2 * iVal P.x) % pI := by
    rw [iVal_sub (mul_spec _ _).2 (mul_spec _ _).2, modI_sub hB hA]
    congr 1; omega
  have hF : iVal f % pI = (2 * iVal P.z) % pI := by
    rw [iVal_sub (add_spec (mul_spec _ _).2 (mul_spec _ _).2).2 (mul_spec _ _).2,
      modI_sub hD hC, Int.sub_zero]
  have hG : iVal g % pI = (2 * iVal P.z) % pI := by
    rw [iVal_add (add_spec (mul_spec _ _).2 (mul_spec _ _).2).2 (mul_spec _ _).2,
      modI_add hD hC, Int.add_zero]
  have hH : iVal h % pI = (2 * iVal P.y) % pI := by
    rw [iVal_add (mul_spec _ _).2 (mul_spec _ _).2, modI_add hB hA]
    congr 1; omega
  have hEF : iVal (mul e f) % pI = ((2 * iVal P.x) * (2 * iVal P.z)) % pI := by
    rw [iVal_mul e f, modI_mul hE hF]
  have hGH : iVal (mul g h) % pI = ((2 * iVal P.z) * (2 * iVal P.y)) % pI := by
    rw [iVal_mul g h, modI_mul hG hH]
  have hFG : iVal (mul f g) % pI = ((2 * iVal P.z) * (2 * iVal P.z)) % pI := by
    rw [iVal_mul f g, modI_mul hF hG]
  refine ⟨natMod_mul_iff_intMod.mpr ?_, natMod_mul_iff_intMod.mpr ?_⟩
  · rw [modI_mul hEF rfl, modI_mul rfl hFG]
    congr 1; ac_rfl
  · rw [modI_mul hGH rfl, modI_mul rfl hFG]
    congr 1; ac_rfl

theorem add_zero_right {P : EdExt} (hP : P.Canonical) : ProjEq (add P zero) P := by
  rw [add_comm]
  exact add_zero_left hP

private theorem int_mul3_rearr (t d : Int) :
    (t * (2 * d)) * t = 2 * (d * (t * t)) := by ac_rfl

private theorem hwcd_ext_xy_zt (e f g h : U256) :
    ((mul e f).toNat * (mul g h).toNat) % p25519Nat =
      ((mul f g).toNat * (mul e h).toNat) % p25519Nat := by
  rw [(mul_spec e f).1, (mul_spec g h).1, (mul_spec f g).1, (mul_spec e h).1,
    ← Nat.mul_mod, ← Nat.mul_mod]
  congr 1; ac_rfl

private theorem hwcd_step1 (G2 H2 E2 F2 D : Int) :
    G2 * H2 - E2 * F2 - (G2 * F2 + D * (E2 * H2)) =
      G2 * H2 - (G2 + E2) * F2 - D * (E2 * H2) := by
  rw [Int.add_mul]; omega

theorem double_zero : ProjEq (double zero) zero := by
  unfold ProjEq double zero
  dsimp only
  let a := sqr Curve25519.zero
  let b := sqr Curve25519.one
  let c := Curve25519.add b b
  let d := Curve25519.neg a
  let e := sub (sub (sqr (Curve25519.add Curve25519.zero Curve25519.one)) a) b
  let g := Curve25519.add d b
  let f := sub g c
  let h := sub d b
  have hA : iVal a % pI = (0 : Int) % pI := by rw [iVal_sqr, iVal_zero, Int.zero_mul]
  have hB : iVal b % pI = (1 : Int) % pI := by rw [iVal_sqr, iVal_one, Int.one_mul]
  have hC : iVal c % pI = (2 : Int) % pI := by
    rw [iVal_add (sqr_spec _).2 (sqr_spec _).2, modI_add hB hB]; rfl
  have hD : iVal d % pI = (0 : Int) % pI := by
    rw [iVal_neg (sqr_spec _).2, modI_neg hA]; rfl
  have hE : iVal e % pI = (0 : Int) % pI := by
    have hxy : iVal (sqr (Curve25519.add Curve25519.zero Curve25519.one)) % pI =
        (1 : Int) % pI := by
      rw [iVal_sqr, modI_mul (iVal_add zero_lt_p one_lt_p) (iVal_add zero_lt_p one_lt_p),
        iVal_zero, iVal_one]; rfl
    have hsub1 : iVal (sub (sqr (Curve25519.add Curve25519.zero Curve25519.one)) a) % pI =
        (1 : Int) % pI := by
      rw [iVal_sub (sqr_spec _).2 (sqr_spec _).2, modI_sub hxy hA]; rfl
    rw [iVal_sub (sub_spec (sqr_spec _).2 (sqr_spec _).2).2 (sqr_spec _).2,
      modI_sub hsub1 hB]; rfl
  have hG : iVal g % pI = (1 : Int) % pI := by
    rw [iVal_add (neg_spec (sqr_spec _).2).2 (sqr_spec _).2, modI_add hD hB]; rfl
  have hF : iVal f % pI = (-1 : Int) % pI := by
    rw [iVal_sub (add_spec (neg_spec (sqr_spec _).2).2 (sqr_spec _).2).2
      (add_spec (sqr_spec _).2 (sqr_spec _).2).2, modI_sub hG hC]; rfl
  have hH : iVal h % pI = (-1 : Int) % pI := by
    rw [iVal_sub (neg_spec (sqr_spec _).2).2 (sqr_spec _).2, modI_sub hD hB]; rfl
  have hEF : iVal (mul e f) % pI = (0 : Int) % pI := by
    rw [iVal_mul e f, modI_mul hE hF, Int.zero_mul]
  have hGH : iVal (mul g h) % pI = (-1 : Int) % pI := by
    rw [iVal_mul g h, modI_mul hG hH, Int.one_mul]
  have hFG : iVal (mul f g) % pI = (-1 : Int) % pI := by
    rw [iVal_mul f g, modI_mul hF hG, Int.mul_one]
  refine ⟨natMod_mul_iff_intMod.mpr ?_, natMod_mul_iff_intMod.mpr ?_⟩
  · rw [modI_mul hEF rfl, iVal_zero, Int.zero_mul, Int.zero_mul]
  · rw [modI_mul hGH rfl, modI_mul rfl hFG, iVal_one, Int.mul_one, Int.one_mul]

/-- **Complete additive inverse law**: `P + (-P)` is projectively equal to `zero` for every
curve point `P`. -/
theorem add_neg_self {P : EdExt} (hP : P.onCurve) : ProjEq (add P (neg P)) zero := by
  obtain ⟨hcan, _, hcurve⟩ := hP
  unfold ProjEq add neg zero
  dsimp only
  let a := mul (sub P.y P.x) (sub P.y (Curve25519.neg P.x))
  let b := mul (Curve25519.add P.y P.x) (Curve25519.add P.y (Curve25519.neg P.x))
  let c := mul (mul P.t edK) (Curve25519.neg P.t)
  let zz := mul P.z P.z
  let d := Curve25519.add zz zz
  let e := sub b a
  let f := sub d c
  let g := Curve25519.add d c
  let h := Curve25519.add b a
  have hA : iVal a % pI = (iVal P.y * iVal P.y - iVal P.x * iVal P.x) % pI := by
    rw [iVal_mul]
    have h1 := iVal_sub hcan.2.1 hcan.1
    have h2 : iVal (sub P.y (Curve25519.neg P.x)) % pI = (iVal P.y + iVal P.x) % pI := by
      rw [iVal_sub hcan.2.1 (neg_spec hcan.1).2, modI_sub rfl (iVal_neg hcan.1), Int.sub_neg]
    rw [modI_mul h1 h2]
    congr 1
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (iVal P.x) (iVal P.y)]
    omega
  have hB : iVal b % pI = (iVal P.y * iVal P.y - iVal P.x * iVal P.x) % pI := by
    rw [iVal_mul]
    have h1 := iVal_add hcan.2.1 hcan.1
    have h2 : iVal (Curve25519.add P.y (Curve25519.neg P.x)) % pI = (iVal P.y - iVal P.x) % pI := by
      rw [iVal_add hcan.2.1 (neg_spec hcan.1).2, modI_add rfl (iVal_neg hcan.1),
        ← Int.sub_eq_add_neg]
    rw [modI_mul h1 h2]
    congr 1
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (iVal P.x) (iVal P.y)]
    omega
  have hC : iVal c % pI = (-(2 * (iVal edD * (iVal P.t * iVal P.t)))) % pI := by
    have htk : iVal (mul P.t edK) % pI = (iVal P.t * (2 * iVal edD)) % pI := by
      rw [iVal_mul P.t edK, modI_mul rfl iVal_edK]
    rw [iVal_mul (mul P.t edK) (Curve25519.neg P.t), modI_mul htk (iVal_neg hcan.2.2.2)]
    exact congrArg (· % pI) (by rw [Int.mul_neg, int_mul3_rearr])
  have hD : iVal d % pI = (2 * (iVal P.z * iVal P.z)) % pI := by
    rw [iVal_add (mul_spec _ _).2 (mul_spec _ _).2, modI_add (iVal_mul P.z P.z) (iVal_mul P.z P.z)]
    congr 1; omega
  have hE : iVal e % pI = (0 : Int) % pI := by
    rw [iVal_sub (mul_spec _ _).2 (mul_spec _ _).2, modI_sub hB hA, Int.sub_self]
  have hF : iVal f % pI = (2 * (iVal P.z * iVal P.z + iVal edD * (iVal P.t * iVal P.t))) % pI := by
    rw [iVal_sub (add_spec (mul_spec _ _).2 (mul_spec _ _).2).2 (mul_spec _ _).2,
      modI_sub hD hC, Int.sub_neg, ← Int.mul_add]
  have hH : iVal h % pI = (2 * (iVal P.y * iVal P.y - iVal P.x * iVal P.x)) % pI := by
    rw [iVal_add (mul_spec _ _).2 (mul_spec _ _).2, modI_add hB hA]
    congr 1; omega
  have hCurveEq : (iVal P.y * iVal P.y - iVal P.x * iVal P.x) % pI =
      (iVal P.z * iVal P.z + iVal edD * (iVal P.t * iVal P.t)) % pI :=
    (modI_eq_iff_sub_zero _ _).mpr hcurve
  have hHF : iVal h % pI = iVal f % pI := by
    rw [hH, hF]
    exact modI_mul rfl hCurveEq
  have hEF : iVal (mul e f) % pI = (0 : Int) % pI := by
    rw [iVal_mul e f, modI_mul hE rfl, Int.zero_mul]
  refine ⟨natMod_mul_iff_intMod.mpr ?_, natMod_mul_iff_intMod.mpr ?_⟩
  · rw [modI_mul hEF rfl, iVal_zero, Int.zero_mul, Int.zero_mul]
  · rw [iVal_one, Int.mul_one, Int.one_mul, iVal_mul g h, iVal_mul f g,
      modI_mul rfl hHF, Int.mul_comm]

/-! ## Curve Invariants (`onCurve_zero`, `onCurve_neg`, `onCurve_double`) -/

theorem onCurve_zero : zero.onCurve := by
  refine ⟨canonical_zero, rfl, ?_⟩
  unfold zero
  change (((1 : Int) * 1 - 0 * 0) - (1 * 1 + (edD.toNat : Int) * (0 * 0))) % pI = 0
  simp

theorem onCurve_neg {P : EdExt} (hP : P.onCurve) : (neg P).onCurve := by
  obtain ⟨hcan, hxy, hcurve⟩ := hP
  refine ⟨canonical_neg hcan, ?_, ?_⟩
  · unfold neg; dsimp only
    apply natMod_mul_iff_intMod.mpr
    rw [modI_mul (iVal_neg hcan.1) rfl, modI_mul rfl (iVal_neg hcan.2.2.2),
      Int.neg_mul, Int.mul_neg]
    exact modI_neg (natMod_mul_iff_intMod.mp hxy)
  · change ((iVal P.y * iVal P.y - iVal (Curve25519.neg P.x) * iVal (Curve25519.neg P.x)) -
      (iVal P.z * iVal P.z +
        iVal edD * (iVal (Curve25519.neg P.t) * iVal (Curve25519.neg P.t)))) % pI = 0
    have hx2 : (iVal (Curve25519.neg P.x) * iVal (Curve25519.neg P.x)) % pI =
        (iVal P.x * iVal P.x) % pI := by
      rw [modI_mul (iVal_neg hcan.1) (iVal_neg hcan.1), Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have ht2 : (iVal (Curve25519.neg P.t) * iVal (Curve25519.neg P.t)) % pI =
        (iVal P.t * iVal P.t) % pI := by
      rw [modI_mul (iVal_neg hcan.2.2.2) (iVal_neg hcan.2.2.2),
        Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [modI_sub (modI_sub rfl hx2) (modI_add rfl (modI_mul rfl ht2))]
    exact hcurve

/-- Any `onCurve` point satisfies the homogeneous quartic Edwards equation
`(Y² - X²)·Z² ≡ Z⁴ + d·X²·Y² (mod p)`. -/
theorem onCurve_quartic {P : EdExt} (hP : P.onCurve) :
    ((iVal P.y * iVal P.y - iVal P.x * iVal P.x) * (iVal P.z * iVal P.z) -
      ((iVal P.z * iVal P.z) * (iVal P.z * iVal P.z) +
        iVal edD * ((iVal P.x * iVal P.y) * (iVal P.x * iVal P.y)))) % pI = 0 := by
  obtain ⟨_, hxy, hcurve⟩ := hP
  have hxyI : (iVal P.x * iVal P.y) % pI = (iVal P.z * iVal P.t) % pI :=
    natMod_mul_iff_intMod.mp hxy
  have hxySq : ((iVal P.x * iVal P.y) * (iVal P.x * iVal P.y)) % pI =
      ((iVal P.z * iVal P.z) * (iVal P.t * iVal P.t)) % pI := by
    rw [modI_mul hxyI hxyI]
    congr 1
    rw [Int.mul_assoc (iVal P.z) (iVal P.t), Int.mul_left_comm (iVal P.t) (iVal P.z),
      ← Int.mul_assoc (iVal P.z) (iVal P.z)]
  have hEq : (iVal P.y * iVal P.y - iVal P.x * iVal P.x) % pI =
      (iVal P.z * iVal P.z + iVal edD * (iVal P.t * iVal P.t)) % pI :=
    (modI_eq_iff_sub_zero _ _).mpr hcurve
  apply (modI_eq_iff_sub_zero _ _).mp
  rw [modI_mul hEq rfl, modI_add rfl (modI_mul rfl hxySq)]
  congr 1
  rw [Int.add_mul, Int.mul_assoc (iVal edD) (iVal P.t * iVal P.t),
    Int.mul_comm (iVal P.t * iVal P.t) (iVal P.z * iVal P.z)]

/-- Exact `Int` polynomial identity behind HWCD08 twisted Edwards doubling (`a = -1`):
`(Y3² - X3²) - (Z3² + d·T3²) = 4·H²·((Y² - X²)·Z² - (Z⁴ + d·(X·Y)²))`. -/
private theorem hwcd_double_ident (X Y Z D : Int) :
    let A := X * X
    let B := Y * Y
    let C := Z * Z + Z * Z
    let E := (X + Y) * (X + Y) - A - B
    let G := -A + B
    let F := G - C
    let H := -A - B
    let X3 := E * F
    let Y3 := G * H
    let Z3 := F * G
    let T3 := E * H
    (Y3 * Y3 - X3 * X3) - (Z3 * Z3 + D * (T3 * T3)) =
      4 * (H * H) * ((B - A) * (Z * Z) - ((Z * Z) * (Z * Z) + D * ((X * Y) * (X * Y)))) := by
  intro A B C E G F H X3 Y3 Z3 T3
  have hE : E = 2 * (X * Y) := by
    dsimp only [E, A, B]
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm Y X]
    omega
  have hE2 : E * E = 4 * ((X * Y) * (X * Y)) := by
    rw [hE, Int.mul_assoc 2, Int.mul_left_comm (X * Y) 2, ← Int.mul_assoc 2 2,
      show (2 : Int) * 2 = 4 from rfl]
  have hAB : (X * Y) * (X * Y) = A * B := by
    dsimp only [A, B]; ac_rfl
  have hH2 : H * H = G * G + E * E := by
    rw [hE2, hAB]
    dsimp only [H, G]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add,
      Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg, Int.mul_comm B A]
    omega
  have hGF : G * G - F * F = 4 * ((B - A) * (Z * Z) - (Z * Z) * (Z * Z)) := by
    have h1 : G * G - F * F = C * (2 * G - C) := by
      dsimp only [F]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm C G,
        Int.mul_comm C (2 * G), Int.mul_assoc 2 G C]
      omega
    rw [h1]
    have hC2 : C = 2 * (Z * Z) := by dsimp only [C]; omega
    have hGeq : G = B - A := by dsimp only [G]; omega
    rw [hC2, hGeq]
    have h2 : 2 * (B - A) - 2 * (Z * Z) = 2 * ((B - A) - Z * Z) :=
      (Int.mul_sub 2 (B - A) (Z * Z)).symm
    rw [h2, Int.mul_assoc 2 (Z * Z), Int.mul_left_comm (Z * Z) 2, ← Int.mul_assoc 2 2,
      show (2 : Int) * 2 = 4 from rfl, Int.mul_sub (Z * Z) (B - A) (Z * Z),
      Int.mul_comm (Z * Z) (B - A)]
  have hfact : (Y3 * Y3 - X3 * X3) - (Z3 * Z3 + D * (T3 * T3)) =
      (H * H) * ((G * G - F * F) - D * (E * E)) := by
    have hY3 : Y3 * Y3 = (G * G) * (H * H) := by dsimp only [Y3]; ac_rfl
    have hX3 : X3 * X3 = (E * E) * (F * F) := by dsimp only [X3]; ac_rfl
    have hZ3 : Z3 * Z3 = (G * G) * (F * F) := by dsimp only [Z3]; ac_rfl
    have hT3 : T3 * T3 = (E * E) * (H * H) := by dsimp only [T3]; ac_rfl
    rw [hY3, hX3, hZ3, hT3]
    have hstep1 := hwcd_step1 (G * G) (H * H) (E * E) (F * F) D
    have hD : D * ((E * E) * (H * H)) = (H * H) * (D * (E * E)) := by ac_rfl
    rw [hstep1, ← hH2, Int.mul_sub (H * H), Int.mul_sub (H * H),
      Int.mul_comm (G * G) (H * H), hD]
  have hD4 : D * (4 * ((X * Y) * (X * Y))) = 4 * (D * ((X * Y) * (X * Y))) := by ac_rfl
  rw [hfact, hGF, hE2, hD4, ← Int.mul_sub 4, Int.mul_left_comm (H * H) 4, ← Int.mul_assoc 4]
  congr 1
  omega

/-- **Twisted Edwards doubling curve invariant**: doubling any `onCurve` point produces an
`onCurve` point. -/
theorem onCurve_double {P : EdExt} (hP : P.onCurve) : (double P).onCurve := by
  have hcan := hP.1
  have hq := onCurve_quartic hP
  refine ⟨canonical_double P, ?_, ?_⟩
  · unfold double; dsimp only
    exact hwcd_ext_xy_zt _ _ _ _
  · unfold double; dsimp only
    let a := sqr P.x
    let b := sqr P.y
    let zz := sqr P.z
    let c := Curve25519.add zz zz
    let d := Curve25519.neg a
    let e := sub (sub (sqr (Curve25519.add P.x P.y)) a) b
    let g := Curve25519.add d b
    let f := sub g c
    let h := sub d b
    let X := iVal P.x; let Y := iVal P.y; let Z := iVal P.z; let D := iVal edD
    let A := X * X; let B := Y * Y; let C := Z * Z + Z * Z
    let E := (X + Y) * (X + Y) - A - B
    let G := -A + B; let F := G - C; let H := -A - B
    have hA : iVal a % pI = A % pI := iVal_sqr P.x
    have hB : iVal b % pI = B % pI := iVal_sqr P.y
    have hC : iVal c % pI = C % pI := by
      rw [iVal_add (sqr_spec P.z).2 (sqr_spec P.z).2, modI_add (iVal_sqr P.z) (iVal_sqr P.z)]
    have hD : iVal d % pI = (-A) % pI := by
      rw [iVal_neg (sqr_spec P.x).2, modI_neg hA]
    have hXY : iVal (sqr (Curve25519.add P.x P.y)) % pI = ((X + Y) * (X + Y)) % pI := by
      rw [iVal_sqr, modI_mul (iVal_add hcan.1 hcan.2.1) (iVal_add hcan.1 hcan.2.1)]
    have hE : iVal e % pI = E % pI := by
      have hsub1 : iVal (sub (sqr (Curve25519.add P.x P.y)) a) % pI =
          ((X + Y) * (X + Y) - A) % pI := by
        rw [iVal_sub (sqr_spec _).2 (sqr_spec P.x).2, modI_sub hXY hA]
      rw [iVal_sub (sub_spec (sqr_spec _).2 (sqr_spec P.x).2).2 (sqr_spec P.y).2,
        modI_sub hsub1 hB]
    have hG : iVal g % pI = G % pI := by
      rw [iVal_add (neg_spec (sqr_spec P.x).2).2 (sqr_spec P.y).2, modI_add hD hB]
    have hF : iVal f % pI = F % pI := by
      rw [iVal_sub (add_spec (neg_spec (sqr_spec P.x).2).2 (sqr_spec P.y).2).2
        (add_spec (sqr_spec P.z).2 (sqr_spec P.z).2).2, modI_sub hG hC]
    have hH : iVal h % pI = H % pI := by
      rw [iVal_sub (neg_spec (sqr_spec P.x).2).2 (sqr_spec P.y).2, modI_sub hD hB]
    have hX3 : iVal (mul e f) % pI = (E * F) % pI := by rw [iVal_mul e f, modI_mul hE hF]
    have hY3 : iVal (mul g h) % pI = (G * H) % pI := by rw [iVal_mul g h, modI_mul hG hH]
    have hZ3 : iVal (mul f g) % pI = (F * G) % pI := by rw [iVal_mul f g, modI_mul hF hG]
    have hT3 : iVal (mul e h) % pI = (E * H) % pI := by rw [iVal_mul e h, modI_mul hE hH]
    change ((iVal (mul g h) * iVal (mul g h) - iVal (mul e f) * iVal (mul e f)) -
      (iVal (mul f g) * iVal (mul f g) + D * (iVal (mul e h) * iVal (mul e h)))) % pI = 0
    rw [modI_sub (modI_sub (modI_mul hY3 hY3) (modI_mul hX3 hX3))
      (modI_add (modI_mul hZ3 hZ3) (modI_mul rfl (modI_mul hT3 hT3)))]
    rw [hwcd_double_ident X Y Z D, Int.mul_emod, hq, Int.mul_zero, Int.zero_emod]

/-! ## RFC 8032 Decompression Exponentiation (`powP58_spec`) -/

private theorem pow2_sub1_chain_ed (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.two_pow_pos a
  have hb : 1 ≤ 2 ^ b := Nat.two_pow_pos b
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
  have hle : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  omega

private theorem pow252_sub3_eq : (2 ^ 250 - 1) * 2 ^ 2 + 1 = (p25519Nat - 5) / 8 := by
  unfold p25519Nat
  have hmul : ((2 ^ 250 - 1) * 2 ^ 2 + 1) * 8 = 2 ^ 255 - 19 - 5 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, show 2 ^ 2 * 8 = 2 ^ 5 from rfl,
      Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, show 250 + 5 = 255 from rfl]
  rw [← hmul, Nat.mul_div_cancel _ (by decide : 0 < 8)]

private theorem pow_mul_one_mod {b x e1 e2 p : Nat}
    (hx : x = b ^ e1 % p) (he : e1 + 1 = e2) :
    (x * b) % p = b ^ e2 % p := by
  rw [hx, Nat.mod_mul_mod, ← he, Nat.pow_add, Nat.pow_one]

/-- **RFC 8032 decompression exponentiation theorem**: `powP58 z` computes
`z^((p - 5) / 8) mod (2^255 - 19)` exactly and returns a canonical residue `< 2^255 - 19`. -/
theorem powP58_spec (z : U256) :
    (powP58 z).toNat = z.toNat ^ ((p25519Nat - 5) / 8) % p25519Nat ∧
    (powP58 z).toNat < p25519Nat := by
  have stepMul : ∀ (x y : U256) (e1 e2 e3 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat →
      y.toNat = z.toNat ^ e2 % p25519Nat →
      e1 + e2 = e3 →
      (mul x y).toNat = z.toNat ^ e3 % p25519Nat ∧ (mul x y).toNat < p25519Nat := by
    intro x y e1 e2 e3 hx hy he
    have hm := mul_spec x y
    refine ⟨?_, hm.2⟩
    rw [hm.1, hx, hy, ← Nat.mul_mod, ← Nat.pow_add, he]
  have stepSqrN : ∀ (x : U256) (k e1 e2 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat → x.toNat < p25519Nat →
      e1 * 2 ^ k = e2 →
      (sqrN k x).toNat = z.toNat ^ e2 % p25519Nat ∧ (sqrN k x).toNat < p25519Nat := by
    intro x k e1 e2 hx hlt he
    have hs := sqrN_spec k x hlt
    refine ⟨?_, hs.2⟩
    rw [hs.1, hx, ← Nat.pow_mod, ← Nat.pow_mul, he]
  have stepSqrNMul : ∀ (x y : U256) (k e1 e2 e3 : Nat),
      x.toNat = z.toNat ^ e1 % p25519Nat → x.toNat < p25519Nat →
      y.toNat = z.toNat ^ e2 % p25519Nat →
      e1 * 2 ^ k + e2 = e3 →
      (mul (sqrN k x) y).toNat = z.toNat ^ e3 % p25519Nat ∧
      (mul (sqrN k x) y).toNat < p25519Nat := by
    intro x y k e1 e2 e3 hx hlt hy he
    have hs := stepSqrN x k e1 (e1 * 2 ^ k) hx hlt rfl
    exact stepMul (sqrN k x) y (e1 * 2 ^ k) e2 e3 hs.1 hy he
  unfold powP58
  dsimp only
  let z2 := sqr z
  let z9 := mul (sqrN 2 z2) z
  let z11 := mul z9 z2
  let t0 := sqr z11
  let z5 := mul t0 z9
  let z10 := mul (sqrN 5 z5) z5
  let z20 := mul (sqrN 10 z10) z10
  let z40 := mul (sqrN 20 z20) z20
  let z50 := mul (sqrN 10 z40) z10
  let z100 := mul (sqrN 50 z50) z50
  let z200 := mul (sqrN 100 z100) z100
  let z250 := mul (sqrN 50 z200) z50
  have hz2 : z2.toNat = z.toNat ^ 2 % p25519Nat ∧ z2.toNat < p25519Nat := by
    have hs := sqr_spec z
    exact ⟨by rw [hs.1, ← Nat.pow_two], hs.2⟩
  have hz9 : z9.toNat = z.toNat ^ 9 % p25519Nat ∧ z9.toNat < p25519Nat := by
    have h8 := stepSqrN z2 2 2 8 hz2.1 hz2.2 rfl
    have hm := mul_spec (sqrN 2 z2) z
    refine ⟨?_, hm.2⟩
    rw [hm.1, h8.1, Nat.mod_mul_mod, show (9 : Nat) = 8 + 1 from rfl, Nat.pow_add, Nat.pow_one]
  have hz11 := stepMul z9 z2 9 2 11 hz9.1 hz2.1 rfl
  have ht0 : t0.toNat = z.toNat ^ 22 % p25519Nat ∧ t0.toNat < p25519Nat := by
    have hs := sqr_spec z11
    refine ⟨?_, hs.2⟩
    rw [hs.1, hz11.1, ← Nat.mul_mod, ← Nat.pow_add]
  have hz5 := stepMul t0 z9 22 9 (2 ^ 5 - 1) ht0.1 hz9.1 rfl
  have hz10 := stepSqrNMul z5 z5 5 (2 ^ 5 - 1) (2 ^ 5 - 1) (2 ^ 10 - 1)
    hz5.1 hz5.2 hz5.1 (pow2_sub1_chain_ed 5 5)
  have hz20 := stepSqrNMul z10 z10 10 (2 ^ 10 - 1) (2 ^ 10 - 1) (2 ^ 20 - 1)
    hz10.1 hz10.2 hz10.1 (pow2_sub1_chain_ed 10 10)
  have hz40 := stepSqrNMul z20 z20 20 (2 ^ 20 - 1) (2 ^ 20 - 1) (2 ^ 40 - 1)
    hz20.1 hz20.2 hz20.1 (pow2_sub1_chain_ed 20 20)
  have hz50 := stepSqrNMul z40 z10 10 (2 ^ 40 - 1) (2 ^ 10 - 1) (2 ^ 50 - 1)
    hz40.1 hz40.2 hz10.1 (pow2_sub1_chain_ed 40 10)
  have hz100 := stepSqrNMul z50 z50 50 (2 ^ 50 - 1) (2 ^ 50 - 1) (2 ^ 100 - 1)
    hz50.1 hz50.2 hz50.1 (pow2_sub1_chain_ed 50 50)
  have hz200 := stepSqrNMul z100 z100 100 (2 ^ 100 - 1) (2 ^ 100 - 1) (2 ^ 200 - 1)
    hz100.1 hz100.2 hz100.1 (pow2_sub1_chain_ed 100 100)
  have hz250 := stepSqrNMul z200 z50 50 (2 ^ 200 - 1) (2 ^ 50 - 1) (2 ^ 250 - 1)
    hz200.1 hz200.2 hz50.1 (pow2_sub1_chain_ed 200 50)
  have h252 := stepSqrN z250 2 (2 ^ 250 - 1) ((2 ^ 250 - 1) * 2 ^ 2) hz250.1 hz250.2 rfl
  have hm := mul_spec (sqrN 2 z250) z
  refine ⟨?_, hm.2⟩
  rw [hm.1]
  exact pow_mul_one_mod h252.1 pow252_sub3_eq

end EdExt
end IxMP.Curve.Ed25519
