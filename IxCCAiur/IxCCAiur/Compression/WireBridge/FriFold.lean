import IxCCAiur.Compression.WireBridge.ExtModel

/-! # The mirror's FRI folds and CertiFRI's (`WireBridge.FriFold`)

The mirror folds a query's row with `friFold2`, `friFold4`, `friFold8`: butterflies
`(e0 + e1) / 2 + β · (e0 - e1) / (2x)` whose point `x` is the two-adic generator raised to the
bit reversal of the query's remaining index bits, and whose twiddles are the precomputed inverse
roots `glW2Inv`, `glW3Inv`. CertiFRI folds with `foldRow` (the line through `(x, e0)` and
`(-x, e1)` evaluated at `β`) at `domainPoint`, iterated `logArity` times by `foldRowMulti`.

On canonical inputs (`extGlOf`) the two compute the same element:

* `cast_glTwoAdicGen_genZ`, `toZMod_domainPoint`: the mirror's generator is CertiFRI's
  `twoAdicGenerator`, and a domain point is a power of a generator;
* `cast_glExpByBits_rev`: the mirror's point, the generator to the power of the reversed bit list
  `bitsOfNat lf g`, is the generator to the power `reverseBitsLen g lf`;
* `reverseBitsLen_group`: the bit reversal of an index `2 ^ a * g + r` of a coset of `2 ^ a`
  points splits into the reversal of `g` and the reversal of `r`, so the points of one coset are
  the mirror's point times powers of the `2 ^ a`-th root of unity;
* `friFold2_eq_foldRow`, `friFold4_eq_foldRowMulti`, `friFold8_eq_foldRowMulti`: the folds;
* `reconEvals2_placeRow`, `reconEvals4_placeRowMulti`, `reconEvals8_placeRowMulti`: the rows the
  mirror reconstructs from the folded value and the siblings are CertiFRI's;
* `rollinArity_hit`, `rollinArity_miss`, `rollinArity_rel`: the roll-in adds `β ^ (2 ^ a)` times
  the reduced opening, as `foldChainMulti` does with `fieldPowTwo β a`, a round without a bucket
  adding a zero reduced opening (`RollRel`);
* `friRound1`, `friRound2`, `friRound3`: one round of a query, row and fold together;
* `verifyQueryMulti_foldChainMulti`: a query's whole fold chain. Started on the same value and
  index, with the same schedule, challenges, sibling rows and roll-ins, the mirror's query loop
  accepts only when the schedule ends at the final height, and ends on CertiFRI's
  `foldChainMulti` value with the index bits of the final level;
* `evalFinalPoly_eq_horner`: the final polynomial is evaluated by Horner's rule on both sides;
  `xFinal_eq_domainPoint`: at the same point.

The section *Where the two models differ* lists the differences, with runnable checks.

The algebra is done in the field `Fp3Model` through `toF3` and `GoldilocksExt3.toModel`; the
mirror's outputs are canonical (`ExtCanon`), so equality in the field is equality of the values.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Fri

/-! ## Canonical values -/

/-- Every coordinate below the Goldilocks prime. -/
def ExtCanon (x : ExtGl) : Prop := x.c0 < glPrime ∧ x.c1 < glPrime ∧ x.c2 < glPrime

theorem glAdd_lt (a b : Nat) : glAdd a b < glPrime := Nat.mod_lt _ (by decide)

theorem extAdd_canon (a b : ExtGl) : ExtCanon (extAdd a b) :=
  ⟨glAdd_lt _ _, glAdd_lt _ _, glAdd_lt _ _⟩

theorem friFold2Step_canon (i : Nat) (b e0 e1 : ExtGl) : ExtCanon (friFold2Step i b e0 e1) :=
  extAdd_canon _ _

theorem extZero_canon : ExtCanon extZero := ⟨by decide, by decide, by decide⟩

theorem cast_inj_of_lt {u v : Nat} (hu : u < glPrime) (hv : v < glPrime) (h : (u : ZP) = v) :
    u = v := by
  rw [cast_eq_iff, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
  exact h

/-- A canonical value with the model of `a` is `extGlOf a`. -/
theorem eq_extGlOf_of_toFp3 {x : ExtGl} {a : GoldilocksExt3} (hc : ExtCanon x)
    (h : toF3 x = GoldilocksExt3.toModel a) : x = extGlOf a := by
  rw [← toF3_extGlOf] at h
  have h0 := congrArg Fp3Model.c0 h
  have h1 := congrArg Fp3Model.c1 h
  have h2 := congrArg Fp3Model.c2 h
  simp only [toF3_c0, toF3_c1, toF3_c2] at h0 h1 h2
  have l0 : a.c0.toNat < glPrime := a.c0.toNat_lt_order
  have l1 : a.c1.toNat < glPrime := a.c1.toNat_lt_order
  have l2 : a.c2.toNat < glPrime := a.c2.toNat_lt_order
  cases x
  simp only [extGlOf, ExtGl.mk.injEq]
  exact ⟨cast_inj_of_lt hc.1 l0 h0, cast_inj_of_lt hc.2.1 l1 h1, cast_inj_of_lt hc.2.2 l2 h2⟩

/-! ## Bits -/

/-- The low `len` bits of `k`, least significant first: the remaining query index bits the
mirror carries at a level with `2 ^ len` points. -/
def bitsOfNat : Nat → Nat → BitList
  | 0, _ => .nil
  | len + 1, k => .cons (k % 2) (bitsOfNat len (k / 2))

/-- The value of a bit list read least significant first, a nonzero entry counting as one
(as `glCondMul` reads it). -/
def binVal : BitList → Nat
  | .nil => 0
  | .cons b rest => (if b = 0 then 0 else 1) + 2 * binVal rest

theorem cast_glExpByBits (base : Nat) : ∀ bits : BitList,
    ((glExpByBits base bits : Nat) : ZP) = (base : ZP) ^ binVal bits
  | .nil => by simp [glExpByBits, binVal]
  | .cons b rest => by
    have ih := cast_glExpByBits (glMul base base) rest
    rw [cast_glMul] at ih
    show ((glCondMul b base (glExpByBits (glMul base base) rest) : Nat) : ZP) = _
    unfold glCondMul
    by_cases hb : b = 0
    · simp only [hb, beq_self_eq_true, ↓reduceIte, ih, binVal, zero_add]
      rw [← sq, ← pow_mul]
    · have hbf : (b == 0) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, cast_glMul, ih, binVal, hb]
      rw [← sq, ← pow_mul, pow_add, pow_one]

theorem binVal_revOnto : ∀ (len k : Nat) (acc : BitList),
    binVal (bitListRevOnto (bitsOfNat len k) acc) = reverseBitsLen.go len k (binVal acc)
  | 0, k, acc => by simp [bitsOfNat, bitListRevOnto, reverseBitsLen.go]
  | len + 1, k, acc => by
    rw [bitsOfNat, bitListRevOnto, binVal_revOnto len (k / 2), reverseBitsLen.go, binVal]
    congr 1
    have : k % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h : k % 2 = 0 <;> simp only [h, ↓reduceIte] <;> omega

theorem binVal_rev (len k : Nat) :
    binVal (bitListRevOnto (bitsOfNat len k) .nil) = reverseBitsLen k len :=
  binVal_revOnto len k .nil

theorem reverseBitsLen_go_acc : ∀ (bits x acc : Nat),
    reverseBitsLen.go bits x acc = acc * 2 ^ bits + reverseBitsLen.go bits x 0
  | 0, x, acc => by simp [reverseBitsLen.go]
  | b + 1, x, acc => by
    rw [reverseBitsLen.go, reverseBitsLen.go, reverseBitsLen_go_acc b _ (2 * acc + x % 2),
      reverseBitsLen_go_acc b _ (2 * 0 + x % 2), pow_succ]
    ring

theorem reverseBitsLen_go_split : ∀ (a lf g r acc : Nat), r < 2 ^ a →
    reverseBitsLen.go (lf + a) (2 ^ a * g + r) acc =
      reverseBitsLen.go lf g (reverseBitsLen.go a r acc)
  | 0, lf, g, r, acc, hr => by
    have : r = 0 := by simpa using hr
    subst this
    simp [reverseBitsLen.go]
  | a + 1, lf, g, r, acc, hr => by
    have hx : 2 ^ (a + 1) * g + r = r + 2 * (2 ^ a * g) := by rw [pow_succ]; ring
    have hr2 : r / 2 < 2 ^ a := by rw [pow_succ] at hr; omega
    rw [show lf + (a + 1) = (lf + a) + 1 by omega, reverseBitsLen.go, hx,
      Nat.add_mul_div_left _ _ (by decide), Nat.add_mul_mod_self_left,
      show r / 2 + 2 ^ a * g = 2 ^ a * g + r / 2 by omega,
      reverseBitsLen_go_split a lf g (r / 2) _ hr2]
    rfl

/-- The bit reversal of the index of entry `r` of coset `g` (`2 ^ a` entries per coset). -/
theorem reverseBitsLen_group (a lf g r : Nat) (hr : r < 2 ^ a) :
    reverseBitsLen (2 ^ a * g + r) (lf + a) =
      reverseBitsLen r a * 2 ^ lf + reverseBitsLen g lf := by
  unfold reverseBitsLen
  rw [reverseBitsLen_go_split a lf g r 0 hr, reverseBitsLen_go_acc]

/-! ## Two-adic generators -/

/-- CertiFRI's generator of order `2 ^ m`, in `ZMod p`. -/
abbrev genZ (m : Nat) : ZP := Goldilocks.toZMod (Goldilocks.twoAdicGenerator m)

theorem genZ_succ_sq (m : Nat) (hm : m < 32) : genZ (m + 1) ^ 2 = genZ m :=
  goldilocks_twoAdicGenerator_sq m hm

theorem genZ_pow_two_pow (m : Nat) : ∀ j : Nat, m + j ≤ 32 → genZ (m + j) ^ (2 ^ j) = genZ m
  | 0, _ => by simp
  | j + 1, h => by
    rw [pow_succ, pow_mul', show m + (j + 1) = (m + j) + 1 by omega,
      genZ_succ_sq (m + j) (by omega)]
    exact genZ_pow_two_pow m j (by omega)

theorem genZ_ne_zero (m : Nat) (hm : m ≤ 32) : genZ m ≠ 0 :=
  (goldilocks_twoAdicGenerator_isPrimitiveRoot m hm).ne_zero (by positivity)

theorem genZ_zero : genZ 0 = 1 := by
  show Goldilocks.toZMod (Goldilocks.ofUInt64 1) = 1
  rw [Goldilocks.toZMod_ofUInt64]; rfl

theorem cast_glGen32 : ((glGen32 : Nat) : ZP) = genZ 32 := by
  have h1 : glGen32 = (0x185629dcda58878c : UInt64).toNat := by decide
  show _ = Goldilocks.toZMod (Goldilocks.ofUInt64 0x185629dcda58878c)
  rw [Goldilocks.toZMod_ofUInt64, h1]

/-- The mirror's `glTwoAdicGen` is CertiFRI's `twoAdicGenerator`. -/
theorem cast_glTwoAdicGen_genZ (b : Nat) (hb : b ≤ 32) :
    ((glTwoAdicGen b : Nat) : ZP) = genZ b := by
  unfold glTwoAdicGen
  by_cases h0 : b = 0
  · subst h0; simp [genZ_zero]
  · have hbf : (b == 0) = false := beq_false_of_ne h0
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    rw [cast_glExpPow2, cast_glGen32,
      show (32 : Nat) = b + (32 - b) by omega, Nat.add_sub_cancel_left]
    exact genZ_pow_two_pow b (32 - b) (by omega)

theorem cast_glInv2 : ((glInv2 : Nat) : ZP) = (2 : ZP)⁻¹ := by
  have h : ((glInv2 : Nat) : ZP) * 2 = 1 := by
    have : glInv2 = 9223372034707292161 := by decide
    rw [this]; decide
  exact eq_inv_of_mul_eq_one_left h

theorem genZ_two : genZ 2 = ((0x0001000000000000 : UInt64).toNat : ZP) := by
  show Goldilocks.toZMod (Goldilocks.ofUInt64 0x0001000000000000) = _
  rw [Goldilocks.toZMod_ofUInt64]

theorem genZ_three : genZ 3 = ((0xfffffffeff000001 : UInt64).toNat : ZP) := by
  show Goldilocks.toZMod (Goldilocks.ofUInt64 0xfffffffeff000001) = _
  rw [Goldilocks.toZMod_ofUInt64]

theorem cast_glW2Inv : ((glW2Inv : Nat) : ZP) = (genZ 2)⁻¹ := by
  have h : ((glW2Inv : Nat) : ZP) * genZ 2 = 1 := by
    rw [genZ_two, ← Nat.cast_mul, ← cast_mod]
    have : (glW2Inv * (0x0001000000000000 : UInt64).toNat) % glPrime = 1 := by decide
    rw [this, Nat.cast_one]
  exact eq_inv_of_mul_eq_one_left h

theorem cast_glW3Inv : ((glW3Inv : Nat) : ZP) = (genZ 3)⁻¹ := by
  have h : ((glW3Inv : Nat) : ZP) * genZ 3 = 1 := by
    rw [genZ_three, ← Nat.cast_mul, ← cast_mod]
    have : (glW3Inv * (0xfffffffeff000001 : UInt64).toNat) % glPrime = 1 := by decide
    rw [this, Nat.cast_one]
  exact eq_inv_of_mul_eq_one_left h

/-! ## Domain points -/

/-- The mirror's fold point: the generator of order `2 ^ m` to the power of the reversed bit list
of the low `lf` bits of `g`. -/
theorem cast_glExpByBits_rev (m lf g : Nat) (hm : m ≤ 32) :
    ((glExpByBits (glTwoAdicGen m) (bitListRevOnto (bitsOfNat lf g) .nil) : Nat) : ZP) =
      genZ m ^ reverseBitsLen g lf := by
  rw [cast_glExpByBits, cast_glTwoAdicGen_genZ m hm, binVal_rev]

/-- CertiFRI's domain point of level `j` of a first domain of `2 ^ n` points. -/
theorem toZMod_domainPoint (n j idx : Nat) (hj : j ≤ n) (hn : n ≤ 32) :
    Goldilocks.toZMod (domainPoint (F := Goldilocks) n j idx) =
      genZ (n - j) ^ reverseBitsLen idx (n - j) := by
  unfold domainPoint
  have hpow := fun (x : Goldilocks) (k : Nat) => Exec.toModel_fieldPow goldilocks_refines x k
  change Goldilocks.toZMod (fieldPow (fieldPow (TwoAdicOps.twoAdicGenerator n) (2 ^ j)) _) = _
  rw [show Goldilocks.toZMod = goldilocks_refines.toModel from rfl, hpow, hpow]
  change (genZ n ^ 2 ^ j) ^ _ = _
  rw [show n = (n - j) + j by omega, genZ_pow_two_pow (n - j) j (by omega),
    show n - j + j - j = n - j by omega]

/-- The domain point of entry `r` of coset `g` at level `cur`, where the folded level has
`2 ^ lf` points: the coset's base point times a power of the `2 ^ a`-th root of unity. -/
theorem toZMod_domainPoint_group (n cur lf a g r : Nat) (h : cur + lf + a = n) (hn : n ≤ 32)
    (hr : r < 2 ^ a) :
    Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 ^ a * g + r)) =
      genZ (lf + a) ^ reverseBitsLen g lf * genZ a ^ reverseBitsLen r a := by
  rw [toZMod_domainPoint n cur _ (by omega) hn, show n - cur = lf + a by omega,
    reverseBitsLen_group a lf g r hr, pow_add, mul_comm (reverseBitsLen r a) (2 ^ lf), pow_mul,
    show lf + a = a + lf by omega, genZ_pow_two_pow a lf (by omega), mul_comm]

/-! ## One binary fold in the field -/

/-- CertiFRI's `foldRow` in the field: the line through `(X, E0)` and `(-X, E1)` at `B`. -/
noncomputable def foldM (B X E0 E1 : Fp3Model) : Fp3Model :=
  E0 + (B - X) * (E1 - E0) * (-X - X)⁻¹

theorem toModel_foldRow (beta : GoldilocksExt3) (x : Goldilocks) (e0 e1 : GoldilocksExt3) :
    GoldilocksExt3.toModel (foldRow beta x e0 e1) =
      foldM (GoldilocksExt3.toModel beta) (Fp3Model.embedHom (Goldilocks.toZMod x))
        (GoldilocksExt3.toModel e0) (GoldilocksExt3.toModel e1) := by
  unfold foldRow foldM
  rw [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_mul,
    GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_inv,
    toModel_embed, toModel_embed, Goldilocks.toZMod_sub, Goldilocks.toZMod_neg,
    ← Fp3Model.embedHom_apply, ← Fp3Model.embedHom_apply, map_sub, map_neg]

theorem two_ne_zero_F3 : (2 : Fp3Model) ≠ 0 := by
  intro h
  have h2 : Fp3Model.embedHom (2 : ZP) = Fp3Model.embedHom 0 := by rw [map_ofNat, h, map_zero]
  exact absurd (Fp3Model.embedHom_injective h2) (by decide)

/-- The mirror's butterfly with `inv2x = (x + x)⁻¹` is `foldRow` at `x`. -/
theorem toF3_friFold2Step (i : Nat) (b e0 e1 : ExtGl) (x : ZP) (hx : x ≠ 0)
    (hi : (i : ZP) = (x + x)⁻¹) :
    toF3 (friFold2Step i b e0 e1) =
      foldM (toF3 b) (Fp3Model.embedHom x) (toF3 e0) (toF3 e1) := by
  unfold friFold2Step foldM
  rw [toF3_extAdd, toF3_extScale, toF3_extAdd, toF3_extMul, toF3_extScale, toF3_extSub, hi,
    cast_glInv2, ← Fp3Model.embedHom_apply, ← Fp3Model.embedHom_apply, map_inv₀, map_inv₀,
    map_add, map_ofNat]
  have hX : Fp3Model.embedHom x ≠ 0 := by
    intro h; exact hx (Fp3Model.embedHom_injective (h.trans (map_zero _).symm))
  have h2 := two_ne_zero_F3
  set X := Fp3Model.embedHom x
  have hXX : X + X ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero h2 hX
  have hnXX : -X - X ≠ 0 := by
    rw [show -X - X = -(X + X) by ring]; exact neg_ne_zero.mpr hXX
  rw [show -X - X = -(X + X) by ring, inv_neg]
  have hY : (X + X) * (X + X)⁻¹ = 1 := mul_inv_cancel₀ hXX
  have h2i : (2 : Fp3Model)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
  linear_combination toF3 e0 * h2i - (2 : Fp3Model)⁻¹ * (toF3 e1 - toF3 e0) * hY -
    (toF3 e0 - toF3 e1) * X * X⁻¹ * (2 : Fp3Model)⁻¹ * h2i

theorem nz_of_embed {x : ZP} (hx : x ≠ 0) : Fp3Model.embedHom x ≠ 0 := by
  intro h; exact hx (Fp3Model.embedHom_injective (h.trans (map_zero _).symm))

/-! ## The folds -/

theorem friGetD_ofFn {α : Type} (m : Nat) (f : Fin m → α) (i : Nat) (d : α) :
    (Array.ofFn f).getD i d = if h : i < m then f ⟨i, h⟩ else d := by
  simp [Array.getD]

theorem foldRowMulti_one (n cur g : Nat) (beta e0 e1 : GoldilocksExt3) :
    foldRowMulti (F := Goldilocks) n 1 cur g beta #[e0, e1] =
      foldRow beta (domainPoint (F := Goldilocks) n cur (2 * g)) e0 e1 := by
  simp only [foldRowMulti, friGetD_ofFn]
  simp

theorem foldRowMulti_two (n cur g : Nat) (beta e0 e1 e2 e3 : GoldilocksExt3) :
    foldRowMulti (F := Goldilocks) n 2 cur g beta #[e0, e1, e2, e3] =
      foldRow (beta * beta) (domainPoint (F := Goldilocks) n (cur + 1) (2 * g))
        (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 2))) e0 e1)
        (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 2 + 1))) e2 e3) := by
  simp only [foldRowMulti, friGetD_ofFn]
  simp

theorem foldRowMulti_three (n cur g : Nat) (beta e0 e1 e2 e3 e4 e5 e6 e7 : GoldilocksExt3) :
    foldRowMulti (F := Goldilocks) n 3 cur g beta #[e0, e1, e2, e3, e4, e5, e6, e7] =
      foldRow (beta * beta * (beta * beta)) (domainPoint (F := Goldilocks) n (cur + 1 + 1) (2 * g))
        (foldRow (beta * beta) (domainPoint (F := Goldilocks) n (cur + 1) (2 * (g * 2)))
          (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 4))) e0 e1)
          (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 4 + 1))) e2 e3))
        (foldRow (beta * beta) (domainPoint (F := Goldilocks) n (cur + 1) (2 * (g * 2 + 1)))
          (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 4 + 2))) e4 e5)
          (foldRow beta (domainPoint (F := Goldilocks) n cur (2 * (g * 4 + 3))) e6 e7)) := by
  simp only [foldRowMulti, friGetD_ofFn]
  simp

/-- The point of entry `r` of coset `g` at the level whose folded level has `2 ^ lf` points,
for a coset of `2 ^ a` entries, with `r` written as `2 * j`. -/
theorem toZMod_domainPoint_pair (n cur lf a g j : Nat) (h : cur + lf + a = n) (hn : n ≤ 32)
    (ha : 1 ≤ a) (hj : 2 * j < 2 ^ a) :
    Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 * (g * 2 ^ (a - 1) + j))) =
      genZ (lf + a) ^ reverseBitsLen g lf * genZ a ^ reverseBitsLen (2 * j) a := by
  rcases a with _ | a
  · exact absurd ha (by decide)
  · rw [show 2 * (g * 2 ^ (a + 1 - 1) + j) = 2 ^ (a + 1) * g + 2 * j by
      rw [Nat.add_sub_cancel, pow_succ]; ring]
    exact toZMod_domainPoint_group n cur lf (a + 1) g (2 * j) h hn hj

/-- The binary fold: `friFold2` on the bits of `g` (the index at the folded level, which has
`2 ^ lf` points) is `foldRow` at the domain point of the row's first entry, round `i` of a first
domain of `2 ^ n` points. -/
theorem friFold2_eq_foldRow (n i lf g : Nat) (h : i + lf + 1 = n) (hn : n ≤ 32)
    (beta e0 e1 : GoldilocksExt3) :
    friFold2 (bitsOfNat lf g) lf (extGlOf beta) (extGlOf e0) (extGlOf e1) =
      extGlOf (foldRow beta (domainPoint (F := Goldilocks) n i (2 * g)) e0 e1) := by
  apply eq_extGlOf_of_toFp3 (friFold2Step_canon _ _ _ _)
  set s := genZ (lf + 1) ^ reverseBitsLen g lf with hs_def
  have hs : s ≠ 0 := pow_ne_zero _ (genZ_ne_zero _ (by omega))
  have hpt : Goldilocks.toZMod (domainPoint (F := Goldilocks) n i (2 * g)) = s := by
    have e := toZMod_domainPoint_pair n i lf 1 g 0 h hn (by decide) (by decide)
    simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at e
    rw [e, show reverseBitsLen 0 1 = 0 by decide, pow_zero, mul_one]
  rw [toF3_friFold2Step _ _ _ _ s hs, toModel_foldRow, hpt]
  · rfl
  · rw [cast_glInv, cast_glAdd, cast_glExpByBits_rev (lf + 1) lf g (by omega)]

/-- The 4-ary fold: `friFold4` is `foldRowMulti` with `logArity = 2`. -/
theorem friFold4_eq_foldRowMulti (n cur lf g : Nat) (h : cur + lf + 2 = n) (hn : n ≤ 32)
    (beta e0 e1 e2 e3 : GoldilocksExt3) :
    friFold4 (bitsOfNat lf g) lf (extGlOf beta) (extGlOf e0) (extGlOf e1) (extGlOf e2)
        (extGlOf e3) =
      extGlOf (foldRowMulti (F := Goldilocks) n 2 cur g beta #[e0, e1, e2, e3]) := by
  have h2Z : (2 : ZP) ≠ 0 := by decide
  apply eq_extGlOf_of_toFp3 (friFold2Step_canon _ _ _ _)
  set s := genZ (lf + 2) ^ reverseBitsLen g lf with hs_def
  have hs : s ≠ 0 := pow_ne_zero _ (genZ_ne_zero _ (by omega))
  have hw : genZ 2 ≠ 0 := genZ_ne_zero 2 (by decide)
  have p0 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 * (g * 2))) = s := by
    have e := toZMod_domainPoint_pair n cur lf 2 g 0 h hn (by decide) (by decide)
    simp only [add_zero, show 2 - 1 = 1 by rfl, pow_one] at e
    rw [e, show reverseBitsLen (2 * 0) 2 = 0 by decide, pow_zero, mul_one]
  have p1 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 * (g * 2 + 1))) =
      s * genZ 2 := by
    have e := toZMod_domainPoint_pair n cur lf 2 g 1 h hn (by decide) (by decide)
    simp only [show 2 - 1 = 1 by rfl, pow_one] at e
    rw [e, show reverseBitsLen (2 * 1) 2 = 1 by decide, pow_one]
  have p2 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n (cur + 1) (2 * g)) = s ^ 2 := by
    have e := toZMod_domainPoint_pair n (cur + 1) lf 1 g 0 (by omega) hn (by decide) (by decide)
    simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at e
    rw [e, show reverseBitsLen 0 1 = 0 by decide, pow_zero, mul_one,
      ← genZ_succ_sq (lf + 1) (by omega), ← pow_mul, mul_comm, pow_mul]
  rw [foldRowMulti_two, toModel_foldRow, toModel_foldRow, toModel_foldRow,
    GoldilocksExt3.toModel_mul, p0, p1, p2]
  generalize hS : glExpByBits (glTwoAdicGen (lf + 2)) (bitListRevOnto (bitsOfNat lf g) .nil) = S
  have hSc : (S : ZP) = s := by rw [← hS, cast_glExpByBits_rev (lf + 2) lf g (by omega)]
  generalize hI : glInv (glAdd S S) = I
  have hIc : (I : ZP) = (s + s)⁻¹ := by rw [← hI, cast_glInv, cast_glAdd, hSc]
  rw [toF3_friFold2Step (glAdd (glMul I I) (glMul I I)) _ _ _ (s ^ 2) (pow_ne_zero _ hs),
    toF3_extSquare, toF3_friFold2Step I _ _ _ s hs hIc,
    toF3_friFold2Step (glMul I glW2Inv) _ _ _ (s * genZ 2) (mul_ne_zero hs hw)]
  · rfl
  · rw [cast_glMul, hIc, cast_glW2Inv]
    simp only [← two_mul]; field_simp
  · rw [cast_glAdd, cast_glMul, hIc]
    simp only [← two_mul]; field_simp

/-- The 8-ary fold: `friFold8` is `foldRowMulti` with `logArity = 3`. -/
theorem friFold8_eq_foldRowMulti (n cur lf g : Nat) (h : cur + lf + 3 = n) (hn : n ≤ 32)
    (beta e0 e1 e2 e3 e4 e5 e6 e7 : GoldilocksExt3) :
    friFold8 (bitsOfNat lf g) lf (extGlOf beta) (extGlOf e0) (extGlOf e1) (extGlOf e2)
        (extGlOf e3) (extGlOf e4) (extGlOf e5) (extGlOf e6) (extGlOf e7) =
      extGlOf (foldRowMulti (F := Goldilocks) n 3 cur g beta
        #[e0, e1, e2, e3, e4, e5, e6, e7]) := by
  have h2Z : (2 : ZP) ≠ 0 := by decide
  apply eq_extGlOf_of_toFp3 (friFold2Step_canon _ _ _ _)
  set s := genZ (lf + 3) ^ reverseBitsLen g lf with hs_def
  have hs : s ≠ 0 := pow_ne_zero _ (genZ_ne_zero _ (by omega))
  have hw : genZ 3 ≠ 0 := genZ_ne_zero 3 (by decide)
  have hw2 : genZ 2 = genZ 3 ^ 2 := (genZ_succ_sq 2 (by decide)).symm
  have q : ∀ j : Nat, 2 * j < 2 ^ 3 →
      Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 * (g * 4 + j))) =
        s * genZ 3 ^ reverseBitsLen (2 * j) 3 := fun j hj => by
    have e := toZMod_domainPoint_pair n cur lf 3 g j h hn (by decide) hj
    simp only [show 3 - 1 = 2 by rfl, show (2 : Nat) ^ 2 = 4 by rfl] at e
    exact e
  have p0 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n cur (2 * (g * 4))) = s := by
    have e := q 0 (by decide)
    rw [add_zero, show reverseBitsLen (2 * 0) 3 = 0 by decide, pow_zero, mul_one] at e
    exact e
  have p1 := q 1 (by decide)
  have p2 := q 2 (by decide)
  have p3 := q 3 (by decide)
  rw [show reverseBitsLen (2 * 1) 3 = 2 by decide] at p1
  rw [show reverseBitsLen (2 * 2) 3 = 1 by decide, pow_one] at p2
  rw [show reverseBitsLen (2 * 3) 3 = 3 by decide] at p3
  have p4 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n (cur + 1) (2 * (g * 2))) =
      s ^ 2 := by
    have e := toZMod_domainPoint_pair n (cur + 1) lf 2 g 0 (by omega) hn (by decide) (by decide)
    simp only [add_zero, show 2 - 1 = 1 by rfl, pow_one] at e
    rw [e, show reverseBitsLen (2 * 0) 2 = 0 by decide, pow_zero, mul_one,
      ← genZ_succ_sq (lf + 2) (by omega), ← pow_mul, mul_comm, pow_mul]
  have p5 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n (cur + 1) (2 * (g * 2 + 1))) =
      s ^ 2 * genZ 3 ^ 2 := by
    have e := toZMod_domainPoint_pair n (cur + 1) lf 2 g 1 (by omega) hn (by decide) (by decide)
    simp only [show 2 - 1 = 1 by rfl, pow_one] at e
    rw [e, show reverseBitsLen (2 * 1) 2 = 1 by decide, pow_one, hw2,
      ← genZ_succ_sq (lf + 2) (by omega), ← pow_mul, mul_comm 2, pow_mul]
  have p6 : Goldilocks.toZMod (domainPoint (F := Goldilocks) n (cur + 1 + 1) (2 * g)) =
      s ^ 4 := by
    have e := toZMod_domainPoint_pair n (cur + 1 + 1) lf 1 g 0 (by omega) hn (by decide) (by decide)
    simp only [Nat.sub_self, pow_zero, mul_one, add_zero] at e
    rw [e, show reverseBitsLen 0 1 = 0 by decide, pow_zero, mul_one,
      ← genZ_succ_sq (lf + 1) (by omega), ← genZ_succ_sq (lf + 1 + 1) (by omega), ← pow_mul,
      ← pow_mul, show lf + 1 + 1 + 1 = lf + 3 by omega]
    rw [hs_def, ← pow_mul]
    congr 1
    ring
  rw [foldRowMulti_three, toModel_foldRow, toModel_foldRow, toModel_foldRow, toModel_foldRow,
    toModel_foldRow, toModel_foldRow, toModel_foldRow, p0, p1, p2, p3, p4, p5, p6]
  simp only [GoldilocksExt3.toModel_mul]
  generalize hS : glExpByBits (glTwoAdicGen (lf + 3)) (bitListRevOnto (bitsOfNat lf g) .nil) = S
  have hSc : (S : ZP) = s := by rw [← hS, cast_glExpByBits_rev (lf + 3) lf g (by omega)]
  generalize hI : glInv (glAdd S S) = I
  have hIc : (I : ZP) = (s + s)⁻¹ := by rw [← hI, cast_glInv, cast_glAdd, hSc]
  generalize hJ : glAdd (glMul I I) (glMul I I) = J
  have hJc : (J : ZP) = (s ^ 2 + s ^ 2)⁻¹ := by
    rw [← hJ, cast_glAdd, cast_glMul, hIc]
    simp only [← two_mul]; field_simp
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero _ hs
  have hw2' : genZ 3 ^ 2 ≠ 0 := pow_ne_zero _ hw
  have hw3' : genZ 3 ^ 3 ≠ 0 := pow_ne_zero _ hw
  rw [toF3_friFold2Step (glAdd (glMul J J) (glMul J J)) _ _ _ (s ^ 4) (pow_ne_zero _ hs),
    toF3_extSquare, toF3_extSquare,
    toF3_friFold2Step J _ _ _ (s ^ 2) hs2 hJc,
    toF3_friFold2Step (glMul J (glMul glW3Inv glW3Inv)) _ _ _ (s ^ 2 * genZ 3 ^ 2)
      (mul_ne_zero hs2 hw2'),
    toF3_friFold2Step I _ _ _ s hs hIc,
    toF3_friFold2Step (glMul I (glMul glW3Inv glW3Inv)) _ _ _ (s * genZ 3 ^ 2)
      (mul_ne_zero hs hw2'),
    toF3_friFold2Step (glMul I glW3Inv) _ _ _ (s * genZ 3) (mul_ne_zero hs hw),
    toF3_friFold2Step (glMul I (glMul (glMul glW3Inv glW3Inv) glW3Inv)) _ _ _ (s * genZ 3 ^ 3)
      (mul_ne_zero hs hw3')]
  · simp only [toF3_extSquare, toF3_extGlOf]
  · rw [cast_glMul, cast_glMul, cast_glMul, hIc, cast_glW3Inv]
    simp only [← two_mul]; field_simp
  · rw [cast_glMul, hIc, cast_glW3Inv]
    simp only [← two_mul]; field_simp
  · rw [cast_glMul, cast_glMul, hIc, cast_glW3Inv]
    simp only [← two_mul]; field_simp
  · rw [cast_glMul, cast_glMul, hJc, cast_glW3Inv]
    simp only [← two_mul]; field_simp
  · rw [cast_glAdd, cast_glMul, hJc]
    simp only [← two_mul]; field_simp


/-! ## Rows -/

/-- The mirror's binary row, from the low index bit, is `placeRow`. -/
theorem reconEvals2_placeRow (index : Nat) (f s : GoldilocksExt3) :
    reconEvals2 (index % 2) (extGlOf f) (.cons (extGlOf s) .nil) =
      { ok := 1, e0 := extGlOf (placeRow f s index).1, e1 := extGlOf (placeRow f s index).2 } := by
  unfold reconEvals2 placeRow
  by_cases h : index % 2 = 0 <;> simp [h]

/-- The mirror's 4-entry row, from the two low index bits, is `placeRowMulti`. -/
theorem reconEvals4_placeRowMulti (k : Nat) (f s0 s1 s2 : GoldilocksExt3) :
    reconEvals4 (k % 2 + (k / 2) % 2 + (k / 2) % 2) (extGlOf f)
        (.cons (extGlOf s0) (.cons (extGlOf s1) (.cons (extGlOf s2) .nil))) =
      let row := placeRowMulti (2 ^ 2) f #[s0, s1, s2] (k % 2 ^ 2)
      { ok := 1, e0 := extGlOf (row.getD 0 0), e1 := extGlOf (row.getD 1 0),
        e2 := extGlOf (row.getD 2 0), e3 := extGlOf (row.getD 3 0) } := by
  have hk : k % 2 + (k / 2) % 2 + (k / 2) % 2 = k % 2 ^ 2 := by omega
  have hlt : k % 2 ^ 2 < 4 := Nat.mod_lt _ (by decide)
  rw [hk]
  generalize k % 2 ^ 2 = j at hlt ⊢
  interval_cases j <;> simp [reconEvals4, placeRowMulti]

/-- The mirror's 8-entry row, from the three low index bits, is `placeRowMulti`. -/
theorem reconEvals8_placeRowMulti (k : Nat) (f s0 s1 s2 s3 s4 s5 s6 : GoldilocksExt3) :
    reconEvals8 (k % 2 + 2 * ((k / 2) % 2) + 4 * ((k / 2 / 2) % 2)) (extGlOf f)
        (.cons (extGlOf s0) (.cons (extGlOf s1) (.cons (extGlOf s2) (.cons (extGlOf s3)
          (.cons (extGlOf s4) (.cons (extGlOf s5) (.cons (extGlOf s6) .nil))))))) =
      let row := placeRowMulti (2 ^ 3) f #[s0, s1, s2, s3, s4, s5, s6] (k % 2 ^ 3)
      { ok := 1, e0 := extGlOf (row.getD 0 0), e1 := extGlOf (row.getD 1 0),
        e2 := extGlOf (row.getD 2 0), e3 := extGlOf (row.getD 3 0),
        e4 := extGlOf (row.getD 4 0), e5 := extGlOf (row.getD 5 0),
        e6 := extGlOf (row.getD 6 0), e7 := extGlOf (row.getD 7 0) } := by
  have hk : k % 2 + 2 * ((k / 2) % 2) + 4 * ((k / 2 / 2) % 2) = k % 2 ^ 3 := by omega
  have hlt : k % 2 ^ 3 < 8 := Nat.mod_lt _ (by decide)
  rw [hk]
  generalize k % 2 ^ 3 = j at hlt ⊢
  interval_cases j <;> simp [reconEvals8, placeRowMulti]

/-! ## Roll-in -/



/-- A roll-in at the folded height adds `β ^ (2 ^ a)` times the reduced opening, as
`foldChainMulti` does. -/
theorem rollinArity_hit (lf la h : Nat) (f beta ro : GoldilocksExt3) (rest : RollBucketList)
    (hh : h = lf) :
    rollinArity (extGlOf f) lf la (extGlOf beta) (.cons { height := h, ro := extGlOf ro } rest) =
      { folded := extGlOf (f + fieldPowTwo beta la * ro), rest := rest } := by
  unfold rollinArity
  simp only [hh, beq_self_eq_true, ↓reduceIte, RollinOut.mk.injEq, and_true]
  apply eq_extGlOf_of_toFp3 (extAdd_canon _ _)
  rw [toF3_extAdd, toF3_extMul, toF3_extExpPow2, GoldilocksExt3.toModel_add,
    GoldilocksExt3.toModel_mul, toModel_fieldPowTwo]
  rfl

/-- Without a bucket at the folded height the mirror adds nothing; CertiFRI adds `β ^ (2 ^ a)`
times a zero reduced opening. -/
theorem rollinArity_miss (lf la : Nat) (f beta : GoldilocksExt3) (rb : RollBucketList)
    (hmiss : ∀ b rest, rb = .cons b rest → b.height ≠ lf) :
    rollinArity (extGlOf f) lf la (extGlOf beta) rb =
      { folded := extGlOf (f + fieldPowTwo beta la * 0), rest := rb } := by
  have hf : f + fieldPowTwo beta la * 0 = f := by
    apply eq_of_toModel
    rw [GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul, GoldilocksExt3.toModel_zero,
      mul_zero, add_zero]
  rw [hf]
  unfold rollinArity
  cases rb with
  | nil => rfl
  | cons b rest =>
    have hne : (b.height == lf) = false := beq_false_of_ne (hmiss b rest rfl)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

/-! ## The final polynomial -/

theorem glExpByBits_lt (base : Nat) : ∀ bits : BitList, glExpByBits base bits < glPrime
  | .nil => by show 1 < glPrime; decide
  | .cons b rest => by
    show glCondMul b base (glExpByBits (glMul base base) rest) < glPrime
    unfold glCondMul
    split
    · exact glExpByBits_lt _ rest
    · exact Nat.mod_lt _ (by decide)

/-- The mirror's final point `xFinal` is CertiFRI's `domainPoint` after the last round. -/
theorem xFinal_eq_domainPoint (n sum logFinal k : Nat) (h : sum + logFinal = n) (hn : n ≤ 32) :
    glExpByBits (glTwoAdicGen logFinal) (bitListRevOnto (bitsOfNat logFinal k) .nil) =
      (domainPoint (F := Goldilocks) n sum k).toNat := by
  apply cast_inj_of_lt (glExpByBits_lt _ _) (Goldilocks.toNat_lt_order _)
  rw [cast_glExpByBits_rev logFinal logFinal k (by omega)]
  show _ = Goldilocks.toZMod _
  rw [toZMod_domainPoint n sum k (by omega) hn, show n - sum = logFinal by omega]

theorem evalFinalPoly_canon (x : Nat) : ∀ xs : ExtGlList, ExtCanon (evalFinalPoly xs x)
  | .nil => extZero_canon
  | .cons _ _ => extAdd_canon _ _

private theorem toF3_evalFinalPoly (x : Goldilocks) : ∀ (xs : ExtGlList) (l : List GoldilocksExt3),
    LRel ExtRel (extGlListToList xs) l →
    toF3 (evalFinalPoly xs x.toNat) = GoldilocksExt3.toModel
      (l.foldr (fun c acc => acc * ExtensionOps.embed (F := Goldilocks) x + c) 0)
  | .nil, [], _ => by
    rw [List.foldr_nil, GoldilocksExt3.toModel_zero]
    show toF3 extZero = 0
    ext <;> simp [extZero]
  | .nil, _ :: _, h => absurd h (by simp [extGlListToList, LRel])
  | .cons _ _, [], h => absurd h (by simp [extGlListToList, LRel])
  | .cons c rest, a :: l, h => by
    obtain ⟨hc, hrest⟩ : ExtRel c a ∧ LRel ExtRel (extGlListToList rest) l := h
    rw [List.foldr_cons, GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul, toModel_embed,
      ← toF3_evalFinalPoly x rest l hrest, hc]
    show toF3 (extAdd (extGlOf a) (extScale (evalFinalPoly rest x.toNat) x.toNat)) = _
    rw [toF3_extAdd, toF3_extScale, toF3_extGlOf]
    rw [mul_comm, add_comm]
    rfl

/-- The mirror's `evalFinalPoly` is CertiFRI's `horner`, on related coefficient lists. -/
theorem evalFinalPoly_eq_horner (xs : ExtGlList) (cs : Array GoldilocksExt3)
    (h : ExtListRel xs cs) (x : Goldilocks) :
    evalFinalPoly xs x.toNat = extGlOf (horner cs (ExtensionOps.embed (F := Goldilocks) x)) := by
  apply eq_extGlOf_of_toFp3 (evalFinalPoly_canon _ _)
  rw [toF3_evalFinalPoly x xs cs.toList h]
  unfold horner
  rw [Array.foldr_toList]

/-! ## One round of a query -/

/-- The mirror's list of a list of CertiFRI values. -/
def extListOf : List GoldilocksExt3 → ExtGlList
  | [] => .nil
  | a :: l => .cons (extGlOf a) (extListOf l)

theorem eq_extListOf : ∀ (sl : ExtGlList) (l : List GoldilocksExt3),
    LRel ExtRel (extGlListToList sl) l → sl = extListOf l
  | .nil, [], _ => rfl
  | .nil, _ :: _, h => absurd h (by simp [extGlListToList, LRel])
  | .cons _ _, [], h => absurd h (by simp [extGlListToList, LRel])
  | .cons s rest, a :: l, h => by
    obtain ⟨hs, hrest⟩ : ExtRel s a ∧ LRel ExtRel (extGlListToList rest) l := h
    rw [extListOf, ← eq_extListOf rest l hrest, ← hs]

theorem foldRowMulti_one_row (n cur g : Nat) (beta : GoldilocksExt3) (row : Array GoldilocksExt3) :
    foldRowMulti (F := Goldilocks) n 1 cur g beta row =
      foldRow beta (domainPoint (F := Goldilocks) n cur (2 * g)) (row.getD 0 0) (row.getD 1 0) := by
  simp only [foldRowMulti, friGetD_ofFn]
  simp

theorem array_eta4 {α : Type} (arr : Array α) (d : α) (h : arr.size = 4) :
    arr = #[arr.getD 0 d, arr.getD 1 d, arr.getD 2 d, arr.getD 3 d] := by
  rcases arr with ⟨l⟩
  simp only [List.size_toArray] at h
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | ⟨x, l⟩⟩⟩⟩⟩ <;> simp at h ⊢

theorem array_eta8 {α : Type} (arr : Array α) (d : α) (h : arr.size = 8) :
    arr = #[arr.getD 0 d, arr.getD 1 d, arr.getD 2 d, arr.getD 3 d, arr.getD 4 d,
      arr.getD 5 d, arr.getD 6 d, arr.getD 7 d] := by
  rcases arr with ⟨l⟩
  simp only [List.size_toArray] at h
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ |
    ⟨x, l⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢

/-- A binary round: the mirror's row and fold, when the row is accepted, are CertiFRI's
`placeRowMulti` and `foldRowMulti` at round `cum` (the bits folded so far), on the index
`K = index >>> cum`. -/
theorem friRound1 (n cum lf K : Nat) (h : cum + lf + 1 = n) (hn : n ≤ 32)
    (f beta : GoldilocksExt3) (sl : ExtGlList) (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals2 (K % 2) (extGlOf f) sl).ok ≠ 0) :
    friFold2 (bitsOfNat lf (K / 2)) lf (extGlOf beta) (reconEvals2 (K % 2) (extGlOf f) sl).e0
        (reconEvals2 (K % 2) (extGlOf f) sl).e1 =
      extGlOf (foldRowMulti (F := Goldilocks) n 1 cum (K / 2) beta
        (placeRowMulti (2 ^ 1) f sa (K % 2 ^ 1))) := by
  rcases sa with ⟨l⟩
  rw [eq_extListOf sl l hs] at hok ⊢
  rcases l with _ | ⟨t0, _ | ⟨t1, l⟩⟩
  · simp [extListOf, reconEvals2] at hok
  · rw [extListOf, extListOf, reconEvals2_placeRow, foldRowMulti_one_row]
    dsimp only
    rw [friFold2_eq_foldRow n cum lf (K / 2) h hn]
    have hk : K % 2 < 2 := Nat.mod_lt _ (by decide)
    unfold placeRow
    by_cases h0 : K % 2 = 0
    · simp [placeRowMulti, h0]
    · have h1 : K % 2 = 1 := by omega
      simp [placeRowMulti, h1]
  · simp [extListOf, reconEvals2] at hok

/-- A 4-ary round, as `friRound1`. -/
theorem friRound2 (n cum lf K : Nat) (h : cum + lf + 2 = n) (hn : n ≤ 32)
    (f beta : GoldilocksExt3) (sl : ExtGlList) (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals4 (K % 2 + (K / 2) % 2 + (K / 2) % 2) (extGlOf f) sl).ok ≠ 0) :
    friFold4 (bitsOfNat lf (K / 2 / 2)) lf (extGlOf beta)
        (reconEvals4 (K % 2 + (K / 2) % 2 + (K / 2) % 2) (extGlOf f) sl).e0
        (reconEvals4 (K % 2 + (K / 2) % 2 + (K / 2) % 2) (extGlOf f) sl).e1
        (reconEvals4 (K % 2 + (K / 2) % 2 + (K / 2) % 2) (extGlOf f) sl).e2
        (reconEvals4 (K % 2 + (K / 2) % 2 + (K / 2) % 2) (extGlOf f) sl).e3 =
      extGlOf (foldRowMulti (F := Goldilocks) n 2 cum (K / 2 / 2) beta
        (placeRowMulti (2 ^ 2) f sa (K % 2 ^ 2))) := by
  rcases sa with ⟨l⟩
  rw [eq_extListOf sl l hs] at hok ⊢
  rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, l⟩⟩⟩⟩
  · simp [extListOf, reconEvals4] at hok
  · simp [extListOf, reconEvals4] at hok
  · simp [extListOf, reconEvals4] at hok
  · rw [extListOf, extListOf, extListOf, extListOf, reconEvals4_placeRowMulti]
    dsimp only
    rw [friFold4_eq_foldRowMulti n cum lf (K / 2 / 2) h hn,
      ← array_eta4 (placeRowMulti (2 ^ 2) f #[t0, t1, t2] (K % 2 ^ 2)) 0 (by simp [placeRowMulti])]
  · simp [extListOf, reconEvals4] at hok

/-- An 8-ary round, as `friRound1`. -/
theorem friRound3 (n cum lf K : Nat) (h : cum + lf + 3 = n) (hn : n ≤ 32)
    (f beta : GoldilocksExt3) (sl : ExtGlList) (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals8 (K % 2 + 2 * ((K / 2) % 2) + 4 * ((K / 2 / 2) % 2)) (extGlOf f)
      sl).ok ≠ 0) :
    let ev := reconEvals8 (K % 2 + 2 * ((K / 2) % 2) + 4 * ((K / 2 / 2) % 2)) (extGlOf f) sl
    friFold8 (bitsOfNat lf (K / 2 / 2 / 2)) lf (extGlOf beta)
        ev.e0 ev.e1 ev.e2 ev.e3 ev.e4 ev.e5 ev.e6 ev.e7 =
      extGlOf (foldRowMulti (F := Goldilocks) n 3 cum (K / 2 / 2 / 2) beta
        (placeRowMulti (2 ^ 3) f sa (K % 2 ^ 3))) := by
  intro ev
  rcases sa with ⟨l⟩
  have hsl := eq_extListOf sl l hs
  subst hsl
  rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ |
    ⟨t7, l⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [extListOf, reconEvals8] at hok; done)
  simp only [ev, extListOf, reconEvals8_placeRowMulti]
  rw [friFold8_eq_foldRowMulti n cum lf (K / 2 / 2 / 2) h hn,
    ← array_eta8 (placeRowMulti (2 ^ 3) f #[t0, t1, t2, t3, t4, t5, t6] (K % 2 ^ 3)) 0
      (by simp [placeRowMulti])]

/-! ## A query -/

/-- The roll-in buckets the mirror carries at a level with `2 ^ logCur` points, against the
reduced openings `rs` that CertiFRI adds after the remaining rounds `as`: a bucket at a round's
folded height carries that round's reduced opening; a round without one adds a zero reduced
opening; no bucket is left after the last round. -/
def RollRel : Nat → List Nat → RollBucketList → List GoldilocksExt3 → Prop
  | _, [], rb, _ => rb = .nil
  | _, _ :: _, _, [] => False
  | logCur, a :: as, .nil, r :: rs => r = 0 ∧ RollRel (logCur - a) as .nil rs
  | logCur, a :: as, .cons b rest, r :: rs =>
    (b.height = logCur - a ∧ b.ro = extGlOf r ∧ RollRel (logCur - a) as rest rs) ∨
    (b.height ≠ logCur - a ∧ r = 0 ∧ RollRel (logCur - a) as (.cons b rest) rs)

theorem rollinArity_rel (logCur a : Nat) (as : List Nat) (rb : RollBucketList)
    (r : GoldilocksExt3) (rs : List GoldilocksExt3) (f beta : GoldilocksExt3)
    (h : RollRel logCur (a :: as) rb (r :: rs)) :
    ∃ rb', rollinArity (extGlOf f) (logCur - a) a (extGlOf beta) rb =
        { folded := extGlOf (f + fieldPowTwo beta a * r), rest := rb' } ∧
      RollRel (logCur - a) as rb' rs := by
  cases rb with
  | nil =>
    obtain ⟨hr, hrest⟩ := h
    subst hr
    exact ⟨.nil, rollinArity_miss _ _ _ _ _ (fun _ _ he => by cases he), hrest⟩
  | cons b rest =>
    rcases h with ⟨hh, hro, hrest⟩ | ⟨hh, hr, hrest⟩
    · cases b with
      | mk bh bro =>
        simp only at hh hro
        subst hro
        exact ⟨rest, rollinArity_hit _ _ _ _ _ _ _ hh, hrest⟩
    · subst hr
      refine ⟨.cons b rest, rollinArity_miss _ _ _ _ _ (fun b' rest' he => ?_), hrest⟩
      rw [← (RollBucketList.cons.inj he).1]
      exact hh

theorem getD_of_drop {α : Type} (arr : Array α) (k : Nat) (d r : α) (rs : List α)
    (h : arr.toList.drop k = r :: rs) : arr.getD k d = r := by
  have h2 := congrArg List.head? h
  rw [List.head?_drop] at h2
  simp only [List.head?_cons] at h2
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h2]
  rfl

theorem drop_succ_of {α : Type} (l : List α) (k : Nat) (r : α) (rs : List α)
    (h : l.drop k = r :: rs) : l.drop (k + 1) = rs := by
  rw [← List.drop_drop, h]
  rfl

theorem shiftRight_add_div (index c a : Nat) : index >>> (c + a) = (index >>> c) / 2 ^ a := by
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow]

/-- One step of `foldChainMulti`, for round `i` of log-arity `a`. -/
theorem foldChainMulti_succ_fst (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (sibs : Nat → Array GoldilocksExt3) (betas : Array GoldilocksExt3) (index i : Nat)
    (hi : i < arities.length) :
    (foldChainMulti (F := Goldilocks) n arities ros sibs betas index (i + 1)).1 =
      foldRowMulti (F := Goldilocks) n arities[i] (cumLogArity arities i)
          ((index >>> cumLogArity arities i) / 2 ^ arities[i]) (betas.getD i 0)
          (placeRowMulti (2 ^ arities[i])
            (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1 (sibs i)
            ((index >>> cumLogArity arities i) % 2 ^ arities[i])) +
        fieldPowTwo (betas.getD i 0) arities[i] * ros.getD (i + 1) 0 := by
  rw [foldChainMulti]
  dsimp only
  rw [List.getD_eq_getElem _ _ hi, shiftRight_add_div]

theorem range_succ_map {α : Type} (f : Nat → α) (i j : Nat) :
    (List.range (j + 1)).map (fun k => f (i + k)) =
      f i :: (List.range j).map (fun k => f (i + 1 + k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  congr 1
  omega

/-- **A query's fold chain.** Started at round `i` of a schedule `arities` on the value of
CertiFRI's fold chain after `i` rounds, the mirror's `verifyQueryMulti` (the remaining arities,
challenges, sibling rows and roll-in buckets related to CertiFRI's) accepts only when the
schedule ends at `logFinal`, and then ends on the value of CertiFRI's fold chain after the last
round, with the bits of the index at the final level. -/
theorem verifyQueryMulti_foldChainMulti (n index logFinal maxLogArity : Nat) (hn : n ≤ 32)
    (arities : List Nat) (ros : Array GoldilocksExt3) (sibs : Nat → Array GoldilocksExt3)
    (betas : Array GoldilocksExt3) :
    ∀ (j i : Nat) (openings : ExtGlListList) (bs : ExtGlList) (las : NatList)
      (roRest : RollBucketList),
      i + j = arities.length → cumLogArity arities i ≤ n →
      natListToList las = arities.drop i →
      LRel ExtRel (extGlListToList bs) (betas.toList.drop i) →
      LRel ExtListRel (extGlListListToList openings)
        ((List.range j).map fun k => sibs (i + k)) →
      RollRel (n - cumLogArity arities i) (arities.drop i) roRest (ros.toList.drop (i + 1)) →
      (verifyQueryMulti
          (extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1)
          bs openings las (bitsOfNat (n - cumLogArity arities i) (index >>> cumLogArity arities i))
          (n - cumLogArity arities i) roRest logFinal maxLogArity).ok = 1 →
      (verifyQueryMulti
          (extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1)
          bs openings las (bitsOfNat (n - cumLogArity arities i) (index >>> cumLogArity arities i))
          (n - cumLogArity arities i) roRest logFinal maxLogArity).folded =
        extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index
          arities.length).1 ∧
      (verifyQueryMulti
          (extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1)
          bs openings las (bitsOfNat (n - cumLogArity arities i) (index >>> cumLogArity arities i))
          (n - cumLogArity arities i) roRest logFinal maxLogArity).remBits =
        bitsOfNat logFinal (index >>> arities.sum) ∧
      arities.sum + logFinal = n := by
  intro j
  induction j with
  | zero =>
    intro i openings bs las roRest hij hcum hlas hbs hop hroll hok
    have hi : i = arities.length := by omega
    subst hi
    rw [List.drop_length] at hlas hroll
    have hlas' : las = .nil := by
      cases las with
      | nil => rfl
      | cons _ _ => simp [natListToList] at hlas
    have hop' : openings = .nil := by
      cases openings with
      | nil => rfl
      | cons _ _ => simp [extGlListListToList, LRel] at hop
    have hroll' : roRest = .nil := hroll
    subst hlas' hop' hroll'
    rw [cumLogArity_length] at hok hcum ⊢
    cases bs with
    | cons _ _ => simp [verifyQueryMulti] at hok
    | nil =>
      by_cases hc : n - arities.sum = logFinal
      · simp only [verifyQueryMulti, hc, beq_self_eq_true, ↓reduceIte, true_and]
        omega
      · have hcf : (n - arities.sum == logFinal) = false := beq_false_of_ne hc
        simp [verifyQueryMulti, hcf] at hok
  | succ j ih =>
    intro i openings bs las roRest hij hcum hlas hbs hop hroll hok
    have hi : i < arities.length := by omega
    have hdrop : arities.drop i = arities[i] :: arities.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hC : cumLogArity arities (i + 1) = cumLogArity arities i + arities[i] :=
      cumLogArity_succ arities hi
    rw [hdrop] at hlas hroll
    rw [range_succ_map] at hop
    cases las with
    | nil => exact absurd hlas (by simp [natListToList]; omega)
    | cons la laRest =>
    simp only [natListToList, List.cons.injEq] at hlas
    obtain ⟨hla, hlas⟩ := hlas
    subst hla
    cases openings with
    | nil => simp [extGlListListToList, LRel] at hop
    | cons sl opRest =>
    obtain ⟨hsl, hop⟩ : ExtListRel sl (sibs i) ∧ _ := hop
    generalize hdb : betas.toList.drop i = dbs at hbs
    cases bs with
    | nil => simp [verifyQueryMulti] at hok
    | cons bh brest =>
    cases dbs with
    | nil => exact absurd hbs (by simp [extGlListToList, LRel])
    | cons t ts =>
    obtain ⟨hbh, hbs⟩ : ExtRel bh t ∧ _ := hbs
    subst hbh
    have hbeta : betas.getD i 0 = t := getD_of_drop betas i 0 t ts hdb
    have hbs' : betas.toList.drop (i + 1) = ts := drop_succ_of _ i t ts hdb
    generalize hdr : ros.toList.drop (i + 1) = drs at hroll
    cases drs with
    | nil => exact absurd hroll (by simp [RollRel])
    | cons r rs =>
    have hro : ros.getD (i + 1) 0 = r := getD_of_drop ros (i + 1) 0 r rs hdr
    have hrs : ros.toList.drop (i + 1 + 1) = rs := drop_succ_of _ (i + 1) r rs hdr
    set a := arities[i] with ha
    set c := cumLogArity arities i with hc
    set K := index >>> c with hK
    set f := (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1 with hf
    have hstep := foldChainMulti_succ_fst n arities ros sibs betas index i hi
    rw [← ha, ← hc, ← hK, ← hf, hbeta, hro] at hstep
    obtain ⟨rb', hri, hroll'⟩ := rollinArity_rel (n - c) a _ roRest r rs
      (foldRowMulti (F := Goldilocks) n a c (K / 2 ^ a) t (placeRowMulti (2 ^ a) f (sibs i)
        (K % 2 ^ a))) t hroll
    have key := ih (i + 1) opRest brest laRest rb' (by omega)
    rw [hC] at key
    unfold verifyQueryMulti at hok ⊢
    dsimp only at hok ⊢
    by_cases hbad : (a == 0 || decide (a > maxLogArity) || decide (n - c < a)) = true
    · simp [hbad] at hok
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hab : 1 ≤ a ∧ a ≤ n - c := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
      obtain ⟨m, hm⟩ : ∃ m, n - c = m + a := ⟨n - c - a, by omega⟩
      have key' := key (by omega) hlas (by rw [hbs']; exact hbs) hop
        (by rw [show n - (c + a) = n - c - a by omega, hrs]; exact hroll')
      rw [show n - (c + a) = m by omega, shiftRight_add_div, ← hK, hstep] at key'
      rw [show n - c - a = m by omega] at hri
      by_cases h1 : a = 1
      · rw [h1] at hm hri key'
        rw [hm] at hok ⊢
        simp only [h1, beq_self_eq_true, ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals2 (K % 2) (extGlOf f) sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals2 (K % 2) (extGlOf f) sl).ok == 0) = false :=
            beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          rw [friRound1 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 = K / 2 ^ 1 by rfl, hri] at hok ⊢
          dsimp only at hok ⊢
          exact key' hok
      by_cases h2 : a = 2
      · rw [h2] at hm hri key'
        rw [hm] at hok ⊢
        simp only [h2, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl).ok == 0) =
              false := beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          rw [friRound2 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 / 2 = K / 2 ^ 2 by omega, hri] at hok ⊢
          dsimp only at hok ⊢
          exact key' hok
      by_cases h3 : a = 3
      · rw [h3] at hm hri key'
        rw [hm] at hok ⊢
        simp only [h3, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f)
            sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f)
              sl).ok == 0) = false := beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          rw [friRound3 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 / 2 / 2 = K / 2 ^ 3 by omega, hri] at hok ⊢
          dsimp only at hok ⊢
          exact key' hok
      have hne1 : (a == 1) = false := beq_false_of_ne h1
      have hne2 : (a == 2) = false := beq_false_of_ne h2
      have hne3 : (a == 3) = false := beq_false_of_ne h3
      simp [hne1, hne2, hne3] at hok


/-! ## Where the two models differ

* Arity. The mirror folds by `2`, `4` or `8` only and rejects a round of any other log-arity
  even when `maxLogArity` allows it (`mirrorArity4Ok`); CertiFRI's `foldRowMulti` folds by any
  power of two, and `scheduleValid` bounds a round by `maxLogArity` alone. The two agree when
  `maxLogArity ≤ 3`.
* Schedule. The mirror reads each round's log-arity from the proof; CertiFRI's multi-arity
  verifier is run on a schedule fixed by the caller (`scheduleOfShape` in
  `verifyTensorMultiArity`). `verifyQueryMulti_foldChainMulti` relates the two on the same
  schedule.
* Roll-in. The mirror adds a reduced opening only where a bucket sits at the folded height;
  CertiFRI adds `fieldPowTwo β a * ros[i + 1]` after every round. `RollRel` states when these
  agree: a round without a bucket has a zero reduced opening.
* Constant final polynomial. With `logFinalPolyLen = 0` CertiFRI also requires the reduced
  opening at the final height to be zero (`constOk`); the query loop of the mirror has no such
  check (`mirrorConstFinalOk`, `certiFriConstOk`).
-/

/-- `n` zero cubic-extension elements. -/
def extZeros : Nat → ExtGlList
  | 0 => .nil
  | k + 1 => .cons extZero (extZeros k)

/-- The mirror's verdict on a single 16-ary round (`logArity = 4`) under `maxLogArity = 4`. -/
def mirrorArity4Ok : Nat :=
  (verifyQueryMulti extZero (.cons extZero .nil) (.cons (extZeros 15) .nil) (.cons 4 .nil)
    (bitsOfNat 4 0) 4 .nil 0 4).ok

theorem mirrorArity4Ok_eq : mirrorArity4Ok = 0 := by decide

/-- The mirror's verdict on a query with no folding round whose value `1` (a nonzero reduced
opening at the final height) equals the constant final polynomial `1`. -/
def mirrorConstFinalOk : Bool :=
  (verifyQueryMulti extOne .nil .nil .nil .nil 0 .nil 0 1).ok == 1 &&
    extEq (verifyQueryMulti extOne .nil .nil .nil .nil 0 .nil 0 1).folded
      (evalFinalPoly (.cons extOne .nil) 1) == 1

theorem mirrorConstFinalOk_eq : mirrorConstFinalOk = true := by decide

/-- CertiFRI's `constOk` on the same query: `logFinalPolyLen = 0` and the reduced opening at the
final height `1`. -/
def certiFriConstOk : Bool :=
  (0 : Nat) != 0 || (#[(1 : GoldilocksExt3)].getD 0 0 == 0)

theorem certiFriConstOk_eq : certiFriConstOk = false := by decide

/-! ## Axioms -/

/-- info: 'WireBridge.friFold2_eq_foldRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friFold2_eq_foldRow

/-- info: 'WireBridge.friFold4_eq_foldRowMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friFold4_eq_foldRowMulti

/-- info: 'WireBridge.friFold8_eq_foldRowMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms friFold8_eq_foldRowMulti

/-- info: 'WireBridge.evalFinalPoly_eq_horner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evalFinalPoly_eq_horner

/-- info: 'WireBridge.xFinal_eq_domainPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms xFinal_eq_domainPoint

/-- info: 'WireBridge.verifyQueryMulti_foldChainMulti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms verifyQueryMulti_foldChainMulti

/-- info: 'WireBridge.mirrorArity4Ok_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms mirrorArity4Ok_eq

end WireBridge
