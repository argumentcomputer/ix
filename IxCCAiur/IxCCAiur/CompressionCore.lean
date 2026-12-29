import IxCCAiur.CompressionIntrinsicsDefs
import IxCCAiur.WitnessIOProofs
import IxCCAiur.FieldLowerProof
import Aiur.Optimized.Depth.Soundness

set_option linter.unusedTactic false

/-! # Goldilocks Algebra, Contracts & Multi-Field World Lemmas (`IxCCAiur.CompressionCore`) -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompressionIntrinsicsProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower
  (Expr Pat Fn natLimit moduleName qualified qualifyName qualifyPat qualifyExpr
   qualifyPatF qualifyExprF hasDoubleColon allDistinct allDistinct_iff_nodup
   isPlainExpr isPlainList isPlainArms isPlainExpr_qualifyExprF
   vE litE letE matchE callE entryName)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalFn_plain_inv evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_array3_inv evalExpr_array8_inv
   evalExpr_let_wildcard_inv evalExpr_let_bind_inv evalExpr_let_tuple2_inv
   evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.TypedGadgets
  (FieldCompatible64 fieldBound64 fieldCompatible64_goldilocks
   evalExpr_call3_inv evalExpr_match_lit_wild_inv)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.FieldLower
  (FieldOp fieldAddE fieldSubE fieldMulE fieldNegE fieldIsZeroE fieldEqE
   fieldInvVarE fieldInvE fieldDivVarsE fieldDivE fieldOpExpr fieldOpBody
   goldilocksModulus bn254Modulus bls12381Modulus checkFieldsIsZero)
open IxCC.AiurBackend.FieldLowerProof
  (FieldsIsZeroSpec fieldsIsZeroSpec_of_check
   fieldCompatible64_bn254 fieldCompatible64_bls12381
   zmod_natCast_ne_zero)
open IxCC.AiurBackend.Blake3Spec
  (hasNoControl no_evalExit_of_noControl evalFn_noControl_inv
   evalExpr_var_eq evalExpr_global_literal_inv evalExpr_project_inv evalExpr_call5_inv
   vecV u64v Stream Blake3LibraryWorld checkBlake3World blake3LibraryWorld_of_check)
open IxCC.AiurBackend.WitnessIO
  (isValidByteList isValidByteList_ofUInt8List ByteStreamRel KzgInputRel
   WitnessByteContracts WitnessWordContracts StarkIOWorld KzgIOWorld IxVMIOWorld
   checkStarkIOFunctions checkKzgIOFunctions
   starkIOWorld_of_check kzgIOWorld_of_check
   witnessByteContracts_of_blake3 witnessWordContracts_of_blake3
   starkIo_read_byte_stream_sound starkIo_read_channel_sound
   kzgIo_read_stream_sound kzgIo_sized_channel_sound
   ixvmIo_read_claim_sound ixvmIo_read_info_sound
   ixvmIo_read_stream_sound ixvmIo_read_tag_sound
   WitnessChannelKind witnessVarName witnessWrapperBody
   witness_wrapper_sound witness_wrapper_assertOk_sound)
open IxCC.AiurBackend.CompressionIntrinsics

/-! ## Section 1: Pure Goldilocks (`GLF`) & Cubic Extension (`ExtGL`) Algebra + No-Wrap Bounds -/

section GoldilocksAlgebra

/-- Canonical Goldilocks prime modulus `2^64 - 2^32 + 1 = 18446744069414584321`. -/
abbrev glModulus : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- Native Goldilocks prime field `ZMod (2^64 - 2^32 + 1)`. -/
abbrev GLF := Aiur.Library.U32.Goldilocks.F

theorem glModulus_eq_emulated : glModulus = Aiur.Library.Field.Goldilocks.Emulated.modulus := rfl

theorem glModulus_pos : 0 < glModulus := by
  unfold glModulus Aiur.Library.U32.Goldilocks.modulus; omega

/-- Cubic extension element of `GLF[X] / (X^3 - X - 1)` represented by its
coefficient triple `(c0, c1, c2)` denoting `c0 + c1 * X + c2 * X^2`. -/
structure ExtGL where
  c0 : GLF
  c1 : GLF
  c2 : GLF
  deriving DecidableEq, Repr

namespace ExtGL

/-- Additive identity `0` in `ExtGL`. -/
def zero : ExtGL := ⟨0, 0, 0⟩

/-- Multiplicative identity `1` in `ExtGL`. -/
def one : ExtGL := ⟨1, 0, 0⟩

/-- Componentwise addition in `ExtGL`. -/
def add (a b : ExtGL) : ExtGL :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩

/-- Componentwise subtraction in `ExtGL`. -/
def sub (a b : ExtGL) : ExtGL :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩

/-- Componentwise negation in `ExtGL`. -/
def neg (a : ExtGL) : ExtGL :=
  ⟨-a.c0, -a.c1, -a.c2⟩

/-- Direct polynomial multiplication in `GLF[X] / (X^3 - X - 1)` using `X^3 = 1 + X`,
`X^4 = X + X^2`. -/
def mul (a b : ExtGL) : ExtGL :=
  ⟨a.c0 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 + a.c1 * b.c2 + a.c2 * b.c1 + a.c2 * b.c2,
   a.c0 * b.c2 + a.c2 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2⟩

/-- Karatsuba multiplication matching `Goldilocks::eg_mul`. -/
def karatsubaMul (a b : ExtGL) : ExtGL :=
  let v0 := a.c0 * b.c0
  let v1 := a.c1 * b.c1
  let v2 := a.c2 * b.c2
  let m01 := ((a.c0 + a.c1) * (b.c0 + b.c1) - v0) - v1
  let m02 := ((a.c0 + a.c2) * (b.c0 + b.c2) - v0) - v2
  let m12 := ((a.c1 + a.c2) * (b.c1 + b.c2) - v1) - v2
  ⟨v0 + m12, (m01 + m12) + v2, (m02 + v1) + v2⟩

/-- Exact equivalence between Karatsuba multiplication (`Goldilocks::eg_mul`) and
polynomial multiplication modulo `X^3 - X - 1`. -/
theorem karatsubaMul_eq_mul (a b : ExtGL) : karatsubaMul a b = mul a b := by
  cases a; cases b
  simp only [karatsubaMul, mul, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Adjugate cofactor triple `(d0, d1, d2)` in `GLF[X] / (X^3 - X - 1)` used by
`Goldilocks::eg_inverse`. -/
def adj (a : ExtGL) : ExtGL :=
  let s := a.c0 + a.c2
  ⟨s * s - a.c1 * (a.c1 + a.c2),
   a.c2 * a.c2 - a.c0 * a.c1,
   a.c1 * a.c1 - a.c2 * s⟩

/-- Cubic field norm `N(a) = a0 * d0 + a2 * d1 + a1 * d2` matching `Goldilocks::eg_inverse`. -/
def norm (a : ExtGL) : GLF :=
  let d := adj a
  (a.c0 * d.c0 + a.c2 * d.c1) + a.c1 * d.c2

/-- Total inverse in `GLF[X] / (X^3 - X - 1)` (mapping zero-norm elements to `0`),
matching `Goldilocks::eg_inverse`. -/
def inv (a : ExtGL) : ExtGL :=
  let d := adj a
  let ninv := (norm a)⁻¹
  ⟨d.c0 * ninv, d.c1 * ninv, d.c2 * ninv⟩

theorem mul_comm (a b : ExtGL) : mul a b = mul b a := by
  cases a; cases b
  simp only [mul, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem mul_assoc (a b c : ExtGL) : mul (mul a b) c = mul a (mul b c) := by
  cases a; cases b; cases c
  simp only [mul, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem one_mul (a : ExtGL) : mul one a = a := by
  cases a
  simp only [mul, one, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem mul_one (a : ExtGL) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem mul_add (a b c : ExtGL) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c
  simp only [mul, add, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Algebraic adjugate identity: `a * adj(a) = (norm(a), 0, 0)` in `GLF[X]/(X^3 - X - 1)`. -/
theorem mul_adj (a : ExtGL) : mul a (adj a) = ⟨norm a, 0, 0⟩ := by
  cases a
  simp only [mul, adj, norm, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Whenever `norm a ≠ 0`, `a * inv(a) = 1` in `GLF[X] / (X^3 - X - 1)`. -/
theorem mul_inv_of_norm_ne_zero {a : ExtGL} (hn : norm a ≠ 0) :
    mul a (inv a) = one := by
  have hadj := mul_adj a
  have hc0 : a.c0 * (adj a).c0 + a.c1 * (adj a).c2 + a.c2 * (adj a).c1 = norm a :=
    (ExtGL.mk.inj hadj).1
  have hc1 : a.c0 * (adj a).c1 + a.c1 * (adj a).c0 + a.c1 * (adj a).c2 +
      a.c2 * (adj a).c1 + a.c2 * (adj a).c2 = 0 :=
    (ExtGL.mk.inj hadj).2.1
  have hc2 : a.c0 * (adj a).c2 + a.c2 * (adj a).c0 + a.c1 * (adj a).c1 +
      a.c2 * (adj a).c2 = 0 :=
    (ExtGL.mk.inj hadj).2.2
  simp only [mul, inv, one, ExtGL.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : a.c0 * ((adj a).c0 * (norm a)⁻¹) + a.c1 * ((adj a).c2 * (norm a)⁻¹) +
        a.c2 * ((adj a).c1 * (norm a)⁻¹) =
        (a.c0 * (adj a).c0 + a.c1 * (adj a).c2 + a.c2 * (adj a).c1) * (norm a)⁻¹ := by ring
    rw [h1, hc0, mul_inv_cancel₀ hn]
  · have h2 : a.c0 * ((adj a).c1 * (norm a)⁻¹) + a.c1 * ((adj a).c0 * (norm a)⁻¹) +
        a.c1 * ((adj a).c2 * (norm a)⁻¹) + a.c2 * ((adj a).c1 * (norm a)⁻¹) +
        a.c2 * ((adj a).c2 * (norm a)⁻¹) =
        (a.c0 * (adj a).c1 + a.c1 * (adj a).c0 + a.c1 * (adj a).c2 +
          a.c2 * (adj a).c1 + a.c2 * (adj a).c2) * (norm a)⁻¹ := by ring
    rw [h2, hc1, zero_mul]
  · have h3 : a.c0 * ((adj a).c2 * (norm a)⁻¹) + a.c2 * ((adj a).c0 * (norm a)⁻¹) +
        a.c1 * ((adj a).c1 * (norm a)⁻¹) + a.c2 * ((adj a).c2 * (norm a)⁻¹) =
        (a.c0 * (adj a).c2 + a.c2 * (adj a).c0 + a.c1 * (adj a).c1 +
          a.c2 * (adj a).c2) * (norm a)⁻¹ := by ring
    rw [h3, hc2, zero_mul]

/-- Total inverse maps `0` to `0`. -/
theorem inv_zero : inv zero = zero := by
  simp [inv, norm, adj, zero]

end ExtGL

/-- Canonical Formal Aiur encoding of a Goldilocks base element `x : GLF` in any
ambient field `F` (`[NatCast F]`): `.field (x.val : F)`.
* Over native `GLF`: `(x.val : GLF) = x`, so `glVal GLF x = .field x`.
* Over `BN254 Fr` / `BLS12-381 Fr`: canonical residue `< glModulus` in `ZMod p`. -/
abbrev glVal (F : Type) [NatCast F] (x : GLF) : SourceValue F :=
  .field (x.val : F)

/-- Canonical Formal Aiur encoding of a cubic extension element `a : ExtGL` in any
ambient field `F`: `.tuple [glVal F a.c0, glVal F a.c1, glVal F a.c2]`. -/
abbrev egVal (F : Type) [NatCast F] (a : ExtGL) : SourceValue F :=
  .tuple [glVal F a.c0, glVal F a.c1, glVal F a.c2]

theorem glVal_native (x : GLF) : glVal GLF x = .field x := by
  simp [glVal]

theorem egVal_native (a : ExtGL) : egVal GLF a = .tuple [.field a.c0, .field a.c1, .field a.c2] := by
  simp [egVal, glVal_native]

/-- Injectivity of the canonical Goldilocks residue embedding `GLF → F`. -/
def GLInjective (F : Type) [NatCast F] : Prop :=
  ∀ a b : GLF, (a.val : F) = (b.val : F) → a = b

theorem glVal_inj {F : Type} [NatCast F] (hinj : GLInjective F) {a b : GLF}
    (h : glVal F a = glVal F b) : a = b :=
  hinj a b (Value.field.inj h)

theorem glInjective_goldilocks : GLInjective GLF := by
  intro a b h
  simpa [ZMod.natCast_zmod_val] using h

theorem glInjective_of_zmod (p : Nat) [Fact (Nat.Prime p)] (hp : glModulus ≤ p) :
    GLInjective (ZMod p) := by
  intro a b h
  have ha : a.val < p := lt_of_lt_of_le a.val_lt hp
  have hb : b.val < p := lt_of_lt_of_le b.val_lt hp
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  exact ZMod.val_injective glModulus hv

theorem glInjective_bn254 : GLInjective Aiur.Library.Field.BN254.F :=
  glInjective_of_zmod bn254Modulus (by unfold glModulus bn254Modulus Aiur.Library.U32.Goldilocks.modulus Aiur.Library.Field.BN254.modulus; norm_num)

theorem glInjective_bls12381 : GLInjective Aiur.Library.Field.BLS12381.F :=
  glInjective_of_zmod bls12381Modulus (by unfold glModulus bls12381Modulus Aiur.Library.U32.Goldilocks.modulus Aiur.Library.Field.BLS12381.modulus; norm_num)

/-! ### Emulated Goldilocks No-Wrap Bounds & Pure Modular Reduction Theorems -/

/-- Sufficient no-wrap bounds for `Aiur.Library.Field.Goldilocks.Emulated` over a prime
field `ZMod p`: both `(p_G - 1)^2 < p` and `(2^64 - 1) * p_G + (p_G - 1) < p`. -/
structure EmulatedGLBounds (p : Nat) [Fact (Nat.Prime p)] : Prop where
  product_lt : (glModulus - 1) ^ 2 < p
  reduction_lt : (2 ^ 64 - 1) * glModulus + (glModulus - 1) < p

/-- `BN254 Fr` satisfies `EmulatedGLBounds` via `CompressionIntrinsics.bn254_emulated_*_bound`. -/
theorem emulatedGLBounds_bn254 : EmulatedGLBounds bn254Modulus where
  product_lt := bn254_emulated_product_bound
  reduction_lt := bn254_emulated_reduction_bound

/-- `BLS12-381 Fr` satisfies `EmulatedGLBounds` via `CompressionIntrinsics.bls12381_emulated_*_bound`. -/
theorem emulatedGLBounds_bls12381 : EmulatedGLBounds bls12381Modulus where
  product_lt := bls12381_emulated_product_bound
  reduction_lt := bls12381_emulated_reduction_bound

section EmulatedBoundsFacts

variable {p : Nat} [Fact (Nat.Prime p)]

theorem EmulatedGLBounds.glModulus_lt (hb : EmulatedGLBounds p) : glModulus < p := by
  have h1 : glModulus ≤ (2 ^ 64 - 1) * glModulus + (glModulus - 1) := by
    unfold glModulus Aiur.Library.U32.Goldilocks.modulus; omega
  exact lt_of_le_of_lt h1 hb.reduction_lt

theorem EmulatedGLBounds.two_mul_glModulus_lt (hb : EmulatedGLBounds p) : 2 * glModulus < p := by
  have h1 : 2 * glModulus ≤ (2 ^ 64 - 1) * glModulus + (glModulus - 1) := by
    unfold glModulus Aiur.Library.U32.Goldilocks.modulus; omega
  exact lt_of_le_of_lt h1 hb.reduction_lt

theorem EmulatedGLBounds.lit1020_lt (hb : EmulatedGLBounds p) : 1020 < p := by
  have h := hb.glModulus_lt
  unfold glModulus Aiur.Library.U32.Goldilocks.modulus at h
  omega

theorem EmulatedGLBounds.glInjective (hb : EmulatedGLBounds p) : GLInjective (ZMod p) :=
  glInjective_of_zmod p (Nat.le_of_lt hb.glModulus_lt)

theorem EmulatedGLBounds.depth_characteristic (hb : EmulatedGLBounds p) :
    ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0 := by
  intro n hpos hle
  have hgl := hb.glModulus_lt
  unfold glModulus Aiur.Library.U32.Goldilocks.modulus at hgl
  exact zmod_natCast_ne_zero hpos (by omega)

theorem EmulatedGLBounds.fieldCompatible64 (hb : EmulatedGLBounds p) :
    FieldCompatible64 (ZMod p) := by
  apply FieldCompatible64.of_charP (ZMod p) p
  have hgl := hb.glModulus_lt
  unfold glModulus Aiur.Library.U32.Goldilocks.modulus at hgl
  unfold fieldBound64
  omega

/-- Little-endian packing of 8 natural bytes into a 64-bit natural number. -/
def packBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : Nat :=
  b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * b4 +
    1099511627776 * b5 + 281474976710656 * b6 + 72057594037927936 * b7

theorem packBytes8_lt {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < 2 ^ 64 := by
  unfold packBytes8; omega

/-- Exact arithmetic soundness of `Goldilocks::gl_lt_p`: on 8 bytes `< 256`, the
branchless test `1 - hi_max * (1 - lo_zero) = 1` holds in `ZMod p` (`1020 < p`)
iff `packBytes8 b0..b7 < glModulus`. -/
theorem gl_lt_p_eq_one_iff (hp : 1020 < p) {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256) :
    let hiSum : ZMod p := (b4 : ZMod p) + b5 + b6 + b7 - 1020
    let loSum : ZMod p := (b0 : ZMod p) + b1 + b2 + b3
    let hiMax : ZMod p := if hiSum = 0 then 1 else 0
    let loZero : ZMod p := if loSum = 0 then 1 else 0
    ((1 : ZMod p) - hiMax * (1 - loZero) = 1) ↔
      packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus := by
  have hpPos : 0 < p := by omega
  have h1ne0 : (1 : ZMod p) ≠ 0 := one_ne_zero
  have hhi_iff : ((b4 : ZMod p) + b5 + b6 + b7 - 1020 = 0) ↔ b4 + b5 + b6 + b7 = 1020 := by
    rw [sub_eq_zero]
    have hcast : ((b4 : ZMod p) + b5 + b6 + b7) = (((b4 + b5 + b6 + b7 : Nat) : ZMod p)) := by
      push_cast; rfl
    have h1020 : (1020 : ZMod p) = ((1020 : Nat) : ZMod p) := by norm_num
    rw [hcast, h1020]
    have hlt1 : b4 + b5 + b6 + b7 < p := by omega
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hp] at hv
      exact hv
    · intro h; rw [h]
  have hlo_iff : ((b0 : ZMod p) + b1 + b2 + b3 = 0) ↔ b0 + b1 + b2 + b3 = 0 := by
    have hcast : ((b0 : ZMod p) + b1 + b2 + b3) = (((b0 + b1 + b2 + b3 : Nat) : ZMod p)) := by
      push_cast; rfl
    rw [hcast]
    have hlt : b0 + b1 + b2 + b3 < p := by omega
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      exact hv
    · intro h; rw [h]; simp
  dsimp only
  simp only [hhi_iff, hlo_iff]
  by_cases hhi : b4 + b5 + b6 + b7 = 1020
  · by_cases hlo : b0 + b1 + b2 + b3 = 0
    · simp only [hhi, hlo, ↓reduceIte, sub_self, mul_zero, sub_zero, true_iff]
      unfold packBytes8 glModulus Aiur.Library.U32.Goldilocks.modulus; omega
    · simp only [hhi, hlo, ↓reduceIte, sub_zero, mul_one, sub_self, false_iff,
        (Ne.symm h1ne0)]
      unfold packBytes8 glModulus Aiur.Library.U32.Goldilocks.modulus; omega
  · simp only [hhi, ↓reduceIte, zero_mul, sub_zero, true_iff]
    unfold packBytes8 glModulus Aiur.Library.U32.Goldilocks.modulus; omega

/-- Soundness of emulated Goldilocks addition: no-wrap lift from `ZMod p` to `GLF`. -/
theorem emulated_gl_add_sound (hb : EmulatedGLBounds p)
    {na nb nr : Nat} (ha : na < glModulus) (hnb : nb < glModulus) (hr : nr < glModulus)
    {carry : ZMod p} (hbool : carry * (carry - 1) = 0)
    (hrel : (na : ZMod p) + (nb : ZMod p) = (nr : ZMod p) + carry * (glModulus : ZMod p)) :
    (nr : GLF) = (na : GLF) + (nb : GLF) := by
  have h2 := hb.two_mul_glModulus_lt
  have hcases : carry = 0 ∨ carry = 1 := by
    rcases mul_eq_zero.mp hbool with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hnat : ∃ c : Nat, c ≤ 1 ∧ na + nb = nr + c * glModulus := by
    rcases hcases with rfl | rfl
    · refine ⟨0, by omega, ?_⟩
      simp only [zero_mul, add_zero] at hrel ⊢
      have hcast : ((na + nb : Nat) : ZMod p) = (nr : ZMod p) := by push_cast; exact hrel
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    · refine ⟨1, by omega, ?_⟩
      simp only [one_mul] at hrel ⊢
      have hcast : ((na + nb : Nat) : ZMod p) = ((nr + glModulus : Nat) : ZMod p) := by
        push_cast; exact hrel
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
  obtain ⟨c, _, hEq⟩ := hnat
  have hgl := congrArg (Nat.cast : Nat → GLF) hEq
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hgl
  exact hgl.symm

/-- Soundness of emulated Goldilocks subtraction: no-wrap lift from `ZMod p` to `GLF`. -/
theorem emulated_gl_sub_sound (hb : EmulatedGLBounds p)
    {na nb nr : Nat} (ha : na < glModulus) (hnb : nb < glModulus) (hr : nr < glModulus)
    {borrow : ZMod p} (hbool : borrow * (borrow - 1) = 0)
    (hrel : (na : ZMod p) + borrow * (glModulus : ZMod p) = (nb : ZMod p) + (nr : ZMod p)) :
    (nr : GLF) = (na : GLF) - (nb : GLF) := by
  have h2 := hb.two_mul_glModulus_lt
  have hcases : borrow = 0 ∨ borrow = 1 := by
    rcases mul_eq_zero.mp hbool with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hnat : ∃ c : Nat, c ≤ 1 ∧ na + c * glModulus = nb + nr := by
    rcases hcases with rfl | rfl
    · refine ⟨0, by omega, ?_⟩
      simp only [zero_mul, add_zero] at hrel ⊢
      have hcast : (na : ZMod p) = ((nb + nr : Nat) : ZMod p) := by push_cast; exact hrel
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
    · refine ⟨1, by omega, ?_⟩
      simp only [one_mul] at hrel ⊢
      have hcast : ((na + glModulus : Nat) : ZMod p) = ((nb + nr : Nat) : ZMod p) := by
        push_cast; exact hrel
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hv
  obtain ⟨c, _, hEq⟩ := hnat
  have hgl := congrArg (Nat.cast : Nat → GLF) hEq
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hgl
  exact eq_sub_of_add_eq' hgl.symm

/-- Soundness of emulated Goldilocks multiplication: no-wrap Euclidean lift from
`ZMod p` to `GLF` using `product_lt` and `reduction_lt`. -/
theorem emulated_gl_mul_sound (hb : EmulatedGLBounds p)
    {na nb nq nr : Nat}
    (ha : na < glModulus) (hnb : nb < glModulus) (hq : nq < 2 ^ 64) (hr : nr < glModulus)
    (hrel : (na : ZMod p) * (nb : ZMod p) = (nq : ZMod p) * (glModulus : ZMod p) + (nr : ZMod p)) :
    (nr : GLF) = (na : GLF) * (nb : GLF) := by
  have hlhs_le : na * nb ≤ (glModulus - 1) ^ 2 := by
    have ha' : na ≤ glModulus - 1 := by omega
    have hb' : nb ≤ glModulus - 1 := by omega
    rw [sq]
    exact Nat.mul_le_mul ha' hb'
  have hlhs_lt : na * nb < p := lt_of_le_of_lt hlhs_le hb.product_lt
  have hrhs_le : nq * glModulus + nr ≤ (2 ^ 64 - 1) * glModulus + (glModulus - 1) :=
    Nat.add_le_add (Nat.mul_le_mul_right glModulus (by omega)) (by omega)
  have hrhs_lt : nq * glModulus + nr < p := lt_of_le_of_lt hrhs_le hb.reduction_lt
  have hcast : ((na * nb : Nat) : ZMod p) = ((nq * glModulus + nr : Nat) : ZMod p) := by
    push_cast; exact hrel
  have hv := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hlhs_lt, ZMod.val_natCast_of_lt hrhs_lt] at hv
  have hgl := congrArg (Nat.cast : Nat → GLF) hv
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at hgl
  exact hgl.symm

/-- Soundness of emulated Goldilocks total inverse (`0 ↦ 0`, `a ≠ 0 ↦ a⁻¹`). -/
theorem emulated_gl_inv_sound (hb : EmulatedGLBounds p)
    {na ninv nprod : Nat}
    (ha : na < glModulus) (hinv : ninv < glModulus) (hprod : nprod < glModulus)
    (hmul : (nprod : GLF) = (na : GLF) * (ninv : GLF))
    (hrel1 : (nprod : ZMod p) = (1 : ZMod p) - (if (na : ZMod p) = 0 then 1 else 0))
    (hrel2 : (if (na : ZMod p) = 0 then (1 : ZMod p) else 0) * (ninv : ZMod p) = 0) :
    (ninv : GLF) = (na : GLF)⁻¹ := by
  have hpgl := hb.glModulus_lt
  have h1lt : 1 < p := lt_trans (by unfold glModulus Aiur.Library.U32.Goldilocks.modulus; omega) hpgl
  have hzero_iff : ((na : ZMod p) = 0) ↔ na = 0 := by
    constructor
    · intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (lt_trans ha hpgl), ZMod.val_zero] at hv
      exact hv
    · intro h; subst h; simp
  by_cases ha0 : na = 0
  · subst ha0
    simp only [Nat.cast_zero, ↓reduceIte, one_mul] at hrel2
    have hv := congrArg ZMod.val hrel2
    rw [ZMod.val_natCast_of_lt (lt_trans hinv hpgl), ZMod.val_zero] at hv
    subst hv
    simp
  · have hneP : (na : ZMod p) ≠ 0 := fun h => ha0 (hzero_iff.mp h)
    simp only [hneP, ↓reduceIte, sub_zero] at hrel1
    have hv := congrArg ZMod.val hrel1
    rw [ZMod.val_natCast_of_lt (lt_trans hprod hpgl), ZMod.val_one] at hv
    have hprod1 : (nprod : GLF) = 1 := by rw [hv]; simp
    have hneGL : (na : GLF) ≠ 0 := by
      intro h0
      have hv0 := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_zero] at hv0
      exact ha0 hv0
    rw [hprod1] at hmul
    exact mul_left_cancel₀ hneGL (by rw [← hmul, mul_inv_cancel₀ hneGL])

end EmulatedBoundsFacts

end GoldilocksAlgebra

/-! ## Section 2: Unified `GoldilocksContracts` (Native `Goldilocks` & Emulated `Goldilocks.Emulated`) -/

section GoldilocksWorldContracts

variable {F : Type} [Field F] [DecidableEq F]

/-- Typed variant of `Gadgets.WorldHasFn`: records both parameter names AND core parameter
types enforced by `SourceFunction.prepare`. -/
def WorldHasTypedFn (world : World F) (name : String) (params : List (String × Aiur.Ty))
    (body : Aiur.Generic.Expr F) : Prop :=
  ∀ args types locals expr,
    world.prepare name args = .ok (types, locals, expr) →
    types = [] ∧
    args.map Value.type = params.map Prod.snd ∧
    locals = (params.map Prod.fst).zip args ∧
    expr = body

omit [Field F] [DecidableEq F] in
theorem WorldHasTypedFn.toWorldHasFn {world : World F} {name : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    (h : WorldHasTypedFn world name params body) :
    WorldHasFn world name (params.map Prod.fst) body := by
  intro args types locals expr hprep
  obtain ⟨rfl, hty, rfl, rfl⟩ := h args types locals expr hprep
  have hlen : args.length = (params.map Prod.fst).length := by
    have := congrArg List.length hty
    simpa using this
  exact ⟨rfl, hlen, rfl, rfl⟩

/-- Executable check that `s` binds monomorphic function `name` with exact typed
parameters `rawParams` and elaborated body `body`. -/
def checkTypedFn {F : Type} [DecidableEq F] (s : Generic.Source F) (name : String)
    (rawParams : List (String × Generic.Ty)) (body : Aiur.Generic.Expr F) : Bool :=
  match s.program.findFunction? name with
  | some f => f.typeParams.isEmpty && (f.params == rawParams) && (f.body == body)
  | none => false

omit [Field F] in
/-- Construct `WorldHasTypedFn` directly from `checkTypedFn`, normalizing `rawParams` to core types. -/
theorem worldHasTypedFn_of_check (s : Generic.Source F) (name : String)
    (rawParams : List (String × Generic.Ty)) (body : Aiur.Generic.Expr F)
    {coreParams : List (String × Aiur.Ty)}
    (hnoDollar : name.toList.head? ≠ some '$')
    (h : checkTypedFn s name rawParams body = true)
    (hCore : rawParams.map (fun (n, t) => (n, (t.subst []).toCore)) = coreParams :=
      by simp [Generic.Ty.subst, Generic.Ty.toCore, List.replicate]) :
    WorldHasTypedFn s.world name coreParams body := by
  subst hCore
  unfold checkTypedFn at h
  cases hf : s.program.findFunction? name with
  | none => rw [hf] at h; simp at h
  | some f =>
    rw [hf] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨htp, hparams⟩, hbody⟩ := h
    have hsym : Instance.ofSymbol name = .ok ⟨name, []⟩ := by
      unfold Instance.ofSymbol
      cases hl : name.toList with
      | nil => rfl
      | cons c cs =>
        rw [hl] at hnoDollar
        have hc : c ≠ '$' := by simpa using hnoDollar
        simp [hc]
    have hsf : s.program.sourceFunction? name =
        some { types := [],
               params := rawParams.map fun (n, t) => (n, (t.subst []).toCore),
               body := body } := by
      unfold Generic.Program.sourceFunction?
      rw [hsym]
      simp [Except.toOption, hf, Generic.arguments, htp, hparams, hbody,
        pure, Except.pure, bind, Except.bind]
    intro args types locals expr hprep
    simp only [Generic.Source.world, sourceWorld, hsf, SourceFunction.prepare] at hprep
    split at hprep
    · next hcond =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
      obtain ⟨rfl, rfl, rfl⟩ := hprep
      exact ⟨rfl, hcond.1.symm, rfl, rfl⟩
    · simp at hprep

/-- Inversion of `EvalFn` on a control-free typed function: yields both core argument
types and `EvalExpr` on the body. -/
theorem evalFn_noControl_typed_inv {world : World F} {name : String}
    {params : List (String × Aiur.Ty)} {body : Aiur.Generic.Expr F}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hfn : WorldHasTypedFn world name params body) (hnc : hasNoControl body = true)
    (ev : EvalFn world name args h r h') :
    args.map Value.type = params.map Prod.snd ∧
    EvalExpr world [] ((params.map Prod.fst).zip args) body h r h' := by
  cases ev with
  | intro prep b =>
    obtain ⟨rfl, hty, rfl, rfl⟩ := hfn _ _ _ _ prep
    exact ⟨hty, b⟩
  | returned prep b =>
    obtain ⟨rfl, _, rfl, rfl⟩ := hfn _ _ _ _ prep
    exact False.elim (no_evalExit_of_noControl hnc b)

omit [Field F] [DecidableEq F] in
private theorem value_field_of_type {v : SourceValue F} (ht : v.type = .field) :
    ∃ x : F, v = .field x := by
  cases v with
  | field x => exact ⟨x, rfl⟩
  | tuple _ | ptr _ _ | construct _ _ _ => simp [Value.type] at ht

omit [Field F] [DecidableEq F] in
private theorem value_array3_of_type {v : SourceValue F}
    (ht : v.type = .tuple [.field, .field, .field]) :
    ∃ x0 x1 x2 : F, v = .tuple [.field x0, .field x1, .field x2] := by
  cases v with
  | tuple xs =>
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at ht
    obtain ⟨x0, rfl⟩ := value_field_of_type ht.1
    obtain ⟨x1, rfl⟩ := value_field_of_type ht.2.1
    obtain ⟨x2, rfl⟩ := value_field_of_type ht.2.2
    exact ⟨x0, x1, x2, rfl⟩
  | field _ | ptr _ _ | construct _ _ _ => simp [Value.type] at ht

omit [Field F] [DecidableEq F] in
private theorem value_array8_of_type {v : SourceValue F}
    (ht : v.type = .tuple (List.replicate 8 .field)) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7 : F,
      v = .tuple [.field x0, .field x1, .field x2, .field x3,
                  .field x4, .field x5, .field x6, .field x7] := by
  cases v with
  | tuple xs =>
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [List.replicate] at ht
    obtain ⟨x0, rfl⟩ := value_field_of_type ht.1
    obtain ⟨x1, rfl⟩ := value_field_of_type ht.2.1
    obtain ⟨x2, rfl⟩ := value_field_of_type ht.2.2.1
    obtain ⟨x3, rfl⟩ := value_field_of_type ht.2.2.2.1
    obtain ⟨x4, rfl⟩ := value_field_of_type ht.2.2.2.2.1
    obtain ⟨x5, rfl⟩ := value_field_of_type ht.2.2.2.2.2.1
    obtain ⟨x6, rfl⟩ := value_field_of_type ht.2.2.2.2.2.2.1
    obtain ⟨x7, rfl⟩ := value_field_of_type ht.2.2.2.2.2.2.2
    exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩
  | field _ | ptr _ _ | construct _ _ _ => simp [Value.type] at ht

/-! ### Unified `GoldilocksBaseContracts` & `GoldilocksContracts` -/

/-- Operational `EvalFn` contracts for the 7 Goldilocks base-field operations,
parameterized by ambient field `F` via `glVal F`. -/
structure GoldilocksBaseContracts (world : World F) : Prop where
  gl_add : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::gl_add" [va, vb] h r h' →
    ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a + b) ∧ h' = h
  gl_sub : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::gl_sub" [va, vb] h r h' →
    ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a - b) ∧ h' = h
  gl_mul : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::gl_mul" [va, vb] h r h' →
    ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a * b) ∧ h' = h
  gl_neg : ∀ {va r h h'},
    EvalFn world "Goldilocks::gl_neg" [va] h r h' →
    ∃ a : GLF, va = glVal F a ∧ r = glVal F (-a) ∧ h' = h
  gl_inverse : ∀ {va r h h'},
    EvalFn world "Goldilocks::gl_inverse" [va] h r h' →
    ∃ a : GLF, va = glVal F a ∧ r = glVal F a⁻¹ ∧ h' = h
  gl_is_zero : ∀ {va r h h'},
    EvalFn world "Goldilocks::gl_is_zero" [va] h r h' →
    ∃ a : GLF, va = glVal F a ∧ r = .field (if a = 0 then (1 : F) else 0) ∧ h' = h
  gl_eq : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::gl_eq" [va, vb] h r h' →
    ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧
      r = .field (if a = b then (1 : F) else 0) ∧ h' = h

/-- Complete operational `EvalFn` contracts for all 11 `GoldilocksOp`s (7 base + 4
cubic extension ops), shared uniformly by native `Aiur.Library.Field.Goldilocks`
and emulated `Aiur.Library.Field.Goldilocks.Emulated`. -/
structure GoldilocksContracts (world : World F) : Prop extends GoldilocksBaseContracts world where
  eg_add : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::eg_add" [va, vb] h r h' →
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.add a b) ∧ h' = h
  eg_sub : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::eg_sub" [va, vb] h r h' →
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.sub a b) ∧ h' = h
  eg_mul : ∀ {va vb r h h'},
    EvalFn world "Goldilocks::eg_mul" [va, vb] h r h' →
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.mul a b) ∧ h' = h
  eg_inverse : ∀ {va r h h'},
    EvalFn world "Goldilocks::eg_inverse" [va] h r h' →
    ∃ a : ExtGL, va = egVal F a ∧ r = egVal F (ExtGL.inv a) ∧ h' = h


end GoldilocksWorldContracts

/-! ### 5.1 Multi-Field Characteristic, `natLimit`, and `checkCompressionWorld` Lemmas -/

/-- Goldilocks (`p_G`) satisfies the depth-pass characteristic bound `0 < n ≤ 2^39 * 2^24 → n ≠ 0`. -/
theorem depth_characteristic_goldilocks :
    ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : GLF) ≠ 0 :=
  Aiur.Optimized.Depth.goldilocks_characteristic

/-- BN254 `Fr` satisfies the depth-pass characteristic bound `0 < n ≤ 2^39 * 2^24 → n ≠ 0`. -/
theorem depth_characteristic_bn254 :
    ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : Aiur.Library.Field.BN254.F) ≠ 0 :=
  emulatedGLBounds_bn254.depth_characteristic

/-- BLS12-381 `Fr` satisfies the depth-pass characteristic bound `0 < n ≤ 2^39 * 2^24 → n ≠ 0`. -/
theorem depth_characteristic_bls12381 :
    ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : Aiur.Library.Field.BLS12381.F) ≠ 0 :=
  emulatedGLBounds_bls12381.depth_characteristic

/-- `natLimit = 2^56 ≤ p_G`. -/
theorem natLimit_le_goldilocks : natLimit ≤ Aiur.Library.U32.Goldilocks.modulus := by
  unfold natLimit Aiur.Library.U32.Goldilocks.modulus; norm_num

/-- `natLimit = 2^56 ≤ BN254 Fr`. -/
theorem natLimit_le_bn254 : natLimit ≤ Aiur.Library.Field.BN254.modulus := by
  unfold natLimit Aiur.Library.Field.BN254.modulus; norm_num

/-- `natLimit = 2^56 ≤ BLS12-381 Fr`. -/
theorem natLimit_le_bls12381 : natLimit ≤ Aiur.Library.Field.BLS12381.modulus := by
  unfold natLimit Aiur.Library.Field.BLS12381.modulus; norm_num

/-- General `ZMod p` canonical-cast recovery for naturals strictly below `natLimit ≤ p`. -/
theorem val_natCast_lt_zmod {p : Nat} [Fact (Nat.Prime p)] (hp : natLimit ≤ p)
    {n : Nat} (hn : n < natLimit) : ((n : ZMod p)).val = n :=
  ZMod.val_cast_of_lt (Nat.lt_of_lt_of_le hn hp)

/-- General `ZMod p` list-argument recovery (polymorphic counterpart of `Claim.vals_of_fields`). -/
theorem vals_of_fields_zmod {p : Nat} [Fact (Nat.Prime p)] (hp : natLimit ≤ p) :
    ∀ {as : List (ZMod p)} {ns : List Nat},
      (∀ n ∈ ns, n < natLimit) →
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) = ns.map (fun n => .field (n : ZMod p)) →
      as.map ZMod.val = ns
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | a :: as, n :: ns, hn, h => by
    simp only [List.map_cons, List.cons.injEq, Value.field.injEq] at h
    obtain ⟨rfl, htl⟩ := h
    rw [List.map_cons, val_natCast_lt_zmod hp (hn n List.mem_cons_self),
      vals_of_fields_zmod hp (fun m hm => hn m (List.mem_cons_of_mem _ hm)) htl]

/-- Decomposition of `CompressionIntrinsics.checkCompressionWorld`: extracts the alias check
and demand-gated `Blake3` / `StarkIO` / `KzgIO` library world checks. -/
theorem checkCompressionWorld_sound {F : Type} [Field F] [DecidableEq F]
    {s : Aiur.Generic.Source F} {lp : LoweredProgram} {aliasSpec? : Option AliasSpec}
    (h : checkCompressionWorld s lp aliasSpec? = true) :
    (∀ spec, aliasSpec? = some spec → checkAliasEntry s spec = true) ∧
    (usesBlake3Library lp.program.functions = true → checkBlake3World s = true) ∧
    (usesStarkIOLibrary lp.program.functions = true → checkStarkIOFunctions s = true) ∧
    (usesKzgIOLibrary lp.program.functions = true → checkKzgIOFunctions s = true) := by
  unfold checkCompressionWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hAlias, hB3⟩, hSIO⟩, hKIO⟩, _hIxIO⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro spec hEq; rw [hEq] at hAlias; exact hAlias
  · intro hu
    rcases hB3 with h0 | h1
    · exact absurd hu (by simp [h0])
    · exact h1
  · intro hu
    rcases hSIO with h0 | h1
    · exact absurd hu (by simp [h0])
    · exact h1
  · intro hu
    rcases hKIO with h0 | h1
    · exact absurd hu (by simp [h0])
    · exact h1

/-- Demand-gated `IxVMIO` projection of `CompressionIntrinsics.checkCompressionWorld`
(kept separate from `checkCompressionWorld_sound` to preserve the 4-tuple signature for
downstream linkers). -/
theorem checkCompressionWorld_ixvmIO_sound {F : Type} [Field F] [DecidableEq F]
    {s : Aiur.Generic.Source F} {lp : LoweredProgram} {aliasSpec? : Option AliasSpec}
    (h : checkCompressionWorld s lp aliasSpec? = true) :
    usesIxvmIOLibrary lp.program.functions = true → WitnessIO.checkIxvmIOFunctions s = true := by
  unfold checkCompressionWorld at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨_, hIxIO⟩ := h
  intro hu
  rcases hIxIO with h0 | h1
  · exact absurd hu (by simp [h0])
  · exact h1


end IxCC.AiurBackend.CompressionIntrinsicsProof
