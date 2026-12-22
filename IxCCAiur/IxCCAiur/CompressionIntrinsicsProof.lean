import IxCCAiur.CompressionIntrinsics
import IxCCAiur.FieldLowerProof
import IxCCAiur.InlineFuseProof
import IxCCAiur.Blake3Spec
import IxCCAiur.WitnessIO
import IxCCAiur.CompiledCert
import IxCCAiur.TypedClaim

set_option linter.unusedTactic false

/-! # Certified Backward Soundness of Compression Intrinsic Lowering (`IxCCAiur.CompressionIntrinsicsProof`)

Establishes end-to-end certified backward soundness for
`IxCC.AiurBackend.CompressionIntrinsics.lowerCompressionOps`, multi-field linking,
custom entry aliasing, and existential witness-stream ingress over arbitrary prime
fields `[Field F] [DecidableEq F]` and concretely over **Goldilocks (`p_G`)**,
**BN254 (`Fr`)**, and **BLS12-381 (`Fr`)**:

1. **Pure Goldilocks (`GLF`) & Cubic Extension (`ExtGL = GLF[X]/(X^3 - X - 1)`) Algebra &
   Emulated No-Wrap Arithmetic**:
   - Exact ring and adjugate-inverse specifications for `ExtGL` matching Karatsuba
     multiplication (`eg_mul`) and adjugate inversion (`eg_inverse`).
   - Generic no-wrap emulated reduction theorems (`EmulatedGLBounds p`) instantiated
     at `BN254 Fr` and `BLS12-381 Fr` using `bn254_emulated_*_bound` and
     `bls12381_emulated_*_bound`.
2. **Unified `GoldilocksContracts` for Both Native and Emulated `Goldilocks` Libraries**:
   - Operational `EvalFn` contracts for all 11 `GoldilocksOp`s (`gl_add`, `gl_sub`,
     `gl_mul`, `gl_neg`, `gl_inverse`, `gl_is_zero`, `gl_eq`, `eg_add`, `eg_sub`,
     `eg_mul`, `eg_inverse`), sharing a single value encoding `glVal F` / `egVal F`.
   - Computable world checkers and soundness proofs discharging `GoldilocksContracts`
     from BOTH native `Aiur.Library.Field.Goldilocks` (over `GLF`) AND emulated
     `Aiur.Library.Field.Goldilocks.Emulated` (over `BN254 Fr`, `BLS12-381 Fr`, and
     any prime `ZMod p` satisfying `EmulatedGLBounds p`).
3. **Per-Op `CompressionOp` Backward Soundness (`field`, `goldilocks`, `blake3`, `witness`)**:
   - `CompressionOp.field`: delegated to `FieldLowerProof` over `ZMod p` and generalized
     to arbitrary `[Field F] [DecidableEq F]`.
   - `CompressionOp.goldilocks`: connected to `GoldilocksContracts` across all scalar,
     `[Field; 3]`, and `(Field, Field, Field)` parameter/return adapter shapes.
   - `CompressionOp.blake3`: connected directly to `Blake3Spec.Blake3Contracts`
     (`compress_init`, `hash`, `pack_digest`).
   - `CompressionOp.witness`: connected directly to `WitnessIO` (`StarkIO::read_channel`,
     `StarkIO::read_byte_stream`, `KzgIO::read_stream`, `KzgIO::sized_channel`),
     yielding unconditional heap extension and existential valid byte streams.
4. **Whole-Program Backward Simulation for `lowerCompressionOps`**:
   - Proves `evalExpr_lowerCompressionExpr_backward`, `evalExpr_lowerCompressionFn_backward`,
     `lowerCompressionOpsCore_backward`, and `lowerCompressionOps_backward` (reusing
     `InlineFuseProof.world_transformBodies_backward` and `pruneUnreachable_backward`)
     under a demand-gated `CompressionIntrinsicWorld`.
5. **End-to-End Composition (`CompressionCert`) with `aliasEntry_sound`, `CompiledCert` /
   `TypedClaim`, and `WitnessIO`**:
   - Composes `plan.checkMemo (rawROM rom) root rows = .ok ()` →
     `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound` →
     `aliasEntry_sound_of_check` → `lowerCompressionOps_backward` →
     `TypedClaim` / `Progress.checkShape` and `WitnessIO.witness_wrapper_*_sound`,
     instantiated for Goldilocks, BN254 `Fr`, and BLS12-381 `Fr`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`. -/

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
open IxCC.AiurBackend.InlineFuse (pruneUnreachable)
open IxCC.AiurBackend.InlineFuseProof
  (SameAuxWorld WorldHasFns WorldProvidesFns WorldSub
   evalFn_of_worldSub pruneUnreachable_backward world_transformBodies_backward
   map_qualifyExprF map_qualifyArmsF)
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
   vecV u64v Stream Blake3LibraryWorld Blake3Contracts
   checkBlake3World blake3LibraryWorld_of_check)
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

/-! ### Shared Cubic-Extension Bodies & Lifting from `GoldilocksBaseContracts` -/

private abbrev glCall (nm : String) (xs : List (Aiur.Generic.Expr F)) : Aiur.Generic.Expr F :=
  .call nm (some []) xs

/-- Exact elaborated body of `Goldilocks::eg_add(a, b)` (identical in native & emulated). -/
def egAddBody : Aiur.Generic.Expr F :=
  .array [
    glCall "Goldilocks::gl_add" [.index (.var "a") 0, .index (.var "b") 0],
    glCall "Goldilocks::gl_add" [.index (.var "a") 1, .index (.var "b") 1],
    glCall "Goldilocks::gl_add" [.index (.var "a") 2, .index (.var "b") 2]]

/-- Exact elaborated body of `Goldilocks::eg_sub(a, b)` (identical in native & emulated). -/
def egSubBody : Aiur.Generic.Expr F :=
  .array [
    glCall "Goldilocks::gl_sub" [.index (.var "a") 0, .index (.var "b") 0],
    glCall "Goldilocks::gl_sub" [.index (.var "a") 1, .index (.var "b") 1],
    glCall "Goldilocks::gl_sub" [.index (.var "a") 2, .index (.var "b") 2]]

/-- Exact elaborated body of `Goldilocks::eg_mul(a, b)` (identical in native & emulated). -/
def egMulBody : Aiur.Generic.Expr F :=
  .letValue (.bind "v0") (glCall "Goldilocks::gl_mul" [.index (.var "a") 0, .index (.var "b") 0]) <|
  .letValue (.bind "v1") (glCall "Goldilocks::gl_mul" [.index (.var "a") 1, .index (.var "b") 1]) <|
  .letValue (.bind "v2") (glCall "Goldilocks::gl_mul" [.index (.var "a") 2, .index (.var "b") 2]) <|
  .letValue (.bind "m01")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_sub"
        [glCall "Goldilocks::gl_mul"
          [glCall "Goldilocks::gl_add" [.index (.var "a") 0, .index (.var "a") 1],
           glCall "Goldilocks::gl_add" [.index (.var "b") 0, .index (.var "b") 1]],
         .var "v0"],
       .var "v1"]) <|
  .letValue (.bind "m02")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_sub"
        [glCall "Goldilocks::gl_mul"
          [glCall "Goldilocks::gl_add" [.index (.var "a") 0, .index (.var "a") 2],
           glCall "Goldilocks::gl_add" [.index (.var "b") 0, .index (.var "b") 2]],
         .var "v0"],
       .var "v2"]) <|
  .letValue (.bind "m12")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_sub"
        [glCall "Goldilocks::gl_mul"
          [glCall "Goldilocks::gl_add" [.index (.var "a") 1, .index (.var "a") 2],
           glCall "Goldilocks::gl_add" [.index (.var "b") 1, .index (.var "b") 2]],
         .var "v1"],
       .var "v2"]) <|
  .array [
    glCall "Goldilocks::gl_add" [.var "v0", .var "m12"],
    glCall "Goldilocks::gl_add" [glCall "Goldilocks::gl_add" [.var "m01", .var "m12"], .var "v2"],
    glCall "Goldilocks::gl_add" [glCall "Goldilocks::gl_add" [.var "m02", .var "v1"], .var "v2"]]

/-- Exact elaborated body of `Goldilocks::eg_inverse(a)` parameterized by the inverse
local binder name (`"ninv"` in native `Goldilocks`, `"inverse"` in `Goldilocks.Emulated`). -/
def egInverseBody (invVar : String) : Aiur.Generic.Expr F :=
  .letValue (.bind "s") (glCall "Goldilocks::gl_add" [.index (.var "a") 0, .index (.var "a") 2]) <|
  .letValue (.bind "d0")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_mul" [.var "s", .var "s"],
       glCall "Goldilocks::gl_mul"
        [.index (.var "a") 1,
         glCall "Goldilocks::gl_add" [.index (.var "a") 1, .index (.var "a") 2]]]) <|
  .letValue (.bind "d1")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_mul" [.index (.var "a") 2, .index (.var "a") 2],
       glCall "Goldilocks::gl_mul" [.index (.var "a") 0, .index (.var "a") 1]]) <|
  .letValue (.bind "d2")
    (glCall "Goldilocks::gl_sub"
      [glCall "Goldilocks::gl_mul" [.index (.var "a") 1, .index (.var "a") 1],
       glCall "Goldilocks::gl_mul" [.index (.var "a") 2, .var "s"]]) <|
  .letValue (.bind "norm")
    (glCall "Goldilocks::gl_add"
      [glCall "Goldilocks::gl_add"
        [glCall "Goldilocks::gl_mul" [.index (.var "a") 0, .var "d0"],
         glCall "Goldilocks::gl_mul" [.index (.var "a") 2, .var "d1"]],
       glCall "Goldilocks::gl_mul" [.index (.var "a") 1, .var "d2"]]) <|
  .letValue (.bind invVar) (glCall "Goldilocks::gl_inverse" [.var "norm"]) <|
  .array [
    glCall "Goldilocks::gl_mul" [.var "d0", .var invVar],
    glCall "Goldilocks::gl_mul" [.var "d1", .var invVar],
    glCall "Goldilocks::gl_mul" [.var "d2", .var invVar]]

private abbrev arr3CoreTy : Aiur.Ty := .tuple [.field, .field, .field]

private theorem evalExpr_idx_var_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {i : Nat} {v r : SourceValue F} {h h' : Heap F}
    (hlook : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    projectValue v i = .ok r ∧ h' = h := by
  obtain ⟨v', evv, hp⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evv
  exact ⟨hp, rfl⟩

/-- Lift `GoldilocksBaseContracts` to `Goldilocks::eg_add`. -/
theorem eval_eg_add_of_base {world : World F} (base : GoldilocksBaseContracts world)
    (hfn : WorldHasTypedFn world "Goldilocks::eg_add" [("a", arr3CoreTy), ("b", arr3CoreTy)] egAddBody)
    {va vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Goldilocks::eg_add" [va, vb] h r h') :
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.add a b) ∧ h' = h := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv hfn rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨xa0, xa1, xa2, rfl⟩ := value_array3_of_type hty.1
  obtain ⟨xb0, xb1, xb2, rfl⟩ := value_array3_of_type hty.2
  obtain ⟨r0, r1, r2, h1, h2, e0, e1, e2, rfl⟩ := evalExpr_array3_inv body
  obtain ⟨u0, v0, _, _, eu0, ev0, hc0⟩ := evalExpr_call2_inv e0
  obtain ⟨hp0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu0
  obtain ⟨hq0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev0
  injection hp0 with hp0; subst hp0; injection hq0 with hq0; subst hq0
  obtain ⟨a0, b0, ha0, hb0, rfl, rfl⟩ := base.gl_add hc0
  obtain ⟨u1, v1, _, _, eu1, ev1, hc1⟩ := evalExpr_call2_inv e1
  obtain ⟨hp1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu1
  obtain ⟨hq1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev1
  injection hp1 with hp1; subst hp1; injection hq1 with hq1; subst hq1
  obtain ⟨a1, b1, ha1, hb1, rfl, rfl⟩ := base.gl_add hc1
  obtain ⟨u2, v2, _, _, eu2, ev2, hc2⟩ := evalExpr_call2_inv e2
  obtain ⟨hp2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu2
  obtain ⟨hq2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev2
  injection hp2 with hp2; subst hp2; injection hq2 with hq2; subst hq2
  obtain ⟨a2, b2, ha2, hb2, rfl, rfl⟩ := base.gl_add hc2
  exact ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, by simp [egVal, ha0, ha1, ha2],
    by simp [egVal, hb0, hb1, hb2], rfl, rfl⟩

/-- Lift `GoldilocksBaseContracts` to `Goldilocks::eg_sub`. -/
theorem eval_eg_sub_of_base {world : World F} (base : GoldilocksBaseContracts world)
    (hfn : WorldHasTypedFn world "Goldilocks::eg_sub" [("a", arr3CoreTy), ("b", arr3CoreTy)] egSubBody)
    {va vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Goldilocks::eg_sub" [va, vb] h r h') :
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.sub a b) ∧ h' = h := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv hfn rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨xa0, xa1, xa2, rfl⟩ := value_array3_of_type hty.1
  obtain ⟨xb0, xb1, xb2, rfl⟩ := value_array3_of_type hty.2
  obtain ⟨r0, r1, r2, h1, h2, e0, e1, e2, rfl⟩ := evalExpr_array3_inv body
  obtain ⟨u0, v0, _, _, eu0, ev0, hc0⟩ := evalExpr_call2_inv e0
  obtain ⟨hp0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu0
  obtain ⟨hq0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev0
  injection hp0 with hp0; subst hp0; injection hq0 with hq0; subst hq0
  obtain ⟨a0, b0, ha0, hb0, rfl, rfl⟩ := base.gl_sub hc0
  obtain ⟨u1, v1, _, _, eu1, ev1, hc1⟩ := evalExpr_call2_inv e1
  obtain ⟨hp1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu1
  obtain ⟨hq1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev1
  injection hp1 with hp1; subst hp1; injection hq1 with hq1; subst hq1
  obtain ⟨a1, b1, ha1, hb1, rfl, rfl⟩ := base.gl_sub hc1
  obtain ⟨u2, v2, _, _, eu2, ev2, hc2⟩ := evalExpr_call2_inv e2
  obtain ⟨hp2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eu2
  obtain ⟨hq2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ev2
  injection hp2 with hp2; subst hp2; injection hq2 with hq2; subst hq2
  obtain ⟨a2, b2, ha2, hb2, rfl, rfl⟩ := base.gl_sub hc2
  exact ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩, by simp [egVal, ha0, ha1, ha2],
    by simp [egVal, hb0, hb1, hb2], rfl, rfl⟩

/-- Helper lemma inverting the Karatsuba cross-term
`gl_sub(gl_sub(gl_mul(gl_add(a[i], a[j]), gl_add(b[i], b[j])), vi), vj)`. -/
private theorem eval_karatsuba_cross {world : World F}
    (hinj : GLInjective F) (base : GoldilocksBaseContracts world)
    {locals : Environment F Nat} {a b : ExtGL} {i j : Nat} {ai aj bi bj : GLF}
    {viName vjName : String} {viVal vjVal : GLF} {r : SourceValue F} {h h' : Heap F}
    (ha : locals.find? (·.1 == "a") = some ("a", egVal F a))
    (hb : locals.find? (·.1 == "b") = some ("b", egVal F b))
    (hvi : locals.find? (·.1 == viName) = some (viName, glVal F viVal))
    (hvj : locals.find? (·.1 == vjName) = some (vjName, glVal F vjVal))
    (hai : projectValue (egVal F a) i = .ok (glVal F ai))
    (haj : projectValue (egVal F a) j = .ok (glVal F aj))
    (hbi : projectValue (egVal F b) i = .ok (glVal F bi))
    (hbj : projectValue (egVal F b) j = .ok (glVal F bj))
    (ev : EvalExpr world [] locals
      (glCall "Goldilocks::gl_sub"
        [glCall "Goldilocks::gl_sub"
          [glCall "Goldilocks::gl_mul"
            [glCall "Goldilocks::gl_add" [.index (.var "a") i, .index (.var "a") j],
             glCall "Goldilocks::gl_add" [.index (.var "b") i, .index (.var "b") j]],
           .var viName],
         .var vjName]) h r h') :
    r = glVal F (((ai + aj) * (bi + bj) - viVal) - vjVal) ∧ h' = h := by
  obtain ⟨_, _, _, _, eSub1, eVj, hcSub2⟩ := evalExpr_call2_inv ev
  obtain ⟨_, _, _, _, eMul, eVi, hcSub1⟩ := evalExpr_call2_inv eSub1
  obtain ⟨_, _, _, _, eAddA, eAddB, hcMul⟩ := evalExpr_call2_inv eMul
  obtain ⟨_, _, _, _, eAi, eAj, hcAddA⟩ := evalExpr_call2_inv eAddA
  obtain ⟨hpAi, rfl⟩ := evalExpr_idx_var_inv ha eAi
  obtain ⟨hpAj, rfl⟩ := evalExpr_idx_var_inv ha eAj
  rw [hai, Except.ok.injEq] at hpAi; subst hpAi
  rw [haj, Except.ok.injEq] at hpAj; subst hpAj
  obtain ⟨ai', aj', hai', haj', rfl, rfl⟩ := base.gl_add hcAddA
  have h1 := glVal_inj hinj hai'; subst h1
  have h2 := glVal_inj hinj haj'; subst h2
  obtain ⟨_, _, _, _, eBi, eBj, hcAddB⟩ := evalExpr_call2_inv eAddB
  obtain ⟨hpBi, rfl⟩ := evalExpr_idx_var_inv hb eBi
  obtain ⟨hpBj, rfl⟩ := evalExpr_idx_var_inv hb eBj
  rw [hbi, Except.ok.injEq] at hpBi; subst hpBi
  rw [hbj, Except.ok.injEq] at hpBj; subst hpBj
  obtain ⟨bi', bj', hbi', hbj', rfl, rfl⟩ := base.gl_add hcAddB
  have h3 := glVal_inj hinj hbi'; subst h3
  have h4 := glVal_inj hinj hbj'; subst h4
  obtain ⟨ma, mb, hma, hmb, rfl, rfl⟩ := base.gl_mul hcMul
  have h5 := glVal_inj hinj hma; subst h5
  have h6 := glVal_inj hinj hmb; subst h6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvi eVi
  obtain ⟨sa, sb, hsa, hsb, rfl, rfl⟩ := base.gl_sub hcSub1
  have h7 := glVal_inj hinj hsa; subst h7
  have h8 := glVal_inj hinj hsb; subst h8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hvj eVj
  obtain ⟨ta, tb, hta, htb, rfl, rfl⟩ := base.gl_sub hcSub2
  have h9 := glVal_inj hinj hta; subst h9
  have h10 := glVal_inj hinj htb; subst h10
  exact ⟨rfl, rfl⟩

/-- Lift `GoldilocksBaseContracts` + `GLInjective F` to `Goldilocks::eg_mul`
(Karatsuba multiplication = `ExtGL.mul` in `GLF[X]/(X^3 - X - 1)`). -/
theorem eval_eg_mul_of_base {world : World F}
    (hinj : GLInjective F) (base : GoldilocksBaseContracts world)
    (hfn : WorldHasTypedFn world "Goldilocks::eg_mul" [("a", arr3CoreTy), ("b", arr3CoreTy)] egMulBody)
    {va vb r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Goldilocks::eg_mul" [va, vb] h r h') :
    ∃ a b : ExtGL, va = egVal F a ∧ vb = egVal F b ∧ r = egVal F (ExtGL.mul a b) ∧ h' = h := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv hfn rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨xa0, xa1, xa2, rfl⟩ := value_array3_of_type hty.1
  obtain ⟨xb0, xb1, xb2, rfl⟩ := value_array3_of_type hty.2
  -- v0 = a[0] * b[0]
  obtain ⟨rv0, _, ev0, body1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, _, _, ea0, eb0, hc0⟩ := evalExpr_call2_inv ev0
  obtain ⟨hp0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea0
  obtain ⟨hq0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eb0
  injection hp0 with hp0; subst hp0; injection hq0 with hq0; subst hq0
  obtain ⟨a0, b0, ha0, hb0, rfl, rfl⟩ := base.gl_mul hc0
  -- v1 = a[1] * b[1]
  obtain ⟨rv1, _, ev1, body2⟩ := evalExpr_let_bind_inv body1
  obtain ⟨_, _, _, _, ea1, eb1, hc1⟩ := evalExpr_call2_inv ev1
  obtain ⟨hp1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea1
  obtain ⟨hq1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eb1
  injection hp1 with hp1; subst hp1; injection hq1 with hq1; subst hq1
  obtain ⟨a1, b1, ha1, hb1, rfl, rfl⟩ := base.gl_mul hc1
  -- v2 = a[2] * b[2]
  obtain ⟨rv2, _, ev2, body3⟩ := evalExpr_let_bind_inv body2
  obtain ⟨_, _, _, _, ea2, eb2, hc2⟩ := evalExpr_call2_inv ev2
  obtain ⟨hp2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea2
  obtain ⟨hq2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) eb2
  injection hp2 with hp2; subst hp2; injection hq2 with hq2; subst hq2
  obtain ⟨a2, b2, ha2, hb2, rfl, rfl⟩ := base.gl_mul hc2
  -- Rewrite input tuples as `egVal F a` and `egVal F b`
  have hxa0 : xa0 = (a0.val : F) := Value.field.inj ha0
  have hxa1 : xa1 = (a1.val : F) := Value.field.inj ha1
  have hxa2 : xa2 = (a2.val : F) := Value.field.inj ha2
  have hxb0 : xb0 = (b0.val : F) := Value.field.inj hb0
  have hxb1 : xb1 = (b1.val : F) := Value.field.inj hb1
  have hxb2 : xb2 = (b2.val : F) := Value.field.inj hb2
  subst hxa0 hxa1 hxa2 hxb0 hxb1 hxb2
  let a : ExtGL := ⟨a0, a1, a2⟩
  let b : ExtGL := ⟨b0, b1, b2⟩
  -- m01, m02, m12
  obtain ⟨rm01, _, em01, body4⟩ := evalExpr_let_bind_inv body3
  obtain ⟨rfl, rfl⟩ := eval_karatsuba_cross hinj base (a := a) (b := b)
    (i := 0) (j := 1) (ai := a0) (aj := a1) (bi := b0) (bj := b1)
    (viVal := a0 * b0) (vjVal := a1 * b1)
    (by simp [a, egVal]) (by simp [b, egVal]) (by simp) (by simp) rfl rfl rfl rfl em01
  obtain ⟨rm02, _, em02, body5⟩ := evalExpr_let_bind_inv body4
  obtain ⟨rfl, rfl⟩ := eval_karatsuba_cross hinj base (a := a) (b := b)
    (i := 0) (j := 2) (ai := a0) (aj := a2) (bi := b0) (bj := b2)
    (viVal := a0 * b0) (vjVal := a2 * b2)
    (by simp [a, egVal]) (by simp [b, egVal]) (by simp) (by simp) rfl rfl rfl rfl em02
  obtain ⟨rm12, _, em12, body6⟩ := evalExpr_let_bind_inv body5
  obtain ⟨rfl, rfl⟩ := eval_karatsuba_cross hinj base (a := a) (b := b)
    (i := 1) (j := 2) (ai := a1) (aj := a2) (bi := b1) (bj := b2)
    (viVal := a1 * b1) (vjVal := a2 * b2)
    (by simp [a, egVal]) (by simp [b, egVal]) (by simp) (by simp) rfl rfl rfl rfl em12
  -- Final 3-element output array
  obtain ⟨c0, c1, c2, _, _, ec0, ec1, ec2, rfl⟩ := evalExpr_array3_inv body6
  -- c0 = gl_add(v0, m12)
  obtain ⟨_, _, _, _, ev0', em12', hcc0⟩ := evalExpr_call2_inv ec0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev0'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) em12'
  obtain ⟨u0, w0, hu0, hw0, rfl, rfl⟩ := base.gl_add hcc0
  have hu0' := glVal_inj hinj hu0; subst hu0'
  have hw0' := glVal_inj hinj hw0; subst hw0'
  -- c1 = gl_add(gl_add(m01, m12), v2)
  obtain ⟨_, _, _, _, ec1a, ev2', hcc1⟩ := evalExpr_call2_inv ec1
  obtain ⟨_, _, _, _, em01', em12'', hcc1a⟩ := evalExpr_call2_inv ec1a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) em01'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) em12''
  obtain ⟨u1a, w1a, hu1a, hw1a, rfl, rfl⟩ := base.gl_add hcc1a
  have hu1a' := glVal_inj hinj hu1a; subst hu1a'
  have hw1a' := glVal_inj hinj hw1a; subst hw1a'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev2'
  obtain ⟨u1, w1, hu1, hw1, rfl, rfl⟩ := base.gl_add hcc1
  have hu1' := glVal_inj hinj hu1; subst hu1'
  have hw1' := glVal_inj hinj hw1; subst hw1'
  -- c2 = gl_add(gl_add(m02, v1), v2)
  obtain ⟨_, _, _, _, ec2a, ev2'', hcc2⟩ := evalExpr_call2_inv ec2
  obtain ⟨_, _, _, _, em02', ev1', hcc2a⟩ := evalExpr_call2_inv ec2a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) em02'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev1'
  obtain ⟨u2a, w2a, hu2a, hw2a, rfl, rfl⟩ := base.gl_add hcc2a
  have hu2a' := glVal_inj hinj hu2a; subst hu2a'
  have hw2a' := glVal_inj hinj hw2a; subst hw2a'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev2''
  obtain ⟨u2, w2, hu2, hw2, rfl, rfl⟩ := base.gl_add hcc2
  have hu2' := glVal_inj hinj hu2; subst hu2'
  have hw2' := glVal_inj hinj hw2; subst hw2'
  refine ⟨a, b, rfl, rfl, ?_, rfl⟩
  rw [← ExtGL.karatsubaMul_eq_mul]
  rfl

/-- Lift `GoldilocksBaseContracts` + `GLInjective F` to `Goldilocks::eg_inverse`
(both native `"ninv"` and emulated `"inverse"`). -/
theorem eval_eg_inverse_of_base {world : World F}
    (hinj : GLInjective F) (base : GoldilocksBaseContracts world)
    {invVar : String}
    (hDistinct : invVar ≠ "d0" ∧ invVar ≠ "d1" ∧ invVar ≠ "d2")
    (hfn : WorldHasTypedFn world "Goldilocks::eg_inverse" [("a", arr3CoreTy)] (egInverseBody invVar))
    {va r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Goldilocks::eg_inverse" [va] h r h') :
    ∃ a : ExtGL, va = egVal F a ∧ r = egVal F (ExtGL.inv a) ∧ h' = h := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv hfn rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨x0, x1, x2, rfl⟩ := value_array3_of_type hty
  -- s = a[0] + a[2]
  obtain ⟨vs, _, evs, body1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, _, _, ea0, ea2, hcs⟩ := evalExpr_call2_inv evs
  obtain ⟨hp0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea0
  obtain ⟨hp2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea2
  injection hp0 with hp0; subst hp0; injection hp2 with hp2; subst hp2
  obtain ⟨a0, a2, ha0, ha2, rfl, rfl⟩ := base.gl_add hcs
  -- d0 = s * s - a[1] * (a[1] + a[2])
  obtain ⟨vd0, _, evd0, body2⟩ := evalExpr_let_bind_inv body1
  obtain ⟨_, _, _, _, eSS, eA1Add, hcd0⟩ := evalExpr_call2_inv evd0
  obtain ⟨_, _, _, _, es1, es2, hcSS⟩ := evalExpr_call2_inv eSS
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) es1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) es2
  obtain ⟨s1, s2, hs1, hs2, rfl, rfl⟩ := base.gl_mul hcSS
  have hs1' := glVal_inj hinj hs1; subst hs1'
  have hs2' := glVal_inj hinj hs2; subst hs2'
  obtain ⟨_, _, _, _, ea1, eA12, hcA1Mul⟩ := evalExpr_call2_inv eA1Add
  obtain ⟨hp1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea1
  injection hp1 with hp1; subst hp1
  obtain ⟨_, _, _, _, ea1', ea2', hcA12⟩ := evalExpr_call2_inv eA12
  obtain ⟨hp1', rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea1'
  obtain ⟨hp2', rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) ea2'
  injection hp1' with hp1'; subst hp1'; injection hp2' with hp2'; subst hp2'
  obtain ⟨a1, a2', ha1, ha2', rfl, rfl⟩ := base.gl_add hcA12
  have ha2'' := glVal_inj hinj (ha2.symm.trans ha2'); subst ha2''
  obtain ⟨a1', sum12, ha1', hsum12, rfl, rfl⟩ := base.gl_mul hcA1Mul
  have ha1'' := glVal_inj hinj (ha1.symm.trans ha1'); subst ha1''
  have hsum12' := glVal_inj hinj hsum12; subst hsum12'
  obtain ⟨d0l, d0r, hd0l, hd0r, rfl, rfl⟩ := base.gl_sub hcd0
  have hd0l' := glVal_inj hinj hd0l; subst hd0l'
  have hd0r' := glVal_inj hinj hd0r; subst hd0r'
  -- Rewrite x0, x1, x2 as canonical GLF values
  have hx0 : x0 = (a0.val : F) := Value.field.inj ha0
  have hx1 : x1 = (a1.val : F) := Value.field.inj ha1
  have hx2 : x2 = (a2.val : F) := Value.field.inj ha2
  subst hx0 hx1 hx2
  -- d1 = a[2] * a[2] - a[0] * a[1]
  obtain ⟨vd1, _, evd1, body3⟩ := evalExpr_let_bind_inv body2
  obtain ⟨_, _, _, _, eA22, eA01, hcd1⟩ := evalExpr_call2_inv evd1
  obtain ⟨_, _, _, _, e2a, e2b, hcA22⟩ := evalExpr_call2_inv eA22
  obtain ⟨p2a, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e2a
  obtain ⟨p2b, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e2b
  injection p2a with p2a; subst p2a; injection p2b with p2b; subst p2b
  obtain ⟨q2a, q2b, hq2a, hq2b, rfl, rfl⟩ := base.gl_mul hcA22
  have hq2a' := glVal_inj hinj hq2a; subst hq2a'
  have hq2b' := glVal_inj hinj hq2b; subst hq2b'
  obtain ⟨_, _, _, _, e0a, e1b, hcA01⟩ := evalExpr_call2_inv eA01
  obtain ⟨p0a, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e0a
  obtain ⟨p1b, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e1b
  injection p0a with p0a; subst p0a; injection p1b with p1b; subst p1b
  obtain ⟨q0a, q1b, hq0a, hq1b, rfl, rfl⟩ := base.gl_mul hcA01
  have hq0a' := glVal_inj hinj hq0a; subst hq0a'
  have hq1b' := glVal_inj hinj hq1b; subst hq1b'
  obtain ⟨d1l, d1r, hd1l, hd1r, rfl, rfl⟩ := base.gl_sub hcd1
  have hd1l' := glVal_inj hinj hd1l; subst hd1l'
  have hd1r' := glVal_inj hinj hd1r; subst hd1r'
  -- d2 = a[1] * a[1] - a[2] * s
  obtain ⟨vd2, _, evd2, body4⟩ := evalExpr_let_bind_inv body3
  obtain ⟨_, _, _, _, eA11, eA2S, hcd2⟩ := evalExpr_call2_inv evd2
  obtain ⟨_, _, _, _, e1a, e1b', hcA11⟩ := evalExpr_call2_inv eA11
  obtain ⟨p1a, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e1a
  obtain ⟨p1b', rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e1b'
  injection p1a with p1a; subst p1a; injection p1b' with p1b'; subst p1b'
  obtain ⟨q1a, q1b', hq1a, hq1b', rfl, rfl⟩ := base.gl_mul hcA11
  have hq1a' := glVal_inj hinj hq1a; subst hq1a'
  have hq1b'' := glVal_inj hinj hq1b'; subst hq1b''
  obtain ⟨_, _, _, _, e2s, ess, hcA2S⟩ := evalExpr_call2_inv eA2S
  obtain ⟨p2s, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e2s
  injection p2s with p2s; subst p2s
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ess
  obtain ⟨q2s, qss, hq2s, hqss, rfl, rfl⟩ := base.gl_mul hcA2S
  have hq2s' := glVal_inj hinj hq2s; subst hq2s'
  have hqss' := glVal_inj hinj hqss; subst hqss'
  obtain ⟨d2l, d2r, hd2l, hd2r, rfl, rfl⟩ := base.gl_sub hcd2
  have hd2l' := glVal_inj hinj hd2l; subst hd2l'
  have hd2r' := glVal_inj hinj hd2r; subst hd2r'
  -- norm = (a[0] * d0 + a[2] * d1) + a[1] * d2
  obtain ⟨vnorm, _, evnorm, body5⟩ := evalExpr_let_bind_inv body4
  obtain ⟨_, _, _, _, eN02, eN1, hcNorm⟩ := evalExpr_call2_inv evnorm
  obtain ⟨_, _, _, _, eN0, eN2, hcN02⟩ := evalExpr_call2_inv eN02
  obtain ⟨_, _, _, _, en0a, en0d, hcN0⟩ := evalExpr_call2_inv eN0
  obtain ⟨pn0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) en0a
  injection pn0 with pn0; subst pn0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) en0d
  obtain ⟨u0a, u0d, hu0a, hu0d, rfl, rfl⟩ := base.gl_mul hcN0
  have hu0a' := glVal_inj hinj hu0a; subst hu0a'
  have hu0d' := glVal_inj hinj hu0d; subst hu0d'
  obtain ⟨_, _, _, _, en2a, en2d, hcN2⟩ := evalExpr_call2_inv eN2
  obtain ⟨pn2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) en2a
  injection pn2 with pn2; subst pn2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) en2d
  obtain ⟨u2a, u2d, hu2a, hu2d, rfl, rfl⟩ := base.gl_mul hcN2
  have hu2a' := glVal_inj hinj hu2a; subst hu2a'
  have hu2d' := glVal_inj hinj hu2d; subst hu2d'
  obtain ⟨un0, un2, hun0, hun2, rfl, rfl⟩ := base.gl_add hcN02
  have hun0' := glVal_inj hinj hun0; subst hun0'
  have hun2' := glVal_inj hinj hun2; subst hun2'
  obtain ⟨_, _, _, _, en1a, en1d, hcN1⟩ := evalExpr_call2_inv eN1
  obtain ⟨pn1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) en1a
  injection pn1 with pn1; subst pn1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) en1d
  obtain ⟨u1a, u1d, hu1a, hu1d, rfl, rfl⟩ := base.gl_mul hcN1
  have hu1a' := glVal_inj hinj hu1a; subst hu1a'
  have hu1d' := glVal_inj hinj hu1d; subst hu1d'
  obtain ⟨un02, un1, hun02, hun1, rfl, rfl⟩ := base.gl_add hcNorm
  have hun02' := glVal_inj hinj hun02; subst hun02'
  have hun1' := glVal_inj hinj hun1; subst hun1'
  -- invVar = gl_inverse(norm)
  obtain ⟨vninv, _, evninv, body6⟩ := evalExpr_let_bind_inv body5
  obtain ⟨_, _, eNormVar, hcInv⟩ := evalExpr_call1_inv evninv
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eNormVar
  obtain ⟨normG, hnormG, rfl, rfl⟩ := base.gl_inverse hcInv
  have hnormG' := glVal_inj hinj hnormG; subst hnormG'
  -- Final [d0 * invVar, d1 * invVar, d2 * invVar]
  obtain ⟨r0, r1, r2, _, _, er0, er1, er2, rfl⟩ := evalExpr_array3_inv body6
  have hneq0 : (invVar == "d0") = false := beq_false_of_ne hDistinct.1
  have hneq1 : (invVar == "d1") = false := beq_false_of_ne hDistinct.2.1
  have hneq2 : (invVar == "d2") = false := beq_false_of_ne hDistinct.2.2
  obtain ⟨_, _, _, _, ed0, ei0, hcr0⟩ := evalExpr_call2_inv er0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [hneq0]; rfl) ed0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ei0
  obtain ⟨w0a, w0b, hw0a, hw0b, rfl, rfl⟩ := base.gl_mul hcr0
  have hw0a' := glVal_inj hinj hw0a; subst hw0a'
  have hw0b' := glVal_inj hinj hw0b; subst hw0b'
  obtain ⟨_, _, _, _, ed1, ei1, hcr1⟩ := evalExpr_call2_inv er1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [hneq1]; rfl) ed1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ei1
  obtain ⟨w1a, w1b, hw1a, hw1b, rfl, rfl⟩ := base.gl_mul hcr1
  have hw1a' := glVal_inj hinj hw1a; subst hw1a'
  have hw1b' := glVal_inj hinj hw1b; subst hw1b'
  obtain ⟨_, _, _, _, ed2, ei2, hcr2⟩ := evalExpr_call2_inv er2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp [hneq2]; rfl) ed2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ei2
  obtain ⟨w2a, w2b, hw2a, hw2b, rfl, rfl⟩ := base.gl_mul hcr2
  have hw2a' := glVal_inj hinj hw2a; subst hw2a'
  have hw2b' := glVal_inj hinj hw2b; subst hw2b'
  exact ⟨⟨a0, a1, a2⟩, rfl, rfl, rfl⟩

/-- Combine any `GoldilocksBaseContracts` with the 4 cubic-extension library functions
to obtain complete `GoldilocksContracts`. -/
theorem GoldilocksContracts.ofBaseAndExt {world : World F}
    (hinj : GLInjective F) (base : GoldilocksBaseContracts world)
    {invVar : String} (hDistinct : invVar ≠ "d0" ∧ invVar ≠ "d1" ∧ invVar ≠ "d2")
    (hAdd : WorldHasTypedFn world "Goldilocks::eg_add" [("a", arr3CoreTy), ("b", arr3CoreTy)] egAddBody)
    (hSub : WorldHasTypedFn world "Goldilocks::eg_sub" [("a", arr3CoreTy), ("b", arr3CoreTy)] egSubBody)
    (hMul : WorldHasTypedFn world "Goldilocks::eg_mul" [("a", arr3CoreTy), ("b", arr3CoreTy)] egMulBody)
    (hInv : WorldHasTypedFn world "Goldilocks::eg_inverse" [("a", arr3CoreTy)] (egInverseBody invVar)) :
    GoldilocksContracts world :=
  { toGoldilocksBaseContracts := base
    eg_add := eval_eg_add_of_base base hAdd
    eg_sub := eval_eg_sub_of_base base hSub
    eg_mul := eval_eg_mul_of_base hinj base hMul
    eg_inverse := eval_eg_inverse_of_base hinj base hDistinct hInv }

end GoldilocksWorldContracts

/-! ### Discharge 1: Native `Aiur.Library.Field.Goldilocks` (over `GLF`) -/

section NativeGoldilocks

/-- Elaborated bodies of the 7 native `Aiur.Library.Field.Goldilocks` base functions. -/
def nativeGlAddBody : Aiur.Generic.Expr GLF := .binary .add (.var "a") (.var "b")
def nativeGlSubBody : Aiur.Generic.Expr GLF := .binary .sub (.var "a") (.var "b")
def nativeGlNegBody : Aiur.Generic.Expr GLF := .binary .sub (.literal 0) (.var "a")
def nativeGlMulBody : Aiur.Generic.Expr GLF := .binary .mul (.var "a") (.var "b")
def nativeGlIsZeroBody : Aiur.Generic.Expr GLF := .call "Fields::is_zero" (some []) [.var "a"]
def nativeGlEqBody : Aiur.Generic.Expr GLF :=
  .call "Fields::is_zero" (some []) [.binary .sub (.var "a") (.var "b")]
def nativeGlInverseBody : Aiur.Generic.Expr GLF :=
  .letValue (.bind "iv") (.hint .field (.var "x") "goldilocks.inverse") <|
  .letValue (.bind "t") (.binary .sub (.binary .mul (.var "x") (.var "iv")) (.literal 1)) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.binary .mul (.var "x") (.var "t"), .literal 0]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := none, runtimeCheck := true })
      [.binary .mul (.var "iv") (.var "t"), .literal 0]) <|
  .var "iv"

/-- World hypothesis for native `Aiur.Library.Field.Goldilocks` over `GLF`. -/
structure GoldilocksNativeWorld (world : World GLF) : Prop where
  fieldsIsZero : FieldsIsZeroSpec world
  gl_add : WorldHasTypedFn world "Goldilocks::gl_add" [("a", .field), ("b", .field)] nativeGlAddBody
  gl_sub : WorldHasTypedFn world "Goldilocks::gl_sub" [("a", .field), ("b", .field)] nativeGlSubBody
  gl_neg : WorldHasTypedFn world "Goldilocks::gl_neg" [("a", .field)] nativeGlNegBody
  gl_mul : WorldHasTypedFn world "Goldilocks::gl_mul" [("a", .field), ("b", .field)] nativeGlMulBody
  gl_is_zero : WorldHasTypedFn world "Goldilocks::gl_is_zero" [("a", .field)] nativeGlIsZeroBody
  gl_eq : WorldHasTypedFn world "Goldilocks::gl_eq" [("a", .field), ("b", .field)] nativeGlEqBody
  gl_inverse : WorldHasTypedFn world "Goldilocks::gl_inverse" [("x", .field)] nativeGlInverseBody
  eg_add : WorldHasTypedFn world "Goldilocks::eg_add" [("a", arr3CoreTy), ("b", arr3CoreTy)] egAddBody
  eg_sub : WorldHasTypedFn world "Goldilocks::eg_sub" [("a", arr3CoreTy), ("b", arr3CoreTy)] egSubBody
  eg_mul : WorldHasTypedFn world "Goldilocks::eg_mul" [("a", arr3CoreTy), ("b", arr3CoreTy)] egMulBody
  eg_inverse : WorldHasTypedFn world "Goldilocks::eg_inverse" [("a", arr3CoreTy)] (egInverseBody "ninv")

/-- Executable checker verifying that `s` binds `Fields::is_zero` and all 11 native
`Aiur.Library.Field.Goldilocks` functions with exact typed signatures and bodies. -/
def checkGoldilocksNativeWorld (s : Generic.Source GLF) : Bool :=
  checkFieldsIsZero s &&
  checkTypedFn s "Goldilocks::gl_add" [("a", .field), ("b", .field)] nativeGlAddBody &&
  checkTypedFn s "Goldilocks::gl_sub" [("a", .field), ("b", .field)] nativeGlSubBody &&
  checkTypedFn s "Goldilocks::gl_neg" [("a", .field)] nativeGlNegBody &&
  checkTypedFn s "Goldilocks::gl_mul" [("a", .field), ("b", .field)] nativeGlMulBody &&
  checkTypedFn s "Goldilocks::gl_is_zero" [("a", .field)] nativeGlIsZeroBody &&
  checkTypedFn s "Goldilocks::gl_eq" [("a", .field), ("b", .field)] nativeGlEqBody &&
  checkTypedFn s "Goldilocks::gl_inverse" [("x", .field)] nativeGlInverseBody &&
  checkTypedFn s "Goldilocks::eg_add" [("a", .array .field 3), ("b", .array .field 3)] egAddBody &&
  checkTypedFn s "Goldilocks::eg_sub" [("a", .array .field 3), ("b", .array .field 3)] egSubBody &&
  checkTypedFn s "Goldilocks::eg_mul" [("a", .array .field 3), ("b", .array .field 3)] egMulBody &&
  checkTypedFn s "Goldilocks::eg_inverse" [("a", .array .field 3)] (egInverseBody "ninv")

theorem goldilocksNativeWorld_of_check {s : Generic.Source GLF}
    (h : checkGoldilocksNativeWorld s = true) : GoldilocksNativeWorld s.world := by
  simp only [checkGoldilocksNativeWorld, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hiz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact {
    fieldsIsZero := fieldsIsZeroSpec_of_check hiz
    gl_add := worldHasTypedFn_of_check s "Goldilocks::gl_add" [("a", .field), ("b", .field)] nativeGlAddBody (by decide) h1
    gl_sub := worldHasTypedFn_of_check s "Goldilocks::gl_sub" [("a", .field), ("b", .field)] nativeGlSubBody (by decide) h2
    gl_neg := worldHasTypedFn_of_check s "Goldilocks::gl_neg" [("a", .field)] nativeGlNegBody (by decide) h3
    gl_mul := worldHasTypedFn_of_check s "Goldilocks::gl_mul" [("a", .field), ("b", .field)] nativeGlMulBody (by decide) h4
    gl_is_zero := worldHasTypedFn_of_check s "Goldilocks::gl_is_zero" [("a", .field)] nativeGlIsZeroBody (by decide) h5
    gl_eq := worldHasTypedFn_of_check s "Goldilocks::gl_eq" [("a", .field), ("b", .field)] nativeGlEqBody (by decide) h6
    gl_inverse := worldHasTypedFn_of_check s "Goldilocks::gl_inverse" [("x", .field)] nativeGlInverseBody (by decide) h7
    eg_add := worldHasTypedFn_of_check s "Goldilocks::eg_add" [("a", .array .field 3), ("b", .array .field 3)] egAddBody (by decide) h8
    eg_sub := worldHasTypedFn_of_check s "Goldilocks::eg_sub" [("a", .array .field 3), ("b", .array .field 3)] egSubBody (by decide) h9
    eg_mul := worldHasTypedFn_of_check s "Goldilocks::eg_mul" [("a", .array .field 3), ("b", .array .field 3)] egMulBody (by decide) h10
    eg_inverse := worldHasTypedFn_of_check s "Goldilocks::eg_inverse" [("a", .array .field 3)] (egInverseBody "ninv") (by decide) h11
  }

/-- Soundness of native `GoldilocksBaseContracts` from `GoldilocksNativeWorld`. -/
theorem goldilocksBaseContracts_of_native {world : World GLF}
    (w : GoldilocksNativeWorld world) : GoldilocksBaseContracts world where
  gl_add := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_add rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty.1
    obtain ⟨b, rfl⟩ := value_field_of_type hty.2
    obtain ⟨_, _, _, ea, eb, hop⟩ := evalExpr_binary_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨a, b, (glVal_native a).symm, (glVal_native b).symm, (glVal_native _).symm, rfl⟩
  gl_sub := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_sub rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty.1
    obtain ⟨b, rfl⟩ := value_field_of_type hty.2
    obtain ⟨_, _, _, ea, eb, hop⟩ := evalExpr_binary_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨a, b, (glVal_native a).symm, (glVal_native b).symm, (glVal_native _).symm, rfl⟩
  gl_mul := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_mul rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty.1
    obtain ⟨b, rfl⟩ := value_field_of_type hty.2
    obtain ⟨_, _, _, ea, eb, hop⟩ := evalExpr_binary_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    exact ⟨a, b, (glVal_native a).symm, (glVal_native b).symm, (glVal_native _).symm, rfl⟩
  gl_neg := fun {va r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_neg rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty
    obtain ⟨_, _, _, e0, ea, hop⟩ := evalExpr_binary_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    simp only [evalBinOp, zero_sub, Except.ok.injEq] at hop; subst hop
    exact ⟨a, (glVal_native a).symm, (glVal_native _).symm, rfl⟩
  gl_inverse := fun {va r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_inverse rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨x, rfl⟩ := value_field_of_type hty
    obtain ⟨viv, _, ehint, body1⟩ := evalExpr_let_bind_inv body
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek
    obtain ⟨vt, _, et, body2⟩ := evalExpr_let_bind_inv body1
    obtain ⟨_, _, _, emul, e1, hsub⟩ := evalExpr_binary_inv et
    obtain ⟨vx1, viv1, _, ex1, eiv1, hmul⟩ := evalExpr_binary_inv emul
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ex1
    obtain ⟨hviv, rfl⟩ := evalExpr_var_eq (by simp; rfl) eiv1
    rw [hviv] at hmul
    cases viv with
    | field iv =>
      simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e1
      simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
      obtain ⟨_, _, eass1, body3⟩ := evalExpr_let_wildcard_inv body2
      obtain ⟨_, _, _, exmul, ez1, heq1, _⟩ := evalExpr_assertEq_inv eass1
      obtain ⟨_, _, _, ex2, et1, hmul1⟩ := evalExpr_binary_inv exmul
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ex2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) et1
      simp only [evalBinOp, Except.ok.injEq] at hmul1; subst hmul1
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ez1
      have hxt : x * (x * iv - 1) = 0 := Value.field.inj heq1
      obtain ⟨_, _, eass2, body4⟩ := evalExpr_let_wildcard_inv body3
      obtain ⟨_, _, _, eivmul, ez2, heq2, _⟩ := evalExpr_assertEq_inv eass2
      obtain ⟨_, _, _, eiv2, et2, hmul2⟩ := evalExpr_binary_inv eivmul
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eiv2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) et2
      simp only [evalBinOp, Except.ok.injEq] at hmul2; subst hmul2
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ez2
      have hivt : iv * (x * iv - 1) = 0 := Value.field.inj heq2
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body4
      have hiv_eq : iv = x⁻¹ := by
        by_cases hx : x = 0
        · subst hx
          simp only [zero_mul, zero_sub, mul_neg, mul_one, neg_eq_zero] at hivt
          simp [hivt]
        · rcases mul_eq_zero.mp hxt with h0 | h1
          · exact False.elim (hx h0)
          · have hxi : x * iv = 1 := sub_eq_zero.mp h1
            exact mul_left_cancel₀ hx (by rw [hxi, mul_inv_cancel₀ hx])
      exact ⟨x, (glVal_native x).symm, by rw [hiv_eq, glVal_native], rfl⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hmul
  gl_is_zero := fun {va r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_is_zero rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty
    obtain ⟨_, _, ea, hc⟩ := evalExpr_call1_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    obtain ⟨x, hx, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hc
    have hxa : a = x := Value.field.inj hx; subst hxa
    exact ⟨a, (glVal_native a).symm, rfl, rfl⟩
  gl_eq := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_eq rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨a, rfl⟩ := value_field_of_type hty.1
    obtain ⟨b, rfl⟩ := value_field_of_type hty.2
    obtain ⟨_, _, esub, hc⟩ := evalExpr_call1_inv body
    obtain ⟨_, _, _, ea, eb, hop⟩ := evalExpr_binary_inv esub
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨x, hx, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hc
    have hxa : a - b = x := Value.field.inj hx; subst hxa
    have hiff : (a - b = 0) ↔ a = b := sub_eq_zero
    exact ⟨a, b, (glVal_native a).symm, (glVal_native b).symm, by simp [hiff], rfl⟩

/-- **Certified native Goldilocks contracts**: from `GoldilocksNativeWorld`, recover
full `GoldilocksContracts` over `GLF`. -/
theorem GoldilocksContracts.ofNativeWorld {world : World GLF}
    (w : GoldilocksNativeWorld world) : GoldilocksContracts world :=
  GoldilocksContracts.ofBaseAndExt glInjective_goldilocks
    (goldilocksBaseContracts_of_native w) (by decide)
    w.eg_add w.eg_sub w.eg_mul w.eg_inverse

/-- **Executable-check bridge for native Goldilocks**: `checkGoldilocksNativeWorld s = true`
directly yields `GoldilocksContracts s.world`. -/
theorem GoldilocksContracts.ofCheckNative {s : Generic.Source GLF}
    (h : checkGoldilocksNativeWorld s = true) : GoldilocksContracts s.world :=
  GoldilocksContracts.ofNativeWorld (goldilocksNativeWorld_of_check h)

end NativeGoldilocks

/-! ### Discharge 2: Emulated `Aiur.Library.Field.Goldilocks.Emulated` (`ZMod p` under `EmulatedGLBounds p`) -/

section EmulatedGoldilocks

variable {p : Nat} [Fact (Nat.Prime p)]

/-- Minimal `UInt8` contracts required by `Aiur.Library.Field.Goldilocks.Emulated`. -/
structure GoldilocksU8Contracts {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop where
  u8_to_field : ∀ v h r h', EvalFn world "UInt8::to_field" [v] h r h' → r = v ∧ h' = h
  u8_from_fields : ∀ v1 v2 h r h',
    EvalFn world "UInt8::from_fields" [v1, v2] h r h' →
    r = .tuple [v1, v2] ∧ h' = h ∧
    ∃ a b : Nat, a < 256 ∧ b < 256 ∧ v1 = .field (a : F) ∧ v2 = .field (b : F)

/-- Construct `GoldilocksU8Contracts` directly from `Blake3Spec.Blake3LibraryWorld`. -/
theorem goldilocksU8Contracts_of_blake3 {F : Type} [Field F] [DecidableEq F]
    {world : World F} (lib : Blake3LibraryWorld world) : GoldilocksU8Contracts world where
  u8_to_field := fun _ _ _ _ ev => Blake3Spec.eval_u8_to_field lib ev
  u8_from_fields := (witnessByteContracts_of_blake3 lib).u8_from_fields

/-- Construct `GoldilocksU8Contracts` directly from `Gadgets.U8MapSpec` + `UInt8::to_field`
and `UInt8::from_fields` function checks (no Blake3 required). -/
theorem goldilocksU8Contracts_of_u8 {F : Type} [Field F] [DecidableEq F]
    {world : World F} (maps : Gadgets.U8MapSpec world)
    (hToField : WorldHasFn world "UInt8::to_field" ["byte"] (.var "byte"))
    (hFromFields : WorldHasFn world "UInt8::from_fields" ["a", "b"]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"]))) :
    GoldilocksU8Contracts world where
  u8_to_field := fun v h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv hToField rfl ev
    obtain ⟨hl, rfl⟩ := evalExpr_var_inv b
    simp at hl
    exact ⟨hl.symm, rfl⟩
  u8_from_fields := fun v1 v2 h r h' ev => by
    obtain ⟨_, b⟩ := evalFn_plain_inv hFromFields rfl ev
    obtain ⟨_, _, hcall, hret⟩ := evalExpr_let_wildcard_inv b
    obtain ⟨va, vb, _, _, eva, evb, hcal⟩ := evalExpr_call2_inv hcall
    obtain ⟨hla, rfl⟩ := evalExpr_var_inv eva
    obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evb
    simp at hla hlb; subst hla hlb
    obtain ⟨_, rfl, a, b', ha, hb, rfl, rfl⟩ := maps.range_pair _ _ _ _ _ hcal
    obtain ⟨va', vb', _, eva', evb', rfl⟩ := evalExpr_tuple2_inv hret
    obtain ⟨hla', rfl⟩ := evalExpr_var_inv eva'
    obtain ⟨hlb', rfl⟩ := evalExpr_var_inv evb'
    simp at hla' hlb'; subst hla' hlb'
    exact ⟨rfl, rfl, a, b', ha, hb, rfl, rfl⟩

private abbrev arr8CoreTy : Aiur.Ty := .tuple (List.replicate 8 .field)

/-- Elaborated bodies of `Aiur.Library.Field.Goldilocks.Emulated` functions over `ZMod p`. -/
def emulCheckedBytesBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue (.tuple [.bind "b0", .bind "b1"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 0, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "b2", .bind "b3"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 2, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "b4", .bind "b5"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 4, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "b6", .bind "b7"])
    (.call "UInt8::from_fields" (some []) [.index (.var "raw") 6, .index (.var "raw") 7]) <|
  .array [.var "b0", .var "b1", .var "b2", .var "b3",
          .var "b4", .var "b5", .var "b6", .var "b7"]

def emulPackBytesBody : Aiur.Generic.Expr (ZMod p) :=
  let tf (i : Nat) : Aiur.Generic.Expr (ZMod p) :=
    .call "UInt8::to_field" (some []) [.index (.var "x") i]
  .binary .add
    (.binary .add
      (.binary .add
        (.binary .add
          (.binary .add
            (.binary .add
              (.binary .add
                (tf 0)
                (.binary .mul (.literal (256 : ZMod p)) (tf 1)))
              (.binary .mul (.literal (65536 : ZMod p)) (tf 2)))
            (.binary .mul (.literal (16777216 : ZMod p)) (tf 3)))
          (.binary .mul (.literal (4294967296 : ZMod p)) (tf 4)))
        (.binary .mul (.literal (1099511627776 : ZMod p)) (tf 5)))
      (.binary .mul (.literal (281474976710656 : ZMod p)) (tf 6)))
    (.binary .mul (.literal (72057594037927936 : ZMod p)) (tf 7))

def emulGlLtPBody : Aiur.Generic.Expr (ZMod p) :=
  let tf (i : Nat) : Aiur.Generic.Expr (ZMod p) :=
    .call "UInt8::to_field" (some []) [.index (.var "x") i]
  .letValue (.bind "hi_max")
    (.call "Fields::is_zero" (some [])
      [.binary .sub
        (.binary .add (.binary .add (.binary .add (tf 4) (tf 5)) (tf 6)) (tf 7))
        (.literal (1020 : ZMod p))]) <|
  .letValue (.bind "lo_zero")
    (.call "Fields::is_zero" (some [])
      [.binary .add (.binary .add (.binary .add (tf 0) (tf 1)) (tf 2)) (tf 3)]) <|
  .binary .sub (.literal (1 : ZMod p))
    (.binary .mul (.var "hi_max") (.binary .sub (.literal (1 : ZMod p)) (.var "lo_zero")))

def emulGlToBytesBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue (.bind "bytes")
    (.call "Goldilocks::checked_bytes" (some [])
      [.hint (.array .field 8) (.var "value") "bytes_le"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks bytes do not recompose", runtimeCheck := true })
      [.call "Goldilocks::pack_bytes" (some []) [.var "bytes"], .var "value"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "noncanonical Goldilocks value", runtimeCheck := true })
      [.call "Goldilocks::gl_lt_p" (some []) [.var "bytes"], .literal (1 : ZMod p)]) <|
  .var "bytes"

def emulGlAddBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "a"]) <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "b"]) <|
  .letValue (.tuple [.bind "result", .bind "carry"])
    (.hint (.tuple [.field, .field]) (.tuple [.var "a", .var "b"]) "goldilocks.emulated.add") <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "result"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks addition carry is not boolean", runtimeCheck := true })
      [.binary .mul (.var "carry") (.binary .sub (.var "carry") (.literal (1 : ZMod p))),
       .literal (0 : ZMod p)]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks addition relation", runtimeCheck := true })
      [.binary .add (.var "a") (.var "b"),
       .binary .add (.var "result")
         (.binary .mul (.var "carry") (.global "Goldilocks::MODULUS" (some .field)))]) <|
  .var "result"

def emulGlSubBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "a"]) <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "b"]) <|
  .letValue (.tuple [.bind "result", .bind "borrow"])
    (.hint (.tuple [.field, .field]) (.tuple [.var "a", .var "b"]) "goldilocks.emulated.sub") <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "result"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks subtraction borrow is not boolean", runtimeCheck := true })
      [.binary .mul (.var "borrow") (.binary .sub (.var "borrow") (.literal (1 : ZMod p))),
       .literal (0 : ZMod p)]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks subtraction relation", runtimeCheck := true })
      [.binary .add (.var "a")
         (.binary .mul (.var "borrow") (.global "Goldilocks::MODULUS" (some .field))),
       .binary .add (.var "b") (.var "result")]) <|
  .var "result"

def emulGlNegBody : Aiur.Generic.Expr (ZMod p) :=
  .call "Goldilocks::gl_sub" (some []) [.literal (0 : ZMod p), .var "a"]

def emulGlMulBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "a"]) <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "b"]) <|
  .letValue (.tuple [.bind "result", .bind "raw_quotient"])
    (.hint (.tuple [.field, .array .field 8]) (.tuple [.var "a", .var "b"]) "goldilocks.emulated.mul") <|
  .letValue (.bind "quotient")
    (.call "Goldilocks::pack_bytes" (some [])
      [.call "Goldilocks::checked_bytes" (some []) [.var "raw_quotient"]]) <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "result"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks multiplication relation", runtimeCheck := true })
      [.binary .mul (.var "a") (.var "b"),
       .binary .add
         (.binary .mul (.var "quotient") (.global "Goldilocks::MODULUS" (some .field)))
         (.var "result")]) <|
  .var "result"

def emulGlIsZeroBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "a"]) <|
  .call "Fields::is_zero" (some []) [.var "a"]

def emulGlEqBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "a"]) <|
  .letValue .wildcard (.call "Goldilocks::gl_to_bytes" (some []) [.var "b"]) <|
  .call "Fields::is_zero" (some []) [.binary .sub (.var "a") (.var "b")]

def emulGlInverseBody : Aiur.Generic.Expr (ZMod p) :=
  .letValue (.bind "inverse")
    (.hint .field (.var "a") "goldilocks.emulated.inverse") <|
  .letValue (.bind "product")
    (.call "Goldilocks::gl_mul" (some []) [.var "a", .var "inverse"]) <|
  .letValue (.bind "zero")
    (.call "Fields::is_zero" (some []) [.var "a"]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks inverse relation", runtimeCheck := true })
      [.var "product", .binary .sub (.literal (1 : ZMod p)) (.var "zero")]) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "Goldilocks zero inverse", runtimeCheck := true })
      [.binary .mul (.var "zero") (.var "inverse"), .literal (0 : ZMod p)]) <|
  .var "inverse"

/-- World hypothesis for `Aiur.Library.Field.Goldilocks.Emulated` over `ZMod p`. -/
structure GoldilocksEmulatedWorld (world : World (ZMod p)) : Prop where
  u8 : GoldilocksU8Contracts world
  fieldsIsZero : FieldsIsZeroSpec world
  const_modulus : world.constant "Goldilocks::MODULUS" .field = .ok (.literal (glModulus : ZMod p))
  checked_bytes : WorldHasTypedFn world "Goldilocks::checked_bytes" [("raw", arr8CoreTy)] emulCheckedBytesBody
  pack_bytes : WorldHasTypedFn world "Goldilocks::pack_bytes" [("x", arr8CoreTy)] emulPackBytesBody
  gl_lt_p : WorldHasTypedFn world "Goldilocks::gl_lt_p" [("x", arr8CoreTy)] emulGlLtPBody
  gl_to_bytes : WorldHasTypedFn world "Goldilocks::gl_to_bytes" [("value", .field)] emulGlToBytesBody
  gl_add : WorldHasTypedFn world "Goldilocks::gl_add" [("a", .field), ("b", .field)] emulGlAddBody
  gl_sub : WorldHasTypedFn world "Goldilocks::gl_sub" [("a", .field), ("b", .field)] emulGlSubBody
  gl_neg : WorldHasTypedFn world "Goldilocks::gl_neg" [("a", .field)] emulGlNegBody
  gl_mul : WorldHasTypedFn world "Goldilocks::gl_mul" [("a", .field), ("b", .field)] emulGlMulBody
  gl_is_zero : WorldHasTypedFn world "Goldilocks::gl_is_zero" [("a", .field)] emulGlIsZeroBody
  gl_eq : WorldHasTypedFn world "Goldilocks::gl_eq" [("a", .field), ("b", .field)] emulGlEqBody
  gl_inverse : WorldHasTypedFn world "Goldilocks::gl_inverse" [("a", .field)] emulGlInverseBody
  eg_add : WorldHasTypedFn world "Goldilocks::eg_add" [("a", arr3CoreTy), ("b", arr3CoreTy)] egAddBody
  eg_sub : WorldHasTypedFn world "Goldilocks::eg_sub" [("a", arr3CoreTy), ("b", arr3CoreTy)] egSubBody
  eg_mul : WorldHasTypedFn world "Goldilocks::eg_mul" [("a", arr3CoreTy), ("b", arr3CoreTy)] egMulBody
  eg_inverse : WorldHasTypedFn world "Goldilocks::eg_inverse" [("a", arr3CoreTy)] (egInverseBody "inverse")

/-- Executable checker verifying `Goldilocks::MODULUS`, `Fields::is_zero`, and all 15
`Aiur.Library.Field.Goldilocks.Emulated` functions on `Generic.Source (ZMod p)`. -/
def checkGoldilocksEmulatedFunctions (s : Generic.Source (ZMod p)) : Bool :=
  let chkMod : Bool :=
    match elaborateConst s.program "Goldilocks::MODULUS" .field with
    | .ok pat => pat == .literal (glModulus : ZMod p)
    | .error _ => false
  chkMod &&
  checkFieldsIsZero s &&
  checkTypedFn s "Goldilocks::checked_bytes" [("raw", .array .field 8)] emulCheckedBytesBody &&
  checkTypedFn s "Goldilocks::pack_bytes" [("x", .array .field 8)] emulPackBytesBody &&
  checkTypedFn s "Goldilocks::gl_lt_p" [("x", .array .field 8)] emulGlLtPBody &&
  checkTypedFn s "Goldilocks::gl_to_bytes" [("value", .field)] emulGlToBytesBody &&
  checkTypedFn s "Goldilocks::gl_add" [("a", .field), ("b", .field)] emulGlAddBody &&
  checkTypedFn s "Goldilocks::gl_sub" [("a", .field), ("b", .field)] emulGlSubBody &&
  checkTypedFn s "Goldilocks::gl_neg" [("a", .field)] emulGlNegBody &&
  checkTypedFn s "Goldilocks::gl_mul" [("a", .field), ("b", .field)] emulGlMulBody &&
  checkTypedFn s "Goldilocks::gl_is_zero" [("a", .field)] emulGlIsZeroBody &&
  checkTypedFn s "Goldilocks::gl_eq" [("a", .field), ("b", .field)] emulGlEqBody &&
  checkTypedFn s "Goldilocks::gl_inverse" [("a", .field)] emulGlInverseBody &&
  checkTypedFn s "Goldilocks::eg_add" [("a", .array .field 3), ("b", .array .field 3)] egAddBody &&
  checkTypedFn s "Goldilocks::eg_sub" [("a", .array .field 3), ("b", .array .field 3)] egSubBody &&
  checkTypedFn s "Goldilocks::eg_mul" [("a", .array .field 3), ("b", .array .field 3)] egMulBody &&
  checkTypedFn s "Goldilocks::eg_inverse" [("a", .array .field 3)] (egInverseBody "inverse")

/-- Full self-contained executable checker for emulated Goldilocks (including `UInt8` tables,
`UInt8::to_field`, `UInt8::from_fields`, `Fields::is_zero`, `Goldilocks::MODULUS`, and all 15
emulated functions). -/
def checkGoldilocksEmulatedWorld (s : Generic.Source (ZMod p)) : Bool :=
  World.checkTables s &&
  checkTypedFn s "UInt8::to_field" [("byte", .field)] (.var "byte") &&
  checkTypedFn s "UInt8::from_fields" [("a", .field), ("b", .field)]
    (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
      (.tuple [.var "a", .var "b"])) &&
  checkGoldilocksEmulatedFunctions s

theorem goldilocksEmulatedWorld_of_functions {s : Generic.Source (ZMod p)}
    (hu8 : GoldilocksU8Contracts s.world)
    (h : checkGoldilocksEmulatedFunctions s = true) :
    GoldilocksEmulatedWorld s.world := by
  simp only [checkGoldilocksEmulatedFunctions, Bool.and_eq_true, and_assoc] at h
  obtain ⟨hMod, hiz, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have hConstMod : s.world.constant "Goldilocks::MODULUS" .field = .ok (.literal (glModulus : ZMod p)) := by
    cases hc : elaborateConst s.program "Goldilocks::MODULUS" .field with
    | error _ => rw [hc] at hMod; simp at hMod
    | ok pat =>
      rw [hc] at hMod
      simp only [beq_iff_eq] at hMod
      simp [Generic.Source.world, sourceWorld, hc, hMod, Except.mapError]
  exact {
    u8 := hu8
    fieldsIsZero := fieldsIsZeroSpec_of_check hiz
    const_modulus := hConstMod
    checked_bytes := worldHasTypedFn_of_check s "Goldilocks::checked_bytes" [("raw", .array .field 8)] emulCheckedBytesBody (by decide) h1
    pack_bytes := worldHasTypedFn_of_check s "Goldilocks::pack_bytes" [("x", .array .field 8)] emulPackBytesBody (by decide) h2
    gl_lt_p := worldHasTypedFn_of_check s "Goldilocks::gl_lt_p" [("x", .array .field 8)] emulGlLtPBody (by decide) h3
    gl_to_bytes := worldHasTypedFn_of_check s "Goldilocks::gl_to_bytes" [("value", .field)] emulGlToBytesBody (by decide) h4
    gl_add := worldHasTypedFn_of_check s "Goldilocks::gl_add" [("a", .field), ("b", .field)] emulGlAddBody (by decide) h5
    gl_sub := worldHasTypedFn_of_check s "Goldilocks::gl_sub" [("a", .field), ("b", .field)] emulGlSubBody (by decide) h6
    gl_neg := worldHasTypedFn_of_check s "Goldilocks::gl_neg" [("a", .field)] emulGlNegBody (by decide) h7
    gl_mul := worldHasTypedFn_of_check s "Goldilocks::gl_mul" [("a", .field), ("b", .field)] emulGlMulBody (by decide) h8
    gl_is_zero := worldHasTypedFn_of_check s "Goldilocks::gl_is_zero" [("a", .field)] emulGlIsZeroBody (by decide) h9
    gl_eq := worldHasTypedFn_of_check s "Goldilocks::gl_eq" [("a", .field), ("b", .field)] emulGlEqBody (by decide) h10
    gl_inverse := worldHasTypedFn_of_check s "Goldilocks::gl_inverse" [("a", .field)] emulGlInverseBody (by decide) h11
    eg_add := worldHasTypedFn_of_check s "Goldilocks::eg_add" [("a", .array .field 3), ("b", .array .field 3)] egAddBody (by decide) h12
    eg_sub := worldHasTypedFn_of_check s "Goldilocks::eg_sub" [("a", .array .field 3), ("b", .array .field 3)] egSubBody (by decide) h13
    eg_mul := worldHasTypedFn_of_check s "Goldilocks::eg_mul" [("a", .array .field 3), ("b", .array .field 3)] egMulBody (by decide) h14
    eg_inverse := worldHasTypedFn_of_check s "Goldilocks::eg_inverse" [("a", .array .field 3)] (egInverseBody "inverse") (by decide) h15
  }

theorem goldilocksEmulatedWorld_of_check {s : Generic.Source (ZMod p)}
    (h : checkGoldilocksEmulatedWorld s = true) :
    GoldilocksEmulatedWorld s.world := by
  simp only [checkGoldilocksEmulatedWorld, Bool.and_eq_true, and_assoc] at h
  obtain ⟨htables, htf, hff, hfns⟩ := h
  have hmaps := Gadgets.u8MapSpec_of_source s (World.u8TablesMatch_of_check htables)
  have hToF : WorldHasFn s.world "UInt8::to_field" ["byte"] (.var "byte") :=
    (worldHasTypedFn_of_check s "UInt8::to_field" [("byte", .field)] (.var "byte")
      (coreParams := [("byte", .field)]) (by decide) htf).toWorldHasFn
  have hFromF : WorldHasFn s.world "UInt8::from_fields" ["a", "b"]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"])) :=
    (worldHasTypedFn_of_check s "UInt8::from_fields" [("a", .field), ("b", .field)]
      (.letValue .wildcard (.call "UInt8::range_pair" (some []) [.var "a", .var "b"])
        (.tuple [.var "a", .var "b"]))
      (coreParams := [("a", .field), ("b", .field)]) (by decide) hff).toWorldHasFn
  have hu8 : GoldilocksU8Contracts s.world :=
    goldilocksU8Contracts_of_u8 hmaps hToF hFromF
  exact goldilocksEmulatedWorld_of_functions hu8 hfns

/-! #### Operational Proofs for Emulated Goldilocks Helpers & All 7 Base Ops -/

private theorem evalExpr_idx8_var_inv {world : World (ZMod p)} {locals : Environment (ZMod p) Nat}
    {nm : String} {i : Nat} {v r : SourceValue (ZMod p)}
    {h h' : Heap (ZMod p)}
    (hlook : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals (.index (.var nm) i) h r h') :
    projectValue v i = .ok r ∧ h' = h :=
  evalExpr_idx_var_inv hlook ev

/-- `Goldilocks::checked_bytes` forces all 8 output elements to be valid bytes `< 256`. -/
theorem eval_emulated_checked_bytes {world : World (ZMod p)}
    (w : GoldilocksEmulatedWorld world) {raw r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::checked_bytes" [raw] h r h') :
    h' = h ∧ ∃ b0 b1 b2 b3 b4 b5 b6 b7 : Nat,
      b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
      b4 < 256 ∧ b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧
      r = .tuple [.field (b0 : ZMod p), .field (b1 : ZMod p), .field (b2 : ZMod p),
                  .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
                  .field (b6 : ZMod p), .field (b7 : ZMod p)] := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.checked_bytes rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩ := value_array8_of_type hty
  -- Pair (0, 1)
  obtain ⟨vb0, vb1, _, ec01, body1⟩ := evalExpr_let_tuple2_inv body
  obtain ⟨_, _, _, _, e0, e1, hc01⟩ := evalExpr_call2_inv ec01
  obtain ⟨hp0, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e0
  obtain ⟨hp1, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e1
  injection hp0 with hp0; subst hp0; injection hp1 with hp1; subst hp1
  obtain ⟨ht01, rfl, b0, b1, hb0, hb1, hx0, hx1⟩ := w.u8.u8_from_fields _ _ _ _ _ hc01
  have hfx0 := Value.field.inj hx0; have hfx1 := Value.field.inj hx1; subst hfx0 hfx1
  injection ht01 with hcons01; injection hcons01 with hEq0 hcons01'; injection hcons01' with hEq1 _
  subst hEq0 hEq1
  -- Pair (2, 3)
  obtain ⟨vb2, vb3, _, ec23, body2⟩ := evalExpr_let_tuple2_inv body1
  obtain ⟨_, _, _, _, e2, e3, hc23⟩ := evalExpr_call2_inv ec23
  obtain ⟨hp2, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e2
  obtain ⟨hp3, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e3
  injection hp2 with hp2; subst hp2; injection hp3 with hp3; subst hp3
  obtain ⟨ht23, rfl, b2, b3, hb2, hb3, hx2, hx3⟩ := w.u8.u8_from_fields _ _ _ _ _ hc23
  have hfx2 := Value.field.inj hx2; have hfx3 := Value.field.inj hx3; subst hfx2 hfx3
  injection ht23 with hcons23; injection hcons23 with hEq2 hcons23'; injection hcons23' with hEq3 _
  subst hEq2 hEq3
  -- Pair (4, 5)
  obtain ⟨vb4, vb5, _, ec45, body3⟩ := evalExpr_let_tuple2_inv body2
  obtain ⟨_, _, _, _, e4, e5, hc45⟩ := evalExpr_call2_inv ec45
  obtain ⟨hp4, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e4
  obtain ⟨hp5, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e5
  injection hp4 with hp4; subst hp4; injection hp5 with hp5; subst hp5
  obtain ⟨ht45, rfl, b4, b5, hb4, hb5, hx4, hx5⟩ := w.u8.u8_from_fields _ _ _ _ _ hc45
  have hfx4 := Value.field.inj hx4; have hfx5 := Value.field.inj hx5; subst hfx4 hfx5
  injection ht45 with hcons45; injection hcons45 with hEq4 hcons45'; injection hcons45' with hEq5 _
  subst hEq4 hEq5
  -- Pair (6, 7)
  obtain ⟨vb6, vb7, _, ec67, body4⟩ := evalExpr_let_tuple2_inv body3
  obtain ⟨_, _, _, _, e6, e7, hc67⟩ := evalExpr_call2_inv ec67
  obtain ⟨hp6, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e6
  obtain ⟨hp7, rfl⟩ := evalExpr_idx8_var_inv (by simp; rfl) e7
  injection hp6 with hp6; subst hp6; injection hp7 with hp7; subst hp7
  obtain ⟨ht67, rfl, b6, b7, hb6, hb7, hx6, hx7⟩ := w.u8.u8_from_fields _ _ _ _ _ hc67
  have hfx6 := Value.field.inj hx6; have hfx7 := Value.field.inj hx7; subst hfx6 hfx7
  injection ht67 with hcons67; injection hcons67 with hEq6 hcons67'; injection hcons67' with hEq7 _
  subst hEq6 hEq7
  -- Output array [b0..b7]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ev0, ev1, ev2, ev3, ev4, ev5, ev6, ev7, rfl⟩ := evalExpr_array8_inv body4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ev7
  exact ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, rfl⟩

private theorem eval_u8_to_field_idx {world : World (ZMod p)}
    (w : GoldilocksEmulatedWorld world) {locals : Environment (ZMod p) Nat}
    {v0 : SourceValue (ZMod p)} {i : Nat} {v r : SourceValue (ZMod p)}
    {h h' : Heap (ZMod p)}
    (hlook : locals.find? (·.1 == "x") = some ("x", v0))
    (hproj : projectValue v0 i = .ok v)
    (ev : EvalExpr world [] locals (.call "UInt8::to_field" (some []) [.index (.var "x") i]) h r h') :
    r = v ∧ h' = h := by
  obtain ⟨_, _, eidx, hc⟩ := evalExpr_call1_inv ev
  obtain ⟨hp, rfl⟩ := evalExpr_idx8_var_inv hlook eidx
  rw [hproj, Except.ok.injEq] at hp; subst hp
  exact w.u8.u8_to_field _ _ _ _ hc

/-- `Goldilocks::pack_bytes` on 8 byte fields produces `((packBytes8 b0..b7 : Nat) : ZMod p)`. -/
theorem eval_emulated_pack_bytes {world : World (ZMod p)}
    (w : GoldilocksEmulatedWorld world) {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    {r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::pack_bytes"
      [.tuple [.field (b0 : ZMod p), .field (b1 : ZMod p), .field (b2 : ZMod p),
               .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
               .field (b6 : ZMod p), .field (b7 : ZMod p)]] h r h') :
    r = .field ((packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 : Nat) : ZMod p) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.pack_bytes rfl ev
  obtain ⟨_, _, _, e6, e7, ha7⟩ := evalExpr_binary_inv body
  obtain ⟨_, _, _, e5, e6m, ha6⟩ := evalExpr_binary_inv e6
  obtain ⟨_, _, _, e4, e5m, ha5⟩ := evalExpr_binary_inv e5
  obtain ⟨_, _, _, e3, e4m, ha4⟩ := evalExpr_binary_inv e4
  obtain ⟨_, _, _, e2, e3m, ha3⟩ := evalExpr_binary_inv e3
  obtain ⟨_, _, _, e1, e2m, ha2⟩ := evalExpr_binary_inv e2
  obtain ⟨_, _, _, e0, e1m, ha1⟩ := evalExpr_binary_inv e1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl e0
  obtain ⟨_, _, _, l1, t1, hm1⟩ := evalExpr_binary_inv e1m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t1
  simp only [evalBinOp, Except.ok.injEq] at hm1; subst hm1; simp only [evalBinOp, Except.ok.injEq] at ha1; subst ha1
  obtain ⟨_, _, _, l2, t2, hm2⟩ := evalExpr_binary_inv e2m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t2
  simp only [evalBinOp, Except.ok.injEq] at hm2; subst hm2; simp only [evalBinOp, Except.ok.injEq] at ha2; subst ha2
  obtain ⟨_, _, _, l3, t3, hm3⟩ := evalExpr_binary_inv e3m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l3
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t3
  simp only [evalBinOp, Except.ok.injEq] at hm3; subst hm3; simp only [evalBinOp, Except.ok.injEq] at ha3; subst ha3
  obtain ⟨_, _, _, l4, t4, hm4⟩ := evalExpr_binary_inv e4m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t4
  simp only [evalBinOp, Except.ok.injEq] at hm4; subst hm4; simp only [evalBinOp, Except.ok.injEq] at ha4; subst ha4
  obtain ⟨_, _, _, l5, t5, hm5⟩ := evalExpr_binary_inv e5m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t5
  simp only [evalBinOp, Except.ok.injEq] at hm5; subst hm5; simp only [evalBinOp, Except.ok.injEq] at ha5; subst ha5
  obtain ⟨_, _, _, l6, t6, hm6⟩ := evalExpr_binary_inv e6m
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t6
  simp only [evalBinOp, Except.ok.injEq] at hm6; subst hm6; simp only [evalBinOp, Except.ok.injEq] at ha6; subst ha6
  obtain ⟨_, _, _, l7, t7, hm7⟩ := evalExpr_binary_inv e7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv l7
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl t7
  simp only [evalBinOp, Except.ok.injEq] at hm7; subst hm7; simp only [evalBinOp, Except.ok.injEq] at ha7; subst ha7
  refine ⟨?_, rfl⟩
  unfold packBytes8
  push_cast
  rfl

/-- `Goldilocks::gl_lt_p` returning `.field 1` on 8 valid bytes `< 256` guarantees
`packBytes8 b0..b7 < glModulus` whenever `1020 < p`. -/
theorem eval_emulated_gl_lt_p {world : World (ZMod p)}
    (w : GoldilocksEmulatedWorld world) (hp : 1020 < p)
    {b0 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256) (h7 : b7 < 256)
    {r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::gl_lt_p"
      [.tuple [.field (b0 : ZMod p), .field (b1 : ZMod p), .field (b2 : ZMod p),
               .field (b3 : ZMod p), .field (b4 : ZMod p), .field (b5 : ZMod p),
               .field (b6 : ZMod p), .field (b7 : ZMod p)]] h r h') :
    h' = h ∧ (r = .field 1 → packBytes8 b0 b1 b2 b3 b4 b5 b6 b7 < glModulus) := by
  obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.gl_lt_p rfl ev
  -- hi_max
  obtain ⟨vhi, _, ehi, body1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, ehisub, hchi⟩ := evalExpr_call1_inv ehi
  obtain ⟨_, _, _, ehisum, el1020, hsub⟩ := evalExpr_binary_inv ehisub
  obtain ⟨_, _, _, ehi6, et7, ha7⟩ := evalExpr_binary_inv ehisum
  obtain ⟨_, _, _, ehi5, et6, ha6⟩ := evalExpr_binary_inv ehi6
  obtain ⟨_, _, _, et4, et5, ha5⟩ := evalExpr_binary_inv ehi5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et5
  simp only [evalBinOp, Except.ok.injEq] at ha5; subst ha5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et6
  simp only [evalBinOp, Except.ok.injEq] at ha6; subst ha6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et7
  simp only [evalBinOp, Except.ok.injEq] at ha7; subst ha7
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1020
  simp only [evalBinOp, Except.ok.injEq] at hsub; subst hsub
  obtain ⟨xhi, hxhi, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hchi
  have hxhi' : (b4 : ZMod p) + b5 + b6 + b7 - 1020 = xhi := Value.field.inj hxhi
  subst hxhi'
  -- lo_zero
  obtain ⟨vlo, _, elo, body2⟩ := evalExpr_let_bind_inv body1
  obtain ⟨_, _, elosum, hclo⟩ := evalExpr_call1_inv elo
  obtain ⟨_, _, _, elo2, et3, hb3⟩ := evalExpr_binary_inv elosum
  obtain ⟨_, _, _, elo1, et2, hb2⟩ := evalExpr_binary_inv elo2
  obtain ⟨_, _, _, et0, et1, hb1⟩ := evalExpr_binary_inv elo1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et0
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et1
  simp only [evalBinOp, Except.ok.injEq] at hb1; subst hb1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et2
  simp only [evalBinOp, Except.ok.injEq] at hb2; subst hb2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field_idx w (by simp; rfl) rfl et3
  simp only [evalBinOp, Except.ok.injEq] at hb3; subst hb3
  obtain ⟨xlo, hxlo, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hclo
  have hxlo' : (b0 : ZMod p) + b1 + b2 + b3 = xlo := Value.field.inj hxlo
  subst hxlo'
  -- 1 - hi_max * (1 - lo_zero)
  obtain ⟨_, _, _, el1, emul, hfin⟩ := evalExpr_binary_inv body2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
  obtain ⟨_, _, _, ehiV, e1lo, hmul⟩ := evalExpr_binary_inv emul
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ehiV
  obtain ⟨_, _, _, el1', eloV, h1lo⟩ := evalExpr_binary_inv e1lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eloV
  simp only [evalBinOp, Except.ok.injEq] at h1lo; subst h1lo
  simp only [evalBinOp, Except.ok.injEq] at hmul; subst hmul
  simp only [evalBinOp, Except.ok.injEq] at hfin; subst hfin
  refine ⟨rfl, fun hr1 => ?_⟩
  have hEq : (1 : ZMod p) -
      (if (b4 : ZMod p) + b5 + b6 + b7 - 1020 = 0 then 1 else 0) *
        (1 - (if (b0 : ZMod p) + b1 + b2 + b3 = 0 then 1 else 0)) = 1 :=
    Value.field.inj hr1
  exact (gl_lt_p_eq_one_iff hp h0 h1 h2 h3 h4 h5 h6 h7).mp hEq

/-- `Goldilocks::gl_to_bytes` is a canonical Goldilocks range check: any derivation forces
`v = .field (n : ZMod p)` for some `n < glModulus`, leaving the heap unchanged. -/
theorem eval_emulated_gl_to_bytes {world : World (ZMod p)}
    (w : GoldilocksEmulatedWorld world) (hb : EmulatedGLBounds p)
    {v r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::gl_to_bytes" [v] h r h') :
    h' = h ∧ ∃ n : Nat, n < glModulus ∧ v = .field (n : ZMod p) := by
  obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_to_bytes rfl ev
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
  obtain ⟨x, rfl⟩ := value_field_of_type hty
  obtain ⟨vbytes, _, ecb, body1⟩ := evalExpr_let_bind_inv body
  obtain ⟨_, _, ehint, hccb⟩ := evalExpr_call1_inv ecb
  obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek
  obtain ⟨rfl, b0, b1, b2, b3, b4, b5, b6, b7, h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
    eval_emulated_checked_bytes w hccb
  -- assert_eq!(pack_bytes(bytes), value)
  obtain ⟨_, _, eass1, body2⟩ := evalExpr_let_wildcard_inv body1
  obtain ⟨_, _, _, epb, evalV, heq1, _⟩ := evalExpr_assertEq_inv eass1
  obtain ⟨_, _, ebv1, hcpb⟩ := evalExpr_call1_inv epb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv1
  obtain ⟨rfl, rfl⟩ := eval_emulated_pack_bytes w hcpb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) evalV
  -- assert_eq!(gl_lt_p(bytes), 1)
  obtain ⟨_, _, eass2, body3⟩ := evalExpr_let_wildcard_inv body2
  obtain ⟨_, _, _, eltp, el1, heq2, _⟩ := evalExpr_assertEq_inv eass2
  obtain ⟨_, _, ebv2, hcltp⟩ := evalExpr_call1_inv eltp
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv2
  obtain ⟨rfl, hlt⟩ := eval_emulated_gl_lt_p w hb.lit1020_lt h0 h1 h2 h3 h4 h5 h6 h7 hcltp
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body3
  exact ⟨rfl, packBytes8 b0 b1 b2 b3 b4 b5 b6 b7, hlt heq2, heq1.symm⟩

private theorem eval_emulated_gl_mul_raw {world : World (ZMod p)}
    (hb : EmulatedGLBounds p) (w : GoldilocksEmulatedWorld world)
    {va vb r : SourceValue (ZMod p)} {h h' : Heap (ZMod p)}
    (ev : EvalFn world "Goldilocks::gl_mul" [va, vb] h r h') :
    h' = h ∧ ∃ na nb nr : Nat,
      na < glModulus ∧ nb < glModulus ∧ nr < glModulus ∧
      va = .field (na : ZMod p) ∧ vb = .field (nb : ZMod p) ∧
      r = .field (nr : ZMod p) ∧ (nr : GLF) = (na : GLF) * (nb : GLF) := by
  obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.gl_mul rfl ev
  obtain ⟨_, _, ea, body1⟩ := evalExpr_let_wildcard_inv body
  obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
  obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hca
  obtain ⟨_, _, eb, body2⟩ := evalExpr_let_wildcard_inv body1
  obtain ⟨_, _, ebv, hcb⟩ := evalExpr_call1_inv eb
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv
  obtain ⟨rfl, nb, hnb, rfl⟩ := eval_emulated_gl_to_bytes w hb hcb
  obtain ⟨vres, vrawq, _, ehint, body3⟩ := evalExpr_let_tuple2_inv body2
  obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
  obtain ⟨_, _, _, eka, ekb, _⟩ := evalExpr_tuple2_inv ek
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eka
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ekb
  obtain ⟨vq, _, epq, body4⟩ := evalExpr_let_bind_inv body3
  obtain ⟨_, _, ecbq, hcpbq⟩ := evalExpr_call1_inv epq
  obtain ⟨_, _, erq, hccbq⟩ := evalExpr_call1_inv ecbq
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erq
  obtain ⟨rfl, q0, q1, q2, q3, q4, q5, q6, q7, hq0, hq1, hq2, hq3, hq4, hq5, hq6, hq7, rfl⟩ :=
    eval_emulated_checked_bytes w hccbq
  obtain ⟨rfl, rfl⟩ := eval_emulated_pack_bytes w hcpbq
  have hqLt : packBytes8 q0 q1 q2 q3 q4 q5 q6 q7 < 2 ^ 64 :=
    packBytes8_lt hq0 hq1 hq2 hq3 hq4 hq5 hq6 hq7
  obtain ⟨_, _, er, body5⟩ := evalExpr_let_wildcard_inv body4
  obtain ⟨_, _, erv, hcr⟩ := evalExpr_call1_inv er
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erv
  obtain ⟨rfl, nr, hnr, rfl⟩ := eval_emulated_gl_to_bytes w hb hcr
  obtain ⟨_, _, eass, body6⟩ := evalExpr_let_wildcard_inv body5
  obtain ⟨_, _, _, elhs, erhs, hrelEq, _⟩ := evalExpr_assertEq_inv eass
  obtain ⟨_, _, _, ela, elb, hlhs⟩ := evalExpr_binary_inv elhs
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ela
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elb
  simp only [evalBinOp, Except.ok.injEq] at hlhs; subst hlhs
  obtain ⟨_, _, _, eqm, erRes, hrhs⟩ := evalExpr_binary_inv erhs
  obtain ⟨_, _, _, eqv, emod, hqm⟩ := evalExpr_binary_inv eqm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eqv
  obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv w.const_modulus emod
  simp only [evalBinOp, Except.ok.injEq] at hqm; subst hqm
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erRes
  simp only [evalBinOp, Except.ok.injEq] at hrhs; subst hrhs
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body6
  exact ⟨rfl, na, nb, nr, hna, hnb, hnr, rfl, rfl, rfl,
    emulated_gl_mul_sound hb hna hnb hqLt hnr (Value.field.inj hrelEq)⟩

private theorem gl_cast_eq_glVal {n : Nat} (hn : n < glModulus) :
    (Value.field (n : ZMod p) : SourceValue (ZMod p)) = glVal (ZMod p) (n : GLF) := by
  simp [glVal, ZMod.val_natCast_of_lt hn]

/-- Soundness of emulated `GoldilocksBaseContracts` from `GoldilocksEmulatedWorld`
under `EmulatedGLBounds p` (covers both `BN254 Fr` and `BLS12-381 Fr`). -/
theorem goldilocksBaseContracts_of_emulated {world : World (ZMod p)}
    (hb : EmulatedGLBounds p) (w : GoldilocksEmulatedWorld world) :
    GoldilocksBaseContracts world where
  gl_add := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_add rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨_, _, ea, body1⟩ := evalExpr_let_wildcard_inv body
    obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hca
    obtain ⟨_, _, eb, body2⟩ := evalExpr_let_wildcard_inv body1
    obtain ⟨_, _, ebv, hcb⟩ := evalExpr_call1_inv eb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv
    obtain ⟨rfl, nb, hnb, rfl⟩ := eval_emulated_gl_to_bytes w hb hcb
    obtain ⟨vres, vcarry, _, ehint, body3⟩ := evalExpr_let_tuple2_inv body2
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨_, _, _, eka, ekb, _⟩ := evalExpr_tuple2_inv ek
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eka
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ekb
    obtain ⟨_, _, er, body4⟩ := evalExpr_let_wildcard_inv body3
    obtain ⟨_, _, erv, hcr⟩ := evalExpr_call1_inv er
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erv
    obtain ⟨rfl, nr, hnr, rfl⟩ := eval_emulated_gl_to_bytes w hb hcr
    obtain ⟨_, _, eass1, body5⟩ := evalExpr_let_wildcard_inv body4
    obtain ⟨_, _, _, ecmul, ez0, hboolEq, _⟩ := evalExpr_assertEq_inv eass1
    obtain ⟨vc1, _, _, ec1, ecsub, hcmul⟩ := evalExpr_binary_inv ecmul
    obtain ⟨hvc1, rfl⟩ := evalExpr_var_eq (by simp; rfl) ec1
    rw [hvc1] at hcmul
    obtain ⟨vc2, _, _, ec2, el1, hcsub⟩ := evalExpr_binary_inv ecsub
    obtain ⟨hvc2, rfl⟩ := evalExpr_var_eq (by simp; rfl) ec2
    rw [hvc2] at hcsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
    cases vcarry with
    | field carry =>
      simp only [evalBinOp, Except.ok.injEq] at hcsub; subst hcsub; simp only [evalBinOp, Except.ok.injEq] at hcmul; subst hcmul
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ez0
      have hbool : carry * (carry - 1) = 0 := Value.field.inj hboolEq
      obtain ⟨_, _, eass2, body6⟩ := evalExpr_let_wildcard_inv body5
      obtain ⟨_, _, _, elhs, erhs, hrelEq, _⟩ := evalExpr_assertEq_inv eass2
      obtain ⟨_, _, _, ela, elb, hlhs⟩ := evalExpr_binary_inv elhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ela
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elb
      simp only [evalBinOp, Except.ok.injEq] at hlhs; subst hlhs
      obtain ⟨_, _, _, erres, ercmod, hrhs⟩ := evalExpr_binary_inv erhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erres
      obtain ⟨_, _, _, erc, emod, hcm⟩ := evalExpr_binary_inv ercmod
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erc
      obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv w.const_modulus emod
      simp only [evalBinOp, Except.ok.injEq] at hcm; subst hcm; simp only [evalBinOp, Except.ok.injEq] at hrhs; subst hrhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body6
      have hgl := emulated_gl_add_sound hb hna hnb hnr hbool (Value.field.inj hrelEq)
      exact ⟨(na : GLF), (nb : GLF), gl_cast_eq_glVal hna, gl_cast_eq_glVal hnb,
        by rw [gl_cast_eq_glVal hnr, hgl], rfl⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hcsub
  gl_sub := fun {va vb r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_sub rfl ev
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hty
    obtain ⟨_, _, ea, body1⟩ := evalExpr_let_wildcard_inv body
    obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hca
    obtain ⟨_, _, eb, body2⟩ := evalExpr_let_wildcard_inv body1
    obtain ⟨_, _, ebv, hcb⟩ := evalExpr_call1_inv eb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv
    obtain ⟨rfl, nb, hnb, rfl⟩ := eval_emulated_gl_to_bytes w hb hcb
    obtain ⟨vres, vborr, _, ehint, body3⟩ := evalExpr_let_tuple2_inv body2
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨_, _, _, eka, ekb, _⟩ := evalExpr_tuple2_inv ek
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eka
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ekb
    obtain ⟨_, _, er, body4⟩ := evalExpr_let_wildcard_inv body3
    obtain ⟨_, _, erv, hcr⟩ := evalExpr_call1_inv er
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erv
    obtain ⟨rfl, nr, hnr, rfl⟩ := eval_emulated_gl_to_bytes w hb hcr
    obtain ⟨_, _, eass1, body5⟩ := evalExpr_let_wildcard_inv body4
    obtain ⟨_, _, _, ebmul, ez0, hboolEq, _⟩ := evalExpr_assertEq_inv eass1
    obtain ⟨vb1, _, _, eb1, ebsub, hbmul⟩ := evalExpr_binary_inv ebmul
    obtain ⟨hvb1, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb1
    rw [hvb1] at hbmul
    obtain ⟨vb2, _, _, eb2, el1, hbsub⟩ := evalExpr_binary_inv ebsub
    obtain ⟨hvb2, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb2
    rw [hvb2] at hbsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
    cases vborr with
    | field borrow =>
      simp only [evalBinOp, Except.ok.injEq] at hbsub; subst hbsub; simp only [evalBinOp, Except.ok.injEq] at hbmul; subst hbmul
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ez0
      have hbool : borrow * (borrow - 1) = 0 := Value.field.inj hboolEq
      obtain ⟨_, _, eass2, body6⟩ := evalExpr_let_wildcard_inv body5
      obtain ⟨_, _, _, elhs, erhs, hrelEq, _⟩ := evalExpr_assertEq_inv eass2
      obtain ⟨_, _, _, ela, elbm, hlhs⟩ := evalExpr_binary_inv elhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ela
      obtain ⟨_, _, _, elb1, emod, hbm⟩ := evalExpr_binary_inv elbm
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elb1
      obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv w.const_modulus emod
      simp only [evalBinOp, Except.ok.injEq] at hbm; subst hbm; simp only [evalBinOp, Except.ok.injEq] at hlhs; subst hlhs
      obtain ⟨_, _, _, erB, erRes, hrhs⟩ := evalExpr_binary_inv erhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erRes
      simp only [evalBinOp, Except.ok.injEq] at hrhs; subst hrhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body6
      have hgl := emulated_gl_sub_sound hb hna hnb hnr hbool (Value.field.inj hrelEq)
      exact ⟨(na : GLF), (nb : GLF), gl_cast_eq_glVal hna, gl_cast_eq_glVal hnb,
        by rw [gl_cast_eq_glVal hnr, hgl], rfl⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hbsub
  gl_mul := fun {va vb r h h'} ev => by
    obtain ⟨rfl, na, nb, nr, hna, hnb, hnr, rfl, rfl, rfl, hgl⟩ :=
      eval_emulated_gl_mul_raw hb w ev
    exact ⟨(na : GLF), (nb : GLF), gl_cast_eq_glVal hna, gl_cast_eq_glVal hnb,
      by rw [gl_cast_eq_glVal hnr, hgl], rfl⟩
  gl_neg := fun {va r h h'} ev => by
    obtain ⟨hty, body⟩ := evalFn_noControl_typed_inv w.gl_neg rfl ev
    obtain ⟨_, _, _, _, e0, ea, hcsub⟩ := evalExpr_call2_inv body
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv e0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ea
    -- Reuse `gl_sub` directly on `[.field 0, va]`
    obtain ⟨hty', body'⟩ := evalFn_noControl_typed_inv w.gl_sub rfl hcsub
    obtain ⟨_, _, ea', body1⟩ := evalExpr_let_wildcard_inv body'
    obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea'
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, n0, hn0, h0Eq⟩ := eval_emulated_gl_to_bytes w hb hca
    have hn0z : n0 = 0 := by
      have hv := congrArg ZMod.val (Value.field.inj h0Eq)
      rw [ZMod.val_zero, ZMod.val_natCast_of_lt (lt_trans hn0 hb.glModulus_lt)] at hv
      exact hv.symm
    subst hn0z
    obtain ⟨_, _, eb, body2⟩ := evalExpr_let_wildcard_inv body1
    obtain ⟨_, _, ebv, hcb⟩ := evalExpr_call1_inv eb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv
    obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hcb
    obtain ⟨vres, vborr, _, ehint, body3⟩ := evalExpr_let_tuple2_inv body2
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨_, _, _, eka, ekb, _⟩ := evalExpr_tuple2_inv ek
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eka
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ekb
    obtain ⟨_, _, er, body4⟩ := evalExpr_let_wildcard_inv body3
    obtain ⟨_, _, erv, hcr⟩ := evalExpr_call1_inv er
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erv
    obtain ⟨rfl, nr, hnr, rfl⟩ := eval_emulated_gl_to_bytes w hb hcr
    obtain ⟨_, _, eass1, body5⟩ := evalExpr_let_wildcard_inv body4
    obtain ⟨_, _, _, ebmul, ez0, hboolEq, _⟩ := evalExpr_assertEq_inv eass1
    obtain ⟨vb1, _, _, eb1, ebsub, hbmul⟩ := evalExpr_binary_inv ebmul
    obtain ⟨hvb1, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb1
    rw [hvb1] at hbmul
    obtain ⟨vb2, _, _, eb2, el1, hbsub⟩ := evalExpr_binary_inv ebsub
    obtain ⟨hvb2, rfl⟩ := evalExpr_var_eq (by simp; rfl) eb2
    rw [hvb2] at hbsub
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
    cases vborr with
    | field borrow =>
      simp only [evalBinOp, Except.ok.injEq] at hbsub; subst hbsub; simp only [evalBinOp, Except.ok.injEq] at hbmul; subst hbmul
      obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ez0
      have hbool : borrow * (borrow - 1) = 0 := Value.field.inj hboolEq
      obtain ⟨_, _, eass2, body6⟩ := evalExpr_let_wildcard_inv body5
      obtain ⟨_, _, _, elhs, erhs, hrelEq, _⟩ := evalExpr_assertEq_inv eass2
      obtain ⟨_, _, _, ela, elbm, hlhs⟩ := evalExpr_binary_inv elhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ela
      obtain ⟨_, _, _, elb1, emod, hbm⟩ := evalExpr_binary_inv elbm
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) elb1
      obtain ⟨rfl, rfl⟩ := evalExpr_global_literal_inv w.const_modulus emod
      simp only [evalBinOp, Except.ok.injEq] at hbm; subst hbm; simp only [evalBinOp, Except.ok.injEq] at hlhs; subst hlhs
      obtain ⟨_, _, _, erB, erRes, hrhs⟩ := evalExpr_binary_inv erhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erB
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) erRes
      simp only [evalBinOp, Except.ok.injEq] at hrhs; subst hrhs
      obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body6
      have hgl := emulated_gl_sub_sound hb glModulus_pos hna hnr hbool
        (by simpa using Value.field.inj hrelEq)
      simp only [Nat.cast_zero, zero_sub] at hgl
      exact ⟨(na : GLF), gl_cast_eq_glVal hna, by rw [gl_cast_eq_glVal hnr, hgl], rfl⟩
    | tuple _ | ptr _ _ | construct _ _ _ => simp [evalBinOp] at hbsub
  gl_inverse := fun {va r h h'} ev => by
    obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.gl_inverse rfl ev
    obtain ⟨vinv, _, ehint, body1⟩ := evalExpr_let_bind_inv body
    obtain ⟨_, ek⟩ := evalExpr_hint_inv ehint
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ek
    obtain ⟨vprod, _, emul, body2⟩ := evalExpr_let_bind_inv body1
    obtain ⟨_, _, _, _, eav, einvv, hcmul⟩ := evalExpr_call2_inv emul
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) einvv
    obtain ⟨rfl, na, ninv, nprod, hna, hninv, hnprod, rfl, rfl, rfl, hglMul⟩ :=
      eval_emulated_gl_mul_raw hb w hcmul
    -- zero = Fields::is_zero(a)
    obtain ⟨vzero, _, eiz, body3⟩ := evalExpr_let_bind_inv body2
    obtain ⟨_, _, eav2, hciz⟩ := evalExpr_call1_inv eiz
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav2
    obtain ⟨xa, hxa, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hciz
    have hxa' : (na : ZMod p) = xa := Value.field.inj hxa; subst hxa'
    -- assert_eq!(product, 1 - zero)
    obtain ⟨_, _, eass1, body4⟩ := evalExpr_let_wildcard_inv body3
    obtain ⟨_, _, _, epv, e1z, hrel1Eq, _⟩ := evalExpr_assertEq_inv eass1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) epv
    obtain ⟨_, _, _, el1, ezv1, h1z⟩ := evalExpr_binary_inv e1z
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ezv1
    simp only [evalBinOp, Except.ok.injEq] at h1z; subst h1z
    -- assert_eq!(zero * inverse, 0)
    obtain ⟨_, _, eass2, body5⟩ := evalExpr_let_wildcard_inv body4
    obtain ⟨_, _, _, ezinv, el0, hrel2Eq, _⟩ := evalExpr_assertEq_inv eass2
    obtain ⟨_, _, _, ezv2, einvv2, hzinv⟩ := evalExpr_binary_inv ezinv
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ezv2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) einvv2
    simp only [evalBinOp, Except.ok.injEq] at hzinv; subst hzinv
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv el0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) body5
    have hinvGL := emulated_gl_inv_sound hb hna hninv hnprod hglMul
      (Value.field.inj hrel1Eq) (Value.field.inj hrel2Eq)
    exact ⟨(na : GLF), gl_cast_eq_glVal hna, by rw [gl_cast_eq_glVal hninv, hinvGL], rfl⟩
  gl_is_zero := fun {va r h h'} ev => by
    obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.gl_is_zero rfl ev
    obtain ⟨_, _, ea, body1⟩ := evalExpr_let_wildcard_inv body
    obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hca
    obtain ⟨_, _, eav2, hciz⟩ := evalExpr_call1_inv body1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav2
    obtain ⟨xa, hxa, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hciz
    have hxa' : (na : ZMod p) = xa := Value.field.inj hxa; subst hxa'
    have hiff : ((na : ZMod p) = 0) ↔ ((na : GLF) = 0) := by
      have hpgl := hb.glModulus_lt
      constructor
      · intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (lt_trans hna hpgl), ZMod.val_zero] at hv
        subst hv; simp
      · intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt hna, ZMod.val_zero] at hv
        subst hv; simp
    exact ⟨(na : GLF), gl_cast_eq_glVal hna, by simp [hiff], rfl⟩
  gl_eq := fun {va vb r h h'} ev => by
    obtain ⟨_, body⟩ := evalFn_noControl_typed_inv w.gl_eq rfl ev
    obtain ⟨_, _, ea, body1⟩ := evalExpr_let_wildcard_inv body
    obtain ⟨_, _, eav, hca⟩ := evalExpr_call1_inv ea
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav
    obtain ⟨rfl, na, hna, rfl⟩ := eval_emulated_gl_to_bytes w hb hca
    obtain ⟨_, _, eb, body2⟩ := evalExpr_let_wildcard_inv body1
    obtain ⟨_, _, ebv, hcb⟩ := evalExpr_call1_inv eb
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv
    obtain ⟨rfl, nb, hnb, rfl⟩ := eval_emulated_gl_to_bytes w hb hcb
    obtain ⟨_, _, esub, hciz⟩ := evalExpr_call1_inv body2
    obtain ⟨_, _, _, eav2, ebv2, hop⟩ := evalExpr_binary_inv esub
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) eav2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by simp; rfl) ebv2
    simp only [evalBinOp, Except.ok.injEq] at hop; subst hop
    obtain ⟨xd, hxd, rfl, rfl⟩ := w.fieldsIsZero.1 _ _ _ _ hciz
    have hxd' : (na : ZMod p) - (nb : ZMod p) = xd := Value.field.inj hxd; subst hxd'
    have hiff : ((na : ZMod p) - (nb : ZMod p) = 0) ↔ ((na : GLF) = (nb : GLF)) := by
      rw [sub_eq_zero]
      have hpgl := hb.glModulus_lt
      constructor
      · intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (lt_trans hna hpgl),
            ZMod.val_natCast_of_lt (lt_trans hnb hpgl)] at hv
        subst hv; rfl
      · intro heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hna, ZMod.val_natCast_of_lt hnb] at hv
        subst hv; rfl
    exact ⟨(na : GLF), (nb : GLF), gl_cast_eq_glVal hna, gl_cast_eq_glVal hnb, by simp [hiff], rfl⟩

/-- **Certified emulated Goldilocks contracts**: from `EmulatedGLBounds p` and
`GoldilocksEmulatedWorld`, recover full `GoldilocksContracts` over `ZMod p`. -/
theorem GoldilocksContracts.ofEmulatedWorld {world : World (ZMod p)}
    (hb : EmulatedGLBounds p) (w : GoldilocksEmulatedWorld world) :
    GoldilocksContracts world :=
  GoldilocksContracts.ofBaseAndExt hb.glInjective
    (goldilocksBaseContracts_of_emulated hb w) (by decide)
    w.eg_add w.eg_sub w.eg_mul w.eg_inverse

/-- **Executable-check bridge for emulated Goldilocks** over any prime `ZMod p`
satisfying `EmulatedGLBounds p`. -/
theorem GoldilocksContracts.ofCheckEmulated (hb : EmulatedGLBounds p)
    {s : Generic.Source (ZMod p)} (h : checkGoldilocksEmulatedWorld s = true) :
    GoldilocksContracts s.world :=
  GoldilocksContracts.ofEmulatedWorld hb (goldilocksEmulatedWorld_of_check h)

/-- **Certified emulated Goldilocks contracts over BN254 `Fr`** (discharging
`EmulatedGLBounds` via `bn254_emulated_product_bound` / `bn254_emulated_reduction_bound`). -/
theorem GoldilocksContracts.ofCheckBN254
    {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkGoldilocksEmulatedWorld s = true) :
    GoldilocksContracts s.world :=
  GoldilocksContracts.ofCheckEmulated emulatedGLBounds_bn254 h

/-- **Certified emulated Goldilocks contracts over BLS12-381 `Fr`** (discharging
`EmulatedGLBounds` via `bls12381_emulated_product_bound` / `bls12381_emulated_reduction_bound`). -/
theorem GoldilocksContracts.ofCheckBLS12381
    {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkGoldilocksEmulatedWorld s = true) :
    GoldilocksContracts s.world :=
  GoldilocksContracts.ofCheckEmulated emulatedGLBounds_bls12381 h

end EmulatedGoldilocks

/-! ## Section 3: Per-Op `CompressionOp` Backward Soundness (`field`, `goldilocks`, `blake3`, `witness`) -/

section PerOpSoundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 3.1 Ambient Prime-Field Ops (`CompressionOp.field`, General `[Field F]` + `FieldLowerProof` Delegation) -/

private theorem evalExpr_vE_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (vE nm)) h r h') :
    locals.find? (·.1 == nm) = some (nm, r) ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
  exact evalExpr_var_inv ev

/-- Generic `[Field F] [DecidableEq F]` `EvalExpr` inversion for `fieldOpExpr op args`. -/
theorem evalExpr_fieldOpExpr_inv_field {world : World F} (hiz : FieldsIsZeroSpec world)
    {locals : Environment F Nat} {op : FieldOp} {args : List Expr} {e : Expr}
    (hop : fieldOpExpr op args = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (xs : List F) (res : F),
      EvalArgs world [] locals (args.map (qualifyExprF F)) h (xs.map .field) h' ∧
      op.eval xs = some res ∧
      r = .field res := by
  cases op <;> rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
    simp only [fieldOpExpr, Option.some.injEq, reduceCtorEq] at hop
  · -- add
    subst hop
    simp only [fieldAddE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨vx, vy, hm, evx, evy, hbin⟩ := evalExpr_binary_inv ev
    cases vx <;> cases vy <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
    subst hbin
    exact ⟨[_, _], _ + _, .cons evx (.cons evy .nil), rfl, rfl⟩
  · -- sub
    subst hop
    simp only [fieldSubE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨vx, vy, hm, evx, evy, hbin⟩ := evalExpr_binary_inv ev
    cases vx <;> cases vy <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
    subst hbin
    exact ⟨[_, _], _ - _, .cons evx (.cons evy .nil), rfl, rfl⟩
  · -- mul
    subst hop
    simp only [fieldMulE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨vx, vy, hm, evx, evy, hbin⟩ := evalExpr_binary_inv ev
    cases vx <;> cases vy <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
    subst hbin
    exact ⟨[_, _], _ * _, .cons evx (.cons evy .nil), rfl, rfl⟩
  · -- neg
    subst hop
    simp only [fieldNegE, litE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev
    obtain ⟨v0, vx, _, ev0, evx, hbin⟩ := evalExpr_binary_inv ev
    obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
    cases vx <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
    subst hbin
    exact ⟨[_], 0 - _, .cons evx .nil, rfl, by simp⟩
  · -- inv
    subst hop
    simp only [fieldInvE, fieldInvVarE, letE, matchE, fieldIsZeroE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, FieldLowerProof.qualifyName_fields_is_zero,
      Nat.cast_zero, Nat.cast_one] at ev
    obtain ⟨va, hm, eva, evb⟩ := evalExpr_let_bind_inv ev
    obtain ⟨viz, hm1, eviz, hbr⟩ := evalExpr_match_lit_wild_inv evb
    obtain ⟨vx, hm2, evv, hcal⟩ := evalExpr_call1_inv eviz
    obtain ⟨hlook, rfl⟩ := evalExpr_var_inv evv
    simp at hlook; subst hlook
    obtain ⟨x, rfl, rfl, rfl⟩ := hiz.1 _ hm2 viz hm1 hcal
    rcases hbr with ⟨h1, ev0⟩ | ⟨hne1, evdiv⟩
    · injection h1 with h1'
      by_cases hx : x = 0
      · subst hx
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
        exact ⟨[0], 0⁻¹, .cons eva .nil, rfl, by simp⟩
      · simp only [hx, ↓reduceIte] at h1'
        exact False.elim (zero_ne_one h1')
    · by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte] at hne1; exact False.elim (hne1 rfl)
      · obtain ⟨v1, vx2, _, ev1, evv2, hbin⟩ := evalExpr_binary_inv evdiv
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
        obtain ⟨hl2, rfl⟩ := evalExpr_var_inv evv2
        simp at hl2; subst hl2
        simp only [evalBinOp, hx, ↓reduceIte, Except.ok.injEq] at hbin
        subst hbin
        exact ⟨[x], x⁻¹, .cons eva .nil, rfl, by simp [one_div]⟩
  · -- div
    subst hop
    simp only [fieldDivE, fieldDivVarsE, matchE, fieldIsZeroE, fieldMulE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, FieldLowerProof.qualifyName_fields_is_zero,
      Nat.cast_zero, Nat.cast_one] at ev
    obtain ⟨va, vb, hm, evtup, evb⟩ := evalExpr_let_tuple2_inv ev
    obtain ⟨va', vb', hm1, eva, evb', htup⟩ := evalExpr_tuple2_inv evtup
    injection htup with hcons; injection hcons with h1 hcons2; injection hcons2 with h2 _
    subst h1; subst h2
    obtain ⟨viz, hm2, eviz, hbr⟩ := evalExpr_match_lit_wild_inv evb
    obtain ⟨vb2, hm3, evv, hcal⟩ := evalExpr_call1_inv eviz
    obtain ⟨hlb, rfl⟩ := evalExpr_var_inv evv
    simp at hlb; subst hlb
    obtain ⟨y, rfl, rfl, rfl⟩ := hiz.1 _ hm3 viz hm2 hcal
    rcases hbr with ⟨h1, ev0⟩ | ⟨hne1, evdiv⟩
    · injection h1 with h1'
      by_cases hy : y = 0
      · subst hy
        obtain ⟨v0, va2, _, evLit0, evva, hbin⟩ := evalExpr_binary_inv ev0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit0
        obtain ⟨hla, rfl⟩ := evalExpr_var_inv evva
        simp at hla; subst hla
        cases va <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
        subst hbin
        exact ⟨[_, 0], _ / 0, .cons eva (.cons evb' .nil), rfl, by simp⟩
      · simp only [hy, ↓reduceIte] at h1'
        exact False.elim (zero_ne_one h1')
    · by_cases hy : y = 0
      · subst hy; simp only [↓reduceIte] at hne1; exact False.elim (hne1 rfl)
      · obtain ⟨va2, vb3, _, evva, evvb, hbin⟩ := evalExpr_binary_inv evdiv
        obtain ⟨hla, rfl⟩ := evalExpr_var_inv evva
        obtain ⟨hlb2, rfl⟩ := evalExpr_var_inv evvb
        simp at hla hlb2; subst hla hlb2
        cases va <;> simp only [evalBinOp, hy, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hbin
        subst hbin
        exact ⟨[_, y], _ / y, .cons eva (.cons evb' .nil), rfl, rfl⟩
  · -- isZero
    subst hop
    simp only [fieldIsZeroE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, FieldLowerProof.qualifyName_fields_is_zero] at ev
    obtain ⟨vx, hm, evx, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨x, rfl, rfl, rfl⟩ := hiz.1 vx hm r h' hcal
    exact ⟨[x], if x = 0 then 1 else 0, .cons evx .nil, rfl, rfl⟩
  · -- eq
    subst hop
    simp only [fieldEqE, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      List.map, FieldLowerProof.qualifyName_fields_is_zero] at ev
    obtain ⟨vd, hm, evsub, hcal⟩ := evalExpr_call1_inv ev
    obtain ⟨d, rfl, rfl, rfl⟩ := hiz.1 vd hm r h' hcal
    obtain ⟨vx, vy, hm1, evx, evy, hbin⟩ := evalExpr_binary_inv evsub
    cases vx <;> cases vy <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
    rename_i x y
    have hd : x - y = d := Value.field.inj hbin
    subst hd
    have hiff : (x - y = 0) ↔ x = y := sub_eq_zero
    exact ⟨[x, y], if x = y then 1 else 0, .cons evx (.cons evy .nil), rfl, by simp [hiff]⟩

/-- Generic `[Field F] [DecidableEq F]` `EvalExpr` inversion for `fieldOpBody`. -/
theorem evalExpr_fieldOpBody_inv_field {world : World F} (hiz : FieldsIsZeroSpec world)
    {op : FieldOp} {dropFirst : Bool} {pNames : List String} {args : List (SourceValue F)}
    {body : Expr} (hnd : pNames.Nodup) (hlen : args.length = pNames.length)
    (hbody : fieldOpBody op (if dropFirst then pNames.drop 1 else pNames) = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] (pNames.zip args) (qualifyExprF F body) h r h') :
    ∃ (xs : List F) (res : F),
      (if dropFirst then ∃ pVal, args = pVal :: xs.map .field else args = xs.map .field) ∧
      op.eval xs = some res ∧
      r = .field res ∧ h' = h := by
  have evalInvVar : ∀ {loc : Environment F Nat} {v : String} {hv : SourceValue F}
      {h0 h1 : Heap F} {r0 : SourceValue F},
      loc.find? (·.1 == v) = some (v, hv) →
      EvalExpr world [] loc (qualifyExprF F (fieldInvVarE v)) h0 r0 h1 →
      ∃ x : F, hv = .field x ∧ r0 = .field x⁻¹ ∧ h1 = h0 := by
    intro loc v hv h0 h1 r0 hlook evI
    simp only [fieldInvVarE, matchE, fieldIsZeroE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, FieldLowerProof.qualifyName_fields_is_zero,
      Nat.cast_zero, Nat.cast_one] at evI
    obtain ⟨viz, hm, eviz, hbr⟩ := evalExpr_match_lit_wild_inv evI
    obtain ⟨vx, hm1, evv, hcal⟩ := evalExpr_call1_inv eviz
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evv
    obtain ⟨x, rfl, rfl, rfl⟩ := hiz.1 _ hm1 viz hm hcal
    rcases hbr with ⟨h1e, ev0⟩ | ⟨hne1, evdiv⟩
    · injection h1e with h1'
      by_cases hx : x = 0
      · subst hx; obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev0
        exact ⟨0, rfl, by simp, rfl⟩
      · simp only [hx, ↓reduceIte] at h1'; exact False.elim (zero_ne_one h1')
    · by_cases hx : x = 0
      · subst hx; simp only [↓reduceIte] at hne1; exact False.elim (hne1 rfl)
      · obtain ⟨v1, vx2, _, ev1, evv2, hbin⟩ := evalExpr_binary_inv evdiv
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv ev1
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook evv2
        simp only [evalBinOp, hx, ↓reduceIte, Except.ok.injEq] at hbin
        subst hbin; exact ⟨x, rfl, by simp [one_div], rfl⟩
  have evalDivVars : ∀ {loc : Environment F Nat} {a b : String} {hva hvb : SourceValue F}
      {h0 h1 : Heap F} {r0 : SourceValue F},
      loc.find? (·.1 == a) = some (a, hva) →
      loc.find? (·.1 == b) = some (b, hvb) →
      EvalExpr world [] loc (qualifyExprF F (fieldDivVarsE a b)) h0 r0 h1 →
      ∃ x y : F, hva = .field x ∧ hvb = .field y ∧ r0 = .field (x / y) ∧ h1 = h0 := by
    intro loc a b hva hvb h0 h1 r0 hla hlb evD
    simp only [fieldDivVarsE, matchE, fieldIsZeroE, fieldMulE, callE, vE, litE,
      qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
      Aiur.Generic.Pattern.map, List.map, FieldLowerProof.qualifyName_fields_is_zero,
      Nat.cast_zero, Nat.cast_one] at evD
    obtain ⟨viz, hm, eviz, hbr⟩ := evalExpr_match_lit_wild_inv evD
    obtain ⟨vb, hm1, evb, hcal⟩ := evalExpr_call1_inv eviz
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evb
    obtain ⟨y, rfl, rfl, rfl⟩ := hiz.1 _ hm1 viz hm hcal
    rcases hbr with ⟨h1e, ev0⟩ | ⟨hne1, evdiv⟩
    · injection h1e with h1'
      by_cases hy : y = 0
      · subst hy
        obtain ⟨v0, va2, _, evLit0, eva, hbin⟩ := evalExpr_binary_inv ev0
        obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv evLit0
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla eva
        cases va2 <;> simp only [evalBinOp, Except.ok.injEq, reduceCtorEq] at hbin
        subst hbin; exact ⟨_, 0, rfl, rfl, by simp, rfl⟩
      · simp only [hy, ↓reduceIte] at h1'; exact False.elim (zero_ne_one h1')
    · by_cases hy : y = 0
      · subst hy; simp only [↓reduceIte] at hne1; exact False.elim (hne1 rfl)
      · obtain ⟨va2, vb2, _, eva, evb2, hbin⟩ := evalExpr_binary_inv evdiv
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hla eva
        obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlb evb2
        cases va2 <;> simp only [evalBinOp, hy, ↓reduceIte, Except.ok.injEq, reduceCtorEq] at hbin
        subst hbin; exact ⟨_, y, rfl, rfl, rfl, rfl⟩
  have evalExprOp1 : ∀ {loc : Environment F Nat} {a : String} {va : SourceValue F}
      {op1 : FieldOp} {e1 : Expr} {h0 h1 : Heap F} {r0 : SourceValue F},
      loc.find? (·.1 == a) = some (a, va) →
      fieldOpExpr op1 [vE a] = some e1 →
      EvalExpr world [] loc (qualifyExprF F e1) h0 r0 h1 →
      ∃ (x res : F), va = .field x ∧ op1.eval [x] = some res ∧ r0 = .field res ∧ h1 = h0 := by
    intro loc a va op1 e1 h0 h1 r0 hla he1 ev1
    obtain ⟨xs, res, ea, hev, rfl⟩ := evalExpr_fieldOpExpr_inv_field hiz he1 ev1
    rcases xs with _ | ⟨x, _ | _⟩ <;> simp only [List.map_cons, List.map_nil] at ea
    · cases ea
    · cases ea with | cons evx t =>
      cases t
      obtain ⟨hl, rfl⟩ := evalExpr_vE_inv evx
      rw [hla, Option.some.injEq, Prod.mk.injEq] at hl
      exact ⟨x, res, hl.2, hev, rfl, rfl⟩
    · cases ea with | cons _ t => cases t
  have evalExprOp2 : ∀ {loc : Environment F Nat} {a b : String} {va vb : SourceValue F}
      {op2 : FieldOp} {e2 : Expr} {h0 h1 : Heap F} {r0 : SourceValue F},
      loc.find? (·.1 == a) = some (a, va) →
      loc.find? (·.1 == b) = some (b, vb) →
      fieldOpExpr op2 [vE a, vE b] = some e2 →
      EvalExpr world [] loc (qualifyExprF F e2) h0 r0 h1 →
      ∃ (x y res : F), va = .field x ∧ vb = .field y ∧
        op2.eval [x, y] = some res ∧ r0 = .field res ∧ h1 = h0 := by
    intro loc a b va vb op2 e2 h0 h1 r0 hla hlb he2 ev2
    obtain ⟨xs, res, ea, hev, rfl⟩ := evalExpr_fieldOpExpr_inv_field hiz he2 ev2
    rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp only [List.map_cons, List.map_nil] at ea
    · cases ea
    · cases ea with | cons _ t => cases t
    · cases ea with | cons evx t1 =>
      cases t1 with | cons evy t2 =>
      cases t2
      obtain ⟨hl1, rfl⟩ := evalExpr_vE_inv evx
      obtain ⟨hl2, rfl⟩ := evalExpr_vE_inv evy
      rw [hla, Option.some.injEq, Prod.mk.injEq] at hl1
      rw [hlb, Option.some.injEq, Prod.mk.injEq] at hl2
      exact ⟨x, y, res, hl1.2, hl2.2, hev, rfl, rfl⟩
    · cases ea with | cons _ t1 => cases t1 with | cons _ t2 => cases t2
  have find2 : ∀ (a b : String) (va vb : SourceValue F), a ≠ b →
      ([a, b].zip [va, vb] : Environment F Nat).find? (·.1 == a) = some (a, va) ∧
      ([a, b].zip [va, vb] : Environment F Nat).find? (·.1 == b) = some (b, vb) := by
    intro a b va vb hne; simp [beq_false_of_ne hne]
  have find3 : ∀ (m a b : String) (vm va vb : SourceValue F), m ≠ a → m ≠ b → a ≠ b →
      ([m, a, b].zip [vm, va, vb] : Environment F Nat).find? (·.1 == a) = some (a, va) ∧
      ([m, a, b].zip [vm, va, vb] : Environment F Nat).find? (·.1 == b) = some (b, vb) := by
    intro m a b vm va vb hma hmb hab
    simp [beq_false_of_ne hma, beq_false_of_ne hmb, beq_false_of_ne hab]
  cases dropFirst
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbody ⊢
    cases op <;> rcases pNames with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [fieldOpBody, Option.some.injEq, reduceCtorEq] at hbody
    · subst hbody; rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      obtain ⟨ha, hb⟩ := find2 a b va vb hnd.1
      obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .add) rfl ev
      exact ⟨[x, y], res, rfl, hev, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      obtain ⟨ha, hb⟩ := find2 a b va vb hnd.1
      obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .sub) rfl ev
      exact ⟨[x, y], res, rfl, hev, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      obtain ⟨ha, hb⟩ := find2 a b va vb hnd.1
      obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .mul) rfl ev
      exact ⟨[x, y], res, rfl, hev, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
      obtain ⟨x, res, rfl, hev, rfl, rfl⟩ := evalExprOp1 (by simp; rfl) (op1 := .neg) rfl ev
      exact ⟨[x], res, rfl, hev, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
      obtain ⟨x, rfl, rfl, rfl⟩ := evalInvVar (by simp; rfl) ev
      exact ⟨[x], x⁻¹, rfl, rfl, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      obtain ⟨ha, hb⟩ := find2 a b va vb hnd.1
      obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := evalDivVars ha hb ev
      exact ⟨[x, y], x / y, rfl, rfl, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
      obtain ⟨x, res, rfl, hev, rfl, rfl⟩ := evalExprOp1 (by simp; rfl) (op1 := .isZero) rfl ev
      exact ⟨[x], res, rfl, hev, rfl, rfl⟩
    · subst hbody; rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
      obtain ⟨ha, hb⟩ := find2 a b va vb hnd.1
      obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .eq) rfl ev
      exact ⟨[x, y], res, rfl, hev, rfl, rfl⟩
  · simp only [↓reduceIte] at hbody ⊢
    rcases pNames with _ | ⟨m, rest⟩
    · cases op <;> simp [fieldOpBody] at hbody
    · simp only [List.drop_succ_cons, List.drop_zero] at hbody
      cases op <;> rcases rest with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
        simp only [fieldOpBody, Option.some.injEq, reduceCtorEq] at hbody
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | ⟨vb, _ | _⟩⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        obtain ⟨ha, hb⟩ := find3 m a b vm va vb hnd.1.1 hnd.1.2 hnd.2.1
        obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .add) rfl ev
        exact ⟨[x, y], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | ⟨vb, _ | _⟩⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        obtain ⟨ha, hb⟩ := find3 m a b vm va vb hnd.1.1 hnd.1.2 hnd.2.1
        obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .sub) rfl ev
        exact ⟨[x, y], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | ⟨vb, _ | _⟩⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        obtain ⟨ha, hb⟩ := find3 m a b vm va vb hnd.1.1 hnd.1.2 hnd.2.1
        obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .mul) rfl ev
        exact ⟨[x, y], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | _⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        obtain ⟨_, ha⟩ := find2 m a vm va hnd.1
        obtain ⟨x, res, rfl, hev, rfl, rfl⟩ := evalExprOp1 ha (op1 := .neg) rfl ev
        exact ⟨[x], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | _⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        obtain ⟨_, ha⟩ := find2 m a vm va hnd.1
        obtain ⟨x, rfl, rfl, rfl⟩ := evalInvVar ha ev
        exact ⟨[x], x⁻¹, ⟨vm, rfl⟩, rfl, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | ⟨vb, _ | _⟩⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        obtain ⟨ha, hb⟩ := find3 m a b vm va vb hnd.1.1 hnd.1.2 hnd.2.1
        obtain ⟨x, y, rfl, rfl, rfl, rfl⟩ := evalDivVars ha hb ev
        exact ⟨[x, y], x / y, ⟨vm, rfl⟩, rfl, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | _⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
        obtain ⟨_, ha⟩ := find2 m a vm va hnd.1
        obtain ⟨x, res, rfl, hev, rfl, rfl⟩ := evalExprOp1 ha (op1 := .isZero) rfl ev
        exact ⟨[x], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩
      · subst hbody; rcases args with _ | ⟨vm, _ | ⟨va, _ | ⟨vb, _ | _⟩⟩⟩ <;> simp at hlen
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
        obtain ⟨ha, hb⟩ := find3 m a b vm va vb hnd.1.1 hnd.1.2 hnd.2.1
        obtain ⟨x, y, res, rfl, rfl, hev, rfl, rfl⟩ := evalExprOp2 ha hb (op2 := .eq) rfl ev
        exact ⟨[x, y], res, ⟨vm, rfl⟩, hev, rfl, rfl⟩

/-- `CompressionOp.field` backward soundness over `ZMod p`, delegated directly to
`FieldLowerProof.evalExpr_fieldOpExpr_inv`. -/
theorem evalExpr_compressionOp_field_zmod_inv {p : Nat} [Fact (Nat.Prime p)]
    {world : World (ZMod p)} (hiz : FieldsIsZeroSpec world)
    {locals : Environment (ZMod p) Nat} {fop : FieldOp} {args : List Expr} {e : Expr}
    (hop : compressionOpExpr (.field fop) args = some e)
    {h h' : Heap (ZMod p)} {r : SourceValue (ZMod p)}
    (ev : EvalExpr world [] locals (qualifyExprF (ZMod p) e) h r h') :
    ∃ (xs : List (ZMod p)) (res : ZMod p),
      EvalArgs world [] locals (args.map (qualifyExprF (ZMod p))) h (xs.map .field) h' ∧
      fop.eval xs = some res ∧
      r = .field res :=
  FieldLowerProof.evalExpr_fieldOpExpr_inv hiz hop ev

/-- `CompressionOp.field` function-body backward soundness over `ZMod p`, delegated
directly to `FieldLowerProof.evalExpr_fieldOpBody_inv`. -/
theorem evalExpr_compressionOpBody_field_zmod_inv {p : Nat} [Fact (Nat.Prime p)]
    {world : World (ZMod p)} (hiz : FieldsIsZeroSpec world)
    {fop : FieldOp} {dropFirst : Bool} {params : List (String × Lower.Ty)}
    {resultTy : Lower.Ty} {args : List (SourceValue (ZMod p))} {body : Expr}
    (hnd : (params.map Prod.fst).Nodup)
    (hlen : args.length = params.length)
    (hbody : compressionOpBody (.field fop) (if dropFirst then params.drop 1 else params) resultTy = some body)
    {h h' : Heap (ZMod p)} {r : SourceValue (ZMod p)}
    (ev : EvalExpr world [] ((params.map Prod.fst).zip args) (qualifyExprF (ZMod p) body) h r h') :
    ∃ (xs : List (ZMod p)) (res : ZMod p),
      (if dropFirst then ∃ pVal, args = pVal :: xs.map .field else args = xs.map .field) ∧
      fop.eval xs = some res ∧
      r = .field res ∧ h' = h := by
  cases dropFirst
  · simp only [Bool.false_eq_true, ↓reduceIte, compressionOpBody] at hbody ⊢
    split at hbody
    · exact FieldLowerProof.evalExpr_fieldOpBody_inv (dropFirst := false) hiz hnd
        (by simpa using hlen) hbody ev
    · cases hbody
  · simp only [↓reduceIte, compressionOpBody, List.map_drop] at hbody ⊢
    split at hbody
    · exact FieldLowerProof.evalExpr_fieldOpBody_inv (dropFirst := true) hiz hnd
        (by simpa using hlen) hbody ev
    · cases hbody

/-! ### 3.2 Goldilocks Base & Cubic-Extension Ops (`CompressionOp.goldilocks`) -/

@[simp] theorem qualifyName_goldilocksOp (gop : GoldilocksOp) :
    qualifyName gop.qualifiedCall = gop.qualifiedCall := by
  cases gop <;> rfl

/-- Value `v` carries cubic extension element `a : ExtGL` via projections `0, 1, 2`
(satisfied by both `[Field; 3]` array values `egVal F a` and `(Field, Field, Field)` tuples). -/
def ExtArgOf (F : Type) [NatCast F] (v : SourceValue F) (a : ExtGL) : Prop :=
  projectValue v 0 = .ok (glVal F a.c0) ∧
  projectValue v 1 = .ok (glVal F a.c1) ∧
  projectValue v 2 = .ok (glVal F a.c2)

omit [Field F] [DecidableEq F] in
theorem extArgOf_egVal [NatCast F] (a : ExtGL) : ExtArgOf F (egVal F a) a :=
  ⟨rfl, rfl, rfl⟩

/-- Semantic input/output relation for `GoldilocksOp` at expression call sites
(covering both direct-arity calls and unpacked 6-scalar / 3-scalar extension calls). -/
def GoldilocksOpExprRel (F : Type) [Field F] :
    GoldilocksOp → List (SourceValue F) → SourceValue F → Prop
  | .add, [va, vb], r => ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a + b)
  | .sub, [va, vb], r => ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a - b)
  | .mul, [va, vb], r => ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧ r = glVal F (a * b)
  | .neg, [va], r => ∃ a : GLF, va = glVal F a ∧ r = glVal F (-a)
  | .inv, [va], r => ∃ a : GLF, va = glVal F a ∧ r = glVal F a⁻¹
  | .isZero, [va], r => ∃ a : GLF, va = glVal F a ∧ r = .field (if a = 0 then (1 : F) else 0)
  | .eq, [va, vb], r => ∃ a b : GLF, va = glVal F a ∧ vb = glVal F b ∧
      r = .field (if a = b then (1 : F) else 0)
  | .extAdd, args, r => ∃ a b : ExtGL,
      (args = [egVal F a, egVal F b] ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.add a b)
  | .extSub, args, r => ∃ a b : ExtGL,
      (args = [egVal F a, egVal F b] ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.sub a b)
  | .extMul, args, r => ∃ a b : ExtGL,
      (args = [egVal F a, egVal F b] ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.mul a b)
  | .extInv, args, r => ∃ a : ExtGL,
      (args = [egVal F a] ∨ args = [glVal F a.c0, glVal F a.c1, glVal F a.c2]) ∧
      r = egVal F (ExtGL.inv a)
  | _, _, _ => False

/-- Semantic input/output relation for `GoldilocksOp` function bodies (generalizing
`GoldilocksOpExprRel` to also accept `(Field, Field, Field)` tuple arguments via `ExtArgOf`). -/
def GoldilocksOpBodyRel (F : Type) [Field F] :
    GoldilocksOp → List (SourceValue F) → SourceValue F → Prop
  | .extAdd, args, r => ∃ a b : ExtGL,
      ((∃ va vb, args = [va, vb] ∧ ExtArgOf F va a ∧ ExtArgOf F vb b) ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.add a b)
  | .extSub, args, r => ∃ a b : ExtGL,
      ((∃ va vb, args = [va, vb] ∧ ExtArgOf F va a ∧ ExtArgOf F vb b) ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.sub a b)
  | .extMul, args, r => ∃ a b : ExtGL,
      ((∃ va vb, args = [va, vb] ∧ ExtArgOf F va a ∧ ExtArgOf F vb b) ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
               glVal F b.c0, glVal F b.c1, glVal F b.c2]) ∧
      r = egVal F (ExtGL.mul a b)
  | .extInv, args, r => ∃ a : ExtGL,
      ((∃ va, args = [va] ∧ ExtArgOf F va a) ∨
       args = [glVal F a.c0, glVal F a.c1, glVal F a.c2]) ∧
      r = egVal F (ExtGL.inv a)
  | gop, args, r => GoldilocksOpExprRel F gop args r

omit [DecidableEq F] in
theorem goldilocksOpExprRel_toBodyRel {gop : GoldilocksOp}
    {args : List (SourceValue F)} {r : SourceValue F}
    (h : GoldilocksOpExprRel F gop args r) : GoldilocksOpBodyRel F gop args r := by
  cases gop with
  | add | sub | mul | neg | inv | isZero | eq | toU64Bytes => exact h
  | extAdd | extSub | extMul =>
    obtain ⟨a, b, harg, rfl⟩ := h
    rcases harg with rfl | rfl
    · exact ⟨a, b, Or.inl ⟨egVal F a, egVal F b, rfl, extArgOf_egVal a, extArgOf_egVal b⟩, rfl⟩
    · exact ⟨a, b, Or.inr rfl, rfl⟩
  | extInv =>
    obtain ⟨a, harg, rfl⟩ := h
    rcases harg with rfl | rfl
    · exact ⟨a, Or.inl ⟨egVal F a, rfl, extArgOf_egVal a⟩, rfl⟩
    · exact ⟨a, Or.inr rfl, rfl⟩

/-- Unified `EvalFn` soundness for any `GoldilocksOp` call given `GoldilocksContracts`. -/
theorem evalFn_goldilocksOp_sound {world : World F} (hgl : GoldilocksContracts world)
    {gop : GoldilocksOp} (hnotU64 : gop ≠ .toU64Bytes)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = gop.arity)
    (ev : EvalFn world gop.qualifiedCall args h r h') :
    GoldilocksOpExprRel F gop args r ∧ h' = h := by
  cases gop <;> rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp [GoldilocksOp.arity] at hlen
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.gl_add ev; exact ⟨⟨a, b, rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.gl_sub ev; exact ⟨⟨a, b, rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.gl_mul ev; exact ⟨⟨a, b, rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, rfl, rfl, rfl⟩ := hgl.gl_neg ev; exact ⟨⟨a, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, rfl, rfl, rfl⟩ := hgl.gl_inverse ev; exact ⟨⟨a, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, rfl, rfl, rfl⟩ := hgl.gl_is_zero ev; exact ⟨⟨a, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.gl_eq ev; exact ⟨⟨a, b, rfl, rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_add ev; exact ⟨⟨a, b, Or.inl rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_sub ev; exact ⟨⟨a, b, Or.inl rfl, rfl⟩, rfl⟩
  · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_mul ev; exact ⟨⟨a, b, Or.inl rfl, rfl⟩, rfl⟩
  · obtain ⟨a, rfl, rfl, rfl⟩ := hgl.eg_inverse ev; exact ⟨⟨a, Or.inl rfl, rfl⟩, rfl⟩
  · exact absurd rfl hnotU64

private theorem evalArgs_length {world : World F} {types : Types} {locals : Environment F Nat} :
    ∀ {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs world types locals es h vs h' → vs.length = es.length
  | _, _, _, _, .nil => rfl
  | _, _, _, _, .cons _ tl => by simp [evalArgs_length tl]

/-- Per-op `EvalExpr` backward soundness for `compressionOpExpr (.goldilocks gop) xs`
(covering all 11 base + cubic-extension ops, including flat scalar argument forms). -/
theorem evalExpr_compressionOp_goldilocks_inv {world : World F} (hgl : GoldilocksContracts world)
    {locals : Environment F Nat} {gop : GoldilocksOp} {xs : List Expr} {e : Expr}
    (hop : compressionOpExpr (.goldilocks gop) xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ vs : List (SourceValue F),
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs h' ∧
      GoldilocksOpExprRel F gop vs r := by
  simp only [compressionOpExpr] at hop
  split at hop
  · cases hop
  · next hnotU64 =>
    have hneU64 : gop ≠ .toU64Bytes := fun hEq => hnotU64 (by subst hEq; rfl)
    split at hop
    · next hlen =>
      injection hop with he; subst he
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        qualifyName_goldilocksOp, map_qualifyExprF] at ev
      obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
      have hvsLen : vs.length = gop.arity := by
        have := evalArgs_length eva
        simp only [List.length_map] at this
        exact this.trans (beq_iff_eq.mp hlen)
      obtain ⟨hrel, rfl⟩ := evalFn_goldilocksOp_sound hgl hneU64 hvsLen hcal
      exact ⟨vs, eva, hrel⟩
    · cases gop <;>
        rcases xs with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩⟩⟩⟩ <;>
        simp only [Option.some.injEq, reduceCtorEq] at hop
      · -- extAdd 6 scalars
        subst hop
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at ev
        obtain ⟨va, vb, h1, hm, eva, evb, hcal⟩ := evalExpr_call2_inv ev
        obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_add hcal
        obtain ⟨u0, u1, u2, _, _, ea0, ea1, ea2, htuA⟩ := evalExpr_array3_inv eva
        injection htuA with hca; injection hca with h0 hca1; injection hca1 with h1' hca2
        injection hca2 with h2 _; subst h0 h1' h2
        obtain ⟨v0, v1, v2, _, _, eb0, eb1, eb2, htuB⟩ := evalExpr_array3_inv evb
        injection htuB with hcb; injection hcb with k0 hcb1; injection hcb1 with k1 hcb2
        injection hcb2 with k2 _; subst k0 k1 k2
        exact ⟨_, .cons ea0 (.cons ea1 (.cons ea2 (.cons eb0 (.cons eb1 (.cons eb2 .nil))))),
          ⟨a, b, Or.inr rfl, rfl⟩⟩
      · -- extSub 6 scalars
        subst hop
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at ev
        obtain ⟨va, vb, h1, hm, eva, evb, hcal⟩ := evalExpr_call2_inv ev
        obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_sub hcal
        obtain ⟨u0, u1, u2, _, _, ea0, ea1, ea2, htuA⟩ := evalExpr_array3_inv eva
        injection htuA with hca; injection hca with h0 hca1; injection hca1 with h1' hca2
        injection hca2 with h2 _; subst h0 h1' h2
        obtain ⟨v0, v1, v2, _, _, eb0, eb1, eb2, htuB⟩ := evalExpr_array3_inv evb
        injection htuB with hcb; injection hcb with k0 hcb1; injection hcb1 with k1 hcb2
        injection hcb2 with k2 _; subst k0 k1 k2
        exact ⟨_, .cons ea0 (.cons ea1 (.cons ea2 (.cons eb0 (.cons eb1 (.cons eb2 .nil))))),
          ⟨a, b, Or.inr rfl, rfl⟩⟩
      · -- extMul 6 scalars
        subst hop
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at ev
        obtain ⟨va, vb, h1, hm, eva, evb, hcal⟩ := evalExpr_call2_inv ev
        obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_mul hcal
        obtain ⟨u0, u1, u2, _, _, ea0, ea1, ea2, htuA⟩ := evalExpr_array3_inv eva
        injection htuA with hca; injection hca with h0 hca1; injection hca1 with h1' hca2
        injection hca2 with h2 _; subst h0 h1' h2
        obtain ⟨v0, v1, v2, _, _, eb0, eb1, eb2, htuB⟩ := evalExpr_array3_inv evb
        injection htuB with hcb; injection hcb with k0 hcb1; injection hcb1 with k1 hcb2
        injection hcb2 with k2 _; subst k0 k1 k2
        exact ⟨_, .cons ea0 (.cons ea1 (.cons ea2 (.cons eb0 (.cons eb1 (.cons eb2 .nil))))),
          ⟨a, b, Or.inr rfl, rfl⟩⟩
      · -- extInv 3 scalars
        subst hop
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at ev
        obtain ⟨va, hm, eva, hcal⟩ := evalExpr_call1_inv ev
        obtain ⟨a, rfl, rfl, rfl⟩ := hgl.eg_inverse hcal
        obtain ⟨u0, u1, u2, _, _, ea0, ea1, ea2, htuA⟩ := evalExpr_array3_inv eva
        injection htuA with hca; injection hca with h0 hca1; injection hca1 with h1' hca2
        injection hca2 with h2 _; subst h0 h1' h2
        exact ⟨_, .cons ea0 (.cons ea1 (.cons ea2 .nil)), ⟨a, Or.inr rfl, rfl⟩⟩

private theorem evalExpr_extResultWrap_inv {world : World F} {locals : Environment F Nat}
    {raw : Expr} {c1 c2 : Bool} {body : Expr} {h h' : Heap F} {r : SourceValue F}
    (hwrap : (if c1 = true then some raw
              else if c2 = true then
                some (letE "_cg_ext" raw
                  (.tuple [.index (vE "_cg_ext") 0, .index (vE "_cg_ext") 1, .index (vE "_cg_ext") 2]))
              else none) = some body)
    (ev : EvalExpr world [] locals (qualifyExprF F body) h r h')
    (hraw : ∀ r0 h1, EvalExpr world [] locals (qualifyExprF F raw) h r0 h1 →
      ∃ res : ExtGL, r0 = egVal F res ∧ h1 = h) :
    ∃ (r0 : SourceValue F), EvalExpr world [] locals (qualifyExprF F raw) h r0 h' ∧
      r = r0 ∧ h' = h := by
  split at hwrap
  · injection hwrap with he; subst he
    obtain ⟨res, rfl, rfl⟩ := hraw r h' ev
    exact ⟨egVal F res, ev, rfl, rfl⟩
  · split at hwrap
    · injection hwrap with he; subst he
      simp only [letE, vE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
        Aiur.Generic.Pattern.map, List.map] at ev
      obtain ⟨vraw, hm, evRaw, evTup⟩ := evalExpr_let_bind_inv ev
      obtain ⟨res, rfl, rfl⟩ := hraw vraw hm evRaw
      cases evTup with
      | tuple hargs =>
        cases hargs with | cons e0 t0 =>
        cases t0 with | cons e1 t1 =>
        cases t1 with | cons e2 t2 =>
        cases t2
        obtain ⟨hp0, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e0
        obtain ⟨hp1, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e1
        obtain ⟨hp2, rfl⟩ := evalExpr_idx_var_inv (by simp; rfl) e2
        injection hp0 with hp0; subst hp0
        injection hp1 with hp1; subst hp1
        injection hp2 with hp2; subst hp2
        exact ⟨egVal F res, evRaw, rfl, rfl⟩
    · cases hwrap

private theorem evalArgs_paramVars_inv {world : World F} {locals : Environment F Nat} :
    ∀ {pNames : List String} {vs vals : List (SourceValue F)} {h h' : Heap F},
      (∀ k v, (k, v) ∈ pNames.zip vs → locals.find? (·.1 == k) = some (k, v)) →
      pNames.length = vs.length →
      EvalArgs world [] locals ((pNames.map vE).map (qualifyExprF F)) h vals h' →
      vals = vs ∧ h' = h
  | [], [], _, _, _, _, _, ev => by cases ev; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, _, _, hlen, _ => by simp at hlen
  | k :: ks, v :: vs, vals, h, h', hlook, hlen, ev => by
    simp only [List.map_cons] at ev
    cases ev with
    | cons evHd evTl =>
      obtain ⟨hlk, rfl⟩ := evalExpr_vE_inv evHd
      have hkv := hlook k v (by simp [List.zip_cons_cons])
      rw [hkv, Option.some.injEq, Prod.mk.injEq] at hlk
      have hvEq : v = _ := hlk.2
      subst hvEq
      have hlookTl : ∀ k' v', (k', v') ∈ ks.zip vs → locals.find? (·.1 == k') = some (k', v') :=
        fun k' v' hmem => hlook k' v' (by simp [List.zip_cons_cons, hmem])
      obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlookTl (by simp at hlen; omega) evTl
      exact ⟨rfl, rfl⟩

omit [Field F] [DecidableEq F] in
private theorem find_zip_nodup_mem {ks : List String} {vs : List (SourceValue F)}
    (hnd : ks.Nodup) (hlen : ks.length = vs.length)
    {k : String} {v : SourceValue F} (hmem : (k, v) ∈ ks.zip vs) :
    (ks.zip vs).find? (·.1 == k) = some (k, v) := by
  induction ks generalizing vs with
  | nil => simp at hmem
  | cons a ks ih =>
    cases vs with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons] at hmem
      rcases hmem with hhd | htl
      · injection hhd with hka hvb; subst hka hvb; simp
      · have hkMem : k ∈ ks := (List.of_mem_zip htl).1
        have hne : a ≠ k := fun heq => hnd.1 (heq ▸ hkMem)
        simp only [List.zip_cons_cons, List.find?_cons, beq_false_of_ne hne]
        exact ih hnd.2 hlen htl

private theorem evalExpr_proj3_array_inv {world : World F} {locals : Environment F Nat}
    {nm : String} {v : SourceValue F} {a : ExtGL} {h h' : Heap F}
    (hlook : locals.find? (·.1 == nm) = some (nm, v))
    (ev : EvalExpr world [] locals
      (qualifyExprF F (.array [.project (vE nm) 0, .project (vE nm) 1, .project (vE nm) 2]))
      h (egVal F a) h') :
    ExtArgOf F v a ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨r0, r1, r2, _, _, e0, e1, e2, htup⟩ := evalExpr_array3_inv ev
  injection htup with hc0; injection hc0 with h0 hc1; injection hc1 with h1 hc2; injection hc2 with h2 _
  subst h0 h1 h2
  obtain ⟨_, ev0, hp0⟩ := evalExpr_project_inv e0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev0
  obtain ⟨_, ev1, hp1⟩ := evalExpr_project_inv e1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev1
  obtain ⟨_, ev2, hp2⟩ := evalExpr_project_inv e2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook ev2
  exact ⟨⟨hp0, hp1, hp2⟩, rfl⟩

private theorem evalExpr_vars3_array_inv {world : World F} {locals : Environment F Nat}
    {n0 n1 n2 : String} {v0 v1 v2 : SourceValue F} {a : ExtGL} {h h' : Heap F}
    (hl0 : locals.find? (·.1 == n0) = some (n0, v0))
    (hl1 : locals.find? (·.1 == n1) = some (n1, v1))
    (hl2 : locals.find? (·.1 == n2) = some (n2, v2))
    (ev : EvalExpr world [] locals
      (qualifyExprF F (.array [vE n0, vE n1, vE n2])) h (egVal F a) h') :
    v0 = glVal F a.c0 ∧ v1 = glVal F a.c1 ∧ v2 = glVal F a.c2 ∧ h' = h := by
  simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev
  obtain ⟨r0, r1, r2, _, _, e0, e1, e2, htup⟩ := evalExpr_array3_inv ev
  injection htup with hc0; injection hc0 with h0 hc1; injection hc1 with h1 hc2; injection hc2 with h2 _
  subst h0 h1 h2
  obtain ⟨he0, rfl⟩ := evalExpr_var_eq hl0 e0
  obtain ⟨he1, rfl⟩ := evalExpr_var_eq hl1 e1
  obtain ⟨he2, rfl⟩ := evalExpr_var_eq hl2 e2
  exact ⟨he0.symm, he1.symm, he2.symm, rfl⟩

private def evalExtBin : GoldilocksOp → ExtGL → ExtGL → ExtGL
  | .extAdd, a, b => ExtGL.add a b
  | .extSub, a, b => ExtGL.sub a b
  | _, a, b => ExtGL.mul a b

/-- Per-op function-body backward soundness for `compressionOpBody (.goldilocks gop)`,
handling all 11 Goldilocks ops and all `[Field; 3]` / `(Field, Field, Field)` / flat-scalar
parameter & return adapters. -/
theorem evalExpr_compressionOpBody_goldilocks_inv {world : World F} (hgl : GoldilocksContracts world)
    {gop : GoldilocksOp} {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {args : List (SourceValue F)} {body : Expr}
    (hnd : (params.map Prod.fst).Nodup)
    (hlen : args.length = params.length)
    (hbody : compressionOpBody (.goldilocks gop) params resultTy = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] ((params.map Prod.fst).zip args) (qualifyExprF F body) h r h') :
    GoldilocksOpBodyRel F gop args r ∧ h' = h := by
  have hlenMap : (params.map Prod.fst).length = args.length := by simp [hlen]
  have hlook : ∀ k v, (k, v) ∈ (params.map Prod.fst).zip args →
      ((params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
    fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
  simp only [compressionOpBody, findExtGlStructSpec_nil, findDigestWordsSpec_nil] at hbody
  have hneU64B : (gop == .toU64Bytes) = false := by
    cases htu : (gop == .toU64Bytes) with
    | false => rfl
    | true =>
      simp only [htu, ↓reduceIte] at hbody
      rcases params with _ | ⟨⟨_, _⟩, _ | _⟩ <;> cases hbody
  have hneU64 : gop ≠ .toU64Bytes := fun hEq => by subst hEq; cases hneU64B
  simp only [hneU64B, Bool.false_eq_true, ↓reduceIte] at hbody
  split at hbody
  · -- Base (non-ext) Goldilocks op
    split at hbody
    · next hcond =>
      injection hbody with he; subst he
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
        qualifyName_goldilocksOp, map_qualifyExprF] at ev
      obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
      have hmapEq : (params.map fun p => vE p.1) = (params.map Prod.fst).map vE := by
        rw [List.map_map]; rfl
      rw [hmapEq] at eva
      obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
      obtain ⟨hrel, rfl⟩ := evalFn_goldilocksOp_sound hgl hneU64 (hlen.trans hcond.1.1) hcal
      exact ⟨goldilocksOpExprRel_toBodyRel hrel, rfl⟩
    · cases hbody
  · -- Cubic extension Goldilocks op (`extAdd`, `extSub`, `extMul`, `extInv`)
    next hnotExt =>
    have hext : gop.isExt = true := by
      cases h : gop.isExt <;> simp_all
    have harCases : (gop.arity = 2 ∧ (gop = .extAdd ∨ gop = .extSub ∨ gop = .extMul)) ∨
        (gop.arity = 1 ∧ gop = .extInv) := by
      cases gop <;> simp [GoldilocksOp.isExt, GoldilocksOp.arity] at hext ⊢
    rcases harCases with ⟨har2, hgop⟩ | ⟨har1, rfl⟩
    · have hbinExt : ∀ {loc : Environment F Nat} {ea eb : Expr} {r0 : SourceValue F} {h1 : Heap F},
          EvalExpr world [] loc
            (qualifyExprF F (callE gop.qualifiedCall [ea, eb])) h r0 h1 →
          ∃ (a b : ExtGL) (hmid : Heap F),
            EvalExpr world [] loc (qualifyExprF F ea) h (egVal F a) hmid ∧
            EvalExpr world [] loc (qualifyExprF F eb) hmid (egVal F b) h1 ∧
            r0 = egVal F (evalExtBin gop a b) := by
        intro loc ea eb r0 h1 evc
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at evc
        obtain ⟨va, vb, hmid, hm, eva, evb, hcal⟩ := evalExpr_call2_inv evc
        rcases hgop with rfl | rfl | rfl
        · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_add hcal
          exact ⟨a, b, hmid, eva, evb, rfl⟩
        · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_sub hcal
          exact ⟨a, b, hmid, eva, evb, rfl⟩
        · obtain ⟨a, b, rfl, rfl, rfl, rfl⟩ := hgl.eg_mul hcal
          exact ⟨a, b, hmid, eva, evb, rfl⟩
      have hbinRel : ∀ {vs : List (SourceValue F)} {a b : ExtGL},
          ((∃ va vb, vs = [va, vb] ∧ ExtArgOf F va a ∧ ExtArgOf F vb b) ∨
           vs = [glVal F a.c0, glVal F a.c1, glVal F a.c2,
                 glVal F b.c0, glVal F b.c1, glVal F b.c2]) →
          GoldilocksOpBodyRel F gop vs (egVal F (evalExtBin gop a b)) := by
        intro vs a b harg
        rcases hgop with rfl | rfl | rfl <;> exact ⟨a, b, harg, rfl⟩
      rw [har2] at hbody
      rcases params with _ | ⟨⟨a0, t0⟩, _ | ⟨⟨a1, t1⟩, _ | ⟨⟨a2, t2⟩, _ | ⟨⟨b0, t3⟩, _ | ⟨⟨b1, t4⟩, _ | ⟨⟨b2, t5⟩, _ | _⟩⟩⟩⟩⟩⟩
      all_goals try simp only at hbody
      all_goals try cases hbody
      · -- 2 params: [(a0, t0), (a1, t1)]
        rcases args with _ | ⟨va, _ | ⟨vb, _ | _⟩⟩ <;> simp at hlen
        have hla := hlook a0 va (by simp [List.zip_cons_cons])
        have hlb := hlook a1 vb (by simp [List.zip_cons_cons])
        split at hbody
        · -- array × array
          obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
            obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evR
            obtain ⟨_, hh1⟩ := evalExpr_vE_inv eva; subst hh1
            obtain ⟨_, hh2⟩ := evalExpr_vE_inv evb; subst hh2
            exact ⟨_, rfl, rfl⟩
          obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evRaw
          obtain ⟨ha', hh1⟩ := evalExpr_vE_inv eva; subst hh1
          obtain ⟨hb', _⟩ := evalExpr_vE_inv evb
          rw [hla, Option.some.injEq, Prod.mk.injEq] at ha'
          rw [hlb, Option.some.injEq, Prod.mk.injEq] at hb'
          have hva : va = egVal F ga := ha'.2
          have hvb : vb = egVal F gb := hb'.2
          subst hva hvb
          exact ⟨hbinRel (Or.inl ⟨_, _, rfl, extArgOf_egVal ga, extArgOf_egVal gb⟩), rfl⟩
        · split at hbody
          · -- tuple × tuple
            obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
              obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evR
              obtain ⟨_, hh1⟩ := evalExpr_proj3_array_inv hla eva; subst hh1
              obtain ⟨_, hh2⟩ := evalExpr_proj3_array_inv hlb evb; subst hh2
              exact ⟨_, rfl, rfl⟩
            obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evRaw
            obtain ⟨hEa, hh1⟩ := evalExpr_proj3_array_inv hla eva; subst hh1
            obtain ⟨hEb, _⟩ := evalExpr_proj3_array_inv hlb evb
            exact ⟨hbinRel (Or.inl ⟨va, vb, rfl, hEa, hEb⟩), rfl⟩
          · cases hbody
      · -- 6 scalar params
        cases t0 <;> (try simp only at hbody) <;> try cases hbody
        cases t1 <;> (try simp only at hbody) <;> try cases hbody
        cases t2 <;> (try simp only at hbody) <;> try cases hbody
        cases t3 <;> (try simp only at hbody) <;> try cases hbody
        cases t4 <;> (try simp only at hbody) <;> try cases hbody
        cases t5 <;> (try simp only at hbody) <;> try cases hbody
        rcases args with _ | ⟨va0, _ | ⟨va1, _ | ⟨va2, _ | ⟨vb0, _ | ⟨vb1, _ | ⟨vb2, _ | _⟩⟩⟩⟩⟩⟩ <;>
          simp at hlen
        have hla0 := hlook a0 va0 (by simp [List.zip_cons_cons])
        have hla1 := hlook a1 va1 (by simp [List.zip_cons_cons])
        have hla2 := hlook a2 va2 (by simp [List.zip_cons_cons])
        have hlb0 := hlook b0 vb0 (by simp [List.zip_cons_cons])
        have hlb1 := hlook b1 vb1 (by simp [List.zip_cons_cons])
        have hlb2 := hlook b2 vb2 (by simp [List.zip_cons_cons])
        obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
          obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evR
          obtain ⟨_, _, _, hh1⟩ := evalExpr_vars3_array_inv hla0 hla1 hla2 eva; subst hh1
          obtain ⟨_, _, _, hh2⟩ := evalExpr_vars3_array_inv hlb0 hlb1 hlb2 evb; subst hh2
          exact ⟨_, rfl, rfl⟩
        obtain ⟨ga, gb, hmid, eva, evb, rfl⟩ := hbinExt evRaw
        obtain ⟨ha0, ha1, ha2, hh1⟩ := evalExpr_vars3_array_inv hla0 hla1 hla2 eva; subst hh1
        obtain ⟨hb0, hb1, hb2, _⟩ := evalExpr_vars3_array_inv hlb0 hlb1 hlb2 evb
        subst ha0 ha1 ha2 hb0 hb1 hb2
        exact ⟨hbinRel (Or.inr rfl), rfl⟩
    · have hunExt : ∀ {loc : Environment F Nat} {ea : Expr} {r0 : SourceValue F} {h1 : Heap F},
          EvalExpr world [] loc
            (qualifyExprF F (callE GoldilocksOp.extInv.qualifiedCall [ea])) h r0 h1 →
          ∃ ga : ExtGL,
            EvalExpr world [] loc (qualifyExprF F ea) h (egVal F ga) h1 ∧
            r0 = egVal F (ExtGL.inv ga) := by
        intro loc ea r0 h1 evc
        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
          qualifyName_goldilocksOp] at evc
        obtain ⟨vx, hm, eva, hcal⟩ := evalExpr_call1_inv evc
        obtain ⟨ga, rfl, rfl, rfl⟩ := hgl.eg_inverse hcal
        exact ⟨ga, eva, rfl⟩
      rw [har1] at hbody
      rcases params with _ | ⟨⟨a0, t0⟩, _ | ⟨⟨a1, t1⟩, _ | ⟨⟨a2, t2⟩, _ | _⟩⟩⟩
      all_goals try simp only at hbody
      all_goals try cases hbody
      · -- 1 param: [(a0, t0)]
        rcases args with _ | ⟨va, _ | _⟩ <;> simp at hlen
        have hla := hlook a0 va (by simp [List.zip_cons_cons])
        split at hbody
        · -- array
          obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
            obtain ⟨ga, eva, rfl⟩ := hunExt evR
            obtain ⟨_, hh1⟩ := evalExpr_vE_inv eva; subst hh1
            exact ⟨_, rfl, rfl⟩
          obtain ⟨ga, eva, rfl⟩ := hunExt evRaw
          obtain ⟨ha', _⟩ := evalExpr_vE_inv eva
          rw [hla, Option.some.injEq, Prod.mk.injEq] at ha'
          have hva : va = egVal F ga := ha'.2; subst hva
          exact ⟨⟨ga, Or.inl ⟨_, rfl, extArgOf_egVal ga⟩, rfl⟩, rfl⟩
        · split at hbody
          · -- tuple
            obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
              obtain ⟨ga, eva, rfl⟩ := hunExt evR
              obtain ⟨_, hh1⟩ := evalExpr_proj3_array_inv hla eva; subst hh1
              exact ⟨_, rfl, rfl⟩
            obtain ⟨ga, eva, rfl⟩ := hunExt evRaw
            obtain ⟨hEa, _⟩ := evalExpr_proj3_array_inv hla eva
            exact ⟨⟨ga, Or.inl ⟨va, rfl, hEa⟩, rfl⟩, rfl⟩
          · cases hbody
      · -- 3 scalar params
        cases t0 <;> (try simp only at hbody) <;> try cases hbody
        cases t1 <;> (try simp only at hbody) <;> try cases hbody
        cases t2 <;> (try simp only at hbody) <;> try cases hbody
        rcases args with _ | ⟨va0, _ | ⟨va1, _ | ⟨va2, _ | _⟩⟩⟩ <;> simp at hlen
        have hla0 := hlook a0 va0 (by simp [List.zip_cons_cons])
        have hla1 := hlook a1 va1 (by simp [List.zip_cons_cons])
        have hla2 := hlook a2 va2 (by simp [List.zip_cons_cons])
        obtain ⟨r0, evRaw, rfl, rfl⟩ := evalExpr_extResultWrap_inv hbody ev fun r0 h1 evR => by
          obtain ⟨ga, eva, rfl⟩ := hunExt evR
          obtain ⟨_, _, _, hh1⟩ := evalExpr_vars3_array_inv hla0 hla1 hla2 eva; subst hh1
          exact ⟨_, rfl, rfl⟩
        obtain ⟨ga, eva, rfl⟩ := hunExt evRaw
        obtain ⟨ha0, ha1, ha2, _⟩ := evalExpr_vars3_array_inv hla0 hla1 hla2 eva
        subst ha0 ha1 ha2
        exact ⟨⟨ga, Or.inr rfl, rfl⟩, rfl⟩

/-! ### 3.3 BLAKE3 Block & Stream Ops (`CompressionOp.blake3` via `Blake3Spec.Blake3Contracts`) -/

@[simp] theorem qualifyName_blake3Op (bop : Blake3Op) :
    qualifyName bop.qualifiedCall = bop.qualifiedCall := by
  cases bop <;> rfl

/-- Generic `EvalExpr` inversion for `compressionOpExpr (.blake3 bop) xs = some e`. -/
theorem evalExpr_compressionOp_blake3_inv {world : World F}
    {locals : Environment F Nat} {bop : Blake3Op} {xs : List Expr} {e : Expr}
    (hop : compressionOpExpr (.blake3 bop) xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (vs : List (SourceValue F)) (hm : Heap F),
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      vs.length = bop.arity ∧
      EvalFn world bop.qualifiedCall vs hm r h' := by
  have hneHW : bop ≠ .hashWords := by
    rintro rfl; simp [compressionOpExpr] at hop
  have hneC : bop ≠ .compress := by
    rintro rfl; simp [compressionOpExpr] at hop
  have hneM : bop ≠ .mmcsCompress := by
    rintro rfl; simp [compressionOpExpr] at hop
  have hop' : (if xs.length == bop.arity then some (callE bop.qualifiedCall xs) else none) = some e := by
    cases bop with
    | hashWords => exact absurd rfl hneHW
    | compress => exact absurd rfl hneC
    | mmcsCompress => exact absurd rfl hneM
    | compressInit | hash | packDigest => exact hop
  split at hop'
  · next hlen =>
    injection hop' with he; subst he
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_blake3Op, map_qualifyExprF] at ev
    obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
    have hvsLen : vs.length = bop.arity := by
      have := evalArgs_length eva
      simp only [List.length_map] at this
      exact this.trans (beq_iff_eq.mp hlen)
    exact ⟨vs, hm, eva, hvsLen, hcal⟩
  · cases hop'

/-- Certified backward soundness for `blake3.compress_init` connected directly to
`Blake3Spec.Blake3Contracts.compress_init`. -/
theorem evalExpr_compressionOp_blake3_compressInit_sound {world : World F}
    (hb3 : Blake3Contracts world) {locals : Environment F Nat}
    {xs : List Expr} {e : Expr}
    (hop : compressionOpExpr (.blake3 .compressInit) xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (vs : List (SourceValue F)) (hm : Heap F),
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      (∀ {cv : Blake3.Pure.CV} {m : Blake3.Pure.Block} {c : UInt64} {len fl : Nat},
        len < 256 → fl < 256 →
        vs = [vecV cv, vecV m, u64v c, .field (len : F), .field (fl : F)] →
        r = vecV (Blake3.Pure.compress cv m c len.toUInt32 fl.toUInt32) ∧ h' = hm) := by
  obtain ⟨vs, hm, eva, _, hcal⟩ := evalExpr_compressionOp_blake3_inv hop ev
  refine ⟨vs, hm, eva, fun hlen hfl hvs => ?_⟩
  subst hvs
  exact hb3.compress_init hlen hfl hcal

/-- Certified backward soundness for `blake3.hash` connected directly to
`Blake3Spec.Blake3Contracts.hash` and `Blake3Contracts.hash_digest`. -/
theorem evalExpr_compressionOp_blake3_hash_sound {world : World F}
    (hb3 : Blake3Contracts world) {locals : Environment F Nat}
    {x : Expr} {e : Expr}
    (hop : compressionOpExpr (.blake3 .hash) [x] = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (inp : SourceValue F) (hm : Heap F),
      EvalExpr world [] locals (qualifyExprF F x) h inp hm ∧
      (∀ {bytes : List UInt8}, Stream hm bytes inp →
        Heap.Extends hm h' ∧ r = vecV (Aiur.Library.Blake3.hashModel bytes) ∧
        (Blake3.Pure.NativeInput bytes →
          Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes)) := by
  obtain ⟨vs, hm, eva, hlen, hcal⟩ := evalExpr_compressionOp_blake3_inv hop ev
  rcases vs with _ | ⟨inp, _ | _⟩ <;> simp [Blake3Op.arity] at hlen
  cases eva with | cons evx t =>
  cases t
  refine ⟨inp, hm, evx, fun hs => ?_⟩
  obtain ⟨ext, hr⟩ := hb3.hash hs hcal
  exact ⟨ext, hr, fun hnat => (hb3.hash_digest hs hnat hcal).2.2⟩

/-- Certified backward soundness for `blake3.pack_digest` connected directly to
`Blake3Spec.Blake3Contracts.pack_digest`. -/
theorem evalExpr_compressionOp_blake3_packDigest_sound {world : World F}
    (hb3 : Blake3Contracts world) {locals : Environment F Nat}
    {x : Expr} {e : Expr}
    (hop : compressionOpExpr (.blake3 .packDigest) [x] = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (inp : SourceValue F) (hm : Heap F),
      EvalExpr world [] locals (qualifyExprF F x) h inp hm ∧
      (∀ {cv : Blake3.Pure.CV}, inp = vecV cv →
        r = .tuple ((Aiur.Library.Blake3.packDigest F cv).toList.map .field) ∧ h' = hm) := by
  obtain ⟨vs, hm, eva, hlen, hcal⟩ := evalExpr_compressionOp_blake3_inv hop ev
  rcases vs with _ | ⟨inp, _ | _⟩ <;> simp [Blake3Op.arity] at hlen
  cases eva with | cons evx t =>
  cases t
  refine ⟨inp, hm, evx, fun hcv => ?_⟩
  subst hcv
  exact hb3.pack_digest hcal

/-- Concrete 3-field `Blake3Contracts` constructors from `checkBlake3World`. -/
theorem blake3Contracts_goldilocks {s : Generic.Source GLF}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheckGoldilocks h

theorem blake3Contracts_bn254 {s : Generic.Source Aiur.Library.Field.BN254.F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck64 fieldCompatible64_bn254 h

theorem blake3Contracts_bls12381 {s : Generic.Source Aiur.Library.Field.BLS12381.F}
    (h : checkBlake3World s = true) : Blake3Contracts s.world :=
  Blake3Contracts.ofCheck64 fieldCompatible64_bls12381 h

/-! ### 3.4 Checked Witness-Stream Channel Ops (`CompressionOp.witness` via `WitnessIO`) -/

@[simp] theorem qualifyName_witnessOp (wop : WitnessOp) :
    qualifyName wop.qualifiedCall = wop.qualifiedCall := by
  cases wop <;> rfl

/-- Postcondition relating a `WitnessOp` output `r` on heap `h'` to an existential valid
byte list `bs : List UInt8` (or a `< 2^56` field tag for `.ixvmReadTag`). -/
def WitnessOpResultRel (F : Type) [Field F] :
    WitnessOp → Heap F → SourceValue F → List UInt8 → Prop
  | .starkReadChannel, h', r, bs => ByteStreamRel h' bs r
  | .starkReadByteStream, h', r, bs => ByteStreamRel h' bs r
  | .kzgReadChannel, h', r, bs => ByteStreamRel h' bs r
  | .kzgSizedChannel, h', r, bs => ∃ inp lenVal, r = .tuple [inp, lenVal] ∧ KzgInputRel h' bs inp
  | .ixvmReadClaim, h', r, bs => ByteStreamRel h' bs r
  | .ixvmReadChannel, h', r, bs => ByteStreamRel h' bs r
  | .ixvmReadStream, h', r, bs => ByteStreamRel h' bs r
  | .ixvmReadTag, _, r, _ => ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F)
  | .ixvmReadChannelWords, h', r, bs => ByteStreamRel h' bs r
  | .ixvmReadTagWords, _, r, _ => ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F)
  | .ixvmReadAuthClaim, h', r, bs => ByteStreamRel h' bs r
  | .ixvmReadAuthChannel, h', r, bs => ByteStreamRel h' bs r

/-- Unified `EvalFn` existential witness-stream soundness for all `WitnessOp`s,
dispatched directly to `WitnessIO`. -/
theorem evalFn_witnessOp_sound {world : World F}
    {wop : WitnessOp}
    (hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld world)
    (hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld world)
    (hix : wop.isIxvm = true → IxVMIOWorld world)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = wop.arity)
    (ev : EvalFn world wop.qualifiedCall args h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, WitnessOpResultRel F wop h' r bs ∧ isValidByteList (bs.map UInt8.toNat) := by
  cases wop with
  | starkReadChannel =>
    rcases args with _ | ⟨a0, _ | _⟩ <;> simp [WitnessOp.arity] at hlen
    exact starkIo_read_channel_sound (hsio (Or.inl rfl)) ev
  | starkReadByteStream =>
    rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | _⟩⟩⟩ <;> simp [WitnessOp.arity] at hlen
    exact starkIo_read_byte_stream_sound (hsio (Or.inr rfl)) ev
  | kzgReadChannel =>
    rcases args with _ | ⟨a0, _ | _⟩ <;> simp [WitnessOp.arity] at hlen
    exact kzgIo_read_stream_sound (hkio (Or.inl rfl)) ev
  | kzgSizedChannel =>
    rcases args with _ | ⟨a0, _ | _⟩ <;> simp [WitnessOp.arity] at hlen
    obtain ⟨ext, bs, inp, lenVal, rfl, hrel, hval⟩ :=
      kzgIo_sized_channel_sound (hkio (Or.inr rfl)) ev
    exact ⟨ext, bs, ⟨inp, lenVal, rfl, hrel⟩, hval⟩
  | ixvmReadClaim =>
    rcases args with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [WitnessOp.arity] at hlen
    exact ixvmIo_read_claim_sound (hix rfl) ev
  | ixvmReadChannel =>
    rcases args with _ | ⟨ch, _ | ⟨key, _ | _⟩⟩ <;> simp [WitnessOp.arity] at hlen
    exact ixvmIo_read_info_sound (hix rfl) ev
  | ixvmReadTag =>
    rcases args with _ | ⟨ch, _ | ⟨key, _ | _⟩⟩ <;> simp [WitnessOp.arity] at hlen
    obtain ⟨rfl, n, hlt, hr⟩ := ixvmIo_read_tag_sound (hix rfl) ev
    exact ⟨Heap.Extends.refl _, [], ⟨n, hlt, hr⟩, isValidByteList_ofUInt8List []⟩
  | ixvmReadStream =>
    rcases args with _ | ⟨ch, _ | ⟨idx, _ | ⟨len, _ | _⟩⟩⟩ <;> simp [WitnessOp.arity] at hlen
    exact ixvmIo_read_stream_sound (hix rfl) ev
  | ixvmReadChannelWords | ixvmReadAuthChannel =>
    rcases args with _ | ⟨ch, _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [WitnessOp.arity] at hlen
    exact WitnessIO.ixvmIo_read_info_words_sound (hix rfl) ev
  | ixvmReadTagWords =>
    rcases args with _ | ⟨ch, _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [WitnessOp.arity] at hlen
    obtain ⟨rfl, n, hlt, hr⟩ := WitnessIO.ixvmIo_read_tag_words_sound (hix rfl) ev
    exact ⟨Heap.Extends.refl _, [], ⟨n, hlt, hr⟩, isValidByteList_ofUInt8List []⟩
  | ixvmReadAuthClaim =>
    rcases args with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [WitnessOp.arity] at hlen
    exact ixvmIo_read_claim_sound (hix rfl) ev

/-- Per-op `EvalExpr` backward soundness for `compressionOpExpr (.witness wop) xs = some e`:
unconditionally extends the heap and produces a finite valid `List UInt8` witness stream. -/
theorem evalExpr_compressionOp_witness_inv {world : World F}
    {locals : Environment F Nat} {wop : WitnessOp}
    (hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld world)
    (hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld world)
    {xs : List Expr} {e : Expr}
    (hop : compressionOpExpr (.witness wop) xs = some e)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F e) h r h') :
    ∃ (vs : List (SourceValue F)) (hm : Heap F),
      EvalArgs world [] locals (xs.map (qualifyExprF F)) h vs hm ∧
      vs.length = wop.arity ∧
      Heap.Extends hm h' ∧
      ∃ bs : List UInt8, WitnessOpResultRel F wop h' r bs ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hnotIx : wop.isIxvm = false := by
    cases hix : wop.isIxvm
    · rfl
    · simp [compressionOpExpr, hix] at hop
  simp only [compressionOpExpr, hnotIx, Bool.false_eq_true, ↓reduceIte] at hop
  split at hop
  · next hlen =>
    injection hop with he; subst he
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_witnessOp, map_qualifyExprF] at ev
    obtain ⟨vs, hm, eva, hcal⟩ := evalExpr_call_inv ev
    have hvsLen : vs.length = wop.arity := by
      have := evalArgs_length eva
      simp only [List.length_map] at this
      exact this.trans (beq_iff_eq.mp hlen)
    obtain ⟨ext, bs, hrel, hval⟩ :=
      evalFn_witnessOp_sound hsio hkio (fun h => by simp [hnotIx] at h) hvsLen hcal
    exact ⟨vs, hm, eva, hvsLen, ext, bs, hrel, hval⟩
  · cases hop

/-- Per-op function-body backward soundness for `compressionOpBody (.witness wop)` on
non-`IxVMIO` compression witness ops (`StarkIO` / `KzgIO`). -/
theorem evalExpr_compressionOpBody_witness_inv {world : World F}
    {wop : WitnessOp}
    (hnotIx : wop.isIxvm = false)
    (hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld world)
    (hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld world)
    {params : List (String × Lower.Ty)} {resultTy : Lower.Ty}
    {args : List (SourceValue F)} {body : Expr}
    (hnd : (params.map Prod.fst).Nodup)
    (hlen : args.length = params.length)
    (hbody : compressionOpBody (.witness wop) params resultTy = some body)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] ((params.map Prod.fst).zip args) (qualifyExprF F body) h r h') :
    args.length = wop.arity ∧
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, WitnessOpResultRel F wop h' r bs ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hbody' : (if params.length == wop.arity then
      some (callE wop.qualifiedCall (params.map fun p => vE p.1)) else none) = some body := by
    cases wop with
    | ixvmReadClaim | ixvmReadChannel | ixvmReadTag | ixvmReadStream
    | ixvmReadChannelWords | ixvmReadTagWords | ixvmReadAuthClaim | ixvmReadAuthChannel =>
      simp [WitnessOp.isIxvm] at hnotIx
    | starkReadChannel | starkReadByteStream | kzgReadChannel | kzgSizedChannel =>
      exact hbody
  split at hbody'
  · next hpar =>
    injection hbody' with he; subst he
    have hlenMap : (params.map Prod.fst).length = args.length := by simp [hlen]
    have hlook : ∀ k v, (k, v) ∈ (params.map Prod.fst).zip args →
        ((params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
      fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      qualifyName_witnessOp, map_qualifyExprF] at ev
    obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
    have hmapEq : (params.map fun p => vE p.1) = (params.map Prod.fst).map vE := by
      rw [List.map_map]; rfl
    rw [hmapEq] at eva
    have har : args.length = wop.arity := hlen.trans (beq_iff_eq.mp hpar)
    obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
    obtain ⟨ext, bs, hrel, hval⟩ :=
      evalFn_witnessOp_sound hsio hkio (fun h => by simp [hnotIx] at h) har hcal
    exact ⟨har, ext, bs, hrel, hval⟩
  · cases hbody'

end PerOpSoundness

/-! ## Section 4: Whole-Program Backward Simulation for `lowerCompressionOps` (`CompressionIntrinsicWorld`) -/

section WholeProgramBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- Active bindings enabled by `cfg : CompressionConfig` (matching `lowerCompressionOpsCore`). -/
def activeCompressionBindings (cfg : CompressionConfig) : List CompressionBinding :=
  cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)

/-- Reference-world semantic specification of a single `CompressionBinding` `b` in `wOrig`:
* `.field fop`: ambient prime-field semantic contract (matching `FieldLowerProof.FieldBindingSpec`).
* `.goldilocks gop`: canonical `GLF` / `ExtGL` semantic contract (`GoldilocksOpBodyRel`).
* `.blake3 bop`: call refinement from `Blake3::*` to `Prog::<b.fnName>`.
* `.witness wop`: existential valid byte-stream ingress contract (`WitnessOpResultRel` +
  `Heap.Extends` + `isValidByteList`). -/
def CompressionBindingSpec (wOrig : World F) (b : CompressionBinding) : Prop :=
  hasDoubleColon b.fnName.toList = false ∧
  match b.op with
  | .field fop =>
    if b.dropFirstParam then
      ∀ (pVal : SourceValue F) (xs : List F) (res : F) (h : Heap F),
        fop.eval xs = some res →
        EvalFn wOrig (qualified b.fnName) (pVal :: xs.map .field) h (.field res) h
    else
      ∀ (xs : List F) (res : F) (h : Heap F),
        fop.eval xs = some res →
        EvalFn wOrig (qualified b.fnName) (xs.map .field) h (.field res) h
  | .goldilocks gop =>
    b.dropFirstParam = false ∧
    ∀ (args : List (SourceValue F)) (r : SourceValue F) (h : Heap F),
      GoldilocksOpBodyRel F gop args r →
      EvalFn wOrig (qualified b.fnName) args h r h
  | .blake3 bop =>
    b.dropFirstParam = false ∧
    (bop ≠ .hashWords ∧ bop ≠ .compress ∧ bop ≠ .mmcsCompress) ∧
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F),
      args.length = bop.arity →
      EvalFn wOrig bop.qualifiedCall args h r h' →
      EvalFn wOrig (qualified b.fnName) args h r h'
  | .witness wop =>
    b.dropFirstParam = false ∧
    wop.isIxvm = false ∧
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F) (bs : List UInt8),
      args.length = wop.arity →
      Heap.Extends h h' →
      WitnessOpResultRel F wop h' r bs →
      isValidByteList (bs.map UInt8.toNat) →
      EvalFn wOrig (qualified b.fnName) args h r h'

/-- Demand-gated compression-intrinsic contract world for `lowerCompressionOps`:
each library family's contract is required only when an active binding uses that family. -/
structure CompressionIntrinsicWorld (wOrig : World F) (active : List CompressionBinding) : Prop where
  fieldsIsZero : (∃ b ∈ active, ∃ fop, b.op = .field fop) → FieldsIsZeroSpec wOrig
  goldilocks : (∃ b ∈ active, ∃ gop, b.op = .goldilocks gop) → GoldilocksContracts wOrig
  blake3 : (∃ b ∈ active,
    (∃ bop, b.op = .blake3 bop) ∨
    b.op = .witness .ixvmReadAuthClaim ∨
    b.op = .witness .ixvmReadAuthChannel) → Blake3Contracts wOrig
  starkIO : (∃ b ∈ active, b.op = .witness .starkReadChannel ∨ b.op = .witness .starkReadByteStream) →
    StarkIOWorld wOrig
  kzgIO : (∃ b ∈ active, b.op = .witness .kzgReadChannel ∨ b.op = .witness .kzgSizedChannel) →
    KzgIOWorld wOrig
  ixvmIO : (∃ b ∈ active, ∃ wop, b.op = .witness wop ∧ wop.isIxvm = true) →
    IxVMIOWorld wOrig
  bindings_ok : ∀ b ∈ active, CompressionBindingSpec wOrig b

/-- Convenience constructor supplying all six library contracts unconditionally. -/
theorem CompressionIntrinsicWorld.ofAll {wOrig : World F} {active : List CompressionBinding}
    (hiz : FieldsIsZeroSpec wOrig)
    (hgl : GoldilocksContracts wOrig)
    (hb3 : Blake3Contracts wOrig)
    (hsio : StarkIOWorld wOrig)
    (hkio : KzgIOWorld wOrig)
    (hixio : IxVMIOWorld wOrig)
    (hbind : ∀ b ∈ active, CompressionBindingSpec wOrig b) :
    CompressionIntrinsicWorld wOrig active where
  fieldsIsZero := fun _ => hiz
  goldilocks := fun _ => hgl
  blake3 := fun _ => hb3
  starkIO := fun _ => hsio
  kzgIO := fun _ => hkio
  ixvmIO := fun _ => hixio
  bindings_ok := hbind

private theorem qualifyName_eq_qualified_of_false {nm : String}
    (h : hasDoubleColon nm.toList = false) :
    qualifyName nm = qualified nm := by
  simp [qualifyName, h]

private theorem evalArgs_lift_forall2 {wOrig : World F} {locals : Environment F Nat} :
    ∀ {xs xs' : List Expr}
      (_hrel : List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
      {h h' : Heap F} {vs : List (SourceValue F)},
      EvalArgs wOrig [] locals (xs'.map (qualifyExprF F)) h vs h' →
      EvalArgs wOrig [] locals (xs.map (qualifyExprF F)) h vs h'
  | [], [], .nil, _, _, _, ev => by cases ev; exact .nil
  | _ :: _, _ :: _, .cons hhd htl, _, _, _, ev => by
    cases ev with
    | cons evhd evtl => exact .cons (hhd _ _ _ evhd) (evalArgs_lift_forall2 htl evtl)

private theorem selectArm_lift_backward {wOrig : World F} {h : Heap F}
    {v : SourceValue F} :
    ∀ {arms arms' : List (Pat × Expr)}
      (_hrel : List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2) arms arms')
      {bs : Environment F Nat} {body' : Aiur.Generic.Expr F},
      SourceSemantics.selectArm wOrig [] h v
        (arms'.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (bs, body')) →
      ∃ body : Aiur.Generic.Expr F,
        SourceSemantics.selectArm wOrig [] h v
          (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
          .ok (some (bs, body)) ∧
        ∀ loc h1 h2 r,
          EvalExpr wOrig [] loc body' h1 r h2 →
          EvalExpr wOrig [] loc body h1 r h2
  | [], [], .nil, _, _, hsel => by simp [SourceSemantics.selectArm] at hsel
  | (p1, b1) :: tl, (p2, b2) :: tl', .cons hhd htl, bs, body', hsel => by
    obtain ⟨rfl, hb⟩ := hhd
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind] at hsel ⊢
    cases hm : wOrig.matchPattern [] h (qualifyPatF F p1) v with
    | error _ => rw [hm] at hsel; cases hsel
    | ok o =>
      rw [hm] at hsel
      cases o with
      | some binds =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hsel
        obtain ⟨rfl, rfl⟩ := hsel
        exact ⟨qualifyExprF F b1, rfl, fun loc h1 h2 r ev => hb loc h1 h2 r ev⟩
      | none => exact selectArm_lift_backward htl hsel

/-- Backward soundness of local call-site intrinsic lowering `lowerCompressionCall`. -/
private theorem evalExpr_lowerCompressionCall_backward {wOrig : World F}
    {bindings : List CompressionBinding} {inlineOps : Bool}
    (hspec : CompressionIntrinsicWorld wOrig bindings)
    {locals : Environment F Nat} {nm : String} {targs : Option (List Lower.Ty)}
    {xs xs' : List Expr}
    (hrel : List.Forall₂ (fun x x' =>
      ∀ h h' r,
        EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
        EvalExpr wOrig [] locals (qualifyExprF F x) h r h') xs xs')
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr wOrig [] locals
      (qualifyExprF F (lowerCompressionCall bindings inlineOps nm targs xs xs')) h r h') :
    EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
  have hfallback :
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs')) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F (.call nm targs xs)) h r h' := by
    intro evc
    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF] at evc ⊢
    cases evc with
    | call ea ef => exact .call (evalArgs_lift_forall2 hrel ea) ef
  unfold lowerCompressionCall at ev
  by_cases hcond : (inlineOps && targs == some []) = true
  · simp only [hcond, ↓reduceIte] at ev
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨_, rfl⟩ := hcond
    cases hfind : bindings.find? (·.fnName == nm) with
    | none => rw [hfind] at ev; exact hfallback ev
    | some b =>
      rw [hfind] at ev
      have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
      have hbNm : b.fnName = nm := by
        have := List.find?_some hfind
        simpa [beq_iff_eq] using this
      have hbSpec := hspec.bindings_ok b hbMem
      have hqn : qualifyName nm = qualified b.fnName := by
        rw [← hbNm]; exact qualifyName_eq_qualified_of_false hbSpec.1
      have hInst : instanceName [] (qualified b.fnName) (some []) = qualified b.fnName := by
        simp [instanceName, Instance.symbol]
      cases hinl : b.canInline with
      | false =>
        simp only [hinl, Bool.not_false, ↓reduceIte] at ev
        exact hfallback ev
      | true =>
        simp only [hinl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
        cases hopB : b.op with
        | goldilocks gop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at ev
          by_cases hext : (gop.isExt || gop == .toU64Bytes) = true
          · simp only [hext, ↓reduceIte] at ev; exact hfallback ev
          · simp only [hext, Bool.false_eq_true, ↓reduceIte] at ev
            cases he : compressionOpExpr (.goldilocks gop) xs' with
            | none => rw [he] at ev; exact hfallback ev
            | some e =>
              rw [he] at ev
              have hgl := hspec.goldilocks ⟨b, hbMem, gop, hopB⟩
              obtain ⟨vs, eva', hglRel⟩ := evalExpr_compressionOp_goldilocks_inv hgl he ev
              have eva := evalArgs_lift_forall2 hrel eva'
              have hfn := hbSpec.2.2 vs r h' (goldilocksOpExprRel_toBodyRel hglRel)
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
                Option.map_some, List.map_nil]
              exact .call eva (by rwa [hInst])
        | field fop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at ev
          have hiz := hspec.fieldsIsZero ⟨b, hbMem, fop, hopB⟩
          cases hdrop : b.dropFirstParam
          · simp only [hdrop, Bool.not_false, ↓reduceIte] at ev
            cases he : compressionOpExpr (.field fop) xs' with
            | none => rw [he] at ev; exact hfallback ev
            | some e =>
              rw [he] at ev
              obtain ⟨vs, res, eva', hev, rfl⟩ := evalExpr_fieldOpExpr_inv_field hiz he ev
              have eva := evalArgs_lift_forall2 hrel eva'
              have hfn := hbSpec.2
              simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hfn
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
                Option.map_some, List.map_nil]
              exact .call eva (by rw [hInst]; exact hfn vs res h' hev)
          · simp only [hdrop, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ev
            cases hrel with
            | nil => exact hfallback ev
            | cons _hhd htl =>
              rename_i hd hd' tl rest'
              cases hd with
              | literal n =>
                dsimp only at ev
                cases he : compressionOpExpr (.field fop) rest' with
                | none => rw [he] at ev; exact hfallback ev
                | some e =>
                  rw [he] at ev
                  obtain ⟨vs, res, evaRest', hev, rfl⟩ := evalExpr_fieldOpExpr_inv_field hiz he ev
                  have evaRest := evalArgs_lift_forall2 htl evaRest'
                  have hfn := hbSpec.2
                  simp only [hdrop, ↓reduceIte] at hfn
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                    List.map, map_qualifyExprF, hqn, Option.map_some]
                  exact .call (.cons .literal evaRest)
                    (by rw [hInst]; exact hfn (.field (n : F)) vs res h' hev)
              | _ => dsimp only at ev; exact hfallback ev
        | blake3 bop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at ev
          cases he : compressionOpExpr (.blake3 bop) xs' with
          | none => rw [he] at ev; exact hfallback ev
          | some e =>
            rw [he] at ev
            obtain ⟨vs, hm, eva', hlen, hcal⟩ := evalExpr_compressionOp_blake3_inv he ev
            have eva := evalArgs_lift_forall2 hrel eva'
            have hfn := hbSpec.2.2.2 vs hm h' r hlen hcal
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
              Option.map_some, List.map_nil]
            exact .call eva (by rwa [hInst])
        | witness wop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at ev
          cases he : compressionOpExpr (.witness wop) xs' with
          | none => rw [he] at ev; exact hfallback ev
          | some e =>
            rw [he] at ev
            have hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld wOrig :=
              fun hw => hspec.starkIO ⟨b, hbMem, hw.imp
                (fun h1 => hopB.trans (congrArg CompressionOp.witness h1))
                (fun h2 => hopB.trans (congrArg CompressionOp.witness h2))⟩
            have hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld wOrig :=
              fun hw => hspec.kzgIO ⟨b, hbMem, hw.imp
                (fun h1 => hopB.trans (congrArg CompressionOp.witness h1))
                (fun h2 => hopB.trans (congrArg CompressionOp.witness h2))⟩
            obtain ⟨vs, hm, eva', hlen, ext, bs, hrelW, hval⟩ :=
              evalExpr_compressionOp_witness_inv hsio hkio he ev
            have eva := evalArgs_lift_forall2 hrel eva'
            have hfn := hbSpec.2.2.2 vs hm h' r bs hlen ext hrelW hval
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, map_qualifyExprF, hqn,
              Option.map_some, List.map_nil]
            exact .call eva (by rwa [hInst])
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at ev
    exact hfallback ev

mutual

/-- **Core Expression Backward Simulation for `lowerCompressionExpr`**:
any `EvalExpr` derivation of `lowerCompressionExpr bindings inlineOps e` in `wOrig`
lifts back to `EvalExpr` of `e` in `wOrig`. -/
theorem evalExpr_lowerCompressionExpr_backward {wOrig : World F}
    {bindings : List CompressionBinding} {inlineOps : Bool}
    (hspec : CompressionIntrinsicWorld wOrig bindings) :
    ∀ (e : Expr) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F),
      EvalExpr wOrig [] locals
        (qualifyExprF F (lowerCompressionExpr bindings inlineOps e)) h r h' →
      EvalExpr wOrig [] locals (qualifyExprF F e) h r h'
  | .call nm targs xs, locals, h, h', r, ev =>
    evalExpr_lowerCompressionCall_backward hspec
      (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ev
  | .tuple xs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | tuple ea =>
      exact .tuple (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ea)
  | .array xs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | array ea =>
      exact .array (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ea)
  | .construct ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | construct ea =>
      exact .construct (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ea)
  | .constructAs ty targs nm xs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | constructAs ea =>
      exact .constructAs (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ea)
  | .record ty fs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | record ea =>
      exact .record (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec fs locals) ea)
  | .update ty fs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | update ea hu =>
      exact .update (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec fs locals) ea) hu
  | .builtin op xs, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyExprF] at ev ⊢
    cases ev with
    | builtin ea ha =>
      exact .builtin (evalArgs_lift_forall2 (evalExpr_lowerCompressionExprList_forall2 hspec xs locals) ea) ha
  | .repeat x n, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | «repeat» evx => exact .«repeat» (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx)
  | .index x i, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | index evx hp => exact .index (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hp
  | .slice x a b, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | slice evx hs => exact .slice (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hs
  | .member x f, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | member evx hm => exact .member (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hm
  | .project x i, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | project evx hp => exact .project (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hp
  | .store x, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | store evx => exact .store (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx)
  | .load x, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | load evx hl => exact .load (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hl
  | .hint ty x ch, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | hint evx ht => exact .hint (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) ht
  | .neg x, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | neg evx ho => exact .neg (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) ho
  | .binary op x y, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | binary evl evr ho =>
      exact .binary (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evl)
        (evalExpr_lowerCompressionExpr_backward hspec y locals _ _ _ evr) ho
  | .letValue pat x b, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
    cases ev with
    | letValue evx hm evb =>
      exact .letValue (evalExpr_lowerCompressionExpr_backward hspec x locals _ _ _ evx) hm
        (evalExpr_lowerCompressionExpr_backward hspec b _ _ _ _ evb)
  | .matchValue s arms, locals, h, h', r, ev => by
    simp only [lowerCompressionExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
      map_qualifyArmsF] at ev ⊢
    cases ev with
    | matchValue evs hsel evbr =>
      obtain ⟨body, hsel', hbr⟩ :=
        selectArm_lift_backward (evalExpr_lowerCompressionArms_forall2 hspec arms) hsel
      exact .matchValue (evalExpr_lowerCompressionExpr_backward hspec s locals _ _ _ evs)
        hsel' (hbr _ _ _ _ evbr)
  | .literal _, _, _, _, _, ev => ev
  | .var _, _, _, _, _, ev => ev
  | .global _ _, _, _, _, _, ev => ev
  | .control _ _, _, _, _, _, ev => ev

theorem evalExpr_lowerCompressionExprList_forall2 {wOrig : World F}
    {bindings : List CompressionBinding} {inlineOps : Bool}
    (hspec : CompressionIntrinsicWorld wOrig bindings) :
    ∀ (xs : List Expr) (locals : Environment F Nat),
      List.Forall₂ (fun x x' =>
        ∀ h h' r,
          EvalExpr wOrig [] locals (qualifyExprF F x') h r h' →
          EvalExpr wOrig [] locals (qualifyExprF F x) h r h')
        xs (lowerCompressionExprList bindings inlineOps xs)
  | [], _ => .nil
  | x :: xs, locals =>
    .cons (fun h h' r ev => evalExpr_lowerCompressionExpr_backward hspec x locals h h' r ev)
      (evalExpr_lowerCompressionExprList_forall2 hspec xs locals)

theorem evalExpr_lowerCompressionArms_forall2 {wOrig : World F}
    {bindings : List CompressionBinding} {inlineOps : Bool}
    (hspec : CompressionIntrinsicWorld wOrig bindings) :
    ∀ (arms : List (Pat × Expr)),
      List.Forall₂ (fun a a' => a.1 = a'.1 ∧
        ∀ bs h1 h2 r,
          EvalExpr wOrig [] bs (qualifyExprF F a'.2) h1 r h2 →
          EvalExpr wOrig [] bs (qualifyExprF F a.2) h1 r h2)
        arms (lowerCompressionArms bindings inlineOps arms)
  | [] => .nil
  | (_, b) :: rest =>
    .cons ⟨rfl, fun bs h1 h2 r ev => evalExpr_lowerCompressionExpr_backward hspec b bs h1 h2 r ev⟩
      (evalExpr_lowerCompressionArms_forall2 hspec rest)

end

/-- Function-level backward simulation for `lowerCompressionFn`. -/
theorem evalExpr_lowerCompressionFn_backward {wOrig : World F}
    {bindings : List CompressionBinding} {inlineOps : Bool}
    (hspec : CompressionIntrinsicWorld wOrig bindings)
    {f : Fn}
    (hOrigHas : WorldHasFn wOrig (qualified f.name) (f.params.map Prod.fst) (qualifyExprF F f.body))
    (hOrigPlain : isPlainExpr f.body = true)
    (hnd : (f.params.map Prod.fst).Nodup)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hlen : args.length = f.params.length)
    (ev : EvalExpr wOrig [] ((f.params.map Prod.fst).zip args)
      (qualifyExprF F (lowerCompressionFn bindings inlineOps f).body) h r h') :
    EvalExpr wOrig [] ((f.params.map Prod.fst).zip args) (qualifyExprF F f.body) h r h' := by
  have hplainQ : isPlainExpr (qualifyExprF F f.body) = true := by
    rw [isPlainExpr_qualifyExprF]; exact hOrigPlain
  unfold lowerCompressionFn at ev
  cases hfind : bindings.find? (·.fnName == f.name) with
  | none =>
    rw [hfind] at ev
    exact evalExpr_lowerCompressionExpr_backward hspec f.body _ h h' r ev
  | some b =>
    rw [hfind] at ev
    dsimp only at ev
    by_cases htp : f.typeParams.isEmpty = true
    · simp only [htp, ↓reduceIte] at ev
      cases hbody : compressionOpBody b.op
          (if b.dropFirstParam then f.params.drop 1 else f.params) f.result with
      | none =>
        rw [hbody] at ev
        exact evalExpr_lowerCompressionExpr_backward hspec f.body _ h h' r ev
      | some body' =>
        rw [hbody] at ev
        have hbMem : b ∈ bindings := List.mem_of_find?_eq_some hfind
        have hbNm : b.fnName = f.name := by
          have := List.find?_some hfind
          simpa [beq_iff_eq] using this
        have hbSpec := hspec.bindings_ok b hbMem
        cases hopB : b.op with
        | field fop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at hbody
          have hiz := hspec.fieldsIsZero ⟨b, hbMem, fop, hopB⟩
          have hbodyF : fieldOpBody fop
              (if b.dropFirstParam then (f.params.map Prod.fst).drop 1 else f.params.map Prod.fst) =
              some body' := by
            cases hdrop : b.dropFirstParam
            · simp only [hdrop, Bool.false_eq_true, ↓reduceIte, compressionOpBody] at hbody ⊢
              split at hbody
              · exact hbody
              · cases hbody
            · simp only [hdrop, ↓reduceIte, compressionOpBody, List.map_drop] at hbody ⊢
              split at hbody
              · exact hbody
              · cases hbody
          obtain ⟨xs, res, hargs, hev, rfl, rfl⟩ :=
            evalExpr_fieldOpBody_inv_field hiz hnd (by simpa using hlen) hbodyF ev
          have hfnOrig : EvalFn wOrig (qualified f.name) args h' (.field res) h' := by
            rw [← hbNm]
            have h2 := hbSpec.2
            cases hdrop : b.dropFirstParam
            · simp only [hdrop, Bool.false_eq_true, ↓reduceIte] at hargs h2
              rw [hargs]; exact h2 xs res h' hev
            · simp only [hdrop, ↓reduceIte] at hargs h2
              obtain ⟨pVal, rfl⟩ := hargs; exact h2 pVal xs res h' hev
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
        | goldilocks gop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at hbody
          have hdropF : b.dropFirstParam = false := hbSpec.2.1
          simp only [hdropF, Bool.false_eq_true, ↓reduceIte] at hbody
          have hgl := hspec.goldilocks ⟨b, hbMem, gop, hopB⟩
          obtain ⟨hglRel, rfl⟩ :=
            evalExpr_compressionOpBody_goldilocks_inv hgl hnd hlen hbody ev
          have hfnOrig : EvalFn wOrig (qualified f.name) args h' r h' := by
            rw [← hbNm]; exact hbSpec.2.2 args r h' hglRel
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
        | blake3 bop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at hbody
          have hdropF : b.dropFirstParam = false := hbSpec.2.1
          have hneHW : bop ≠ .hashWords := hbSpec.2.2.1.1
          have hneC : bop ≠ .compress := hbSpec.2.2.1.2.1
          have hneM : bop ≠ .mmcsCompress := hbSpec.2.2.1.2.2
          simp only [hdropF, Bool.false_eq_true, ↓reduceIte] at hbody
          have ⟨hpar, he⟩ : f.params.length = bop.arity ∧
              body' = callE bop.qualifiedCall (f.params.map fun p => vE p.1) := by
            cases bop with
            | hashWords => exact absurd rfl hneHW
            | compress => exact absurd rfl hneC
            | mmcsCompress => exact absurd rfl hneM
            | hash => exact compressionOpBody_blake3_hash_nil f.params f.result hbody
            | compressInit | packDigest =>
              simp only [compressionOpBody] at hbody
              split at hbody
              · next hlenEq =>
                injection hbody with hEq
                exact ⟨beq_iff_eq.mp hlenEq, hEq.symm⟩
              · cases hbody
          subst he
          have hlenMap : (f.params.map Prod.fst).length = args.length := by simp [hlen]
          have hlook : ∀ k v, (k, v) ∈ (f.params.map Prod.fst).zip args →
              ((f.params.map Prod.fst).zip args).find? (·.1 == k) = some (k, v) :=
            fun _ _ hm => find_zip_nodup_mem hnd hlenMap hm
          simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            qualifyName_blake3Op, map_qualifyExprF] at ev
          obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
          have hmapEq : (f.params.map fun p => vE p.1) = (f.params.map Prod.fst).map vE := by
            rw [List.map_map]; rfl
          rw [hmapEq] at eva
          have har : args.length = bop.arity := hlen.trans hpar
          obtain ⟨rfl, rfl⟩ := evalArgs_paramVars_inv hlook hlenMap eva
          have hfnOrig : EvalFn wOrig (qualified f.name) vals hm r h' := by
            rw [← hbNm]; exact hbSpec.2.2.2 vals hm h' r har hcal
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
        | witness wop =>
          simp only [CompressionBindingSpec, hopB] at hbSpec
          simp only [hopB] at hbody
          have hdropF : b.dropFirstParam = false := hbSpec.2.1
          have hnotIx : wop.isIxvm = false := hbSpec.2.2.1
          simp only [hdropF, Bool.false_eq_true, ↓reduceIte] at hbody
          have hsio : (wop = .starkReadChannel ∨ wop = .starkReadByteStream) → StarkIOWorld wOrig :=
            fun hw => hspec.starkIO ⟨b, hbMem, hw.imp
              (fun h1 => hopB.trans (congrArg CompressionOp.witness h1))
              (fun h2 => hopB.trans (congrArg CompressionOp.witness h2))⟩
          have hkio : (wop = .kzgReadChannel ∨ wop = .kzgSizedChannel) → KzgIOWorld wOrig :=
            fun hw => hspec.kzgIO ⟨b, hbMem, hw.imp
              (fun h1 => hopB.trans (congrArg CompressionOp.witness h1))
              (fun h2 => hopB.trans (congrArg CompressionOp.witness h2))⟩
          obtain ⟨har, ext, bs, hrelW, hval⟩ :=
            evalExpr_compressionOpBody_witness_inv hnotIx hsio hkio hnd hlen hbody ev
          have hfnOrig : EvalFn wOrig (qualified f.name) args h r h' := by
            rw [← hbNm]; exact hbSpec.2.2.2 args h h' r bs har ext hrelW hval
          exact (evalFn_plain_inv hOrigHas hplainQ hfnOrig).2
    · simp only [htp, Bool.false_eq_true, ↓reduceIte] at ev
      exact evalExpr_lowerCompressionExpr_backward hspec f.body _ h h' r ev

private theorem lowerCompressionFn_name_params (bindings : List CompressionBinding)
    (inlineOps : Bool) (f : Fn) :
    (lowerCompressionFn bindings inlineOps f).name = f.name ∧
    (lowerCompressionFn bindings inlineOps f).params = f.params := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **Program-Level Backward Soundness for `lowerCompressionOpsCore`** over arbitrary
`[Field F] [DecidableEq F]`: every `EvalFn` derivation in the compression-lowered world
`wOpt` simulates backward to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerCompressionOpsCore_backward {wOpt wOrig : World F}
    {cfg : CompressionConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  rw [lowerCompressionOpsCore_nil_enums hNoEnums] at hOptHas hExt
  dsimp only at hOptHas hExt
  by_cases hempty : (activeCompressionBindings cfg).isEmpty = true
  · have he : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).isEmpty = true := hempty
    simp only [he, ↓reduceIte] at hOptHas hExt
    have hsub : WorldSub wOpt wOrig := by
      refine ⟨haux, fun nm' args' res hprep => ?_⟩
      by_cases hex : ∃ f ∈ fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨types, locals, body⟩
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f hf args' types locals body hprep
        exact hOrigProv f hf args' hlen
      · exact hExt nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    exact evalFn_of_worldSub hsub ev
  · have he : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).isEmpty = false :=
      Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt
    set active := activeCompressionBindings cfg
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params)
        fns (fns.map (lowerCompressionFn active cfg.inlineOps)) := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ => lowerCompressionFn_name_params active cfg.inlineOps f
    have hPlainOpt : ∀ f' ∈ fns.map (lowerCompressionFn active cfg.inlineOps),
        isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerCompressionFn_plain active cfg.inlineOps [] none (hPlain f hf)
    have hUnique : ∀ f g, f ∈ fns → g ∈ fns → f.name = g.name → f = g := by
      clear hrel hPlainOpt hOptHas hOrigHas hOrigProv hExt hspec ev haux hndParams hPlain hempty he hNoEnums
      induction fns with
      | nil => intro _ _ hf; cases hf
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hndNames
        intro f g hf hg hnm
        rcases List.mem_cons.mp hf with rfl | hft <;> rcases List.mem_cons.mp hg with rfl | hgt
        · rfl
        · exfalso; exact hndNames.1 (hnm ▸ List.mem_map.mpr ⟨g, hgt, rfl⟩)
        · exfalso; exact hndNames.1 (hnm.symm ▸ List.mem_map.mpr ⟨f, hft, rfl⟩)
        · exact ih hndNames.2 f g hft hgt hnm
    refine world_transformBodies_backward haux hrel hOptHas hOrigProv hExt hPlainOpt ?_ ev
    intro f f' hf hf' hnm _ args' h1 r1 h2 hlen evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerCompressionFn_name_params active cfg.inlineOps g).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    exact evalExpr_lowerCompressionFn_backward hspec (hOrigHas g hg) (hPlain g hg)
      (hndParams g hg) hlen evBody

/-- **End-to-End Whole-Program Backward Soundness for `lowerCompressionOps` + `pruneUnreachable`**
over arbitrary `[Field F] [DecidableEq F]`:
composes `InlineFuseProof.pruneUnreachable_backward` with `lowerCompressionOpsCore_backward`,
simulating every `EvalFn` derivation in the final pruned compression-lowered world `wPruned`
back to `EvalFn` in the pre-intrinsic world `wOrig`. -/
theorem lowerCompressionOps_backward {wPruned wMid wOrig : World F}
    {cfg : CompressionConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerCompressionOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerCompressionOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact lowerCompressionOpsCore_backward hNoEnums hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hspec evMid

/-! ### 4.1 General Enum-Enabled Backward Soundness (Removing `noEnums : cfg.enums = []`) -/

/-- Exact adapter helper list appended by `lowerCompressionOpsCore cfg fns` (empty when no
active binding exists or when `cfg.enums = []`). -/
def compressionAdapters (cfg : CompressionConfig) (fns : List Fn) : List Fn :=
  let active := activeCompressionBindings cfg
  if active.isEmpty then []
  else
    let objBL := inferObjByteListDesc? cfg.enums fns (active.map fun b => (b.fnName, b.op))
    demandedAdapterFns cfg.enums active fns objBL

theorem compressionAdapters_nil_enums {cfg : CompressionConfig} (h : cfg.enums = [])
    (fns : List Fn) : compressionAdapters cfg fns = [] := by
  unfold compressionAdapters; dsimp only
  split
  · rfl
  · simp [h, inferObjByteListDesc?_nil, demandedAdapterFns_nil]

theorem mem_compressionAdapters_prefix {cfg : CompressionConfig} {fns : List Fn} {a : Fn}
    (ha : a ∈ compressionAdapters cfg fns) :
    a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_'] := by
  unfold compressionAdapters at ha; dsimp only at ha
  split at ha
  · cases ha
  · exact mem_demandedAdapterFns_prefix ha

theorem mem_compressionAdapters_not_mem_fns {cfg : CompressionConfig} {fns : List Fn} {a : Fn}
    (ha : a ∈ compressionAdapters cfg fns) :
    ∀ f ∈ fns, a.name ≠ f.name := by
  unfold compressionAdapters at ha; dsimp only at ha
  split at ha
  · cases ha
  · exact mem_demandedAdapterFns_not_mem_fns ha

theorem entryName_ne_compressionAdapter {cfg : CompressionConfig} {fns : List Fn} (i : Nat)
    {a : Fn} (ha : a ∈ compressionAdapters cfg fns) :
    qualified a.name ≠ qualified (entryName i) := by
  unfold compressionAdapters at ha; dsimp only at ha
  split at ha
  · cases ha
  · exact entryName_ne_demandedAdapter i ha

theorem qualified_adapter_prefix {a : Fn}
    (hp : a.name.toList.take 6 = ['_', 'i', 'x', 'v', 'm', '_']) :
    (qualified a.name).toList.take 12 =
      ['P', 'r', 'o', 'g', ':', ':', '_', 'i', 'x', 'v', 'm', '_'] := by
  simp only [qualified, moduleName, String.toList_append]
  have h1 : ("Prog".toList ++ "::".toList) = ['P', 'r', 'o', 'g', ':', ':'] := rfl
  rw [h1]
  simp only [List.cons_append, List.nil_append, List.take_succ_cons]
  exact congrArg (fun l => 'P' :: 'r' :: 'o' :: 'g' :: ':' :: ':' :: l) hp

/-- Executable predicate: `nm` is not equal to any qualified adapter name in `adapters`. -/
def notAdapterCall (adapters : List Fn) (nm : String) : Bool :=
  adapters.all fun a => qualified a.name != nm

theorem notAdapterCall_iff {adapters : List Fn} {nm : String} :
    notAdapterCall adapters nm = true ↔ ∀ a ∈ adapters, qualified a.name ≠ nm := by
  simp [notAdapterCall, List.all_eq_true]

theorem notAdapterCall_nil (nm : String) : notAdapterCall [] nm = true := rfl

mutual

/-- Executable check that every `.call` inside an `Aiur.Generic.Expr F` (evaluated under
type environment `types`) satisfies `p (instanceName types name targs) = true`. -/
def exprCallsOk (types : Aiur.Generic.SourceSemantics.Types) (p : String → Bool) :
    Aiur.Generic.Expr F → Bool
  | .call nm targs xs => p (instanceName types nm targs) && exprListCallsOk types p xs
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsOk types p xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => exprCallsOk types p x
  | .binary _ x y => exprCallsOk types p x && exprCallsOk types p y
  | .letValue _ x b => exprCallsOk types p x && exprCallsOk types p b
  | .matchValue s arms => exprCallsOk types p s && exprArmsCallsOk types p arms
  | .literal _ | .var _ | .global _ _ => true

def exprListCallsOk (types : Aiur.Generic.SourceSemantics.Types) (p : String → Bool) :
    List (Aiur.Generic.Expr F) → Bool
  | [] => true
  | x :: xs => exprCallsOk types p x && exprListCallsOk types p xs

def exprArmsCallsOk (types : Aiur.Generic.SourceSemantics.Types) (p : String → Bool) :
    List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F) → Bool
  | [] => true
  | (_, b) :: rest => exprCallsOk types p b && exprArmsCallsOk types p rest

end

section
omit [Field F] [DecidableEq F]

mutual

theorem exprCallsOk_true_of_all {types : Aiur.Generic.SourceSemantics.Types}
    {p : String → Bool} (hp : ∀ nm, p nm = true) :
    ∀ e : Aiur.Generic.Expr F, exprCallsOk types p e = true
  | .call nm targs xs => by
    simp [exprCallsOk, hp (instanceName types nm targs), exprListCallsOk_true_of_all hp xs]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => exprListCallsOk_true_of_all hp xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => exprCallsOk_true_of_all hp x
  | .binary _ x y => by simp [exprCallsOk, exprCallsOk_true_of_all hp x, exprCallsOk_true_of_all hp y]
  | .letValue _ x b => by simp [exprCallsOk, exprCallsOk_true_of_all hp x, exprCallsOk_true_of_all hp b]
  | .matchValue s arms => by
    simp [exprCallsOk, exprCallsOk_true_of_all hp s, exprArmsCallsOk_true_of_all hp arms]
  | .literal _ | .var _ | .global _ _ => rfl

theorem exprListCallsOk_true_of_all {types : Aiur.Generic.SourceSemantics.Types}
    {p : String → Bool} (hp : ∀ nm, p nm = true) :
    ∀ xs : List (Aiur.Generic.Expr F), exprListCallsOk types p xs = true
  | [] => rfl
  | x :: xs => by simp [exprListCallsOk, exprCallsOk_true_of_all hp x, exprListCallsOk_true_of_all hp xs]

theorem exprArmsCallsOk_true_of_all {types : Aiur.Generic.SourceSemantics.Types}
    {p : String → Bool} (hp : ∀ nm, p nm = true) :
    ∀ arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F), exprArmsCallsOk types p arms = true
  | [] => rfl
  | (_, b) :: rest => by
    simp [exprArmsCallsOk, exprCallsOk_true_of_all hp b, exprArmsCallsOk_true_of_all hp rest]

end

end

omit [Field F] in
private theorem selectArm_callsOk {w : World F} {types : Aiur.Generic.SourceSemantics.Types}
    {p : String → Bool} {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      exprArmsCallsOk types p arms = true →
      SourceSemantics.selectArm w types h v arms = .ok (some (bs, body)) →
      exprCallsOk types p body = true
  | [], _, _, _, hs => by simp [SourceSemantics.selectArm] at hs
  | (pat, b) :: rest, bs, body, hok, hs => by
    simp only [exprArmsCallsOk, Bool.and_eq_true] at hok
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern types h pat v with
    | error _ => rw [hm] at hs; cases hs
    | ok o =>
      rw [hm] at hs
      cases o with
      | some binds =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        exact hok.1
      | none => exact selectArm_callsOk hok.2 hs

mutual

/-- Guarded depth-indexed world transfer: transfers `EvalExprN` from `w1` to `w2` when every
call reachable in `e` (and constants in `w1`) satisfies `p`. -/
theorem evalExprN_transfer_world_guarded {w1 w2 : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld w1 w2)
    (hconst : ∀ nm ty pat body, w1.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h', p nm = true →
      Backward.EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Aiur.Generic.SourceSemantics.Types} {locals : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      exprCallsOk types p e = true →
      Backward.EvalExprN w1 d types locals e h r h' →
      EvalExpr w2 types locals e h r h'
  | _, _, _, _, _, _, _, .literal => .literal
  | _, _, _, _, _, _, _, .var hl => .var hl
  | _, _, _, _, _, _, _, .global hl hi v =>
    .global (by rw [← haux.constant_eq]; exact hl) hi
      (evalExprN_transfer_world_guarded haux hconst hcall (hconst _ _ _ _ hl hi) v)
  | _, _, _, _, _, _, hok, .tuple xs =>
    .tuple (evalArgsN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, hok, .array xs =>
    .array (evalArgsN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, hok, .repeat v =>
    .repeat (evalExprN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, hok, .index v hp =>
    .index (evalExprN_transfer_world_guarded haux hconst hcall hok v) hp
  | _, _, _, _, _, _, hok, .slice v hs =>
    .slice (evalExprN_transfer_world_guarded haux hconst hcall hok v) hs
  | _, _, _, _, _, _, hok, .builtin xs ha =>
    .builtin (evalArgsN_transfer_world_guarded haux hconst hcall hok xs) ha
  | _, _, _, _, _, _, hok, .update xs ha =>
    .update (evalArgsN_transfer_world_guarded haux hconst hcall hok xs) ha
  | _, _, _, _, _, _, hok, .record xs =>
    .record (evalArgsN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, hok, .member v hp =>
    .member (evalExprN_transfer_world_guarded haux hconst hcall hok v) hp
  | _, _, _, _, _, _, hok, .construct xs =>
    .construct (evalArgsN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, hok, .constructAs xs =>
    .constructAs (evalArgsN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, hok, .project v hp =>
    .project (evalExprN_transfer_world_guarded haux hconst hcall hok v) hp
  | _, _, _, _, _, _, hok, .letValue v hm b => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .letValue (evalExprN_transfer_world_guarded haux hconst hcall hok.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExprN_transfer_world_guarded haux hconst hcall hok.2 b)
  | _, _, _, _, _, _, hok, .store v =>
    .store (evalExprN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, hok, .load v hl =>
    .load (evalExprN_transfer_world_guarded haux hconst hcall hok v) hl
  | _, _, _, _, _, _, hok, .hint k ht => by
    simp only [exprCallsOk] at hok
    exact .hint (evalExprN_transfer_world_guarded haux hconst hcall hok k)
      (by rw [← haux.typed_eq]; exact ht)
  | _, _, _, _, _, _, hok, .neg v hop =>
    .neg (evalExprN_transfer_world_guarded haux hconst hcall hok v) hop
  | _, _, _, _, _, _, hok, .binary l r hop => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .binary (evalExprN_transfer_world_guarded haux hconst hcall hok.1 l)
      (evalExprN_transfer_world_guarded haux hconst hcall hok.2 r) hop
  | _, _, _, _, _, _, hok, .call hlt xs cal => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .call (evalArgsN_transfer_world_guarded haux hconst hcall hok.2 xs)
      (hcall _ hlt _ _ _ _ _ hok.1 cal)
  | _, _, _, _, _, _, hok, .matchValue v hs b => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .matchValue (evalExprN_transfer_world_guarded haux hconst hcall hok.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExprN_transfer_world_guarded haux hconst hcall (selectArm_callsOk hok.2 hs) b)
  | _, _, _, _, _, _, hok, .block b =>
    .block (evalExprN_transfer_world_guarded haux hconst hcall hok b)
  | _, _, _, _, _, _, hok, .blockExit b =>
    .blockExit (evalExitN_transfer_world_guarded haux hconst hcall hok b)

theorem evalArgsN_transfer_world_guarded {w1 w2 : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld w1 w2)
    (hconst : ∀ nm ty pat body, w1.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h', p nm = true →
      Backward.EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Aiur.Generic.SourceSemantics.Types} {locals : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      exprListCallsOk types p es = true →
      Backward.EvalArgsN w1 d types locals es h vs h' →
      EvalArgs w2 types locals es h vs h'
  | _, _, _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, _, hok, .cons hd tl => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    exact .cons (evalExprN_transfer_world_guarded haux hconst hcall hok.1 hd)
      (evalArgsN_transfer_world_guarded haux hconst hcall hok.2 tl)

theorem evalExitN_transfer_world_guarded {w1 w2 : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld w1 w2)
    (hconst : ∀ nm ty pat body, w1.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h', p nm = true →
      Backward.EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Aiur.Generic.SourceSemantics.Types} {locals : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprCallsOk types p e = true →
      Backward.EvalExitN w1 d types locals e h t r h' →
      EvalExit w2 types locals e h t r h'
  | _, _, _, _, _, _, _, hok, .exit v =>
    .exit (evalExprN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .exitPayload v =>
    .exitPayload (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromBlock hd b =>
    .fromBlock hd (evalExitN_transfer_world_guarded haux hconst hcall hok b)
  | _, _, _, _, _, _, _, _, .fromGlobal hl hi v =>
    .fromGlobal (by rw [← haux.constant_eq]; exact hl) hi
      (evalExitN_transfer_world_guarded haux hconst hcall (hconst _ _ _ _ hl hi) v)
  | _, _, _, _, _, _, _, hok, .fromTuple xs =>
    .fromTuple (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromArray xs =>
    .fromArray (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromRepeat v =>
    .fromRepeat (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromIndex v =>
    .fromIndex (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromSlice v =>
    .fromSlice (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromBuiltin xs =>
    .fromBuiltin (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromUpdate xs =>
    .fromUpdate (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromRecord xs =>
    .fromRecord (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromMember v =>
    .fromMember (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromConstruct xs =>
    .fromConstruct (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromConstructAs xs =>
    .fromConstructAs (evalArgsExitN_transfer_world_guarded haux hconst hcall hok xs)
  | _, _, _, _, _, _, _, hok, .fromProject v =>
    .fromProject (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromLetValue v => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .fromLetValue (evalExitN_transfer_world_guarded haux hconst hcall hok.1 v)
  | _, _, _, _, _, _, _, hok, .letBody v hm b => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .letBody (evalExprN_transfer_world_guarded haux hconst hcall hok.1 v)
      (by rw [← haux.matchPattern_eq]; exact hm)
      (evalExitN_transfer_world_guarded haux hconst hcall hok.2 b)
  | _, _, _, _, _, _, _, hok, .fromStore v =>
    .fromStore (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromLoad v =>
    .fromLoad (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromHint v =>
    .fromHint (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .fromNeg v =>
    .fromNeg (evalExitN_transfer_world_guarded haux hconst hcall hok v)
  | _, _, _, _, _, _, _, hok, .binaryLeft v => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .binaryLeft (evalExitN_transfer_world_guarded haux hconst hcall hok.1 v)
  | _, _, _, _, _, _, _, hok, .binaryRight l r => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .binaryRight (evalExprN_transfer_world_guarded haux hconst hcall hok.1 l)
      (evalExitN_transfer_world_guarded haux hconst hcall hok.2 r)
  | _, _, _, _, _, _, _, hok, .fromCall xs => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .fromCall (evalArgsExitN_transfer_world_guarded haux hconst hcall hok.2 xs)
  | _, _, _, _, _, _, _, hok, .fromMatchValue v => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .fromMatchValue (evalExitN_transfer_world_guarded haux hconst hcall hok.1 v)
  | _, _, _, _, _, _, _, hok, .matchBody v hs b => by
    simp only [exprCallsOk, Bool.and_eq_true] at hok
    exact .matchBody (evalExprN_transfer_world_guarded haux hconst hcall hok.1 v)
      (by rw [← haux.selectArm_eq]; exact hs)
      (evalExitN_transfer_world_guarded haux hconst hcall (selectArm_callsOk hok.2 hs) b)

theorem evalArgsExitN_transfer_world_guarded {w1 w2 : World F} {d : Nat} {p : String → Bool}
    (haux : SameAuxWorld w1 w2)
    (hconst : ∀ nm ty pat body, w1.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body → exprCallsOk [] p body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h', p nm = true →
      Backward.EvalFnN w1 d' nm args h r h' → EvalFn w2 nm args h r h') :
    ∀ {types : Aiur.Generic.SourceSemantics.Types} {locals : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {t : ExitTarget} {r : SourceValue F},
      exprListCallsOk types p es = true →
      Backward.EvalArgsExitN w1 d types locals es h t r h' →
      EvalArgsExit w2 types locals es h t r h'
  | _, _, _, _, _, _, _, hok, .head v => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    exact .head (evalExitN_transfer_world_guarded haux hconst hcall hok.1 v)
  | _, _, _, _, _, _, _, hok, .tail hd tl => by
    simp only [exprListCallsOk, Bool.and_eq_true] at hok
    exact .tail (evalExprN_transfer_world_guarded haux hconst hcall hok.1 hd)
      (evalArgsExitN_transfer_world_guarded haux hconst hcall hok.2 tl)

end

/-- **Cross-World Body Transformation Lifting Lemma with Disjoint Appended Adapters**:
generalizes `InlineFuseProof.world_transformBodies_backward` to programs of the form
`fns' ++ adapters` (where `adapters` are newly synthesized helper functions disjoint from `fns`,
such as `DataByteListDesc`/`DigestWordsDesc` adapters for `cfg.enums ≠ []`). -/
theorem world_transformBodies_withAdapters_backward {wOpt wOrig : World F}
    {fns fns' adapters : List Fn}
    (haux : SameAuxWorld wOpt wOrig)
    (hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns')
    (hOptHas : WorldHasFns wOpt (fns' ++ adapters))
    (hExt : ∀ nm args res,
      (∀ g ∈ fns' ++ adapters, qualified g.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hConstOk : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      exprCallsOk [] (notAdapterCall adapters) body = true)
    (hExtCallsOk : ∀ nm args types locals body,
      (∀ g ∈ fns' ++ adapters, qualified g.name ≠ nm) →
      wOpt.prepare nm args = .ok (types, locals, body) →
      exprCallsOk types (notAdapterCall adapters) body = true)
    (hPlain : ∀ f' ∈ fns', isPlainExpr f'.body = true)
    (hBodySim : ∀ f f', f ∈ fns → f' ∈ fns' → f'.name = f.name → f'.params = f.params →
      ∀ args h r h' (d : Nat), args.length = f.params.length →
        (∀ d' < d, ∀ nm' args' h1 r1 h2, notAdapterCall adapters nm' = true →
          Backward.EvalFnN wOpt d' nm' args' h1 r1 h2 → EvalFn wOrig nm' args' h1 r1 h2) →
        Backward.EvalExprN wOpt d [] ((f.params.map Prod.fst).zip args)
          (qualifyExprF F f'.body) h r h' →
        EvalFn wOrig (qualified f.name) args h r h')
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hNotAdap : notAdapterCall adapters nm = true)
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have hPair : ∀ f' ∈ fns', ∃ f ∈ fns, f'.name = f.name ∧ f'.params = f.params := by
    clear hOptHas hExt hConstOk hExtCallsOk hPlain hBodySim ev hNotAdap
    induction hrel with
    | nil => intro _ h; cases h
    | cons h1 _ ih =>
      intro f' hf'
      rcases List.mem_cons.mp hf' with rfl | htl
      · exact ⟨_, List.mem_cons_self, h1.1, h1.2⟩
      · obtain ⟨f, hf, hn, hp⟩ := ih f' htl
        exact ⟨f, List.mem_cons_of_mem _ hf, hn, hp⟩
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  revert nm args h h' r hNotAdap ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args h h' r hNotAdap _ evN
    have hcall : ∀ d' < d, ∀ nm' args' h1 r1 h2, notAdapterCall adapters nm' = true →
        Backward.EvalFnN wOpt d' nm' args' h1 r1 h2 → EvalFn wOrig nm' args' h1 r1 h2 :=
      fun d' hlt nm' args' h1 r1 h2 hna e => ih d' hlt hna e.toEvalFn e
    by_cases hex : ∃ f' ∈ fns', qualified f'.name = nm
    · obtain ⟨f', hf', rfl⟩ := hex
      obtain ⟨f, hf, hnm, hpar⟩ := hPair f' hf'
      cases evN with
      | intro prep body =>
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f' (List.mem_append_left _ hf') args _ _ _ prep
        have hlen' : args.length = f.params.length := by rw [← hpar]; simpa using hlen
        have body' : Backward.EvalExprN wOpt d [] ((f.params.map Prod.fst).zip args)
            (qualifyExprF F f'.body) h r h' := by rw [← hpar]; exact body
        rw [hnm]
        exact hBodySim f f' hf hf' hnm hpar args h r h' d hlen' hcall body'
      | returned prep body =>
        obtain ⟨rfl, _, rfl, rfl⟩ := hOptHas f' (List.mem_append_left _ hf') args _ _ _ prep
        exact False.elim (Gadgets.no_evalExit_of_plain
          (by rw [isPlainExpr_qualifyExprF]; exact hPlain f' hf') body.toEvalExit)
    · have hNotAll : ∀ g ∈ fns' ++ adapters, qualified g.name ≠ nm := by
        intro g hg heq
        rcases List.mem_append.mp hg with hf' | ha
        · exact hex ⟨g, hf', heq⟩
        · exact (notAdapterCall_iff.mp hNotAdap) g ha heq
      cases evN with
      | intro prep body =>
        have hok := hExtCallsOk nm args _ _ _ hNotAll prep
        exact .intro (hExt nm args _ hNotAll prep)
          (evalExprN_transfer_world_guarded haux hConstOk hcall hok body)
      | returned prep body =>
        have hok := hExtCallsOk nm args _ _ _ hNotAll prep
        exact .returned (hExt nm args _ hNotAll prep)
          (evalExitN_transfer_world_guarded haux hConstOk hcall hok body)

/-- Cross-world soundness obligation for enum/adapter-adapted bindings in `lowerCompressionOpsCoreWith`
(`.blake3 .hash`, `.blake3 .hashWords`, and `ixvm.io.*` when `cfg.enums` / `objBL` / `byteListAsStream`
produce a specialized body calling `IxVMIO::*`, `Blake3::*`, or synthesized adapters in `wOpt`).
Vacuously satisfied when `cfg.enums = []`, `objBL = none`, `byteListAsStream = false` via
`CompressionIntrinsicWorld`! -/
def EnumBindingSim (wOpt wOrig : World F) (cfg : CompressionConfig) (fns : List Fn)
    (objBL : Option WitnessIO.DataByteListDesc) (byteListAsStream : Bool) : Prop :=
  let active := activeCompressionBindings cfg
  ∀ f ∈ fns, ∀ b, active.find? (·.fnName == f.name) = some b →
    f.typeParams.isEmpty = true →
    ∀ body', compressionOpBody b.op
        (if b.dropFirstParam then f.params.drop 1 else f.params)
        f.result cfg.enums objBL byteListAsStream = some body' →
    (b.op = .blake3 .hash ∨ b.op = .blake3 .hashWords ∨ b.op = .blake3 .compress ∨
      b.op = .blake3 .mmcsCompress ∨
      (∃ gop, b.op = .goldilocks gop ∧ (gop.isExt = true ∨ gop = .toU64Bytes)) ∨
      ∃ wop, b.op = .witness wop ∧ wop.isIxvm = true) →
    ∀ (args : List (SourceValue F)) (h h' : Heap F) (r : SourceValue F) (d : Nat),
      args.length = f.params.length →
      Backward.EvalExprN wOpt d [] ((f.params.map Prod.fst).zip args)
        (qualifyExprF F body') h r h' →
      EvalFn wOrig (qualified f.name) args h r h'

private theorem lowerCompressionFn_name_params_gen (bindings : List CompressionBinding)
    (inlineOps : Bool) (f : Fn) (enums : List Aiur.Generic.EnumDecl)
    (objBL : Option WitnessIO.DataByteListDesc) (bAsS : Bool) :
    (lowerCompressionFn bindings inlineOps f enums objBL bAsS).name = f.name ∧
    (lowerCompressionFn bindings inlineOps f enums objBL bAsS).params = f.params := by
  unfold lowerCompressionFn
  cases bindings.find? (·.fnName == f.name) with
  | none => exact ⟨rfl, rfl⟩
  | some b =>
    dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

/-- **General Program-Level Backward Soundness for `lowerCompressionOpsCoreWith`**
(NO `cfg.enums = []` restriction!): supports arbitrary `cfg.enums`, `DataByteListDesc` /
`DigestWordsDesc` adapters, and `byteListAsStream` zero-copy lowering. -/
theorem lowerCompressionOpsCoreWith_backward {wOpt wOrig : World F}
    {cfg : CompressionConfig} {fns : List Fn}
    {objBL : Option WitnessIO.DataByteListDesc} {bAsS : Bool}
    (haux : SameAuxWorld wOpt wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hOptHas : WorldHasFns wOpt (lowerCompressionOpsCoreWith cfg fns objBL bAsS))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExt : ∀ nm args res,
      (∀ g ∈ lowerCompressionOpsCoreWith cfg fns objBL bAsS, qualified g.name ≠ nm) →
      wOpt.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hConstOk : ∀ nm ty pat body, wOpt.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      exprCallsOk [] (notAdapterCall
        (if (activeCompressionBindings cfg).isEmpty then []
         else demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL)) body = true)
    (hExtCallsOk : ∀ nm args types locals body,
      (∀ g ∈ lowerCompressionOpsCoreWith cfg fns objBL bAsS, qualified g.name ≠ nm) →
      wOpt.prepare nm args = .ok (types, locals, body) →
      exprCallsOk types (notAdapterCall
        (if (activeCompressionBindings cfg).isEmpty then []
         else demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL)) body = true)
    (hFnCallsOk : ∀ f ∈ fns, ∀ body',
      body' = (lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums objBL bAsS).body →
      (∀ b, (activeCompressionBindings cfg).find? (·.fnName == f.name) = some b →
        f.typeParams.isEmpty = true →
        (compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
          f.result cfg.enums objBL bAsS).isSome →
        b.op ≠ .blake3 .hash ∧ b.op ≠ .blake3 .hashWords ∧ b.op ≠ .blake3 .compress ∧
          b.op ≠ .blake3 .mmcsCompress ∧
          (∀ gop, b.op = .goldilocks gop → gop.isExt = false ∧ gop ≠ .toU64Bytes) ∧
          ∀ wop, b.op = .witness wop → wop.isIxvm = false) →
      exprCallsOk [] (notAdapterCall
        (if (activeCompressionBindings cfg).isEmpty then []
         else demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL))
        (qualifyExprF F body') = true)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    (hEnumSim : EnumBindingSim wOpt wOrig cfg fns objBL bAsS)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hNotAdap : notAdapterCall
      (if (activeCompressionBindings cfg).isEmpty then []
       else demandedAdapterFns cfg.enums (activeCompressionBindings cfg) fns objBL) nm = true)
    (ev : EvalFn wOpt nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  unfold lowerCompressionOpsCoreWith at hOptHas hExt hExtCallsOk
  by_cases hempty : (activeCompressionBindings cfg).isEmpty = true
  · have he : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).isEmpty = true := hempty
    simp only [he, ↓reduceIte] at hOptHas hExt
    have hsub : WorldSub wOpt wOrig := by
      refine ⟨haux, fun nm' args' res hprep => ?_⟩
      by_cases hex : ∃ f ∈ fns, qualified f.name = nm'
      · obtain ⟨f, hf, rfl⟩ := hex
        rcases res with ⟨types, locals, body⟩
        obtain ⟨rfl, hlen, rfl, rfl⟩ := hOptHas f hf args' types locals body hprep
        exact hOrigProv f hf args' hlen
      · exact hExt nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
    exact evalFn_of_worldSub hsub ev
  · have he : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).isEmpty = false :=
      Bool.eq_false_iff.mpr hempty
    simp only [he, Bool.false_eq_true, ↓reduceIte] at hOptHas hExt hExtCallsOk
    simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hConstOk hExtCallsOk hFnCallsOk hNotAdap
    set active := activeCompressionBindings cfg
    set adapters := demandedAdapterFns cfg.enums active fns objBL
    set fns' := fns.map (fun f => lowerCompressionFn active cfg.inlineOps f cfg.enums objBL bAsS)
    have hrel : List.Forall₂ (fun f f' => f'.name = f.name ∧ f'.params = f.params) fns fns' := by
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun f _ =>
        lowerCompressionFn_name_params_gen active cfg.inlineOps f cfg.enums objBL bAsS
    have hPlainOpt : ∀ f' ∈ fns', isPlainExpr f'.body = true := by
      intro f' hf'
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      exact lowerCompressionFn_plain active cfg.inlineOps cfg.enums objBL (hPlain f hf) bAsS
    have hUnique : ∀ f g, f ∈ fns → g ∈ fns → f.name = g.name → f = g := by
      clear hrel hPlainOpt hOptHas hOrigHas hOrigProv hExt hConstOk hExtCallsOk hFnCallsOk
        hspec hEnumSim hNotAdap ev haux hndParams hPlain hempty he active adapters fns'
      induction fns with
      | nil => intro _ _ hf; cases hf
      | cons hd tl ih =>
        simp only [List.map_cons, List.nodup_cons] at hndNames
        intro f g hf hg hnm
        rcases List.mem_cons.mp hf with rfl | hft <;> rcases List.mem_cons.mp hg with rfl | hgt
        · rfl
        · exfalso; exact hndNames.1 (hnm ▸ List.mem_map.mpr ⟨g, hgt, rfl⟩)
        · exfalso; exact hndNames.1 (hnm.symm ▸ List.mem_map.mpr ⟨f, hft, rfl⟩)
        · exact ih hndNames.2 f g hft hgt hnm
    refine world_transformBodies_withAdapters_backward haux hrel hOptHas hExt hConstOk
      hExtCallsOk hPlainOpt ?_ hNotAdap ev
    intro f f' hf hf' hnm _ args' h1 r1 h2 d hlen hcall evBody
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf'
    have hgnm : g.name = f.name :=
      (lowerCompressionFn_name_params_gen active cfg.inlineOps g cfg.enums objBL bAsS).1.symm.trans hnm
    have hgf : g = f := hUnique g f hg hf hgnm
    subst hgf
    -- Case split on whether `g` lowered via an enum/adapter-using binding or via standard path.
    cases hfind : active.find? (·.fnName == g.name) with
    | none =>
      have hok := hFnCallsOk g hg _ rfl (fun b hb => by rw [hfind] at hb; cases hb)
      have evOrig := evalExprN_transfer_world_guarded haux hConstOk hcall hok evBody
      have evOrigBody : EvalExpr wOrig [] ((g.params.map Prod.fst).zip args')
          (qualifyExprF F g.body) h1 r1 h2 := by
        simp only [lowerCompressionFn, hfind] at evOrig
        exact evalExpr_lowerCompressionExpr_backward hspec g.body _ h1 h2 r1 evOrig
      exact .intro (hOrigProv g hg args' (by simpa using hlen)) evOrigBody
    | some b =>
      cases htp : g.typeParams.isEmpty with
      | false =>
        have hok := hFnCallsOk g hg _ rfl (fun _ _ htp' => by rw [htp] at htp'; cases htp')
        have evOrig := evalExprN_transfer_world_guarded haux hConstOk hcall hok evBody
        have evOrigBody : EvalExpr wOrig [] ((g.params.map Prod.fst).zip args')
            (qualifyExprF F g.body) h1 r1 h2 := by
          simp only [lowerCompressionFn, hfind, htp, Bool.false_eq_true, ↓reduceIte] at evOrig
          exact evalExpr_lowerCompressionExpr_backward hspec g.body _ h1 h2 r1 evOrig
        exact .intro (hOrigProv g hg args' (by simpa using hlen)) evOrigBody
      | true =>
        cases hbody : compressionOpBody b.op
            (if b.dropFirstParam then g.params.drop 1 else g.params)
            g.result cfg.enums objBL bAsS with
        | none =>
          have hok := hFnCallsOk g hg _ rfl (fun b' hb' _ hsome => by
            rw [hfind] at hb'; injection hb' with hbEq; subst hbEq
            rw [hbody] at hsome; simp at hsome)
          have evOrig := evalExprN_transfer_world_guarded haux hConstOk hcall hok evBody
          have evOrigBody : EvalExpr wOrig [] ((g.params.map Prod.fst).zip args')
              (qualifyExprF F g.body) h1 r1 h2 := by
            simp only [lowerCompressionFn, hfind, htp, ↓reduceIte, hbody] at evOrig
            exact evalExpr_lowerCompressionExpr_backward hspec g.body _ h1 h2 r1 evOrig
          exact .intro (hOrigProv g hg args' (by simpa using hlen)) evOrigBody
        | some body' =>
          have hBodyEq : (lowerCompressionFn active cfg.inlineOps g cfg.enums objBL bAsS).body = body' := by
            unfold lowerCompressionFn
            rw [hfind, htp]
            simp only [↓reduceIte]
            rw [hbody]
          by_cases hEnumOp : b.op = .blake3 .hash ∨ b.op = .blake3 .hashWords ∨
              b.op = .blake3 .compress ∨ b.op = .blake3 .mmcsCompress ∨
              (∃ gop, b.op = .goldilocks gop ∧ (gop.isExt = true ∨ gop = .toU64Bytes)) ∨
              ∃ wop, b.op = .witness wop ∧ wop.isIxvm = true
          · rw [hBodyEq] at evBody
            exact hEnumSim g hg b hfind htp body' hbody hEnumOp args' h1 h2 r1 d hlen evBody
          · have hok := hFnCallsOk g hg _ rfl (fun b' hb' _ _ => by
              rw [hfind] at hb'; injection hb' with hbEq; subst hbEq
              refine ⟨fun h1 => hEnumOp (Or.inl h1),
                      fun h2 => hEnumOp (Or.inr (Or.inl h2)),
                      fun h3 => hEnumOp (Or.inr (Or.inr (Or.inl h3))),
                      fun h4 => hEnumOp (Or.inr (Or.inr (Or.inr (Or.inl h4)))),
                      fun gop hg => ?_,
                      fun wop hw => ?_⟩
              · refine ⟨?_, fun htu => hEnumOp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gop, hg, Or.inr htu⟩)))))⟩
                cases hext : gop.isExt with
                | false => rfl
                | true => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gop, hg, Or.inl hext⟩))))) hEnumOp
              · cases hix : wop.isIxvm with
                | false => rfl
                | true => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨wop, hw, hix⟩))))) hEnumOp)
            have evOrig := evalExprN_transfer_world_guarded haux hConstOk hcall hok evBody
            have hbodyIndep : compressionOpBody b.op
                (if b.dropFirstParam then g.params.drop 1 else g.params)
                g.result [] none false = some body' := by
              rw [← hbody]
              cases hop : b.op with
              | field fop => exact (compressionOpBody_field_indep fop _ _ _ _ _).symm
              | goldilocks gop =>
                have hbase : gop.isExt = false := by
                  cases hext : gop.isExt with
                  | false => rfl
                  | true => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gop, hop, Or.inl hext⟩))))) hEnumOp
                have hnotU64 : gop ≠ .toU64Bytes :=
                  fun htu => hEnumOp (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨gop, hop, Or.inr htu⟩)))))
                exact (compressionOpBody_goldilocks_base_indep hbase hnotU64 _ _ _ _ _).symm
              | blake3 bop =>
                have hneH : bop ≠ .hash := fun hEq => hEnumOp (Or.inl (hop.trans (congrArg _ hEq)))
                have hneHW : bop ≠ .hashWords := fun hEq =>
                  hEnumOp (Or.inr (Or.inl (hop.trans (congrArg _ hEq))))
                have hneC : bop ≠ .compress := fun hEq =>
                  hEnumOp (Or.inr (Or.inr (Or.inl (hop.trans (congrArg _ hEq)))))
                have hneM : bop ≠ .mmcsCompress := fun hEq =>
                  hEnumOp (Or.inr (Or.inr (Or.inr (Or.inl (hop.trans (congrArg _ hEq))))))
                exact (compressionOpBody_blake3_nonHash_indep hneH hneHW hneC hneM _ _ _ _ _).symm
              | witness wop =>
                have hnotIx : wop.isIxvm = false := by
                  cases hix : wop.isIxvm with
                  | false => rfl
                  | true => exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨wop, hop, hix⟩))))) hEnumOp
                exact (compressionOpBody_witness_nonIxvm_indep hnotIx _ _ _ _ _).symm
            have hBodyEq0 : (lowerCompressionFn active cfg.inlineOps g).body = body' := by
              unfold lowerCompressionFn
              rw [hfind, htp]
              simp only [↓reduceIte]
              rw [hbodyIndep]
            have evLower : EvalExpr wOrig [] ((g.params.map Prod.fst).zip args')
                (qualifyExprF F (lowerCompressionFn active cfg.inlineOps g).body) h1 r1 h2 := by
              rw [hBodyEq] at evOrig
              rw [hBodyEq0]
              exact evOrig
            have evOrigBody := evalExpr_lowerCompressionFn_backward hspec (hOrigHas g hg)
              (hPlain g hg) (hndParams g hg) hlen evLower
            exact .intro (hOrigProv g hg args' (by simpa using hlen)) evOrigBody

/-- **General End-to-End Whole-Program Backward Soundness for `lowerCompressionOps`**
(NO `cfg.enums = []` restriction!): composes `pruneUnreachable_backward` with
`lowerCompressionOpsCoreWith_backward`. -/
theorem lowerCompressionOps_backward_general {wPruned wMid wOrig : World F}
    {cfg : CompressionConfig} {fns : List Fn}
    (hauxPM : SameAuxWorld wPruned wMid)
    (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns)
    (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hConstOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      exprCallsOk [] (notAdapterCall (compressionAdapters cfg fns)) body = true)
    (hExtCallsOk : ∀ nm args types locals body,
      (∀ g ∈ lowerCompressionOpsCore cfg fns, qualified g.name ≠ nm) →
      wMid.prepare nm args = .ok (types, locals, body) →
      exprCallsOk types (notAdapterCall (compressionAdapters cfg fns)) body = true)
    (hFnCallsOk : ∀ f ∈ fns, ∀ body',
      body' = (lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums
        (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
        false).body →
      (∀ b, (activeCompressionBindings cfg).find? (·.fnName == f.name) = some b →
        f.typeParams.isEmpty = true →
        (compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
          f.result cfg.enums
          (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
          false).isSome →
        b.op ≠ .blake3 .hash ∧ b.op ≠ .blake3 .hashWords ∧ b.op ≠ .blake3 .compress ∧
          b.op ≠ .blake3 .mmcsCompress ∧
          (∀ gop, b.op = .goldilocks gop → gop.isExt = false ∧ gop ≠ .toU64Bytes) ∧
          ∀ wop, b.op = .witness wop → wop.isIxvm = false) →
      exprCallsOk [] (notAdapterCall (compressionAdapters cfg fns)) (qualifyExprF F body') = true)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    (hEnumSim : EnumBindingSim wMid wOrig cfg fns
      (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
      false)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hNotAdap : notAdapterCall (compressionAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' := by
  have evMid : EvalFn wMid nm args h r h' := by
    unfold lowerCompressionOps at hPrunedHas hExtPM
    cases hroots : cfg.pruneRoots with
    | none =>
      rw [hroots] at hPrunedHas hExtPM
      have hsub : WorldSub wPruned wMid := by
        refine ⟨hauxPM, fun nm' args' res hprep => ?_⟩
        by_cases hex : ∃ f ∈ lowerCompressionOpsCore cfg fns, qualified f.name = nm'
        · obtain ⟨f, hf, rfl⟩ := hex
          rcases res with ⟨types, locals, body⟩
          obtain ⟨rfl, hlen, rfl, rfl⟩ := hPrunedHas f hf args' types locals body hprep
          exact hMidProv f hf args' hlen
        · exact hExtPM nm' args' res (fun f hf heq => hex ⟨f, hf, heq⟩) hprep
      exact evalFn_of_worldSub hsub ev
    | some roots =>
      rw [hroots] at hPrunedHas hExtPM
      exact pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  have hCoreEq : lowerCompressionOpsCore cfg fns =
      lowerCompressionOpsCoreWith cfg fns
        (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
        false := by
    unfold lowerCompressionOpsCore lowerCompressionOpsCoreWith activeCompressionBindings
    rfl
  rw [hCoreEq] at hMidHas hExtMO hExtCallsOk
  exact lowerCompressionOpsCoreWith_backward hauxMO hndNames hndParams hPlain
    hMidHas hOrigHas hOrigProv hExtMO hConstOk hExtCallsOk hFnCallsOk hspec hEnumSim hNotAdap evMid

end WholeProgramBackward

/-! ### Concrete 3-Field Whole-Program Corollaries (`Goldilocks`, `BN254`, `BLS12-381`) -/

section ThreeFieldLowerBackward

/-- End-to-end backward simulation for `lowerCompressionOps` instantiated at **Goldilocks (`p_G`)**. -/
theorem lowerCompressionOps_backward_goldilocks
    {wPruned wMid wOrig : World GLF} {cfg : CompressionConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid) (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    {nm : String} {args : List (SourceValue GLF)} {h h' : Heap GLF} {r : SourceValue GLF}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCompressionOps_backward hNoEnums hauxPM hauxMO hndNames hndParams hPlain
    hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO hspec ev

/-- End-to-end backward simulation for `lowerCompressionOps` instantiated at **BN254 (`Fr`)**. -/
theorem lowerCompressionOps_backward_bn254
    {wPruned wMid wOrig : World Aiur.Library.Field.BN254.F}
    {cfg : CompressionConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid) (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BN254.F)}
    {h h' : Heap Aiur.Library.Field.BN254.F} {r : SourceValue Aiur.Library.Field.BN254.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCompressionOps_backward hNoEnums hauxPM hauxMO hndNames hndParams hPlain
    hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO hspec ev

/-- End-to-end backward simulation for `lowerCompressionOps` instantiated at **BLS12-381 (`Fr`)**. -/
theorem lowerCompressionOps_backward_bls12381
    {wPruned wMid wOrig : World Aiur.Library.Field.BLS12381.F}
    {cfg : CompressionConfig} {fns : List Fn}
    (hNoEnums : cfg.enums = [])
    (hauxPM : SameAuxWorld wPruned wMid) (hauxMO : SameAuxWorld wMid wOrig)
    (hndNames : (fns.map (·.name)).Nodup)
    (hndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (hPlain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (hPrunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (hMidHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (hMidProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (hOrigHas : WorldHasFns wOrig fns) (hOrigProv : WorldProvidesFns wOrig fns)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (hExtMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (hspec : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg))
    {nm : String} {args : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {h h' : Heap Aiur.Library.Field.BLS12381.F} {r : SourceValue Aiur.Library.Field.BLS12381.F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCompressionOps_backward hNoEnums hauxPM hauxMO hndNames hndParams hPlain
    hPrunedHas hMidHas hMidProv hOrigHas hOrigProv hExtPM hExtMO hspec ev

end ThreeFieldLowerBackward

/-! ## Section 5: Top-Level Composition (`CompressionCert`, `aliasEntry_sound`, `CompiledCert`/`TypedClaim`, `WitnessIO`) -/

section EndToEndCompression

open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.AiurBackend.CompiledCert (ArtifactKind)
open IxCC.AiurBackend.TypedRep (Rep)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedWorld (checkTypedWorld)
open IxCC.AiurBackend.TypedBackward (natCoreProgram)
open IxCC.AiurBackend.TypedClaim (typed_entry_source_sound_checked result_fieldNat)
open IxCC.AiurBackend.Claim (Accepted obs_nat)
open IxCC.AiurBackend.Progress (checkShape neverStuck_of_checkShape)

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

/-! ### 5.2 Structural Lowering Bridge (`CompressionLowerBridge` & `CompressionLowerBridgeGen`) -/

/-- Bundles the structural world correspondence connecting a final pruned compression-lowered
world `wPruned` back through its unpruned intermediate world `wMid` to the pre-intrinsic
`TypedLower` world `wOrig` under `CompressionIntrinsicWorld`. -/
structure CompressionLowerBridge {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : CompressionConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  noEnums : cfg.enums = []
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns)
  midHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  intrinsicWorld : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg)

/-- Lift any `EvalFn` derivation across a `CompressionLowerBridge`. -/
theorem CompressionLowerBridge.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    (bridge : CompressionLowerBridge wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCompressionOps_backward bridge.noEnums bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld ev

/-- General enum-enabled structural world correspondence connecting a final pruned
compression-lowered world `wPruned` back through its unpruned intermediate world `wMid` to the
pre-intrinsic `TypedLower` world `wOrig` under `CompressionIntrinsicWorld` — **supporting
arbitrary `cfg.enums` (NO `noEnums : cfg.enums = []` restriction)** including
`DataByteListDesc` / `DigestWordsDesc` adapters and `ixvm.io.*` / `blake3.{hash,hash_words}`
bindings. -/
structure CompressionLowerBridgeGen {F : Type} [Field F] [DecidableEq F]
    (wPruned : World F) (cfg : CompressionConfig) (fns : List Fn) (wOrig : World F) where
  wMid : World F
  auxPM : SameAuxWorld wPruned wMid
  auxMO : SameAuxWorld wMid wOrig
  ndNames : (fns.map (·.name)).Nodup
  ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup
  plain : ∀ f ∈ fns, isPlainExpr f.body = true
  prunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns)
  midHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns)
  midProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns)
  origHas : WorldHasFns wOrig fns
  origProv : WorldProvidesFns wOrig fns
  extPM : ∀ nm args res,
    (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
    wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res
  extMO : ∀ nm args res,
    (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
    wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res
  constOk : ∀ nm ty pat body, wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    exprCallsOk [] (notAdapterCall (compressionAdapters cfg fns)) body = true
  extCallsOk : ∀ nm args types locals body,
    (∀ g ∈ lowerCompressionOpsCore cfg fns, qualified g.name ≠ nm) →
    wMid.prepare nm args = .ok (types, locals, body) →
    exprCallsOk types (notAdapterCall (compressionAdapters cfg fns)) body = true
  fnCallsOk : ∀ f ∈ fns, ∀ body',
    body' = (lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f cfg.enums
      (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
      false).body →
    (∀ b, (activeCompressionBindings cfg).find? (·.fnName == f.name) = some b →
      f.typeParams.isEmpty = true →
      (compressionOpBody b.op (if b.dropFirstParam then f.params.drop 1 else f.params)
        f.result cfg.enums
        (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
        false).isSome →
      b.op ≠ .blake3 .hash ∧ b.op ≠ .blake3 .hashWords ∧ b.op ≠ .blake3 .compress ∧
        b.op ≠ .blake3 .mmcsCompress ∧
        (∀ gop, b.op = .goldilocks gop → gop.isExt = false ∧ gop ≠ .toU64Bytes) ∧
        ∀ wop, b.op = .witness wop → wop.isIxvm = false) →
    exprCallsOk [] (notAdapterCall (compressionAdapters cfg fns)) (qualifyExprF F body') = true
  intrinsicWorld : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg)
  enumBindSim : EnumBindingSim wMid wOrig cfg fns
    (inferObjByteListDesc? cfg.enums fns ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)))
    false

/-- Lift any non-adapter `EvalFn` derivation across a `CompressionLowerBridgeGen`
(works for arbitrary `cfg.enums ≠ []`). -/
theorem CompressionLowerBridgeGen.backward {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    (bridge : CompressionLowerBridgeGen wPruned cfg fns wOrig)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hNotAdap : notAdapterCall (compressionAdapters cfg fns) nm = true)
    (ev : EvalFn wPruned nm args h r h') :
    EvalFn wOrig nm args h r h' :=
  lowerCompressionOps_backward_general bridge.auxPM bridge.auxMO bridge.ndNames
    bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.constOk
    bridge.extCallsOk bridge.fnCallsOk bridge.intrinsicWorld bridge.enumBindSim hNotAdap ev

/-- Lift any entrypoint `Prog::main<i>` `EvalFn` derivation across a `CompressionLowerBridgeGen`
with zero adapter side-condition (entries `"main<i>"` are unconditionally disjoint from
`"_ixvm_*"` adapters). -/
theorem CompressionLowerBridgeGen.backward_entry {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    (bridge : CompressionLowerBridgeGen wPruned cfg fns wOrig)
    (i : Nat) {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wPruned (qualified (entryName i)) args h r h') :
    EvalFn wOrig (qualified (entryName i)) args h r h' :=
  bridge.backward (notAdapterCall_iff.mpr fun _ ha => entryName_ne_compressionAdapter i ha) ev

/-- `cfg.enums = []` constructor for `CompressionLowerBridgeGen`: automatically discharges
`constOk`, `extCallsOk`, `fnCallsOk`, and `enumBindSim` from `CompressionIntrinsicWorld`. -/
def CompressionLowerBridgeGen.ofNoEnums {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    (wMid : World F) (hNoEnums : cfg.enums = [])
    (auxPM : SameAuxWorld wPruned wMid) (auxMO : SameAuxWorld wMid wOrig)
    (ndNames : (fns.map (·.name)).Nodup)
    (ndParams : ∀ f ∈ fns, (f.params.map Prod.fst).Nodup)
    (plain : ∀ f ∈ fns, isPlainExpr f.body = true)
    (prunedHas : WorldHasFns wPruned (lowerCompressionOps cfg fns))
    (midHas : WorldHasFns wMid (lowerCompressionOpsCore cfg fns))
    (midProv : WorldProvidesFns wMid (lowerCompressionOpsCore cfg fns))
    (origHas : WorldHasFns wOrig fns) (origProv : WorldProvidesFns wOrig fns)
    (extPM : ∀ nm args res,
      (∀ f ∈ lowerCompressionOps cfg fns, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    (extMO : ∀ nm args res,
      (∀ f' ∈ lowerCompressionOpsCore cfg fns, qualified f'.name ≠ nm) →
      wMid.prepare nm args = .ok res → wOrig.prepare nm args = .ok res)
    (intrinsicWorld : CompressionIntrinsicWorld wOrig (activeCompressionBindings cfg)) :
    CompressionLowerBridgeGen wPruned cfg fns wOrig where
  wMid := wMid
  auxPM := auxPM
  auxMO := auxMO
  ndNames := ndNames
  ndParams := ndParams
  plain := plain
  prunedHas := prunedHas
  midHas := midHas
  midProv := midProv
  origHas := origHas
  origProv := origProv
  extPM := extPM
  extMO := extMO
  constOk := fun _ _ _ body _ _ => by
    rw [compressionAdapters_nil_enums hNoEnums]
    exact exprCallsOk_true_of_all notAdapterCall_nil body
  extCallsOk := fun _ _ types _ body _ _ => by
    rw [compressionAdapters_nil_enums hNoEnums]
    exact exprCallsOk_true_of_all notAdapterCall_nil body
  fnCallsOk := fun _ _ body' _ _ => by
    rw [compressionAdapters_nil_enums hNoEnums]
    exact exprCallsOk_true_of_all notAdapterCall_nil (qualifyExprF F body')
  intrinsicWorld := intrinsicWorld
  enumBindSim := by
    intro f hf b hfind htp body' hbody hEnumOp args h1 h2 r1 d hlen evBody
    have hObjNil : inferObjByteListDesc? cfg.enums fns
        ((activeCompressionBindings cfg).map fun b => (b.fnName, b.op)) = none := by
      rw [hNoEnums]; exact inferObjByteListDesc?_nil _ _
    rw [hObjNil, hNoEnums] at hbody
    have hActNE : (activeCompressionBindings cfg).isEmpty = false := by
      have hm : b ∈ activeCompressionBindings cfg := List.mem_of_find?_eq_some hfind
      cases hAct : activeCompressionBindings cfg with
      | nil => rw [hAct] at hm; cases hm
      | cons _ _ => rfl
    let f' := lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f
    have hf'Mem : f' ∈ lowerCompressionOpsCore cfg fns := by
      rw [lowerCompressionOpsCore_nil_enums hNoEnums]
      have hActNE' : (cfg.bindings.filter (fun b => compressionOpEnabled cfg b.op)).isEmpty = false :=
        hActNE
      simp only [hActNE', Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    have hf'Name : f'.name = f.name :=
      (lowerCompressionFn_name_params_gen _ _ f [] none false).1
    have hf'Params : f'.params = f.params :=
      (lowerCompressionFn_name_params_gen _ _ f [] none false).2
    have hf'Body : f'.body = body' := by
      show (lowerCompressionFn (activeCompressionBindings cfg) cfg.inlineOps f).body = body'
      unfold lowerCompressionFn
      rw [hfind, htp]
      simp only [↓reduceIte, hbody]
    have hprep : wMid.prepare (qualified f.name) args =
        .ok ([], (f.params.map Prod.fst).zip args, qualifyExprF F body') := by
      have hp := midProv f' hf'Mem args (by simpa [hf'Params] using hlen)
      rwa [hf'Name, hf'Params, hf'Body] at hp
    have evMid : EvalFn wMid (qualified f.name) args h1 r1 h2 :=
      .intro hprep evBody.toEvalExpr
    exact lowerCompressionOpsCore_backward hNoEnums auxMO ndNames ndParams plain
      midHas origHas origProv extMO intrinsicWorld evMid

/-- Lift any `cfg.enums = []` `CompressionLowerBridge` into `CompressionLowerBridgeGen`. -/
def CompressionLowerBridgeGen.ofBridge {F : Type} [Field F] [DecidableEq F]
    {wPruned wOrig : World F} {cfg : CompressionConfig} {fns : List Fn}
    (bridge : CompressionLowerBridge wPruned cfg fns wOrig) :
    CompressionLowerBridgeGen wPruned cfg fns wOrig :=
  CompressionLowerBridgeGen.ofNoEnums bridge.wMid bridge.noEnums bridge.auxPM bridge.auxMO
    bridge.ndNames bridge.ndParams bridge.plain bridge.prunedHas bridge.midHas bridge.midProv
    bridge.origHas bridge.origProv bridge.extPM bridge.extMO bridge.intrinsicWorld

/-! ### 5.3 Multi-Field Compression Artifact Certificate (`CompressionCert`) -/

/-- **Certified compression artifact (`CompressionCert`)** over an arbitrary prime field `F`:
extends `CompiledCert.TypedCert` to multi-field compression-intrinsic programs lowered by
`lowerCompressionProgram`, linked with `linkedProgramWith`, and optionally exported under
a custom `--entry-name` / `--assert-ok` wrapper via `aliasEntry` (such as
`CompressWrap::verify_root`, `CompressGL::verify_root`, `CompressNarrowFixed::step_v1`,
or `CompressFinalNarrow::verify_accumulator_v1`). -/
structure CompressionCert {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    (prepared : Aiur.Modules.Prepared moduleProg) (entryIdx : Nat) where
  lowered : TypedLower.lowerProgram P shapeCert sched = .ok lp
  natCoreOk : natCoreProgram P shapeCert = true
  compEq : lpComp = lowerCompressionProgram compCfg lp
  aliasSpec : AliasSpec
  targetEntryEq : aliasSpec.targetEntry = qualified (entryName entryIdx)
  identityOk : aliasSpec.hasWrapper = false →
    aliasSpec.entry = aliasSpec.targetEntry ∧ aliasSpec.assertOk = false
  compressionWorldOk :
    checkCompressionWorld prepared.environment.source lpComp (some aliasSpec) = true
  id : String → Except String Nat
  compiled : Aiur.Optimized.ModulesArtifact prepared
  physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact
  dcfg : Aiur.Optimized.Depth.Config
  measures : Aiur.Optimized.Depth.Structural.Plan
  plan : Aiur.Optimized.Grouping.Plan
    (Aiur.Optimized.Depth.system dcfg physical.system) id
  depthPlanOk : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true
  external : String
  entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances
  selected : prepared.find? external = some entry
  entryNameEq : entry.resolved.name = aliasSpec.entry
  artifactKind : ArtifactKind
  artifactBytes : ByteArray
  artifactDigest : Ixon.Address
  digestEq : artifactDigest = Ixon.Address.blake3Pure artifactBytes

/-- **Stage 1 (`checkMemo` → `EvalFn` at the aliased entry)**:
any weighted trace rows accepted by `cert.plan.checkMemo` yield a source-level `EvalFn`
derivation at `cert.aliasSpec.entry` in `prepared.environment.source.world`. -/
theorem CompressionCert.evalFn_entry_of_checkMemo {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue F) (heap : Heap F),
      EvalFn prepared.environment.source.world cert.aliasSpec.entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom).decode
        cert.compiled.specialized.program.enums) heap value result := by
  obtain ⟨certified, bits, activated⟩ :=
    Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound cert.depthPlanOk
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound cert.compiled cert.physical certified bits
      cert.plan activated cert.selected valid signed rooted outside bound characteristic
      checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [cert.selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [cert.entryNameEq] at hevalFn
  exact ⟨value, heap, hevalFn, hrep⟩

/-- **Stage 2 (`checkMemo` + `aliasEntry_sound_of_check` → `EvalFn` at `Prog::main<i>`)**:
unwraps custom `--entry-name` / `--assert-ok` aliasing (or identity export) directly to
`EvalFn` of `Prog::main<i>` in `prepared.environment.source.world`. -/
theorem CompressionCert.evalFn_target_of_checkMemo {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result) :
    ∃ (value : SourceValue F) (heap : Heap F),
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.circuit.system rom).decode
        cert.compiled.specialized.program.enums) heap value result ∧
      if cert.aliasSpec.assertOk then
        value = .tuple [] ∧
        EvalFn prepared.environment.source.world (qualified (entryName i)) args [] (.field 1) heap
      else
        EvalFn prepared.environment.source.world (qualified (entryName i)) args [] value heap := by
  obtain ⟨value, heap, hevEntry, hrep⟩ :=
    cert.evalFn_entry_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  have hAliasChk : checkAliasEntry prepared.environment.source cert.aliasSpec = true :=
    (checkCompressionWorld_sound cert.compressionWorldOk).1 cert.aliasSpec rfl
  cases hWrap : cert.aliasSpec.hasWrapper with
  | true =>
    have hSound := aliasEntry_sound_of_check hWrap hAliasChk hevEntry
    rw [cert.targetEntryEq] at hSound
    exact ⟨value, heap, hrep, hSound⟩
  | false =>
    obtain ⟨hEntEq, hAssFalse⟩ := cert.identityOk hWrap
    rw [hEntEq, cert.targetEntryEq] at hevEntry
    refine ⟨value, heap, hrep, ?_⟩
    simp only [hAssFalse, Bool.false_eq_true, ↓reduceIte]
    exact hevEntry

/-! ### 5.4 End-to-End Source Soundness & Existential Witness-Stream Theorems -/

/-- **Headline End-to-End Theorem (`--assert-ok` Aliased Compression Entry → Source `Nat 1`)**
over arbitrary prime `ZMod p` (`[Fact (Nat.Prime p)]`):
composes `cert.plan.checkMemo = .ok ()` → `depth_grouped_activated_heap_sound` →
`aliasEntry_sound_of_check` → `lowerCompressionOps_backward` →
`TypedClaim.typed_entry_source_sound_checked` + `Progress.checkShape` (escape-free!),
recovering that the checked Lean/Ix source evaluator returns `Nat 1` on `as.map ZMod.val`. -/
theorem CompressionCert.accepted_assertOk_source {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) := by
  obtain ⟨_, heap, _, hTarget⟩ :=
    cert.evalFn_target_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  simp only [hAssert, ↓reduceIte] at hTarget
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] (.field 1) heap :=
    bridge.backward hTarget.2
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) =
        ns.map (fun n => .field (n : ZMod p)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered fc hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod hnat hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, _, hn, rfl, hveq⟩ := htvr.fieldNat_inv hfn
  have hcast : (n : ZMod p) = (1 : ZMod p) := Value.field.inj hveq.symm
  have hn1 : n = 1 := by
    have h1lt : 1 < p := (Fact.out : Nat.Prime p).one_lt
    have hv := congrArg ZMod.val hcast
    rw [val_natCast_lt_zmod hnat hn, ZMod.val_one] at hv
    exact hv
  subst hn1
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, Eq.trans hobs (obs_nat 1)⟩

/-- **Headline End-to-End Theorem (Passthrough Compression Entry → Source `Nat y.val`)**
over arbitrary prime `ZMod p` (`[Fact (Nat.Prime p)]`):
for `assertOk = false` and unboxed public result `.field y`, recovers that the checked
source evaluator returns `Nat y.val` (escape-free via `Progress.checkShape`). -/
theorem CompressionCert.accepted_passthrough_nat {p : Nat} [Fact (Nat.Prime p)]
    (fc : FieldCompatible64 (ZMod p))
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : ZMod p) ≠ 0)
    (hnat : natLimit ≤ p)
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program (ZMod p)} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hNoAssert : cert.aliasSpec.assertOk = false)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source (ZMod p)}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List (ZMod p)} {y : ZMod p}
    {rom : Aiur.WidthROM (ZMod p)} (valid : rom.Valid)
    {wires : List (Aiur.WireValue (ZMod p))} {output : Aiur.WireValue (ZMod p)}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message (ZMod p)}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow (ZMod p))} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨value, heap, hrep, hTarget⟩ :=
    cert.evalFn_target_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  simp only [hNoAssert, Bool.false_eq_true, ↓reduceIte] at hTarget
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : ZMod p → SourceValue (ZMod p))) [] value heap :=
    bridge.backward hTarget
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : ZMod p → SourceValue (ZMod p)) =
        ns.map (fun n => .field (n : ZMod p)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf cert.natCoreOk cert.lowered fc hwOrig hexp evOrig hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod hnat hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod hnat hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩

/-- **Headline End-to-End Existential Witness Theorem (`--assert-ok` Aliased Entry +
`WitnessIO` + `lowerCompressionOps`)** over arbitrary `[Field F] [DecidableEq F]`:
from `cert.plan.checkMemo (rawROM rom) root rows = .ok ()` on an aliased `--assert-ok`
compression entry (e.g. `CompressWrap::verify_root`, `CompressGL::verify_root`,
`CompressNarrowFixed::step_v1`, `CompressFinalNarrow::verify_accumulator_v1`) wrapping a
`WitnessIO` ingress entry whose inner predicate `checkFnName` was lowered by
`lowerCompressionOps`, recovers the existence of finite, valid (`< 256`) byte-stream
witnesses `ws : List (List UInt8)` satisfying the pre-intrinsic specification `Spec pub ws`. -/
theorem CompressionCert.accepted_witness_assertOk_sound {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue F)}
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws := by
  obtain ⟨_, heap, _, hTarget⟩ :=
    cert.evalFn_target_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  simp only [hAssert, ↓reduceIte] at hTarget
  exact witness_wrapper_sound hsio hkio hchkQual hnd hwrap
    (fun pubArgs h1 h2 wPtrs ws hRel evInner =>
      hSpec pubArgs h1 h2 wPtrs ws hRel (bridge.backward evInner))
    hTarget.2

/-- **Headline End-to-End Existential Witness Theorem (Passthrough Entry Returning `.field 1`)**
over arbitrary `[Field F] [DecidableEq F]`:
composes `cert.plan.checkMemo = .ok ()` with `aliasEntry_sound_of_check` (`assertOk = false`),
`WitnessIO.witness_wrapper_sound`, and `CompressionLowerBridge.backward`. -/
theorem CompressionCert.accepted_witness_sound {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (hNoAssert : cert.aliasSpec.assertOk = false)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue F)}
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.field 1)) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws := by
  obtain ⟨value, heap, hrep, hTarget⟩ :=
    cert.evalFn_target_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  simp only [hNoAssert, Bool.false_eq_true, ↓reduceIte] at hTarget
  cases hrep
  exact witness_wrapper_sound hsio hkio hchkQual hnd hwrap
    (fun pubArgs h1 h2 wPtrs ws hRel evInner =>
      hSpec pubArgs h1 h2 wPtrs ws hRel (bridge.backward evInner))
    hTarget

/-- **Headline End-to-End Existential Witness Theorem (Inline `--assert-ok` Witness Wrapper)**
over arbitrary `[Field F] [DecidableEq F]`:
for entries where `Prog::main<i>` itself executes `witnessWrapperBody ... true` (returning
`()` = `.tuple []`) and is exported directly or via a passthrough alias. -/
theorem CompressionCert.accepted_witness_inlineAssertOk_sound {F : Type} [Field F] [DecidableEq F]
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ 2 ^ 39 * 2 ^ 24 → (n : F) ≠ 0)
    (hNoAssert : cert.aliasSpec.assertOk = false)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF F (witnessWrapperBody pubParams channels checkFnName true)))
    {Spec : List (SourceValue F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue F)) (h1 h2 : Heap F)
      (wPtrs : List (SourceValue F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue F)}
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws := by
  obtain ⟨value, heap, hrep, hTarget⟩ :=
    cert.evalFn_target_of_checkMemo characteristic valid signed rooted outside bound checked
      arguments decoded
  simp only [hNoAssert, Bool.false_eq_true, ↓reduceIte] at hTarget
  cases hrep with
  | tuple hitems =>
    cases hitems
    exact witness_wrapper_assertOk_sound hsio hkio hchkQual hnd hwrap
      (fun pubArgs h1 h2 wPtrs ws hRel evInner =>
        hSpec pubArgs h1 h2 wPtrs ws hRel (bridge.backward evInner))
      hTarget

/-! ### 5.5 Direct `Claim.Accepted` Bridge Over Goldilocks -/

/-- **Direct `Claim.Accepted` Compression Soundness Bridge (Goldilocks)**:
composes an accepted Goldilocks `Claim.Accepted` claim on a `lowerCompressionOps`-transformed
program directly with `CompressionLowerBridge` + `TypedClaim` + `Progress.checkShape`. -/
theorem accepted_compression_nat {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig}
    (hnc : natCoreProgram f.fir shapeCert = true)
    (hlow : TypedLower.lowerProgram f.fir shapeCert sched = .ok lp)
    {moduleProg : Aiur.Modules.Program GLF} (prepared : Aiur.Modules.Prepared moduleProg)
    {sOrig : Aiur.Generic.Source GLF}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {i : Nat} {g : Fir.FunId} (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {as : List GLF} {y : GLF}
    (acc : Accepted prepared i (as.map Value.field) (.field y))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat y.val) := by
  obtain ⟨id, compiled, physical, dcfg, plan, external, entry, rom, wires, output, root, rows,
    certified, bits, activated, selected, hname, valid, signed, rooted, outside, bound,
    checked, arguments, decoded⟩ := acc
  obtain ⟨value, heap, hevalMod, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_goldilocks compiled physical certified bits plan
      activated selected valid signed rooted outside bound checked arguments decoded
  obtain ⟨entry', hsel', hevalFn⟩ := hevalMod
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalFn
  have evOrig : EvalFn sOrig.world (qualified (entryName i))
      (as.map (Value.field : GLF → SourceValue GLF)) [] value heap :=
    bridge.backward hevalFn
  have hnsPred : ∀ ns : List Nat,
      as.map (Value.field : GLF → SourceValue GLF) = ns.map (fun n => .field (n : GLF)) →
      Compose.NeverStuck ⟨f.src, f.checked⟩ (i, ns) := by
    intro ns hargs
    have hlen : ns.length = as.length := by
      have := congrArg List.length hargs
      simp only [List.length_map] at this
      exact this.symm
    exact neverStuck_of_checkShape (by rw [hlen]; exact hshape)
  obtain ⟨ns, w, hns, hargs, hrepGet, htvr, hsrc⟩ :=
    typed_entry_source_sound_checked hf hnc hlow fieldCompatible64_goldilocks hwOrig hexp evOrig
      hnsPred
  have hretEq : TypedRep.repOf f.fir shapeCert (TypedRep.scanFeatures f.fir) (shapeCert.fn g).ret = retR := by
    rw [hrepGet, Option.some.injEq] at hret
    exact hret
  rw [hretEq] at htvr
  have hvals : as.map ZMod.val = ns := vals_of_fields_zmod natLimit_le_goldilocks hns hargs
  rw [hvals] at hcov ⊢
  obtain ⟨n, hn, rfl, hy⟩ := result_fieldNat hfn htvr hrep
  have hval : y.val = n := by rw [← hy]; exact val_natCast_lt_zmod natLimit_le_goldilocks hn
  obtain ⟨k, v, hrun, hobs⟩ := hsrc hcov
  exact ⟨k, v, hrun, by rw [hval]; exact Eq.trans hobs (obs_nat n)⟩

/-! ### 5.6 Concrete 3-Field End-to-End Compression Cert Corollaries (`Goldilocks`, `BN254`, `BLS12-381`) -/

/-- **Goldilocks (`p_G`) End-to-End `--assert-ok` Compression Cert Theorem**
(all field bounds & characteristic conditions discharged). -/
theorem compressionCert_assertOk_goldilocks
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source GLF} (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List GLF}
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_goldilocks depth_characteristic_goldilocks
    natLimit_le_goldilocks hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- **Goldilocks (`p_G`) End-to-End `--assert-ok` Existential Witness Theorem**
(characteristic condition discharged). -/
theorem compressionCert_witness_goldilocks
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program GLF} {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World GLF}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF GLF (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue GLF) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue GLF)) (h1 h2 : Heap GLF)
      (wPtrs : List (SourceValue GLF)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue GLF)}
    {rom : Aiur.WidthROM GLF} (valid : rom.Valid)
    {wires : List (Aiur.WireValue GLF)} {output : Aiur.WireValue GLF}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message GLF}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow GLF)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws :=
  cert.accepted_witness_assertOk_sound depth_characteristic_goldilocks hAssert hsio hkio bridge
    hchkQual hnd hwrap hSpec valid signed rooted outside bound checked arguments decoded

/-- **BN254 (`Fr`) End-to-End `--assert-ok` Compression Cert Theorem**
(all field bounds & characteristic conditions discharged). -/
theorem compressionCert_assertOk_bn254
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BN254.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BN254.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bn254 depth_characteristic_bn254
    natLimit_le_bn254 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- **BN254 (`Fr`) End-to-End `--assert-ok` Existential Witness Theorem**
(characteristic condition discharged). -/
theorem compressionCert_witness_bn254
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BN254.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BN254.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BN254.F (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue Aiur.Library.Field.BN254.F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BN254.F))
      (h1 h2 : Heap Aiur.Library.Field.BN254.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BN254.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue Aiur.Library.Field.BN254.F)}
    {rom : Aiur.WidthROM Aiur.Library.Field.BN254.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BN254.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BN254.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BN254.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BN254.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws :=
  cert.accepted_witness_assertOk_sound depth_characteristic_bn254 hAssert hsio hkio bridge
    hchkQual hnd hwrap hSpec valid signed rooted outside bound checked arguments decoded

/-- **BLS12-381 (`Fr`) End-to-End `--assert-ok` Compression Cert Theorem**
(all field bounds & characteristic conditions discharged). -/
theorem compressionCert_assertOk_bls12381
    {cfg : Recheck.Config} {P : Src.Program} {c : Recheck.Cert}
    {f : Recheck.FrontFir} (hf : Recheck.runFir cfg P c = .ok f)
    {shapeCert : Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : LoweredProgram} {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat} {g : Fir.FunId}
    (cert : CompressionCert (P := f.fir) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hexp : f.fir.exports[i]? = some g)
    {retR : Rep} (hret : lp.exportReps[i]? = some retR) (hfn : retR.isFieldNat = true)
    {sOrig : Aiur.Generic.Source Aiur.Library.Field.BLS12381.F}
    (hwOrig : checkTypedWorld sOrig lp = true)
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions sOrig.world)
    {as : List Aiur.Library.Field.BLS12381.F}
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple []))
    (hcov : f.Covered c (i, as.map ZMod.val))
    {shapes : SrcShape.Cert} (hshape : checkShape f.src shapes i as.length = true) :
    ∃ k v, Sem.Lang.run (⟨f.src, f.checked⟩ : CheckedProgram) (i, as.map ZMod.val) k = .ok v ∧
      Sem.Lang.obs (S := CheckedProgram) v = some (.nat 1) :=
  cert.accepted_assertOk_source fieldCompatible64_bls12381 depth_characteristic_bls12381
    natLimit_le_bls12381 hf hAssert hexp hret hfn hwOrig bridge valid signed rooted outside
    bound checked arguments decoded hcov hshape

/-- **BLS12-381 (`Fr`) End-to-End `--assert-ok` Existential Witness Theorem**
(characteristic condition discharged). -/
theorem compressionCert_witness_bls12381
    {P : Fir.Program} {shapeCert : Fir.Shape.ShapeCert}
    {sched : Schedule.CircuitSchedule} {lp : LoweredProgram}
    {compCfg : CompressionConfig} {lpComp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.Field.BLS12381.F}
    {prepared : Aiur.Modules.Prepared moduleProg}
    {i : Nat}
    (cert : CompressionCert (P := P) (shapeCert := shapeCert) (sched := sched) (lp := lp)
      (compCfg := compCfg) (lpComp := lpComp) prepared i)
    (hAssert : cert.aliasSpec.assertOk = true)
    (hsio : StarkIOWorld prepared.environment.source.world)
    (hkio : KzgIOWorld prepared.environment.source.world)
    {wOrig : World Aiur.Library.Field.BLS12381.F}
    (bridge : CompressionLowerBridge prepared.environment.source.world compCfg
      lp.program.functions wOrig)
    {checkFnName : String} {pubParams : List String}
    {channels : List (WitnessChannelKind × Nat)}
    (hchkQual : hasDoubleColon checkFnName.toList = true)
    (hnd : (pubParams ++ (List.range channels.length).map witnessVarName).Nodup)
    (hwrap : WorldHasFn prepared.environment.source.world (qualified (entryName i)) pubParams
      (qualifyExprF Aiur.Library.Field.BLS12381.F (witnessWrapperBody pubParams channels checkFnName false)))
    {Spec : List (SourceValue Aiur.Library.Field.BLS12381.F) → List (List UInt8) → Prop}
    (hSpec : ∀ (pubArgs : List (SourceValue Aiur.Library.Field.BLS12381.F))
      (h1 h2 : Heap Aiur.Library.Field.BLS12381.F)
      (wPtrs : List (SourceValue Aiur.Library.Field.BLS12381.F)) (ws : List (List UInt8)),
      List.Forall₂ (ByteStreamRel h1) ws wPtrs →
      EvalFn wOrig checkFnName (pubArgs ++ wPtrs) h1 (.field 1) h2 →
      Spec pubArgs ws)
    {pub : List (SourceValue Aiur.Library.Field.BLS12381.F)}
    {rom : Aiur.WidthROM Aiur.Library.Field.BLS12381.F} (valid : rom.Valid)
    {wires : List (Aiur.WireValue Aiur.Library.Field.BLS12381.F)}
    {output : Aiur.WireValue Aiur.Library.Field.BLS12381.F}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.Field.BLS12381.F}
    (rooted : Aiur.Optimized.Depth.erase cert.dcfg root =
      Aiur.Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.Field.BLS12381.F)} (bound : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues cert.compiled.specialized.program.enums wires
      (Aiur.entryValues pub))
    (decoded : output.decode cert.compiled.specialized.program.enums = some (.tuple [])) :
    ∃ ws : List (List UInt8),
      ws.length = channels.length ∧
      (∀ b ∈ ws, isValidByteList (b.map UInt8.toNat)) ∧
      Spec pub ws :=
  cert.accepted_witness_assertOk_sound depth_characteristic_bls12381 hAssert hsio hkio bridge
    hchkQual hnd hwrap hSpec valid signed rooted outside bound checked arguments decoded

end EndToEndCompression

/-! ## Section 6: Kernel-Checked Axiom Fences (`⊆ [propext, Classical.choice, Quot.sound]`) -/

section AxiomFences

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.GoldilocksContracts.ofCheckNative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GoldilocksContracts.ofCheckNative

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.GoldilocksContracts.ofCheckEmulated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GoldilocksContracts.ofCheckEmulated

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.GoldilocksContracts.ofCheckBN254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GoldilocksContracts.ofCheckBN254

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.GoldilocksContracts.ofCheckBLS12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GoldilocksContracts.ofCheckBLS12381

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_field_zmod_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_field_zmod_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOpBody_field_zmod_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_field_zmod_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_goldilocks_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_goldilocks_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOpBody_goldilocks_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_goldilocks_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_blake3_compressInit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_blake3_compressInit_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_blake3_hash_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_blake3_hash_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_blake3_packDigest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_blake3_packDigest_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOp_witness_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOp_witness_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_compressionOpBody_witness_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_compressionOpBody_witness_inv

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOpsCore_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOpsCore_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward_goldilocks

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward_bn254

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward_bls12381

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.evalFn_target_of_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.evalFn_target_of_checkMemo

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_assertOk_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.accepted_assertOk_source

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_passthrough_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.accepted_passthrough_nat

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_witness_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.accepted_witness_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_witness_assertOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.accepted_witness_assertOk_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionCert.accepted_witness_inlineAssertOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionCert.accepted_witness_inlineAssertOk_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.accepted_compression_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_compression_nat

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_assertOk_goldilocks

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_witness_goldilocks

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_assertOk_bn254

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_bn254' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_witness_bn254

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_assertOk_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_assertOk_bls12381

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.compressionCert_witness_bls12381' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressionCert_witness_bls12381

end AxiomFences

/-! ## Section 7: Certified Backward Soundness of Zero-Copy `ByteList` → `Bytes::Stream` -/

deriving instance ReflBEq, LawfulBEq for WitnessIO.DataByteListDesc

section ZeroCopyByteListBackward

open IxCC.AiurBackend.Backward
  (EvalExprN EvalArgsN EvalFnN evalFnN_plain_inv evalExprN_literal_inv evalExprN_var_inv
   evalExprN_let_bind_inv evalExprN_let_wildcard_inv evalExprN_call_inv
   evalExprN_construct_inv evalExprN_store_inv evalExprN_load_inv evalExprN_binary_inv)

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 7.1 Per-Op Zero-Copy `Bytes::Stream` Intrinsic Soundness -/

/-- Certified soundness of zero-copy `blake3.hash` on `Bytes::Stream`:
`IxVMIO::address_to_stream(Blake3::digest_bytes(Blake3::hash(bs)))` extends the heap
monotonically and produces the exact 32-byte BLAKE3 digest as a `Bytes::Stream`
without redundant `UInt8::from_field` lookups or `ByteList` copying. -/
theorem evalExpr_blake3_hash_stream_sound {world : World F}
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {bsVar : String}
    {bytes : List UInt8} {vBs r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == bsVar) = some (bsVar, vBs))
    (hStream : ByteStreamRel h bytes vBs)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::address_to_stream"
        [callE "Blake3::digest_bytes" [callE "Blake3::hash" [vE bsVar]]])) h r h') :
    Heap.Extends h h' ∧
    ByteStreamRel h' (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList r ∧
    (Blake3.Pure.NativeInput bytes →
      Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes) = Blake3.Pure.digest bytes) := by
  have hqA : qualifyName "IxVMIO::address_to_stream" = "IxVMIO::address_to_stream" := rfl
  have hqD : qualifyName "Blake3::digest_bytes" = "Blake3::digest_bytes" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map,
    hqA, hqD, hqH] at ev
  obtain ⟨vDig, h2, evDig, hcalA⟩ := evalExpr_call1_inv ev
  obtain ⟨vCv, h1, evHash, hcalD⟩ := evalExpr_call1_inv evDig
  obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
  rw [hFind] at hl; injection hl with hp; injection hp with _ hEq; subst hEq
  obtain ⟨ext1, rfl⟩ := hb3.hash hStream hcalH
  obtain ⟨rfl, rfl⟩ := hb3.digest_bytes hcalD
  have hlen32 : (Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bytes)).toList.length = 32 :=
    Vector.length_toList
  obtain ⟨ext2, hOut⟩ := WitnessIO.ixvmIo_address_to_stream_sound hix hlen32 hcalA
  exact ⟨ext1.trans ext2, hOut, fun hnat => (hb3.hash_digest hStream hnat hcalH).2.2⟩

private theorem evalExpr_assertWordsEq8_inv {world : World F}
    {digVar : String} {words : List F} {body : Expr} :
    ∀ (ws : List Expr) (idx : Nat) (locals : Environment F Nat) (h h' : Heap F) (r : SourceValue F)
      (_ : locals.find? (·.1 == digVar) = some (digVar, .tuple (words.map .field))),
      EvalExpr world [] locals (qualifyExprF F (assertWordsEq8 digVar ws idx body)) h r h' →
      ∃ hMid, Heap.Extends h hMid ∧
        (∀ j (hj : j < ws.length), ∃ hm1 hm2, ∃ (hlt : idx + j < words.length),
          EvalExpr world [] locals (qualifyExprF F (ws[j]'hj)) hm1
            (.field (words[idx + j]'hlt)) hm2) ∧
        EvalExpr world [] locals (qualifyExprF F body) hMid r h'
  | [], _, _, h, _, _, _, ev =>
    ⟨h, Heap.Extends.refl _, fun _ hj => absurd hj (Nat.not_lt_zero _), ev⟩
  | w :: ws, idx, locals, h, h', r, hDig, ev => by
    simp only [assertWordsEq8, Lower.seqE, qualifyExprF, qualifyExpr, qualifyPat,
      Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, vE] at ev
    obtain ⟨_, h1, evAE, evRest⟩ := evalExpr_let_wildcard_inv ev
    obtain ⟨vL, vR, h0, evIdx, evW, hEqLR, _⟩ := evalExpr_assertEq_inv evAE
    subst hEqLR
    obtain ⟨vDig, evDigV, hproj⟩ := evalExpr_index_inv evIdx
    obtain ⟨hlD, hEqH0⟩ := evalExpr_var_inv evDigV
    rw [hEqH0] at evW
    rw [hDig] at hlD; injection hlD with hp; injection hp with _ hEqD; subst hEqD
    have hidxLt : idx < words.length := by
      simp only [projectValue, pure, Except.pure] at hproj
      cases hget : (words.map (Value.field : F → SourceValue F))[idx]? with
      | none => rw [hget] at hproj; cases hproj
      | some _ =>
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        simpa using hlt
    have hmapLt : idx < (words.map (Value.field : F → SourceValue F)).length := by simpa using hidxLt
    simp only [projectValue, List.getElem?_eq_getElem hmapLt, List.getElem_map,
      pure, Except.pure, Except.ok.injEq] at hproj
    subst hproj
    have ext01 : Heap.Extends h h1 := by
      obtain ⟨dW, evWN⟩ := Backward.EvalExprN.ofEvalExpr evW
      exact evWN.heap_extends
    obtain ⟨hMid, ext1m, hWords, evBody⟩ :=
      evalExpr_assertWordsEq8_inv ws (idx + 1) locals h1 h' r hDig evRest
    refine ⟨hMid, ext01.trans ext1m, ?_, evBody⟩
    intro j hj
    cases j with
    | zero => exact ⟨h, h1, by omega, by simpa [qualifyExprF] using evW⟩
    | succ j' =>
      obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j' (by simpa using hj)
      have hidxEq : idx + (j' + 1) = idx + 1 + j' := by omega
      exact ⟨hm1, hm2, by omega, by simpa [hidxEq] using hev⟩

/-- Certified soundness of zero-copy authenticated witness streaming (`ixvm.io.read_auth_claim` /
`ixvm.io.read_auth_channel` returning `Bytes::Stream` directly with zero `bytestream_to_D5` copy):
any accepted derivation extends the heap monotonically, yields a finite valid `List UInt8`
represented directly by `r` (`ByteStreamRel h' bs r`), and verifies every expected digest word
against `Blake3::pack_digest(Blake3::hash(bs))`. -/
theorem evalExpr_authStream_zeroCopy_sound {world : World F}
    (hb3 : Blake3Contracts world)
    {locals : Environment F Nat}
    {streamExpr : Expr} {expectedWords : List Expr}
    {h h' : Heap F} {r : SourceValue F}
    (hRaw : ∀ vS h1,
      EvalExpr world [] locals (qualifyExprF F streamExpr) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr streamExpr expectedWords (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      let digWords := (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList
      ∀ j (hj : j < expectedWords.length), ∃ hm1 hm2, ∃ (hlt : j < digWords.length),
        EvalExpr world []
          (("_auth_dig", .tuple (digWords.map .field)) :: ("_auth_s", r) :: locals)
          (qualifyExprF F (expectedWords[j]'hj)) hm1 (.field (digWords[j]'hlt)) hm2 := by
  have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [authStreamExpr, letE, callE, vE, qualifyExprF, qualifyExpr, qualifyPat,
    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqP, hqH] at ev
  obtain ⟨vS, h1, evStream, evLetDig⟩ := evalExpr_let_bind_inv ev
  obtain ⟨ext01, bs, hStream1⟩ := hRaw vS h1 evStream
  obtain ⟨vDig, h2, evPack, evAsserts⟩ := evalExpr_let_bind_inv evLetDig
  obtain ⟨vCv, h1b, evHash, hcalP⟩ := evalExpr_call1_inv evPack
  obtain ⟨vArg, h1a, evSV, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hlS, h1aEq⟩ := evalExpr_var_inv evSV; simp at hlS; subst hlS
  rw [h1aEq] at hcalH
  obtain ⟨ext12, rfl⟩ := hb3.hash hStream1 hcalH
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest hcalP
  have hDigFind : (("_auth_dig",
      .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field)) ::
      ("_auth_s", vS) :: locals).find? (·.1 == "_auth_dig") =
    some ("_auth_dig",
      .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList.map .field)) := by
    simp
  obtain ⟨hMid, ext2m, hWords, evRet⟩ :=
    evalExpr_assertWordsEq8_inv expectedWords 0 _ h2 h' r hDigFind evAsserts
  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evRet
  obtain ⟨hlRet, hMidEq⟩ := evalExpr_var_inv evRet
  simp at hlRet; subst hlRet
  rw [← hMidEq] at ext2m
  have extTot : Heap.Extends h1 h' := ext12.trans ext2m
  refine ⟨ext01.trans extTot, bs, hStream1.mono extTot, isValidByteList_ofUInt8List bs, ?_⟩
  dsimp only
  intro j hj
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hj
  exact ⟨hm1, hm2, by simpa using hlt, by simpa using hev⟩

/-- Certified soundness of zero-copy `ixvm.io.read_channel` with `Bytes::Stream` key and output:
`IxVMIO::read_info(chE, IxVMIO::stream_to_addr32(key))` checks exact 32-byte key length and
returns a finite valid `Bytes::Stream`. -/
theorem evalExpr_ixvm_read_channel_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {chE : Expr} {keyVar : String}
    {keyBs : List UInt8} {vKey r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == keyVar) = some (keyVar, vKey))
    (hKeyStream : ByteStreamRel h keyBs vKey)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_info"
        [chE, callE "IxVMIO::stream_to_addr32" [vE keyVar]])) h r h') :
    Heap.Extends h h' ∧ keyBs.length = 32 ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hqI : qualifyName "IxVMIO::read_info" = "IxVMIO::read_info" := rfl
  have hqA : qualifyName "IxVMIO::stream_to_addr32" = "IxVMIO::stream_to_addr32" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqI, hqA] at ev
  obtain ⟨vCh, vAddr, h1, h2, evCh, evAddr, hcalI⟩ := evalExpr_call2_inv ev
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCh
    exact evCN.heap_extends
  obtain ⟨vK, h1b, evKV, hcalA⟩ := evalExpr_call1_inv evAddr
  obtain ⟨hlK, rfl⟩ := evalExpr_var_inv evKV
  rw [hFind] at hlK; injection hlK with hp; injection hp with _ hEqK; subst hEqK
  obtain ⟨rfl, hlen32, _⟩ := WitnessIO.ixvmIo_stream_to_addr32_sound hix (hKeyStream.mono ext01) hcalA
  obtain ⟨ext12, bs, hStream, hValid⟩ := ixvmIo_read_info_sound hix hcalI
  exact ⟨ext01.trans ext12, hlen32, bs, hStream, hValid⟩

/-- Certified soundness of zero-copy `ixvm.io.read_tag` with `Bytes::Stream` key:
`IxVMIO::read_tag(chE, IxVMIO::stream_to_addr32(key))` checks exact 32-byte key length and
returns a `< 2^56` field tag. -/
theorem evalExpr_ixvm_read_tag_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {chE : Expr} {keyVar : String}
    {keyBs : List UInt8} {vKey r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == keyVar) = some (keyVar, vKey))
    (hKeyStream : ByteStreamRel h keyBs vKey)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_tag"
        [chE, callE "IxVMIO::stream_to_addr32" [vE keyVar]])) h r h') :
    Heap.Extends h h' ∧ keyBs.length = 32 ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  have hqT : qualifyName "IxVMIO::read_tag" = "IxVMIO::read_tag" := rfl
  have hqA : qualifyName "IxVMIO::stream_to_addr32" = "IxVMIO::stream_to_addr32" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqT, hqA] at ev
  obtain ⟨vCh, vAddr, h1, h2, evCh, evAddr, hcalT⟩ := evalExpr_call2_inv ev
  have ext01 : Heap.Extends h h1 := by
    obtain ⟨dC, evCN⟩ := Backward.EvalExprN.ofEvalExpr evCh
    exact evCN.heap_extends
  obtain ⟨vK, h1b, evKV, hcalA⟩ := evalExpr_call1_inv evAddr
  obtain ⟨hlK, rfl⟩ := evalExpr_var_inv evKV
  rw [hFind] at hlK; injection hlK with hp; injection hp with _ hEqK; subst hEqK
  obtain ⟨rfl, hlen32, _⟩ := WitnessIO.ixvmIo_stream_to_addr32_sound hix (hKeyStream.mono ext01) hcalA
  obtain ⟨rfl, n, hlt, hr⟩ := ixvmIo_read_tag_sound hix hcalT
  exact ⟨ext01, hlen32, n, hlt, hr⟩

/-! ### 7.2 Value & Pattern Simulation Relation (`StreamValRel`) -/

/-- Core Aiur type rewrite corresponding to replacing `Prog::<d.enumName>` with `Bytes::Stream`. -/
def rewriteCoreTy (d : WitnessIO.DataByteListDesc) : Aiur.Ty → Aiur.Ty
  | .field => .field
  | .tuple ts => .tuple (ts.map (rewriteCoreTy d))
  | .ptr t => .ptr (rewriteCoreTy d t)
  | .enum nm =>
    if nm == qualified d.enumName then .ptr (.enum Blake3Spec.byteStreamEnum) else .enum nm
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

/-- True iff core Aiur type `t` does not contain `Blake3Spec.byteStreamEnum`. -/
def coreTyNoByteStream : Aiur.Ty → Prop
  | .field => True
  | .tuple ts => ∀ t ∈ ts, coreTyNoByteStream t
  | .ptr t => coreTyNoByteStream t
  | .enum nm => nm ≠ Blake3Spec.byteStreamEnum
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | have := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega

private theorem rewriteCoreTy_ne_byteStreamEnum (d : WitnessIO.DataByteListDesc) :
    ∀ {t : Aiur.Ty}, coreTyNoByteStream t →
      rewriteCoreTy d t ≠ .enum Blake3Spec.byteStreamEnum
  | .field, _ => by simp [rewriteCoreTy]
  | .tuple _, _ => by simp [rewriteCoreTy]
  | .ptr _, _ => by simp [rewriteCoreTy]
  | .enum nm, hno => by
    simp only [coreTyNoByteStream] at hno
    simp only [rewriteCoreTy]
    split
    · intro h; cases h
    · intro h; injection h with hnm; exact hno hnm

theorem rewriteCoreTy_inj (d : WitnessIO.DataByteListDesc) :
    ∀ {t₁ t₂ : Aiur.Ty}, coreTyNoByteStream t₁ → coreTyNoByteStream t₂ →
      rewriteCoreTy d t₁ = rewriteCoreTy d t₂ → t₁ = t₂
  | .field, .field, _, _, _ => rfl
  | .tuple ts₁, .tuple ts₂, h1, h2, heq => by
    simp only [coreTyNoByteStream] at h1 h2
    simp only [rewriteCoreTy, Aiur.Ty.tuple.injEq] at heq
    congr 1
    have go : ∀ {xs ys : List Aiur.Ty},
        (∀ x ∈ xs, coreTyNoByteStream x) →
        (∀ y ∈ ys, coreTyNoByteStream y) →
        (∀ x ∈ xs, ∀ y ∈ ys, rewriteCoreTy d x = rewriteCoreTy d y → x = y) →
        xs.map (rewriteCoreTy d) = ys.map (rewriteCoreTy d) → xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys _ _ _ hm; cases ys <;> simp at hm; rfl
      | cons x xs ih =>
        intro ys hx hy hinj hm
        cases ys with
        | nil => simp at hm
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at hm
          rw [hinj x List.mem_cons_self y List.mem_cons_self hm.1,
              ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
                 (fun b hb => hy b (List.mem_cons_of_mem _ hb))
                 (fun a ha b hb => hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
                 hm.2]
    exact go h1 h2 (fun x hx y hy hxy =>
      rewriteCoreTy_inj d (h1 x hx) (h2 y hy) hxy) heq
  | .ptr t₁, .ptr t₂, h1, h2, heq => by
    simp only [coreTyNoByteStream] at h1 h2
    simp only [rewriteCoreTy, Aiur.Ty.ptr.injEq] at heq
    exact congrArg Aiur.Ty.ptr (rewriteCoreTy_inj d h1 h2 heq)
  | .ptr t₁, .enum nm₂, h1, _, heq => by
    simp only [coreTyNoByteStream] at h1
    simp only [rewriteCoreTy] at heq
    split at heq
    · injection heq with hptr
      exact absurd hptr (rewriteCoreTy_ne_byteStreamEnum d h1)
    · cases heq
  | .enum nm₁, .ptr t₂, _, h2, heq => by
    simp only [coreTyNoByteStream] at h2
    simp only [rewriteCoreTy] at heq
    split at heq
    · injection heq with hptr
      exact absurd hptr.symm (rewriteCoreTy_ne_byteStreamEnum d h2)
    · cases heq
  | .enum nm₁, .enum nm₂, _, _, heq => by
    simp only [rewriteCoreTy] at heq
    split at heq <;> split at heq
    · next h1 h2 =>
      rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]
    · cases heq
    · cases heq
    · injection heq with hnm; rw [hnm]
  | .field, .tuple _, _, _, heq | .field, .ptr _, _, _, heq
  | .tuple _, .field, _, _, heq | .tuple _, .ptr _, _, _, heq
  | .ptr _, .field, _, _, heq | .ptr _, .tuple _, _, _, heq => by
    simp [rewriteCoreTy] at heq
  | .field, .enum _, _, _, heq | .tuple _, .enum _, _, _, heq => by
    simp only [rewriteCoreTy] at heq; split at heq <;> cases heq
  | .enum _, .field, _, _, heq | .enum _, .tuple _, _, _, heq => by
    simp only [rewriteCoreTy] at heq; split at heq <;> cases heq
termination_by t₁ _ => sizeOf t₁
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem ‹_ ∈ ts₁›; omega)

/-- Simulation relation between a zero-copy `Bytes::Stream` value `vOpt` on `hOpt` and
the corresponding unboxed `Prog::<d.enumName>` value `vOrig` on `hOrig`. -/
inductive StreamValRel (d : WitnessIO.DataByteListDesc) (hOpt hOrig : Heap F) :
    SourceValue F → SourceValue F → Prop where
  | field (x : F) :
      StreamValRel d hOpt hOrig (.field x) (.field x)
  | byteList {bs : List UInt8} {vOpt vOrig : SourceValue F} :
      ByteStreamRel hOpt bs vOpt →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig →
      StreamValRel d hOpt hOrig vOpt vOrig
  | tuple {vsOpt vsOrig : List (SourceValue F)} :
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig →
      StreamValRel d hOpt hOrig (.tuple vsOpt) (.tuple vsOrig)
  | construct {ty ctor : String} {vsOpt vsOrig : List (SourceValue F)} :
      ty ≠ qualified d.enumName →
      ty ≠ Blake3Spec.byteStreamEnum →
      List.Forall₂ (StreamValRel d hOpt hOrig) vsOpt vsOrig →
      StreamValRel d hOpt hOrig (.construct ty ctor vsOpt) (.construct ty ctor vsOrig)
  | ptr {tyOpt tyOrig : Aiur.Ty} {aOpt aOrig : Nat} {uOpt uOrig : SourceValue F} :
      coreTyNoByteStream tyOrig →
      tyOpt = rewriteCoreTy d tyOrig →
      hOpt[aOpt]? = some uOpt →
      hOrig[aOrig]? = some uOrig →
      uOpt.type = tyOpt →
      uOrig.type = tyOrig →
      StreamValRel d hOpt hOrig uOpt uOrig →
      StreamValRel d hOpt hOrig (.ptr tyOpt aOpt) (.ptr tyOrig aOrig)

omit [DecidableEq F] in
theorem StreamValRel.mono {d : WitnessIO.DataByteListDesc}
    {hOpt hOpt' hOrig hOrig' : Heap F}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    StreamValRel d hOpt' hOrig' vOpt vOrig := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => List.Forall₂ (StreamValRel d hOpt' hOrig') xs ys) with
  | field x => exact .field x
  | byteList hs hd => exact .byteList (hs.mono extOpt) (hd.mono extOrig)
  | tuple _ ih => exact .tuple ih
  | construct hne1 hne2 _ ih => exact .construct hne1 hne2 ih
  | ptr hno hty h1 h2 ht1 ht2 _ ih =>
    exact .ptr hno hty (Blake3Spec.cell_extend extOpt h1) (Blake3Spec.cell_extend extOrig h2) ht1 ht2 ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
private theorem byteStreamRel_type {h : Heap F} {bs : List UInt8} {v : SourceValue F}
    (hs : ByteStreamRel h bs v) : v.type = .ptr (.enum Blake3Spec.byteStreamEnum) := by
  cases hs <;> simp [Value.type]

omit [DecidableEq F] in
private theorem dataByteListRel_type {en nilC consC : String} {h : Heap F} {bs : List UInt8}
    {v : SourceValue F} (hd : WitnessIO.DataByteListRel en nilC consC h bs v) :
    v.type = .enum en := by
  cases hd <;> simp

omit [DecidableEq F] in
theorem StreamValRel.type_eq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    vOpt.type = rewriteCoreTy d vOrig.type := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => xs.map Value.type = (ys.map Value.type).map (rewriteCoreTy d)) with
  | field x => simp [Value.type, rewriteCoreTy]
  | byteList hs hd =>
    rw [byteStreamRel_type hs, dataByteListRel_type hd]
    simp [rewriteCoreTy]
  | tuple _ ih =>
    simp only [Value.type, rewriteCoreTy, Aiur.Ty.tuple.injEq]
    exact ih
  | construct hne1 _ _ _ =>
    simp [rewriteCoreTy, beq_eq_false_iff_ne.mpr hne1]
  | ptr _ hty _ _ _ _ _ _ =>
    simp [Value.type, rewriteCoreTy, hty]
  | nil => rfl
  | cons _ _ ih1 ih2 =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih1, ih2⟩

private def AllCoreNoBS {F : Type} (ys : List (SourceValue F)) : Prop :=
  ∀ y ∈ ys, coreTyNoByteStream y.type

omit [DecidableEq F] in
theorem StreamValRel.orig_noByteStream {d : WitnessIO.DataByteListDesc}
    (hneDB : qualified d.enumName ≠ Blake3Spec.byteStreamEnum)
    {hOpt hOrig : Heap F} {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig) :
    coreTyNoByteStream vOrig.type := by
  induction hr using StreamValRel.rec
    (motive_2 := fun _ ys _ => AllCoreNoBS ys) with
  | field _ => simp [Value.type, coreTyNoByteStream]
  | byteList _ hd =>
    rw [dataByteListRel_type hd]
    simp only [coreTyNoByteStream]
    exact hneDB
  | tuple _ ih =>
    simp only [Value.type, coreTyNoByteStream]
    intro t ht
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
    exact ih y hy
  | construct _ hne2 _ _ =>
    simp only [Value.type, coreTyNoByteStream]
    exact hne2
  | ptr hno _ _ _ _ _ _ _ =>
    simp only [Value.type, coreTyNoByteStream]
    exact hno
  | nil => intro _ h; cases h
  | cons _ _ ih1 ih2 =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact ih1
    · exact ih2 y hrest

omit [DecidableEq F] in
theorem StreamValRel.byteStream_inv {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {addr : Nat} {vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig (.ptr (.enum Blake3Spec.byteStreamEnum) addr) vOrig) :
    ∃ bs : List UInt8,
      ByteStreamRel hOpt bs (.ptr (.enum Blake3Spec.byteStreamEnum) addr) ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs vOrig := by
  cases hr with
  | byteList hs hd => exact ⟨_, hs, hd⟩
  | ptr hno hty _ _ _ _ _ =>
    exact absurd hty.symm (rewriteCoreTy_ne_byteStreamEnum d hno)

omit [Field F] [DecidableEq F] in
private theorem pointerFree_tuple_iff {vs : List (SourceValue F)} :
    (Value.tuple vs).pointerFree = true ↔ ∀ v ∈ vs, v.pointerFree = true := by
  rw [Value.pointerFree, List.all_eq_true]
  constructor
  · intro h v hv; exact h _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact h v hv

omit [Field F] [DecidableEq F] in
private theorem pointerFree_construct_iff {ty ctor : String} {vs : List (SourceValue F)} :
    (Value.construct ty ctor vs).pointerFree = true ↔ ∀ v ∈ vs, v.pointerFree = true := by
  rw [Value.pointerFree, List.all_eq_true]
  constructor
  · intro h v hv; exact h _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  · intro h x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact h v hv

private def PfListRel {F : Type} (xs ys : List (SourceValue F)) : Prop :=
  (∀ x ∈ xs, x.pointerFree = true) → ys = xs ∧ ∀ y ∈ ys, y.pointerFree = true

omit [DecidableEq F] in
theorem StreamValRel.pointerFree_eq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt vOrig : SourceValue F}
    (hr : StreamValRel d hOpt hOrig vOpt vOrig)
    (hpf : vOpt.pointerFree = true) :
    vOrig = vOpt ∧ vOrig.pointerFree = true := by
  induction hr using StreamValRel.rec
    (motive_2 := fun xs ys _ => PfListRel xs ys) with
  | field x => exact ⟨rfl, hpf⟩
  | byteList hs _ => cases hs <;> simp [Value.pointerFree] at hpf
  | tuple _ ih =>
    have hpf' := pointerFree_tuple_iff.mp hpf
    obtain ⟨rfl, _⟩ := ih hpf'
    exact ⟨rfl, pointerFree_tuple_iff.mpr hpf'⟩
  | construct _ _ _ ih =>
    have hpf' := pointerFree_construct_iff.mp hpf
    obtain ⟨rfl, _⟩ := ih hpf'
    exact ⟨rfl, pointerFree_construct_iff.mpr hpf'⟩
  | ptr _ _ _ _ _ _ _ _ => simp [Value.pointerFree] at hpf
  | nil => intro _; exact ⟨rfl, fun _ h => by cases h⟩
  | cons _ _ ih1 ih2 =>
    intro hall
    have h1 := ih1 (hall _ List.mem_cons_self)
    have h2 := ih2 (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact ⟨by rw [h1.1, h2.1], fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hrest
      · exact h1.2
      · exact h2.2 y hrest⟩

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_ptr_contents {h : Heap F} {ty : Aiur.Ty} {a₁ a₂ : Nat}
    {s₁ s₂ : SourceValue F}
    (heq : HeapValueEq h (.ptr ty a₁) (.ptr ty a₂))
    (h₁ : h[a₁]? = some s₁) (h₂ : h[a₂]? = some s₂) :
    HeapValueEq h s₁ s₂ := by
  cases heq with
  | refl => rw [h₁] at h₂; injection h₂ with hs; subst hs; exact .refl _
  | ptr h₁' h₂' _ _ hc =>
    rw [h₁] at h₁'; injection h₁' with hs₁; subst hs₁
    rw [h₂] at h₂'; injection h₂' with hs₂; subst hs₂
    exact hc

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_construct_inv {h : Heap F} {n₁ n₂ c₁ c₂ : String}
    {xs₁ xs₂ : List (SourceValue F)}
    (heq : HeapValueEq h (.construct n₁ c₁ xs₁) (.construct n₂ c₂ xs₂)) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ List.Forall₂ (HeapValueEq h) xs₁ xs₂ := by
  generalize ha : (Value.construct n₁ c₁ xs₁ : SourceValue F) = a at heq
  generalize hb : (Value.construct n₂ c₂ xs₂ : SourceValue F) = b at heq
  cases heq with
  | refl =>
    rw [← ha] at hb; injection hb with hn hc hxs
    subst hn hc hxs
    exact ⟨rfl, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
  | construct items =>
    injection ha with hn1 hc1 hxs1; injection hb with hn2 hc2 hxs2
    subst hn1 hc1 hxs1 hn2 hc2 hxs2
    exact ⟨rfl, rfl, items⟩
  | tuple _ | ptr _ _ _ _ _ => cases ha

omit [Field F] [DecidableEq F] in
private theorem heapValueEq_field_inv {h : Heap F} {x y : F}
    (heq : HeapValueEq h (.field x) (.field y)) : x = y := by
  generalize ha : (Value.field x : SourceValue F) = a at heq
  generalize hb : (Value.field y : SourceValue F) = b at heq
  cases heq with
  | refl => rw [← ha] at hb; exact (Value.field.inj hb).symm
  | tuple _ | construct _ | ptr _ _ _ _ _ => cases ha

omit [DecidableEq F] in
private theorem byteStreamRel_heapValueEq_dataByteList {d : WitnessIO.DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {bs₁ bs₂ : List UInt8} {vOpt₁ vOpt₂ vOrig₁ vOrig₂ : SourceValue F},
      ByteStreamRel hOpt bs₁ vOpt₁ →
      ByteStreamRel hOpt bs₂ vOpt₂ →
      HeapValueEq hOpt vOpt₁ vOpt₂ →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs₁ vOrig₁ →
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig bs₂ vOrig₂ →
      HeapValueEq hOrig vOrig₁ vOrig₂
  | [], [], _, _, _, _, .nil _, .nil _, _, .nil, .nil => .refl _
  | [], _ :: _, _, _, _, _, .nil h1, .cons h2 _ _, heq, _, _ => by
    have ⟨_, hnc, _⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    exact absurd hnc (by decide)
  | _ :: _, [], _, _, _, _, .cons h1 _ _, .nil h2, heq, _, _ => by
    have ⟨_, hnc, _⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    exact absurd hnc (by decide)
  | b₁ :: r₁, b₂ :: r₂, _, _, _, _,
    .cons h1 hhd1 htl1, .cons h2 hhd2 htl2, heq,
    .cons hat1 hdt1, .cons hat2 hdt2 => by
    have hhd1' : _ = Value.field (b₁.toNat : F) := hhd1
    have hhd2' : _ = Value.field (b₂.toNat : F) := hhd2
    rw [hhd1'] at h1; rw [hhd2'] at h2
    have ⟨_, _, items⟩ := heapValueEq_construct_inv (heapValueEq_ptr_contents heq h1 h2)
    cases items with | cons hb trest =>
    cases trest with | cons ht tnil =>
    cases tnil
    have hbEq : (b₁.toNat : F) = (b₂.toNat : F) := heapValueEq_field_inv hb
    have htvEq := byteStreamRel_heapValueEq_dataByteList htl1 htl2 ht hdt1 hdt2
    have hptrEq : HeapValueEq hOrig (.ptr (.enum (qualified d.enumName)) _)
        (.ptr (.enum (qualified d.enumName)) _) :=
      .ptr hat1 hat2 (dataByteListRel_type hdt1) (dataByteListRel_type hdt2) htvEq
    exact .construct (.cons (hbEq ▸ .refl _) (.cons hptrEq .nil))

private def HeapEqStep {F : Type} [Field F] (d : WitnessIO.DataByteListDesc)
    (hOpt hOrig : Heap F) (vOpt₁ vOrig₁ : SourceValue F) : Prop :=
  ∀ {vOpt₂ vOrig₂}, StreamValRel d hOpt hOrig vOpt₂ vOrig₂ →
    HeapValueEq hOpt vOpt₁ vOpt₂ → HeapValueEq hOrig vOrig₁ vOrig₂

private def HeapEqListStep {F : Type} [Field F] (d : WitnessIO.DataByteListDesc)
    (hOpt hOrig : Heap F) (xs₁ ys₁ : List (SourceValue F)) : Prop :=
  ∀ {xs₂ ys₂}, List.Forall₂ (StreamValRel d hOpt hOrig) xs₂ ys₂ →
    List.Forall₂ (HeapValueEq hOpt) xs₁ xs₂ → List.Forall₂ (HeapValueEq hOrig) ys₁ ys₂

omit [DecidableEq F] in
theorem StreamValRel.heapValueEq {d : WitnessIO.DataByteListDesc} {hOpt hOrig : Heap F}
    {vOpt₁ vOpt₂ vOrig₁ vOrig₂ : SourceValue F}
    (hr₁ : StreamValRel d hOpt hOrig vOpt₁ vOrig₁)
    (hr₂ : StreamValRel d hOpt hOrig vOpt₂ vOrig₂)
    (heq : HeapValueEq hOpt vOpt₁ vOpt₂) :
    HeapValueEq hOrig vOrig₁ vOrig₂ := by
  refine StreamValRel.rec
    (motive_1 := fun a b _ => HeapEqStep d hOpt hOrig a b)
    (motive_2 := fun xs ys _ => HeapEqListStep d hOpt hOrig xs ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr₁ hr₂ heq
  · intro x vOpt₂ vOrig₂ hr₂ heq
    have hvEq : vOpt₂ = .field x := by
      generalize ha : (Value.field x : SourceValue F) = a at heq
      cases heq with
      | refl => rfl
      | tuple _ | construct _ | ptr _ _ _ _ _ => cases ha
    subst hvEq
    cases hr₂ with
    | field _ => exact .refl _
    | byteList hs _ => cases hs
  · intro bs vOpt₁ vOrig₁ hs₁ hd₁ vOpt₂ vOrig₂ hr₂ heq
    cases hs₁ with
    | nil h1 =>
      have hptr : ∃ a₂, vOpt₂ = .ptr (.enum Blake3Spec.byteStreamEnum) a₂ := by
        cases heq with
        | refl => exact ⟨_, rfl⟩
        | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
      obtain ⟨a₂, rfl⟩ := hptr
      obtain ⟨bs₂, hs₂, hd₂⟩ := hr₂.byteStream_inv
      exact byteStreamRel_heapValueEq_dataByteList (.nil h1) hs₂ heq hd₁ hd₂
    | cons h1 hhd1 htl1 =>
      have hptr : ∃ a₂, vOpt₂ = .ptr (.enum Blake3Spec.byteStreamEnum) a₂ := by
        cases heq with
        | refl => exact ⟨_, rfl⟩
        | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
      obtain ⟨a₂, rfl⟩ := hptr
      obtain ⟨bs₂, hs₂, hd₂⟩ := hr₂.byteStream_inv
      exact byteStreamRel_heapValueEq_dataByteList (.cons h1 hhd1 htl1) hs₂ heq hd₁ hd₂
  · intro vsOpt vsOrig _ ih vOpt₂ vOrig₂ hr₂ heq
    have hxs : ∃ ysOpt, vOpt₂ = .tuple ysOpt ∧ List.Forall₂ (HeapValueEq hOpt) vsOpt ysOpt := by
      cases heq with
      | refl => exact ⟨vsOpt, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
      | tuple items => exact ⟨_, rfl, items⟩
    obtain ⟨ysOpt, rfl, hitems⟩ := hxs
    cases hr₂ with
    | byteList hs _ => cases hs
    | tuple hrel₂ => exact .tuple (ih hrel₂ hitems)
  · intro ty ctor vsOpt vsOrig _ _ _ ih vOpt₂ vOrig₂ hr₂ heq
    have hxs : ∃ ysOpt, vOpt₂ = .construct ty ctor ysOpt ∧
        List.Forall₂ (HeapValueEq hOpt) vsOpt ysOpt := by
      cases heq with
      | refl => exact ⟨vsOpt, rfl, List.forall₂_same.mpr fun x _ => .refl x⟩
      | construct items => exact ⟨_, rfl, items⟩
    obtain ⟨ysOpt, rfl, hitems⟩ := hxs
    cases hr₂ with
    | byteList hs _ => cases hs
    | construct _ _ hrel₂ => exact .construct (ih hrel₂ hitems)
  · intro tyOpt tyOrig aOpt aOrig uOpt uOrig hno hty hOpt1 hOrig1 htOpt1 htOrig1 _ ih vOpt₂ vOrig₂ hr₂ heq
    have hptr : ∃ aOpt₂, vOpt₂ = .ptr tyOpt aOpt₂ := by
      cases heq with
      | refl => exact ⟨_, rfl⟩
      | ptr _ _ _ _ _ => exact ⟨_, rfl⟩
    obtain ⟨aOpt₂, rfl⟩ := hptr
    cases hr₂ with
    | byteList hs _ =>
      have htyBS : tyOpt = Aiur.Ty.enum Blake3Spec.byteStreamEnum := by
        cases hs <;> rfl
      exact absurd (hty.symm.trans htyBS) (rewriteCoreTy_ne_byteStreamEnum d hno)
    | ptr hno₂ hty₂ hOpt2 hOrig2 _ htOrig2 hrel₂ =>
      have htyEq := rewriteCoreTy_inj d hno hno₂ (hty.symm.trans hty₂)
      subst htyEq
      have hc := heapValueEq_ptr_contents heq hOpt1 hOpt2
      exact .ptr hOrig1 hOrig2 htOrig1 htOrig2 (ih hrel₂ hc)
  · intro xs₂ ys₂ hrel₂ heqs
    cases heqs; cases hrel₂; exact .nil
  · intro a b l₁ l₂ _ _ ih1 ih2 xs₂ ys₂ hrel₂ heqs
    cases heqs with | cons he1 het =>
    cases hrel₂ with | cons hr1 hrt =>
    exact .cons (ih1 hr1 he1) (ih2 hrt het)

private theorem qualifyName_ne_of_safe {d : WitnessIO.DataByteListDesc}
    {nm : String}
    (hne1 : nm ≠ d.enumName) (hne2 : nm ≠ qualified d.enumName)
    (hNoDol : nm.toList.contains '$' = false) :
    qualifyName nm ≠ qualified d.enumName ∧ qualifyName nm ≠ Blake3Spec.byteStreamEnum := by
  refine ⟨?_, ?_⟩
  · unfold qualifyName
    split
    · exact hne2
    · intro h
      have h1 := congrArg (fun s => s.toList.drop 6) h
      simp [qualified, moduleName, String.toList_append] at h1
      exact hne1 (String.ext h1)
  · intro h
    have hdol := congrArg (fun s => s.toList.contains '$') h
    have hBS : Blake3Spec.byteStreamEnum.toList.contains '$' = true := by
      unfold Blake3Spec.byteStreamEnum Aiur.Generic.Instance.symbol
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, String.toList_ofList]
      rfl
    have hQ : (qualifyName nm).toList.contains '$' = nm.toList.contains '$' := by
      unfold qualifyName
      split
      · rfl
      · unfold qualified moduleName
        have hPre : ("Prog" ++ "::").toList.contains '$' = false := by decide
        rw [String.toList_append, List.contains_append, hPre, Bool.false_or]
    rw [hQ, hBS] at hdol
    rw [hdol] at hNoDol
    cases hNoDol

private theorem qualifyName_eq_qualified_of_noColon {nm : String}
    (h : hasDoubleColon nm.toList = false) : qualifyName nm = qualified nm := by
  simp [qualifyName, h]

private theorem qualifyName_eq_self_of_colon {nm : String}
    (h : hasDoubleColon nm.toList = true) : qualifyName nm = nm := by
  simp [qualifyName, h]

private theorem qualified_inj {a b : String} (h : qualified a = qualified b) : a = b := by
  have h1 := congrArg (fun s => s.toList.drop 6) h
  simp [qualified, moduleName, String.toList_append] at h1
  exact String.ext h1

private theorem qualified_ne_byteStreamEnum (nm : String) :
    qualified nm ≠ Blake3Spec.byteStreamEnum := by
  intro hEq
  have h1 := congrArg (fun s => s.toList.head?) hEq
  simp [qualified, moduleName, Blake3Spec.byteStreamEnum, Aiur.Generic.Instance.symbol,
    String.toList_append, String.toList_ofList] at h1

private theorem isProgQualified_qualified (nm : String) :
    isProgQualified (qualified nm) = true := by
  unfold isProgQualified qualified moduleName
  rw [String.toList_append]
  rfl

private theorem ne_qualified_of_not_isProgQualified {nm other : String}
    (h : isProgQualified nm = false) : nm ≠ qualified other := by
  intro heq
  rw [heq, isProgQualified_qualified] at h
  cases h

private theorem isZbsName_zbsHasVar (n : Nat) : isZbsName (zbsHasVar n) = true := by
  unfold isZbsName zbsHasVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsByteVar (n : Nat) : isZbsName (zbsByteVar n) = true := by
  unfold isZbsName zbsByteVar; rw [String.toList_append]; rfl

private theorem isZbsName_zbsRestVar (n : Nat) : isZbsName (zbsRestVar n) = true := by
  unfold isZbsName zbsRestVar; rw [String.toList_append]; rfl

private theorem ne_zbsHasVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsHasVar n := by
  intro h; rw [h, isZbsName_zbsHasVar] at hx; cases hx

private theorem ne_zbsByteVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsByteVar n := by
  intro h; rw [h, isZbsName_zbsByteVar] at hx; cases hx

private theorem ne_zbsRestVar_of_not_zbs {x : String} (hx : !isZbsName x = true) (n : Nat) :
    x ≠ zbsRestVar n := by
  intro h; rw [h, isZbsName_zbsRestVar] at hx; cases hx

private theorem zbsHasVar_ne_zbsByteVar (i j : Nat) : zbsHasVar i ≠ zbsByteVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsByteVar, String.toList_append] at hc

private theorem zbsHasVar_ne_zbsRestVar (i j : Nat) : zbsHasVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsHasVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_ne_zbsRestVar (i j : Nat) : zbsByteVar i ≠ zbsRestVar j := by
  intro h
  have hc := congrArg (fun s => s.toList[5]?) h
  simp [zbsByteVar, zbsRestVar, String.toList_append] at hc

private theorem zbsByteVar_inj {i j : Nat} (h : zbsByteVar i = zbsByteVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsByteVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem zbsRestVar_inj {i j : Nat} (h : zbsRestVar i = zbsRestVar j) : i = j := by
  have h1 := congrArg (fun s => s.toList.drop 7) h
  simp [zbsRestVar, String.toList_append] at h1
  exact Lower.localName_inj (String.ext h1)

private theorem namesNodup_iff_nodup {xs : List String} :
    namesNodup xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [namesNodup]
  | cons x rest ih =>
    simp [namesNodup, Bool.and_eq_true, List.nodup_cons, ih]

private theorem find?_eq_some_of_mem_nodup {α : Type} {key : α → String}
    {xs : List α} (hnd : (xs.map key).Nodup) {x : α} (hmem : x ∈ xs) :
    xs.find? (fun a => key a == key x) = some x := by
  induction xs with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hne : key a ≠ key x := fun heq =>
        hnd.1 (heq ▸ List.mem_map.mpr ⟨x, hrest, rfl⟩)
      simp [List.find?, beq_eq_false_iff_ne.mpr hne, ih hnd.2 hrest]

private theorem findDataByteListDesc_ctors {enums : List Aiur.Generic.EnumDecl}
    {d : WitnessIO.DataByteListDesc}
    (hDesc : findDataByteListDesc enums (.named d.enumName []) = some d)
    (hCtorNd : ∀ ed ∈ enums, (ed.constructors.map (·.name)).Nodup) :
    (enums.any (·.name == d.enumName) = true) ∧
    findEnumCtorFields enums d.enumName d.nilCtor = some [] ∧
    findEnumCtorFields enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])] := by
  unfold findDataByteListDesc at hDesc
  dsimp only at hDesc
  cases hEn : enums.find? (·.name == d.enumName) with
  | none => rw [hEn] at hDesc; simp at hDesc
  | some ed =>
    rw [hEn] at hDesc
    dsimp only at hDesc
    split at hDesc
    · cases hNil : ed.constructors.find? (·.fields.isEmpty) with
      | none => rw [hNil] at hDesc; simp at hDesc
      | some cNil =>
        rw [hNil] at hDesc
        cases hCons : ed.constructors.find? (fun c => c.fields == [.field, .ptr (.named d.enumName [])]) with
        | none => rw [hCons] at hDesc; simp at hDesc
        | some cCons =>
          rw [hCons] at hDesc
          simp only [Option.some.injEq] at hDesc
          have hNilEq : cNil.name = d.nilCtor := congrArg WitnessIO.DataByteListDesc.nilCtor hDesc
          have hConsEq : cCons.name = d.consCtor := congrArg WitnessIO.DataByteListDesc.consCtor hDesc
          have hNilEmpty : cNil.fields = [] := List.isEmpty_iff.mp (by simpa using List.find?_some hNil)
          have hConsFields : cCons.fields = [.field, .ptr (.named d.enumName [])] :=
            beq_iff_eq.mp (by simpa using List.find?_some hCons)
          have hedMem : ed ∈ enums := List.mem_of_find?_eq_some hEn
          have hnd := hCtorNd ed hedMem
          have hFindNil : ed.constructors.find? (·.name == d.nilCtor) = some cNil := by
            rw [← hNilEq]
            exact find?_eq_some_of_mem_nodup hnd (List.mem_of_find?_eq_some hNil)
          have hFindCons : ed.constructors.find? (·.name == d.consCtor) = some cCons := by
            rw [← hConsEq]
            exact find?_eq_some_of_mem_nodup hnd (List.mem_of_find?_eq_some hCons)
          refine ⟨?_, ?_, ?_⟩
          · exact List.any_eq_true.mpr ⟨ed, hedMem, by simpa using List.find?_some hEn⟩
          · simp [findEnumCtorFields, hEn, hFindNil, hNilEmpty]
          · simp [findEnumCtorFields, hEn, hFindCons, hConsFields]
    · simp at hDesc

/-- Runtime typing invariant on `worldOpt` values matching `ByteListAbsTy`. Certifies that
every `.ptr` value is a genuine pointer (never a `Bytes::Stream`) and every `.enum d.enumName`
value is a valid `ByteStreamRel`. -/
inductive ValHasAbsTy (d : WitnessIO.DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (hOpt : Heap F) : ByteListAbsTy → SourceValue F → Prop where
  | pf {v : SourceValue F} :
      v.pointerFree = true →
      ValHasAbsTy d enums hOpt .pf v
  | tuple {ts : List ByteListAbsTy} {vs : List (SourceValue F)} :
      List.Forall₂ (ValHasAbsTy d enums hOpt) ts vs →
      ValHasAbsTy d enums hOpt (.tuple ts) (.tuple vs)
  | ptr {t : ByteListAbsTy} {tyOpt : Aiur.Ty} {aOpt : Nat} {uOpt : SourceValue F} :
      tyOpt ≠ .enum Blake3Spec.byteStreamEnum →
      hOpt[aOpt]? = some uOpt →
      uOpt.type = tyOpt →
      ValHasAbsTy d enums hOpt t uOpt →
      ValHasAbsTy d enums hOpt (.ptr t) (.ptr tyOpt aOpt)
  | byteList {bs : List UInt8} {v : SourceValue F} :
      ByteStreamRel hOpt bs v →
      ValHasAbsTy d enums hOpt (.enum d.enumName) v
  | enum {nm ctor : String} {ed : Aiur.Generic.EnumDecl} {c : Aiur.Generic.ConstructorDecl}
      {vs : List (SourceValue F)} :
      nm ≠ d.enumName →
      enums.find? (·.name == nm) = some ed →
      ed.constructors.find? (·.name == ctor) = some c →
      List.Forall₂ (ValHasAbsTy d enums hOpt) (absTyOfLowerList enums c.fields) vs →
      ValHasAbsTy d enums hOpt (.enum nm) (.construct (qualified nm) ctor vs)

omit [DecidableEq F] in
theorem ValHasAbsTy.mono {d : WitnessIO.DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {hOpt hOpt' : Heap F} (ext : Heap.Extends hOpt hOpt')
    {t : ByteListAbsTy} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt t v) :
    ValHasAbsTy d enums hOpt' t v := by
  induction hv using ValHasAbsTy.rec
    (motive_2 := fun ts vs _ => List.Forall₂ (ValHasAbsTy d enums hOpt') ts vs) with
  | pf hpf => exact .pf hpf
  | tuple _ ih => exact .tuple ih
  | ptr hne hget hty _ ih => exact .ptr hne (Blake3Spec.cell_extend ext hget) hty ih
  | byteList hs => exact .byteList (hs.mono ext)
  | «enum» hne hed hc _ ih => exact .enum hne hed hc ih
  | nil => exact .nil
  | cons _ _ ih1 ih2 => exact .cons ih1 ih2

omit [DecidableEq F] in
theorem ValHasAbsTy.pf_inv {d : WitnessIO.DataByteListDesc} {enums : List Aiur.Generic.EnumDecl}
    {hOpt : Heap F} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt .pf v) : v.pointerFree = true := by
  cases hv; assumption

omit [DecidableEq F] in
theorem ValHasAbsTy.byteList_inv {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt (.enum d.enumName) v) :
    ∃ bs : List UInt8, ByteStreamRel hOpt bs v := by
  cases hv with
  | byteList hs => exact ⟨_, hs⟩
  | «enum» hne _ _ _ => exact absurd rfl hne

omit [DecidableEq F] in
theorem ValHasAbsTy.ptr_inv {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} {t : ByteListAbsTy} {v : SourceValue F}
    (hv : ValHasAbsTy d enums hOpt (.ptr t) v) :
    ∃ tyOpt aOpt uOpt,
      v = .ptr tyOpt aOpt ∧ tyOpt ≠ .enum Blake3Spec.byteStreamEnum ∧
      hOpt[aOpt]? = some uOpt ∧ uOpt.type = tyOpt ∧ ValHasAbsTy d enums hOpt t uOpt := by
  cases hv with
  | ptr hne hget hty hu => exact ⟨_, _, _, rfl, hne, hget, hty, hu⟩

omit [DecidableEq F] in
private theorem valHasAbsTy_all_pf {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {hOpt : Heap F} :
    ∀ {ts : List ByteListAbsTy} {vs : List (SourceValue F)},
      ts.all (· == .pf) = true →
      List.Forall₂ (ValHasAbsTy d enums hOpt) ts vs →
      ∀ v ∈ vs, v.pointerFree = true
  | [], [], _, .nil => fun _ h => by cases h
  | t :: ts, v :: vs, hall, .cons hv hrest => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    rcases hall with ⟨rfl, hall'⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hv.pf_inv
    · exact valHasAbsTy_all_pf hall' hrest x hmem

private theorem attach_map_val {α : Type} (xs : List α) :
    xs.attach.map Subtype.val = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.attach_cons]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_map {A B : Type} (g : A → B)
    (f : B → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith f (xs.map g) vs = matchListWith (fun x v => f (g x) v) xs vs := by
  induction xs generalizing vs with
  | nil => cases vs <;> rfl
  | cons x xs ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, matchListWith, bind, Except.bind, pure, Except.pure]
      cases f (g x) v with
      | error _ => rfl
      | ok o =>
        cases o with
        | none => rfl
        | some _ => rw [ih]

omit [Field F] [DecidableEq F] in
private theorem matchListWith_attach {A : Type}
    (f : A → SourceValue F → Except EvalError (Option (Environment F Nat)))
    (xs : List A) (vs : List (SourceValue F)) :
    matchListWith (fun p v => f p.val v) xs.attach vs = matchListWith f xs vs := by
  rw [← matchListWith_map Subtype.val f, attach_map_val]

private theorem constructorName_named_nil (nm : String) :
    constructorName [] (.named nm []) = nm := by
  simp [constructorName, Aiur.Generic.Ty.toCore, Aiur.Generic.Instance.symbol]

omit [DecidableEq F] in
private theorem qualifyPatF_tuple (ps : List Pat) :
    qualifyPatF F (.tuple ps) = .tuple (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_array (ps : List Pat) :
    qualifyPatF F (.array ps) = .array (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

omit [DecidableEq F] in
private theorem qualifyPatF_construct_named (nm ctor : String) (ps : List Pat) :
    qualifyPatF F (.construct (.named nm []) ctor ps) =
      .construct (.named (qualifyName nm) []) ctor (ps.map (qualifyPatF F)) := by
  simp [qualifyPatF, qualifyPat, Lower.qualifyTy, Aiur.Generic.Pattern.map, List.map_map, Function.comp_def]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons ha _ ih => exact .cons ha ih

/-- Backward simulation of pattern matching (`some` and `none` outcomes simultaneously) for any
pattern satisfying `patSafeForByteListElim`. -/
theorem StreamValRel.matchPattern_sim {d : WitnessIO.DataByteListDesc}
    {worldOpt worldOrig : World F} {hOpt hOrig : Heap F} :
    ∀ {pat : Pat} {vOpt vOrig : SourceValue F},
      patSafeForByteListElim d pat = true →
      StreamValRel d hOpt hOrig vOpt vOrig →
      (∀ bindsOpt,
        worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok (some bindsOpt) →
        ∃ bindsOrig,
          worldOrig.matchPattern [] hOrig (qualifyPatF F pat) vOrig = .ok (some bindsOrig) ∧
          List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig ∧
          (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
          bindsOpt.map Prod.fst = pat.bindingNames) ∧
      (worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok none →
        worldOrig.matchPattern [] hOrig (qualifyPatF F pat) vOrig = .ok none)
  | .literal n, vOpt, vOrig, _, hr => by
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
      cases hr with
      | field x =>
        have hBinds : bindsOpt = [] := by
          simp only [Aiur.Pattern.bindings] at hm
          split at hm <;> simp at hm
          exact hm
        subst hBinds
        exact ⟨[], hm, .nil, (fun _ h => by cases h), by simp [Aiur.Generic.Pattern.bindingNames]⟩
      | byteList hs _ => cases hs <;> simp [Aiur.Pattern.bindings] at hm
      | tuple _ => simp [Aiur.Pattern.bindings] at hm
      | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
      | ptr _ _ _ _ _ _ _ => simp [Aiur.Pattern.bindings] at hm
    · intro hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm ⊢
      cases hr with
      | field x => exact hm
      | byteList _ hd => cases hd <;> simp [Aiur.Pattern.bindings]
      | tuple _ => simp [Aiur.Pattern.bindings]
      | construct _ _ _ => simp [Aiur.Pattern.bindings]
      | ptr _ _ _ _ _ _ _ => simp [Aiur.Pattern.bindings]
  | .wildcard, _, _, _, _ => by
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm ⊢
      subst hm
      exact ⟨[], rfl, .nil, (fun _ h => by cases h), by simp [Aiur.Generic.Pattern.bindingNames]⟩
    · intro hm
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .bind x, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    constructor
    · intro bindsOpt hm
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm ⊢
      subst hm
      refine ⟨[(x, vOrig)], rfl, .cons ⟨rfl, hr⟩ .nil, ?_, by simp [Aiur.Generic.Pattern.bindingNames]⟩
      intro b hb; simp only [List.mem_singleton] at hb; subst hb; exact by simpa using hsafe
    · intro hm
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure] at hm
  | .tuple ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none =>
                rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hsafe.1
          · exact ihp hsafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | tuple hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hsafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_tuple] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_tuple] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      exact ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => by cases hd <;> (rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure])⟩
    | construct _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_tuple] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_tuple]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
  | .array ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim] at hsafe
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hsafe.1
          · exact ihp hsafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | tuple hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hsafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_array] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_array] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      exact ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => by cases hd <;> (rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure])⟩
    | construct _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_array] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_array]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
  | .construct (.named nm []) ctor ps, vOpt, vOrig, hsafe, hr => by
    simp only [patSafeForByteListElim, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hsafe
    obtain ⟨⟨⟨hne1, hne2⟩, hNoDol⟩, hpsSafe⟩ := hsafe
    have hQNe := qualifyName_ne_of_safe hne1 hne2 hNoDol
    have hList : ∀ {qs : List Pat} {xsOpt xsOrig : List (SourceValue F)},
        patListSafeForByteListElim d qs = true →
        List.Forall₂ (StreamValRel d hOpt hOrig) xsOpt xsOrig →
        (∀ q ∈ qs, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
          (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
            ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
              List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
              (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
              bOpt.map Prod.fst = q.bindingNames) ∧
          (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
            worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none)) →
        (∀ bOpt,
          matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok (some bOpt) →
          ∃ bOrig,
            matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
              .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = qs.flatMap Aiur.Generic.Pattern.bindingNames) ∧
        (matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs xsOpt =
            .ok none →
          matchListWith (fun p v => worldOrig.matchPattern [] hOrig (qualifyPatF F p) v) qs xsOrig =
            .ok none) := by
      intro qs
      induction qs with
      | nil =>
        intro xsOpt xsOrig _ hxs _
        cases hxs with
        | nil =>
          refine ⟨fun bOpt hm => ?_, fun hm => ?_⟩
          · simp [matchListWith, pure, Except.pure] at hm; subst hm
            exact ⟨[], rfl, .nil, (fun _ h => by cases h), rfl⟩
          · simp [matchListWith, pure, Except.pure] at hm
        | cons _ _ =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
      | cons q qs ihL =>
        intro xsOpt xsOrig hsQ hxs ihOne
        simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsQ
        cases hxs with
        | nil =>
          refine ⟨fun _ hm => by simp [matchListWith, pure, Except.pure] at hm, fun _ => rfl⟩
        | cons hx hxt =>
          have hq := ihOne q List.mem_cons_self _ _ hx
          have hrest := ihL hsQ.2 hxt (fun r hr => ihOne r (List.mem_cons_of_mem _ hr))
          constructor
          · intro bOpt hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => simp at hm
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, hrel1, hzbs1, hnm1⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => simp at hm
                  | some b2 =>
                    simp only [Except.ok.injEq, Option.some.injEq] at hm
                    subst hm
                    obtain ⟨b2Orig, h2Orig, hrel2, hzbs2, hnm2⟩ := hrest.1 b2 h2
                    rw [h2Orig]
                    refine ⟨b1Orig ++ b2Orig, rfl, forall₂_append hrel1 hrel2, ?_, ?_⟩
                    · intro b hb
                      rcases List.mem_append.mp hb with hb1 | hb2
                      · exact hzbs1 b hb1
                      · exact hzbs2 b hb2
                    · simp [List.map_append, hnm1, hnm2]
          · intro hm
            simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm ⊢
            cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
            | error e => rw [h1] at hm; cases hm
            | ok o1 =>
              rw [h1] at hm
              cases o1 with
              | none => rw [hq.2 h1]
              | some b1 =>
                simp only at hm
                obtain ⟨b1Orig, h1Orig, _, _, _⟩ := hq.1 b1 h1
                rw [h1Orig]; simp only
                cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                | error e => rw [h2] at hm; cases hm
                | ok o2 =>
                  rw [h2] at hm
                  cases o2 with
                  | none => rw [hrest.2 h2]
                  | some b2 => simp at hm
    have ihElem : ∀ q ∈ ps, ∀ xOpt xOrig, StreamValRel d hOpt hOrig xOpt xOrig →
        (∀ bOpt, worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok (some bOpt) →
          ∃ bOrig, worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok (some bOrig) ∧
            List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bOpt bOrig ∧
            (∀ b ∈ bOpt, !isZbsName b.1 = true) ∧
            bOpt.map Prod.fst = q.bindingNames) ∧
        (worldOpt.matchPattern [] hOpt (qualifyPatF F q) xOpt = .ok none →
          worldOrig.matchPattern [] hOrig (qualifyPatF F q) xOrig = .ok none) := by
      intro q hq xOpt xOrig hrx
      have hsq : patSafeForByteListElim d q = true := by
        clear hList
        induction ps with
        | nil => cases hq
        | cons a as ihp =>
          simp only [patListSafeForByteListElim, Bool.and_eq_true] at hpsSafe
          rcases List.mem_cons.mp hq with rfl | hm
          · exact hpsSafe.1
          · exact ihp hpsSafe.2 hm
      exact StreamValRel.matchPattern_sim hsq hrx
    cases hr with
    | construct _ _ hxs =>
      have hlen : _ = _ := hxs.length_eq
      have hL := hList hpsSafe hxs ihElem
      constructor
      · intro bOpt hm
        rw [qualifyPatF_construct_named] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · simp [pure, Except.pure] at hm
        · next hne =>
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          obtain ⟨bOrig, hO, hR, hZ, hN⟩ := hL.1 bOpt hm
          exact ⟨bOrig, hO, hR, hZ, by simpa [Aiur.Generic.Pattern.bindingNames] using hN⟩
      · intro hm
        rw [qualifyPatF_construct_named] at hm ⊢
        simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
          matchListWith_attach, matchListWith_map] at hm ⊢
        rw [← hlen]
        split at hm
        · next he => simp [he, pure, Except.pure]
        · next hne => rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hL.2 hm
    | field _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | tuple _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | ptr _ _ _ _ _ _ _ =>
      exact ⟨fun _ hm => by rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm,
        fun _ => by rw [qualifyPatF_construct_named]; simp [World.matchPattern, matchPatternWith, pure, Except.pure]⟩
    | byteList hs hd =>
      refine ⟨fun _ hm => by cases hs <;> (rw [qualifyPatF_construct_named] at hm; simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm),
        fun _ => ?_⟩
      rw [qualifyPatF_construct_named]
      cases hd <;>
        simp [World.matchPattern, matchPatternWith, constructorName_named_nil,
          bne_iff_ne, Ne.symm hQNe.1, pure, Except.pure]
  | .global _ _, _, _, hsafe, _ | .load _, _, _, hsafe, _ | .orElse _ _ _, _, _, hsafe, _
  | .repeat _ _, _, _, hsafe, _ | .record _ _, _, _, hsafe, _ | .constructAs _ _ _ _, _, _, hsafe, _
  | .construct .field _ _, _, _, hsafe, _ | .construct (.param _) _ _, _, _, hsafe, _
  | .construct (.ptr _) _ _, _, _, hsafe, _ | .construct (.tuple _) _ _, _, _, hsafe, _
  | .construct (.array _ _) _ _, _, _, hsafe, _
  | .construct (.named _ (_ :: _)) _ _, _, _, hsafe, _ => by
    simp [patSafeForByteListElim] at hsafe
termination_by pat _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

/-- `ValHasAbsTy` preservation across `bindPatAbsTy?` and `World.matchPattern`. -/
theorem ValHasAbsTy.matchPattern_bind {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {worldOpt : World F} {hOpt : Heap F} :
    ∀ {pat : Pat} {tv : ByteListAbsTy} {vOpt : SourceValue F}
      {env env' : List (String × ByteListAbsTy)} {bindsOpt : Environment F Nat},
      patSafeForByteListElim d pat = true →
      ValHasAbsTy d enums hOpt tv vOpt →
      bindPatAbsTy? enums pat tv env = some env' →
      worldOpt.matchPattern [] hOpt (qualifyPatF F pat) vOpt = .ok (some bindsOpt) →
      ∃ bindsAbs,
        env' = bindsAbs ++ env ∧
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bindsOpt bindsAbs
  | .wildcard, _, _, env, env', bindsOpt, _, _, hbind, hm => by
    simp only [bindPatAbsTy?, Option.some.injEq] at hbind
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hbind hm
    exact ⟨[], rfl, .nil⟩
  | .literal n, tv, vOpt, env, env', bindsOpt, _, _, hbind, hm => by
    cases tv with
    | pf =>
      simp only [bindPatAbsTy?, Option.some.injEq] at hbind; subst hbind
      simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure, Except.ok.injEq] at hm
      cases vOpt with
      | field x =>
        simp only [Aiur.Pattern.bindings] at hm
        split at hm <;> simp at hm; subst hm
        exact ⟨[], rfl, .nil⟩
      | tuple _ | ptr _ _ | construct _ _ _ => simp [Aiur.Pattern.bindings] at hm
    | tuple _ | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .bind x, tv, vOpt, env, env', bindsOpt, _, hv, hbind, hm => by
    simp only [bindPatAbsTy?, Option.some.injEq] at hbind; subst hbind
    simp only [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
      matchPatternWith, pure, Except.pure, Except.ok.injEq, Option.some.injEq] at hm
    subst hm
    exact ⟨[(x, tv)], rfl, .cons ⟨rfl, hv⟩ .nil⟩
  | .tuple ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim] at hsafe
    rw [qualifyPatF_tuple] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          have hpf := pointerFree_tuple_iff.mp hv.pf_inv
          exact hUnif hsafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · cases hv with | tuple htw =>
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .array ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim] at hsafe
    rw [qualifyPatF_array] at hm
    cases vOpt with
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          have hpf := pointerFree_tuple_iff.mp hv.pf_inv
          exact hUnif hsafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
            ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
        | tuple ts =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · cases hv with | tuple htw =>
            exact hTyped hsafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | ptr _ | «enum» _ => simp [bindPatAbsTy?] at hbind
  | .construct (.named en []) ctor ps, tv, vOpt, env, env', bindsOpt, hsafe, hv, hbind, hm => by
    simp only [patSafeForByteListElim, Bool.and_eq_true, bne_iff_ne] at hsafe
    obtain ⟨_, hpsSafe⟩ := hsafe
    rw [qualifyPatF_construct_named] at hm
    cases vOpt with
    | field _ | tuple _ | ptr _ _ =>
      simp [World.matchPattern, matchPatternWith, pure, Except.pure] at hm
    | construct actualNm actualCtor vs =>
      simp only [World.matchPattern, matchPatternWith, constructorName_named_nil, List.length_map,
        matchListWith_attach, matchListWith_map] at hm
      split at hm
      · simp [pure, Except.pure] at hm
      · next hcond =>
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hcond
        obtain ⟨⟨_, hCtorEq⟩, _⟩ := hcond
        subst hCtorEq
        have hUnif : ∀ {qs : List Pat} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            (∀ w ∈ ws, w.pointerFree = true) →
            bindPatListUniformAbsTy? enums qs .pf e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt .pf w →
              bindPatAbsTy? enums q .pf eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ws e0 e1 bOpt _ _ hb hm' _
            cases ws with
            | nil =>
              simp [bindPatListUniformAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [matchListWith, pure, Except.pure] at hm'
          | cons q qs ihL =>
            intro ws e0 e1 bOpt hsq hpf hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ws with
            | nil => simp [matchListWith, pure, Except.pure] at hm'
            | cons w ws =>
              simp only [bindPatListUniformAbsTy?] at hb
              cases hb2 : bindPatListUniformAbsTy? enums qs .pf e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) w with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2
                          (fun x hx => hpf x (List.mem_cons_of_mem _ hx)) hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self w eMid e1 b1
                          hsq.1 (.pf (hpf w List.mem_cons_self)) hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        have hTyped : ∀ {qs : List Pat} {ts : List ByteListAbsTy} {ws : List (SourceValue F)}
            {e0 e1 : List (String × ByteListAbsTy)} {bOpt : Environment F Nat},
            patListSafeForByteListElim d qs = true →
            List.Forall₂ (ValHasAbsTy d enums hOpt) ts ws →
            bindPatListAbsTy? enums qs ts e0 = some e1 →
            matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs ws =
              .ok (some bOpt) →
            (∀ q ∈ qs, ∀ t w eA eB bA,
              patSafeForByteListElim d q = true →
              ValHasAbsTy d enums hOpt t w →
              bindPatAbsTy? enums q t eA = some eB →
              worldOpt.matchPattern [] hOpt (qualifyPatF F q) w = .ok (some bA) →
              ∃ bAbs, eB = bAbs ++ eA ∧
                List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bA bAbs) →
            ∃ bAbs, e1 = bAbs ++ e0 ∧
              List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bOpt bAbs := by
          intro qs
          induction qs with
          | nil =>
            intro ts ws e0 e1 bOpt _ htw hb hm' _
            cases ts with
            | nil =>
              cases htw
              simp [bindPatListAbsTy?] at hb; subst hb
              simp [matchListWith, pure, Except.pure] at hm'; subst hm'
              exact ⟨[], rfl, .nil⟩
            | cons _ _ => simp [bindPatListAbsTy?] at hb
          | cons q qs ihL =>
            intro ts ws e0 e1 bOpt hsq htw hb hm' ih1
            simp only [patListSafeForByteListElim, Bool.and_eq_true] at hsq
            cases ts with
            | nil => simp [bindPatListAbsTy?] at hb
            | cons t ts =>
              cases htw with | cons hvw htws =>
              simp only [bindPatListAbsTy?] at hb
              cases hb2 : bindPatListAbsTy? enums qs ts e0 with
              | none => rw [hb2] at hb; cases hb
              | some eMid =>
                rw [hb2] at hb
                simp only [matchListWith, bind, Except.bind, pure, Except.pure] at hm'
                cases h1 : worldOpt.matchPattern [] hOpt (qualifyPatF F q) _ with
                | error _ => rw [h1] at hm'; cases hm'
                | ok o1 =>
                  rw [h1] at hm'
                  cases o1 with
                  | none => simp at hm'
                  | some b1 =>
                    simp only at hm'
                    cases h2 : matchListWith (fun p v => worldOpt.matchPattern [] hOpt (qualifyPatF F p) v) qs _ with
                    | error _ => rw [h2] at hm'; cases hm'
                    | ok o2 =>
                      rw [h2] at hm'
                      cases o2 with
                      | none => simp at hm'
                      | some b2 =>
                        simp only [Except.ok.injEq, Option.some.injEq] at hm'; subst hm'
                        obtain ⟨b2Abs, heMid, hrel2⟩ := ihL hsq.2 htws hb2 h2
                          (fun r hr => ih1 r (List.mem_cons_of_mem _ hr))
                        obtain ⟨b1Abs, he1, hrel1⟩ := ih1 q List.mem_cons_self t _ eMid e1 b1
                          hsq.1 hvw hb h1
                        exact ⟨b1Abs ++ b2Abs, by rw [he1, heMid, List.append_assoc], forall₂_append hrel1 hrel2⟩
        cases tv with
        | pf =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · have hpf := pointerFree_construct_iff.mp hv.pf_inv
            exact hUnif hpsSafe hpf hbind hm (fun q hq _ _ _ _ hsq hvw hbq hmq =>
              ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
          · cases hbind
        | «enum» en' =>
          simp only [bindPatAbsTy?] at hbind
          split at hbind
          · next hEqEn =>
            have hEnEq : en = en' := beq_iff_eq.mp hEqEn
            subst hEnEq
            cases hv with
            | byteList hs => cases hs
            | «enum» _ hed hc htw =>
              simp only [findEnumCtorFields, hed, hc] at hbind
              split at hbind
              · exact hTyped hpsSafe htw hbind hm (fun q hq _ _ _ _ _ hsq hvw hbq hmq =>
                  ValHasAbsTy.matchPattern_bind hsq hvw hbq hmq)
              · cases hbind
          · cases hbind
        | tuple _ | ptr _ => simp [bindPatAbsTy?] at hbind
  | .global _ _, _, _, _, _, _, hsafe, _, _, _ | .load _, _, _, _, _, _, hsafe, _, _, _
  | .orElse _ _ _, _, _, _, _, _, hsafe, _, _, _ | .repeat _ _, _, _, _, _, _, hsafe, _, _, _
  | .record _ _, _, _, _, _, _, hsafe, _, _, _ | .constructAs _ _ _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct .field _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.param _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.ptr _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.tuple _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.array _ _) _ _, _, _, _, _, _, hsafe, _, _, _
  | .construct (.named _ (_ :: _)) _ _, _, _, _, _, _, hsafe, _, _, _ => by
    simp [patSafeForByteListElim] at hsafe
termination_by pat _ _ _ _ _ => sizeOf pat
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

/-! ### 7.3 Whole-Program Backward Simulation for `rewriteByteListProgram` -/

/-- A `Constant F` (necessarily pointer-free) containing neither `qualified d.enumName`
nor `Blake3Spec.byteStreamEnum` constructors anywhere inside it. -/
def ConstantSafeForByteList {F : Type} (d : WitnessIO.DataByteListDesc) : Constant F → Prop
  | .field _ => True
  | .tuple xs => ∀ x ∈ xs, ConstantSafeForByteList d x
  | .construct nm _ xs =>
    nm ≠ qualified d.enumName ∧ nm ≠ Blake3Spec.byteStreamEnum ∧
    ∀ x ∈ xs, ConstantSafeForByteList d x
  | .ptr _ a => Empty.elim a

omit [DecidableEq F] in
private theorem constantSafeForByteList_streamValRel {d : WitnessIO.DataByteListDesc}
    {hOpt hOrig : Heap F} :
    ∀ {c : Constant F}, ConstantSafeForByteList d c →
      StreamValRel d hOpt hOrig (c.toValue : SourceValue F) (c.toValue : SourceValue F)
  | .field x, _ => by
    simp only [Constant.toValue, Value.mapAddress]
    exact .field x
  | .tuple xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hc (fun y _ hcy => constantSafeForByteList_streamValRel hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .tuple hres
  | .construct nm ctor xs, hc => by
    simp only [ConstantSafeForByteList] at hc
    rcases hc with ⟨hne1, hne2, hxs⟩
    have hgo : ∀ {ys : List (Constant F)},
        (∀ y ∈ ys, ConstantSafeForByteList d y) →
        (∀ y ∈ ys, ConstantSafeForByteList d y →
          StreamValRel d hOpt hOrig (y.toValue : SourceValue F) (y.toValue : SourceValue F)) →
        List.Forall₂ (StreamValRel d hOpt hOrig)
          (ys.map (Constant.toValue : Constant F → SourceValue F))
          (ys.map (Constant.toValue : Constant F → SourceValue F)) := by
      intro ys
      induction ys with
      | nil => intro _ _; exact .nil
      | cons y ys ih =>
        intro hy hstep
        exact .cons (hstep y List.mem_cons_self (hy y List.mem_cons_self))
          (ih (fun z hz => hy z (List.mem_cons_of_mem _ hz))
            (fun z hz => hstep z (List.mem_cons_of_mem _ hz)))
    have hres := hgo hxs (fun y _ hcy => constantSafeForByteList_streamValRel hcy)
    simp only [Constant.toValue, Value.mapAddress]
    exact .construct hne1 hne2 hres
  | .ptr _ a, _ => Empty.elim a
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals have := List.sizeOf_lt_of_mem ‹_ ∈ _›
  all_goals omega

private theorem ty_subst_nil (t : Lower.Ty) : t.subst [] = t :=
  Aiur.Generic.Ty.subst_nil t

mutual

private theorem exprSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {e : Expr}, exprSafeForByteListElim d e = true → isPlainExpr e = true
  | .literal _, _ => by simp [isPlainExpr]
  | .var _, _ => by simp [isPlainExpr]
  | .tuple xs, h | .array xs, h | .builtin _ xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain h
  | .construct nm targs ctor xs, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    split at h
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain h.2
    · simp only [Bool.and_eq_true] at h
      exact exprListSafeForByteListElim_plain h.2
  | .call _ _ xs, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprListSafeForByteListElim_plain h.2
  | .index x _, h | .project x _, h | .store x, h | .load x, h | .neg x, h => by
    simp only [exprSafeForByteListElim] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain h
  | .hint _ k _, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp only [isPlainExpr]
    exact exprSafeForByteListElim_plain h.2
  | .binary _ l r, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1, exprSafeForByteListElim_plain h.2]
  | .letValue _ val body, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1.2, exprSafeForByteListElim_plain h.2]
  | .matchValue scrut arms, h => by
    simp only [exprSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainExpr, exprSafeForByteListElim_plain h.1.1, armsSafeForByteListElim_plain h.2]
  | .global _ _, h | .control _ _, h | .constructAs _ _ _ _, h | .record _ _, h
  | .member _ _, h | .update _ _, h | .repeat _ _, h | .slice _ _ _, h => by
    simp [exprSafeForByteListElim] at h
termination_by e _ => sizeOf e

private theorem exprListSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {xs : List Expr}, exprListSafeForByteListElim d xs = true → isPlainList xs = true
  | [], _ => by simp [isPlainList]
  | x :: xs, h => by
    simp only [exprListSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainList, exprSafeForByteListElim_plain h.1, exprListSafeForByteListElim_plain h.2]
termination_by xs _ => sizeOf xs

private theorem armsSafeForByteListElim_plain {d : WitnessIO.DataByteListDesc} :
    ∀ {arms : List (Pat × Expr)}, armsSafeForByteListElim d arms = true → isPlainArms arms = true
  | [], _ => by simp [isPlainArms]
  | (_, b) :: rest, h => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at h
    simp [isPlainArms, exprSafeForByteListElim_plain h.1, armsSafeForByteListElim_plain h.2]
termination_by arms _ => sizeOf arms

end

private theorem lookup_mem {α : Type} {xs : List (String × α)} {k : String} {v : α}
    (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.lookup] at h
    cases hk : (k == k0) with
    | true =>
      rw [hk] at h; injection h with hv; subst hv
      have hkEq : k = k0 := beq_iff_eq.mp hk
      subst hkEq; exact List.mem_cons_self
    | false =>
      rw [hk] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_filter_fst {α : Type} (p : String → Bool)
    (xs : List (String × α)) (k : String) :
    (xs.filter fun a => p a.1).lookup k = if p k then xs.lookup k else none := by
  induction xs with
  | nil => simp [List.lookup]
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.filter_cons]
    cases hp : p k0 with
    | true =>
      simp only [↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; simp [hp]
      | false =>
        exact ih
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.lookup]
      cases hk : (k == k0) with
      | true =>
        have hkEq : k = k0 := beq_iff_eq.mp hk
        subst hkEq; rw [ih]; simp [hp]
      | false =>
        exact ih

private theorem lookup_dropBoundStepped (bound : List String)
    (stepped : List (String × String × String)) (k : String) :
    (dropBoundStepped bound stepped).lookup k = if !bound.contains k then stepped.lookup k else none :=
  lookup_filter_fst (fun s => !bound.contains s) stepped k

private theorem lookup_dropBoundLoadMap (bound : List String)
    (loadMap : List (String × String)) (k : String) :
    (dropBoundLoadMap bound loadMap).lookup k = if !bound.contains k then loadMap.lookup k else none :=
  lookup_filter_fst (fun s => !bound.contains s) loadMap k

private theorem find?_append_left_of_not_mem {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).find? (·.1 == k) = ys.find? (·.1 == k) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.find?]
    have hne : a.1 ≠ k := hnot a List.mem_cons_self
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

private theorem lookup_append_left_of_not_mem {α : Type}
    {xs ys : List (String × α)} {k : String}
    (hnot : ∀ a ∈ xs, a.1 ≠ k) :
    (xs ++ ys).lookup k = ys.lookup k := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨k0, v0⟩
    simp only [List.cons_append, List.lookup]
    have hne : k ≠ k0 := Ne.symm (hnot (k0, v0) List.mem_cons_self)
    simp [beq_eq_false_iff_ne.mpr hne, ih (fun b hb => hnot b (List.mem_cons_of_mem _ hb))]

/-- Environment simulation invariant tying together `rewriteByteListExpr`'s fresh counter `c`,
`stepped` cache, `loadMap` tail-unboxing map, `ByteListAbsTy` environment `env`, and the
`worldOpt`/`worldOrig` local environments and heaps. -/
structure StreamEnvRel (d : WitnessIO.DataByteListDesc) (enums : List Aiur.Generic.EnumDecl)
    (c : Nat) (stepped : List (String × String × String))
    (loadMap : List (String × String)) (env : List (String × ByteListAbsTy))
    (hOpt hOrig : Heap F) (localsOpt localsOrig : Environment F Nat) : Prop where
  stepped_fresh : ∀ sVar bNm rNm, (sVar, bNm, rNm) ∈ stepped →
    !isZbsName sVar = true ∧ ∃ k < c, bNm = zbsByteVar k ∧ rNm = zbsRestVar k
  loadMap_fresh : ∀ q rNm, (q, rNm) ∈ loadMap →
    !isZbsName q = true ∧ ∃ k < c, rNm = zbsRestVar k
  regular : ∀ x t vOpt,
    !isZbsName x = true →
    loadMap.lookup x = none →
    env.lookup x = some t →
    localsOpt.find? (·.1 == x) = some (x, vOpt) →
    ∃ vOrig,
      localsOrig.find? (·.1 == x) = some (x, vOrig) ∧
      StreamValRel d hOpt hOrig vOpt vOrig ∧
      ValHasAbsTy d enums hOpt t vOpt
  stepped_ok : ∀ sVar bNm rNm,
    stepped.lookup sVar = some (bNm, rNm) →
    ∃ (b : UInt8) (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == bNm) = some (bNm, .field (b.toNat : F)) ∧
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == sVar) = some (sVar,
        .construct (qualified d.enumName) d.consCtor
          [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig
  loadMap_ok : ∀ q rNm,
    loadMap.lookup q = some rNm →
    env.lookup q = some (.ptr (.enum d.enumName)) ∧
    ∃ (rest : List UInt8) (rVal : SourceValue F)
      (tailAddr : Nat) (vTailOrig : SourceValue F),
      localsOpt.find? (·.1 == rNm) = some (rNm, rVal) ∧
      ByteStreamRel hOpt rest rVal ∧
      localsOrig.find? (·.1 == q) = some (q, .ptr (.enum (qualified d.enumName)) tailAddr) ∧
      hOrig[tailAddr]? = some vTailOrig ∧
      WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig

omit [DecidableEq F] in
private theorem StreamEnvRel.mono {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOpt' hOrig hOrig' : Heap F} {localsOpt localsOrig : Environment F Nat}
    (extOpt : Heap.Extends hOpt hOpt') (extOrig : Heap.Extends hOrig hOrig')
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c stepped loadMap env hOpt' hOrig' localsOpt localsOrig where
  stepped_fresh := h.stepped_fresh
  loadMap_fresh := h.loadMap_fresh
  regular x t vOpt hz hlm henv hopt := by
    obtain ⟨vOrig, horig, hr, ht⟩ := h.regular x t vOpt hz hlm henv hopt
    exact ⟨vOrig, horig, hr.mono extOpt extOrig, ht.mono extOpt⟩
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar bNm rNm hst
    exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs.mono extOpt, hs, Blake3Spec.cell_extend extOrig hget, hdl.mono extOrig⟩
  loadMap_ok q rNm hlm := by
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q rNm hlm
    exact ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs.mono extOpt, hq, Blake3Spec.cell_extend extOrig hget, hdl.mono extOrig⟩

omit [DecidableEq F] in
private theorem StreamEnvRel.weaken_c {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c c' : Nat} (hle : c ≤ c')
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c' stepped loadMap env hOpt hOrig localsOpt localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, Nat.lt_of_lt_of_le hk hle, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, Nat.lt_of_lt_of_le hk hle, hr⟩
  regular := h.regular
  stepped_ok := h.stepped_ok
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel.bind_zbs3 {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {vH vB vR : SourceValue F}
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums (c + 1) stepped loadMap env hOpt hOrig
      ((zbsHasVar c, vH) :: (zbsByteVar c, vB) :: (zbsRestVar c, vR) :: localsOpt) localsOrig where
  stepped_fresh sVar bNm rNm hmem := by
    obtain ⟨hz, k, hk, hb, hr⟩ := h.stepped_fresh sVar bNm rNm hmem
    exact ⟨hz, k, by omega, hb, hr⟩
  loadMap_fresh q rNm hmem := by
    obtain ⟨hz, k, hk, hr⟩ := h.loadMap_fresh q rNm hmem
    exact ⟨hz, k, by omega, hr⟩
  regular x t vOpt hz hlm henv hopt := by
    have h1 : zbsHasVar c ≠ x := (ne_zbsHasVar_of_not_zbs hz c).symm
    have h2 : zbsByteVar c ≠ x := (ne_zbsByteVar_of_not_zbs hz c).symm
    have h3 : zbsRestVar c ≠ x := (ne_zbsRestVar_of_not_zbs hz c).symm
    simp only [List.find?, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2,
      beq_eq_false_iff_ne.mpr h3] at hopt
    exact h.regular x t vOpt hz hlm henv hopt
  stepped_ok sVar bNm rNm hst := by
    obtain ⟨_, k, hk, rfl, rfl⟩ := h.stepped_fresh sVar bNm rNm (lookup_mem hst)
    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
      h.stepped_ok sVar (zbsByteVar k) (zbsRestVar k) hst
    have hB1 : zbsHasVar c ≠ zbsByteVar k := zbsHasVar_ne_zbsByteVar c k
    have hB2 : zbsByteVar c ≠ zbsByteVar k := fun he => absurd (zbsByteVar_inj he) (by omega)
    have hB3 : zbsRestVar c ≠ zbsByteVar k := (zbsByteVar_ne_zbsRestVar k c).symm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj he) (by omega)
    refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, hs, hget, hdl⟩
    · simp [List.find?, beq_eq_false_iff_ne.mpr hB1, beq_eq_false_iff_ne.mpr hB2,
        beq_eq_false_iff_ne.mpr hB3, hb]
    · simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
        beq_eq_false_iff_ne.mpr hR3, hr]
  loadMap_ok q rNm hlm := by
    obtain ⟨_, k, hk, rfl⟩ := h.loadMap_fresh q rNm (lookup_mem hlm)
    obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
      h.loadMap_ok q (zbsRestVar k) hlm
    have hR1 : zbsHasVar c ≠ zbsRestVar k := zbsHasVar_ne_zbsRestVar c k
    have hR2 : zbsByteVar c ≠ zbsRestVar k := zbsByteVar_ne_zbsRestVar c k
    have hR3 : zbsRestVar c ≠ zbsRestVar k := fun he => absurd (zbsRestVar_inj he) (by omega)
    refine ⟨henv, rest, rVal, tailAddr, vTailOrig, ?_, hbs, hq, hget, hdl⟩
    simp [List.find?, beq_eq_false_iff_ne.mpr hR1, beq_eq_false_iff_ne.mpr hR2,
      beq_eq_false_iff_ne.mpr hR3, hr]

omit [DecidableEq F] in
private theorem StreamEnvRel.add_stepped {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {sVar : String} {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (hsZbs : !isZbsName sVar = true)
    (hb : localsOpt.find? (·.1 == zbsByteVar k) = some (zbsByteVar k, .field (b.toNat : F)))
    (hr : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hs : localsOrig.find? (·.1 == sVar) = some (sVar,
      .construct (qualified d.enumName) d.consCtor
        [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) tailAddr]))
    (hget : hOrig[tailAddr]? = some vTailOrig)
    (hdl : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c ((sVar, zbsByteVar k, zbsRestVar k) :: stepped) loadMap env
      hOpt hOrig localsOpt localsOrig where
  stepped_fresh sv bn rn hmem := by
    rcases List.mem_cons.mp hmem with heq | hrest
    · injection heq with h1 h2; injection h2 with h2 h3; subst h1 h2 h3
      exact ⟨hsZbs, k, hk, rfl, rfl⟩
    · exact h.stepped_fresh sv bn rn hrest
  loadMap_fresh := h.loadMap_fresh
  regular := h.regular
  stepped_ok sv bn rn hst := by
    simp only [List.lookup] at hst
    cases hEq : (sv == sVar) with
    | true =>
      rw [hEq] at hst; injection hst with hp; injection hp with hbn hrn; subst hbn hrn
      have hsv : sv = sVar := beq_iff_eq.mp hEq
      subst hsv
      exact ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩
    | false =>
      rw [hEq] at hst
      exact h.stepped_ok sv bn rn hst
  loadMap_ok := h.loadMap_ok

omit [DecidableEq F] in
private theorem StreamEnvRel.extend_pat {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c : Nat}
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {bindsOpt bindsOrig : Environment F Nat} {bindsAbs : List (String × ByteListAbsTy)}
    {bound : List String}
    (hRelO : List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bindsOpt bindsOrig)
    (hRelA : List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bindsOpt bindsAbs)
    (hZbs : ∀ b ∈ bindsOpt, !isZbsName b.1 = true)
    (hNames : bindsOpt.map Prod.fst = bound)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    StreamEnvRel d enums c (dropBoundStepped bound stepped) (dropBoundLoadMap bound loadMap)
      (bindsAbs ++ env) hOpt hOrig (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig) := by
  have hOrigNames : bindsOrig.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelA hZbs hNames h
    induction hRelO with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hAbsNames : bindsAbs.map Prod.fst = bound := by
    rw [← hNames]
    clear hRelO hZbs hNames h
    induction hRelA with
    | nil => rfl
    | cons h1 _ ih => simp [h1.1, ih]
  have hNotZbsOpt : ∀ z, isZbsName z = true → ∀ b ∈ bindsOpt, b.1 ≠ z := by
    intro z hz b hb heq
    have hnb := hZbs b hb
    rw [heq, hz] at hnb; cases hnb
  have hSkipOrig : ∀ x, bound.contains x = false → ∀ b ∈ bindsOrig, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hOrigNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  have hSkipAbs : ∀ x, bound.contains x = false → ∀ b ∈ bindsAbs, b.1 ≠ x := by
    intro x hnc b hb heq
    have hmem : x ∈ bound := by
      rw [← hAbsNames]
      exact List.mem_map.mpr ⟨b, hb, heq⟩
    have hct : bound.contains x = true := List.contains_iff_mem.mpr hmem
    rw [hct] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => by
        exact h.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := fun q rn hm => by
        exact h.loadMap_fresh q rn (List.mem_of_mem_filter hm)
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro x t vOpt hxZbs hlm henv hopt
    have hgo : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = false →
        (bo ++ localsOpt).find? (·.1 == x) = localsOpt.find? (·.1 == x) ∧
        (bi ++ localsOrig).find? (·.1 == x) = localsOrig.find? (·.1 == x) ∧
        (ba ++ env).lookup x = env.lookup x := by
      intro bo bi ba h1 h2 hnc
      induction h1 generalizing ba with
      | nil => cases h2; exact ⟨rfl, rfl, rfl⟩
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnc
        have hne1 : a1.1 ≠ x := Ne.symm hnc.1
        have hne2 : a2.1 ≠ x := by rw [← hd.1]; exact hne1
        have hne3 : x ≠ a3.1 := by rw [← hd2.1]; exact hnc.1
        obtain ⟨r1, r2, r3⟩ := ih tl2 hnc.2
        refine ⟨by simp [beq_eq_false_iff_ne.mpr hne1, r1],
                by simp [beq_eq_false_iff_ne.mpr hne2, r2],
                by simp [List.lookup, beq_eq_false_iff_ne.mpr hne3, r3]⟩
    have hhit : ∀ {bo bi : Environment F Nat} {ba : List (String × ByteListAbsTy)},
        List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt hOrig a.2 b.2) bo bi →
        List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d enums hOpt a.2 b.2) bo ba →
        (bo.map Prod.fst).contains x = true →
        (ba ++ env).lookup x = some t →
        (bo ++ localsOpt).find? (·.1 == x) = some (x, vOpt) →
        ∃ vOrig, (bi ++ localsOrig).find? (·.1 == x) = some (x, vOrig) ∧
          StreamValRel d hOpt hOrig vOpt vOrig ∧ ValHasAbsTy d enums hOpt t vOpt := by
      intro bo bi ba h1 h2 hc ha ho
      induction h1 generalizing ba with
      | nil => simp at hc
      | @cons a1 a2 _ _ hd _ ih =>
        cases h2 with | @cons _ a3 _ _ hd2 tl2 =>
        rcases a1 with ⟨k1, v1⟩; rcases a2 with ⟨k2, v2⟩; rcases a3 with ⟨k3, t3⟩
        dsimp only at hd hd2
        rcases hd with ⟨rfl, hrv⟩; rcases hd2 with ⟨rfl, htv⟩
        by_cases hkx : k1 = x
        · subst hkx
          simp only [List.cons_append, List.find?, beq_self_eq_true, Option.some.injEq,
            Prod.mk.injEq, true_and] at ho
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at ha
          subst ho ha
          exact ⟨v2, by simp, hrv, htv⟩
        · have hne' : x ≠ k1 := Ne.symm hkx
          simp only [List.map_cons, List.contains_cons, beq_eq_false_iff_ne.mpr hne',
            Bool.false_or] at hc
          simp only [List.cons_append, List.find?, beq_eq_false_iff_ne.mpr hkx] at ho ⊢
          simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr hne'] at ha
          exact ih tl2 hc ha ho
    cases hbx : bound.contains x with
    | true =>
      rw [← hNames] at hbx
      exact hhit hRelO hRelA hbx henv hopt
    | false =>
      have hbx' : (bindsOpt.map Prod.fst).contains x = false := by rw [hNames]; exact hbx
      obtain ⟨r1, r2, r3⟩ := hgo hRelO hRelA hbx'
      rw [r1] at hopt; rw [r3] at henv; rw [r2]
      rw [lookup_dropBoundLoadMap] at hlm
      simp only [hbx, Bool.not_false, ↓reduceIte] at hlm
      exact h.regular x t vOpt hxZbs hlm henv hopt
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped] at hst
    cases hbc : bound.contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k, _, rfl, rfl⟩ := h.stepped_fresh sv bn rn (lookup_mem hst)
      obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hb, hr, hbs, hs, hget, hdl⟩ :=
        h.stepped_ok sv (zbsByteVar k) (zbsRestVar k) hst
      refine ⟨b, rest, rVal, tailAddr, vTailOrig, ?_, ?_, hbs, ?_, hget, hdl⟩
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsByteVar k))]; exact hb
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsRestVar k))]; exact hr
      · rw [find?_append_left_of_not_mem (hSkipOrig sv hbc)]; exact hs
  · intro q rn hlm
    rw [lookup_dropBoundLoadMap] at hlm
    cases hbc : bound.contains q with
    | true => rw [hbc] at hlm; simp at hlm
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hlm
      obtain ⟨_, k, _, rfl⟩ := h.loadMap_fresh q rn (lookup_mem hlm)
      obtain ⟨henv, rest, rVal, tailAddr, vTailOrig, hr, hbs, hq, hget, hdl⟩ :=
        h.loadMap_ok q (zbsRestVar k) hlm
      refine ⟨?_, rest, rVal, tailAddr, vTailOrig, ?_, hbs, ?_, hget, hdl⟩
      · rw [lookup_append_left_of_not_mem (hSkipAbs q hbc)]; exact henv
      · rw [find?_append_left_of_not_mem (hNotZbsOpt _ (isZbsName_zbsRestVar k))]; exact hr
      · rw [find?_append_left_of_not_mem (hSkipOrig q hbc)]; exact hq

/-- Bindings produced by matching `Cons(p0, p1)` (or `.wildcard`) against `[v0, v1]` in `worldOrig`. -/
def consArmBinds (p0 p1 : Pat) (v0 v1 : SourceValue F) : Environment F Nat :=
  (match p0 with | .bind q0 => [(q0, v0)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, v1)] | _ => [])

omit [Field F] [DecidableEq F] in
private theorem consArmBinds_names (p0 p1 : Pat) (v0 v1 : SourceValue F)
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true) :
    (consArmBinds p0 p1 v0 v1).map Prod.fst = p0.bindingNames ++ p1.bindingNames := by
  cases p0 <;> simp [isSimpleByteListPat] at h0 <;>
    (cases p1 <;> simp [isSimpleByteListPat] at h1 <;>
      simp [consArmBinds, Aiur.Generic.Pattern.bindingNames])

private theorem firstNilArm_selectArm {d : WitnessIO.DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstNilArm d arms = some eNil →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.nilCtor [])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some ([], qualifyExprF F eNil))
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hAll, hNil => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstNilArm at hNil
    cases p with
    | wildcard =>
      simp only [isNilArmPat, ↓reduceIte, Option.some.injEq] at hNil
      subst hNil
      simp [qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [isNilArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.some.injEq] at hNil
            subst hNil
            rw [qualifyPatF_construct_named]
            simp only [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern,
              matchPatternWith, constructorName_named_nil, List.length_map, List.length_nil,
              bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ite_false,
              matchListWith_attach, matchListWith_map, matchListWith,
              bind, Except.bind, pure, Except.pure]
          | cons p0 ps1 =>
            cases ps1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons p1 ps2 =>
              cases ps2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, _⟩, _⟩, _⟩
                simp only [isNilArmPat, Bool.false_eq_true, ↓reduceIte] at hNil
                rw [qualifyPatF_construct_named]
                simp [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern, matchPatternWith,
                  constructorName_named_nil, pure, Except.pure]
                exact firstNilArm_selectArm hNoCol hNeCtor hAllRest hNil
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstConsArm_selectArm {d : WitnessIO.DataByteListDesc}
    {worldOrig : World F} {hOrig : Heap F}
    (hNoCol : hasDoubleColon d.enumName.toList = false)
    (hNeCtor : d.nilCtor ≠ d.consCtor)
    {v0 v1 : SourceValue F} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      SourceSemantics.selectArm worldOrig [] hOrig
        (.construct (qualified d.enumName) d.consCtor [v0, v1])
        (arms.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
        .ok (some (consArmBinds p0 p1 v0 v1, qualifyExprF F eCons))
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hAll, hCons => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases hAll with ⟨hValP, hAllRest⟩
    simp only [List.map_cons, SourceSemantics.selectArm, bind, Except.bind, pure, Except.pure]
    unfold firstConsArm at hCons
    cases p with
    | wildcard =>
      simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map, World.matchPattern,
        matchPatternWith, pure, Except.pure]
    | construct t ctor ps =>
      cases t with
      | named nm args =>
        cases args with
        | nil =>
          cases ps with
          | nil =>
            simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
            rcases hValP with ⟨rfl, rfl⟩
            simp only [matchConsArmPat] at hCons
            rw [qualifyPatF_construct_named]
            simp [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern, matchPatternWith,
              constructorName_named_nil, pure, Except.pure]
            exact firstConsArm_selectArm hNoCol hNeCtor hAllRest hCons
          | cons q0 qs1 =>
            cases qs1 with
            | nil => simp [isValidByteListArmPat] at hValP
            | cons q1 qs2 =>
              cases qs2 with
              | nil =>
                simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hValP
                rcases hValP with ⟨⟨⟨⟨rfl, rfl⟩, hq0⟩, hq1⟩, _⟩
                simp only [matchConsArmPat, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                  Option.some.injEq, Prod.mk.injEq] at hCons
                rcases hCons with ⟨rfl, rfl, rfl⟩
                rw [qualifyPatF_construct_named]
                simp only [qualifyName_eq_qualified_of_noColon hNoCol, World.matchPattern,
                  matchPatternWith, constructorName_named_nil, List.length_map, List.length_cons,
                  List.length_nil, bne_self_eq_false, Bool.or_self,
                  matchListWith_attach, matchListWith_map]
                cases q0 <;> simp [isSimpleByteListPat] at hq0 <;>
                  (cases q1 <;> simp [isSimpleByteListPat] at hq1 <;>
                    simp [consArmBinds, qualifyPatF, qualifyPat, Aiur.Generic.Pattern.map,
                      matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure])
              | cons _ _ => simp [isValidByteListArmPat] at hValP
        | cons _ _ => simp [isValidByteListArmPat] at hValP
      | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hValP
    | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
    | «repeat» _ _ | record _ _ | constructAs _ _ _ _ =>
      simp [isValidByteListArmPat] at hValP

private theorem firstNilArm_safe_ty {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hNilF : findEnumCtorFields prog.enums d.enumName d.nilCtor = some []) :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstNilArm d arms = some eNil →
      exprSafeForByteListElim d eNil = true ∧ inferAbsTy? prog d env eNil = some tOut
  | [], _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, eNil, hSafe, hVal, hTy, hNil => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstNilArm at hNil
        split at hNil
        · next hIsNil =>
          injection hNil with heq; subst heq
          have hEnvEq : env' = env := by
            cases p with
            | wildcard => simp [bindPatAbsTy?] at hb; exact hb.symm
            | construct t ctor ps =>
              cases t with
              | named nm args =>
                cases args with
                | nil =>
                  cases ps with
                  | nil =>
                    simp only [isNilArmPat, Bool.and_eq_true, beq_iff_eq] at hIsNil
                    rcases hIsNil with ⟨rfl, rfl⟩
                    simp [bindPatAbsTy?, hNilF, absTyOfLowerList, bindPatListAbsTy?] at hb
                    exact hb.symm
                  | cons _ _ => simp [isNilArmPat] at hIsNil
                | cons _ _ => simp [isNilArmPat] at hIsNil
              | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIsNil
            | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
            | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIsNil
          subst hEnvEq
          exact ⟨hSafe.1, by rw [ht1, ht1Eq.1]⟩
        · cases rest with
          | nil => simp [firstNilArm] at hNil
          | cons a as =>
            exact firstNilArm_safe_ty hNilF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hNil

private def simpleByteListPatsNe : Pat → Pat → Prop
  | .bind x, .bind y => x ≠ y
  | _, _ => True

private def consAbsEnvPrefix (d : WitnessIO.DataByteListDesc) (p0 p1 : Pat) :
    List (String × ByteListAbsTy) :=
  (match p0 with | .bind q0 => [(q0, ByteListAbsTy.pf)] | _ => []) ++
  (match p1 with | .bind q1 => [(q1, ByteListAbsTy.ptr (.enum d.enumName))] | _ => [])

private def consOptLocals (p0 p1 : Pat) (useLM : Bool)
    (vB vR : SourceValue F) (hOptLen : Nat) (localsOpt : Environment F Nat) : Environment F Nat :=
  let localsMid : Environment F Nat := match p0 with
    | .bind q0 => (q0, vB) :: localsOpt
    | _ => localsOpt
  match p1, useLM with
  | .bind q1, false => (q1, Value.ptr vR.type hOptLen) :: localsMid
  | _, _ => localsMid

private def consOptHeap (p1 : Pat) (useLM : Bool) (hOpt : Heap F) (vR : SourceValue F) : Heap F :=
  match p1, useLM with
  | .bind _, false => hOpt ++ [vR]
  | _, _ => hOpt

private theorem firstConsArm_safe_ty {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {tOut : ByteListAbsTy}
    (hEnAny : prog.enums.any (·.name == d.enumName) = true)
    (hConsF : findEnumCtorFields prog.enums d.enumName d.consCtor =
      some [.field, .ptr (.named d.enumName [])]) :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      armsSafeForByteListElim d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env (.enum d.enumName) arms = some tOut →
      firstConsArm d arms = some (p0, p1, eCons) →
      isSimpleByteListPat p0 = true ∧ isSimpleByteListPat p1 = true ∧
      simpleByteListPatsNe p0 p1 ∧
      exprSafeForByteListElim d eCons = true ∧
      inferAbsTy? prog d (consAbsEnvPrefix d p0 p1 ++ env) eCons = some tOut
  | [], _, _, _, _, _, hTy, _ => by simp [inferArmsAbsTy?] at hTy
  | (p, b) :: rest, p0, p1, eCons, hSafe, hVal, hTy, hCons => by
    simp only [armsSafeForByteListElim, Bool.and_eq_true] at hSafe
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p (.enum d.enumName) env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        have ht1Eq : t1 = tOut ∧ (rest ≠ [] → inferArmsAbsTy? prog d env (.enum d.enumName) rest = some tOut) := by
          cases rest with
          | nil =>
            simp only [Option.some.injEq] at hTy
            exact ⟨hTy, fun h => absurd rfl h⟩
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env (.enum d.enumName) (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              rw [ht2] at hTy; dsimp only at hTy
              split at hTy
              · next heq =>
                simp only [Option.some.injEq] at hTy
                have heq' : t1 = t2 := beq_iff_eq.mp heq
                exact ⟨hTy, fun _ => by rw [← heq', hTy]⟩
              · cases hTy
        unfold firstConsArm at hCons
        cases hm : matchConsArmPat d p with
        | none =>
          rw [hm] at hCons
          cases rest with
          | nil => simp [firstConsArm] at hCons
          | cons a as =>
            exact firstConsArm_safe_ty hEnAny hConsF hSafe.2 hVal.2 (ht1Eq.2 (by simp)) hCons
        | some pp =>
          rw [hm] at hCons
          rcases pp with ⟨q0, q1⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCons
          rcases hCons with ⟨rfl, rfl, rfl⟩
          cases p with
          | wildcard =>
            simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            simp only [bindPatAbsTy?, Option.some.injEq] at hb; subst hb
            exact ⟨rfl, rfl, trivial, hSafe.1, by simpa [consAbsEnvPrefix, ht1Eq.1] using ht1⟩
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                cases ps with
                | nil => simp [matchConsArmPat] at hm
                | cons a0 as1 =>
                  cases as1 with
                  | nil => simp [matchConsArmPat] at hm
                  | cons a1 as2 =>
                    cases as2 with
                    | nil =>
                      simp only [matchConsArmPat] at hm
                      split at hm
                      · next hEq =>
                        simp only [Bool.and_eq_true, beq_iff_eq] at hEq
                        rcases hEq with ⟨rfl, rfl⟩
                        simp only [Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hValP := hVal.1
                        simp only [isValidByteListArmPat, beq_self_eq_true, Bool.and_self,
                          Bool.true_and, Bool.and_eq_true] at hValP
                        rcases hValP with ⟨⟨hs0, hs1⟩, hne01⟩
                        have hAbsF : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                            [.pf, .ptr (.enum d.enumName)] := by
                          simp [absTyOfLowerList, absTyOfLower, hEnAny]
                        simp only [bindPatAbsTy?, beq_self_eq_true, ↓reduceIte, hConsF, hAbsF,
                          List.length_cons, List.length_nil, bindPatListAbsTy?] at hb
                        have hEnv' : env' = consAbsEnvPrefix d a0 a1 ++ env := by
                          unfold consAbsEnvPrefix
                          cases a0 <;> simp [isSimpleByteListPat] at hs0 <;>
                            (cases a1 <;> simp [isSimpleByteListPat] at hs1 <;>
                              simp [bindPatAbsTy?] at hb <;> exact hb.symm)
                        have hNeProp : simpleByteListPatsNe a0 a1 := by
                          cases a0 with
                          | bind x =>
                            cases a1 with
                            | bind y => simpa [simpleByteListPatsNe] using hne01
                            | _ => trivial
                          | _ => trivial
                        rw [hEnv'] at ht1
                        exact ⟨hs0, hs1, hNeProp, hSafe.1, by rw [ht1, ht1Eq.1]⟩
                      · cases hm
                    | cons _ _ => simp [matchConsArmPat] at hm
              | cons _ _ => simp [matchConsArmPat] at hm
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm

private theorem armsMatchByteList_scrutTy {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {env : List (String × ByteListAbsTy)}
    {scrutTy tOut : ByteListAbsTy}
    (hEnSome : (prog.enums.find? (·.name == d.enumName)).isSome = true) :
    ∀ {arms : List (Pat × Expr)},
      armsMatchByteList d arms = true →
      arms.all (fun a => isValidByteListArmPat d a.1) = true →
      inferArmsAbsTy? prog d env scrutTy arms = some tOut →
      scrutTy = .enum d.enumName
  | [], hMatch, _, _ => by simp [armsMatchByteList] at hMatch
  | (p, b) :: rest, hMatch, hVal, hTy => by
    simp only [armsMatchByteList, List.any_cons, Bool.or_eq_true] at hMatch
    simp only [List.all_cons, Bool.and_eq_true] at hVal
    unfold inferArmsAbsTy? at hTy
    cases hb : bindPatAbsTy? prog.enums p scrutTy env with
    | none => rw [hb] at hTy; simp at hTy
    | some env' =>
      rw [hb] at hTy; dsimp only at hTy
      cases ht1 : inferAbsTy? prog d env' b with
      | none => rw [ht1] at hTy; simp at hTy
      | some t1 =>
        rw [ht1] at hTy; dsimp only at hTy
        rcases hMatch with hMent | hRest
        · cases p with
          | construct t ctor ps =>
            cases t with
            | named nm args =>
              cases args with
              | nil =>
                have hNmEq : nm = d.enumName := by
                  have hv := hVal.1
                  cases ps with
                  | nil =>
                    simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                    exact hv.1
                  | cons q0 qs1 =>
                    cases qs1 with
                    | nil => simp [isValidByteListArmPat] at hv
                    | cons q1 qs2 =>
                      cases qs2 with
                      | nil =>
                        simp only [isValidByteListArmPat, Bool.and_eq_true, beq_iff_eq] at hv
                        exact hv.1.1.1.1
                      | cons _ _ => simp [isValidByteListArmPat] at hv
                subst hNmEq
                cases scrutTy with
                | «enum» en' =>
                  simp only [bindPatAbsTy?] at hb
                  split at hb
                  · next heq => exact congrArg ByteListAbsTy.enum (beq_iff_eq.mp heq).symm
                  · cases hb
                | pf =>
                  simp only [bindPatAbsTy?] at hb
                  cases hfd : prog.enums.find? (·.name == d.enumName) with
                  | none => rw [hfd] at hEnSome; simp at hEnSome
                  | some _ => rw [hfd] at hb; simp at hb
                | tuple _ | ptr _ => simp [bindPatAbsTy?] at hb
              | cons _ _ => simp [isValidByteListArmPat] at hVal
            | field | param _ | ptr _ | tuple _ | array _ _ => simp [isValidByteListArmPat] at hVal
          | wildcard => simp [patMentionsEnum] at hMent
          | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
          | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isValidByteListArmPat] at hVal
        · cases rest with
          | nil => simp at hRest
          | cons a as =>
            cases ht2 : inferArmsAbsTy? prog d env scrutTy (a :: as) with
            | none => rw [ht2] at hTy; simp at hTy
            | some t2 =>
              exact armsMatchByteList_scrutTy hEnSome hRest hVal.2 ht2

private theorem varOnlyLoadedIn_firstNilArm {d : WitnessIO.DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {eNil : Expr},
      varOnlyLoadedInArms v arms = true →
      firstNilArm d arms = some eNil →
      varOnlyLoadedIn v eNil = true
  | [], _, _, hNil => by simp [firstNilArm] at hNil
  | (p, b) :: rest, eNil, hV, hNil => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstNilArm at hNil
    split at hNil
    · next hIs =>
      injection hNil with hEq; subst hEq
      have hEmpty : p.bindingNames = [] := by
        cases p with
        | wildcard => simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [Aiur.Generic.Pattern.bindingNames]
              | cons _ _ => simp [isNilArmPat] at hIs
            | cons _ _ => simp [isNilArmPat] at hIs
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [isNilArmPat] at hIs
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [isNilArmPat] at hIs
      rcases hV.1 with hmem | hok
      · rw [hEmpty] at hmem; simp at hmem
      · exact hok
    · exact varOnlyLoadedIn_firstNilArm hV.2 hNil

private theorem varOnlyLoadedIn_firstConsArm {d : WitnessIO.DataByteListDesc} {v : String} :
    ∀ {arms : List (Pat × Expr)} {p0 p1 : Pat} {eCons : Expr},
      varOnlyLoadedInArms v arms = true →
      firstConsArm d arms = some (p0, p1, eCons) →
      (p0.bindingNames ++ p1.bindingNames).contains v = true ∨ varOnlyLoadedIn v eCons = true
  | [], _, _, _, _, hCons => by simp [firstConsArm] at hCons
  | (p, b) :: rest, p0, p1, eCons, hV, hCons => by
    simp only [varOnlyLoadedInArms, Bool.and_eq_true, Bool.or_eq_true] at hV
    unfold firstConsArm at hCons
    cases hm : matchConsArmPat d p with
    | none =>
      rw [hm] at hCons
      exact varOnlyLoadedIn_firstConsArm hV.2 hCons
    | some pp =>
      rw [hm] at hCons
      rcases pp with ⟨q0, q1⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hCons
      rcases hCons with ⟨rfl, rfl, rfl⟩
      have hNames : p.bindingNames = q0.bindingNames ++ q1.bindingNames := by
        cases p with
        | wildcard =>
          simp only [matchConsArmPat, Option.some.injEq, Prod.mk.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩; simp [Aiur.Generic.Pattern.bindingNames]
        | construct t ctor ps =>
          cases t with
          | named nm args =>
            cases args with
            | nil =>
              cases ps with
              | nil => simp [matchConsArmPat] at hm
              | cons a0 as1 =>
                cases as1 with
                | nil => simp [matchConsArmPat] at hm
                | cons a1 as2 =>
                  cases as2 with
                  | nil =>
                    simp only [matchConsArmPat] at hm
                    split at hm
                    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      simp [Aiur.Generic.Pattern.bindingNames]
                    · cases hm
                  | cons _ _ => simp [matchConsArmPat] at hm
            | cons _ _ => simp [matchConsArmPat] at hm
          | field | param _ | ptr _ | tuple _ | array _ _ => simp [matchConsArmPat] at hm
        | literal _ | bind _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _
        | «repeat» _ _ | record _ _ | constructAs _ _ _ _ => simp [matchConsArmPat] at hm
      rw [← hNames]
      exact hV.1

omit [DecidableEq F] in
private theorem qualifyExprF_letE (q : String) (v b : Expr) :
    qualifyExprF F (letE q v b) =
      .letValue (.bind q) (qualifyExprF F v) (qualifyExprF F b) := by
  simp [letE, qualifyExprF, qualifyExpr, qualifyPat, Aiur.Generic.Expr.map,
    Aiur.Generic.Pattern.map]

private theorem wrapConsPat_bind_plain {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {q0 bNm rNm : String} {body' : Expr}
    {vB res : SourceValue F} {hOpt hOpt' : Heap F}
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat (.bind q0) .wildcard true bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth [] ((q0, vB) :: localsOpt)
      (qualifyExprF F body') hOpt res hOpt' := by
  unfold wrapConsPat at ev
  cases body' with
  | var x =>
    dsimp only at ev
    cases hxq : (x == q0) with
    | true =>
      rw [hxq] at ev
      simp only [↓reduceIte, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
      have hxEq : x = q0 := beq_iff_eq.mp hxq
      subst hxEq
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact EvalExprN.var (by simp [List.find?])
    | false =>
      rw [hxq] at ev; simp only [Bool.false_eq_true, ↓reduceIte] at ev
      rw [qualifyExprF_letE] at ev
      obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
      simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
      obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
      rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
      exact evB
  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
    dsimp only at ev
    rw [qualifyExprF_letE] at ev
    obtain ⟨v0, h1m, ev0, evB⟩ := evalExprN_let_bind_inv ev
    simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
    obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev0
    rw [hb] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
    exact evB

/-- Unwrap `wrapConsPat` on an `EvalExprN` derivation, exposing the exact `body'` derivation
with `p0`/`p1` bindings installed in `localsOpt1` (and `.store` applied to `rNm` iff `p1 = .bind q1`
and `useLM = false`). -/
private theorem wrapConsPat_backward {worldOpt : World F} {depth : Nat}
    {localsOpt : Environment F Nat} {p0 p1 : Pat} {useLM : Bool}
    {bNm rNm : String} {body' : Expr} {vB vR res : SourceValue F} {hOpt hOpt' : Heap F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hrZbs : isZbsName rNm = true)
    (hb : localsOpt.find? (·.1 == bNm) = some (bNm, vB))
    (hr : localsOpt.find? (·.1 == rNm) = some (rNm, vR))
    (ev : EvalExprN worldOpt depth [] localsOpt
      (qualifyExprF F (wrapConsPat p0 p1 useLM bNm rNm body')) hOpt res hOpt') :
    EvalExprN worldOpt depth []
      (consOptLocals p0 p1 useLM vB vR hOpt.length localsOpt)
      (qualifyExprF F body')
      (consOptHeap p1 useLM hOpt vR)
      res hOpt' := by
  cases p0 with
  | wildcard =>
    cases p1 with
    | wildcard => exact ev
    | bind q1 =>
      cases useLM with
      | true => exact ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q1 (.store (vE rNm)) body')) hOpt res hOpt' at ev
        dsimp only [consOptLocals, consOptHeap]
        rw [qualifyExprF_letE] at ev
        obtain ⟨vPtr, h1m, evStore, evB⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv evV
        rw [hr] at hfind; injection hfind with hp; injection hp with _ hvEq; subst hvEq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | bind q0 =>
    cases p1 with
    | wildcard => exact wrapConsPat_bind_plain (rNm := rNm) hb ev
    | bind q1 =>
      cases useLM with
      | true => exact wrapConsPat_bind_plain (rNm := rNm) hb ev
      | false =>
        change EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (letE q0 (vE bNm) (letE q1 (.store (vE rNm)) body'))) hOpt res hOpt' at ev
        dsimp only [consOptLocals, consOptHeap]
        rw [qualifyExprF_letE, qualifyExprF_letE] at ev
        obtain ⟨v0, h1m, ev0, evRest⟩ := evalExprN_let_bind_inv ev
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev0
        obtain ⟨hfind0, rfl⟩ := evalExprN_var_inv ev0
        rw [hb] at hfind0; injection hfind0 with hp0; injection hp0 with _ hv0Eq; subst hv0Eq
        obtain ⟨vPtr, h2m, evStore, evB⟩ := evalExprN_let_bind_inv evRest
        simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evStore
        obtain ⟨vSt, hMidS, evV, rfl, rfl⟩ := evalExprN_store_inv evStore
        obtain ⟨hfind1, rfl⟩ := evalExprN_var_inv evV
        have hne0r : q0 ≠ rNm := by
          intro heq; simp only [isSimpleByteListPat] at h0; rw [heq, hrZbs] at h0; cases h0
        simp only [List.find?, beq_eq_false_iff_ne.mpr hne0r] at hfind1
        rw [hr] at hfind1; injection hfind1 with hp1; injection hp1 with _ hv1Eq; subst hv1Eq
        exact evB
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
      simp [isSimpleByteListPat] at h1
  | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
  | record _ _ | construct _ _ _ | constructAs _ _ _ _ =>
    simp [isSimpleByteListPat] at h0

omit [DecidableEq F] in
private theorem StreamEnvRel.extend_cons {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl} {c k : Nat} (hk : k < c)
    {stepped : List (String × String × String)} {loadMap : List (String × String)}
    {env : List (String × ByteListAbsTy)}
    {hOpt hOrig : Heap F} {localsOpt localsOrig : Environment F Nat}
    {p0 p1 : Pat} {useLM : Bool}
    {b : UInt8} {rest : List UInt8} {rVal : SourceValue F}
    {tailAddr : Nat} {vTailOrig : SourceValue F}
    (h0 : isSimpleByteListPat p0 = true) (h1 : isSimpleByteListPat p1 = true)
    (hNe01 : simpleByteListPatsNe p0 p1)
    (hrOpt : localsOpt.find? (·.1 == zbsRestVar k) = some (zbsRestVar k, rVal))
    (hbs : ByteStreamRel hOpt rest rVal)
    (hgetOrig : hOrig[tailAddr]? = some vTailOrig)
    (hdl : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest vTailOrig)
    (h : StreamEnvRel d enums c stepped loadMap env hOpt hOrig localsOpt localsOrig) :
    let bound := p0.bindingNames ++ p1.bindingNames
    let stepped1 := dropBoundStepped bound stepped
    let loadMap0 := dropBoundLoadMap bound loadMap
    let loadMap1 := match p1 with
      | .bind q1 => if useLM then (q1, zbsRestVar k) :: loadMap0 else loadMap0
      | _ => loadMap0
    StreamEnvRel d enums c stepped1 loadMap1
      (consAbsEnvPrefix d p0 p1 ++ env)
      (consOptHeap p1 useLM hOpt rVal) hOrig
      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
        localsOrig) := by
  dsimp only
  have hExtOpt : Heap.Extends hOpt (consOptHeap p1 useLM hOpt rVal) := by
    cases p1 <;> cases useLM <;> first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
  have hM := h.mono hExtOpt (Heap.Extends.refl _)
  have hbs1 : ByteStreamRel (consOptHeap p1 useLM hOpt rVal) rest rVal := hbs.mono hExtOpt
  have hNotZbsP1 : ∀ q1, p1 = .bind q1 → !isZbsName q1 = true := by
    intro q1 heq; subst heq; simpa [isSimpleByteListPat] using h1
  have hFindZbs : ∀ z, isZbsName z = true →
      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == z) =
      localsOpt.find? (·.1 == z) := by
    intro z hz
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard => cases useLM <;> rfl
      | bind q1 =>
        cases useLM with
        | true => rfl
        | false =>
          have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
          simp [consOptLocals, beq_eq_false_iff_ne.mpr hne1]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      have hne0 : q0 ≠ z := fun he => by simp only [isSimpleByteListPat] at h0; rw [he, hz] at h0; cases h0
      cases p1 with
      | wildcard =>
        cases useLM <;> simp [consOptLocals, beq_eq_false_iff_ne.mpr hne0]
      | bind q1 =>
        have hne1 : q1 ≠ z := fun he => by simp only [isSimpleByteListPat] at h1; rw [he, hz] at h1; cases h1
        cases useLM with
        | true => simp [consOptLocals, beq_eq_false_iff_ne.mpr hne0]
        | false => simp [consOptLocals, List.find?, beq_eq_false_iff_ne.mpr hne1, beq_eq_false_iff_ne.mpr hne0]
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  have hSkipOrig : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == x) =
      localsOrig.find? (·.1 == x) := by
    intro x hnc
    apply find?_append_left_of_not_mem
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      rw [← consArmBinds_names p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) h0 h1]
      exact List.mem_map.mpr ⟨pair, hmem, heq⟩
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  have hSkipEnv : ∀ x, (p0.bindingNames ++ p1.bindingNames).contains x = false →
      (consAbsEnvPrefix d p0 p1 ++ env).lookup x = env.lookup x := by
    intro x hnc
    apply lookup_append_left_of_not_mem
    intro pair hmem heq
    have hm : x ∈ p0.bindingNames ++ p1.bindingNames := by
      cases p0 with
      | wildcard =>
        cases p1 with
        | wildcard => simp [consAbsEnvPrefix] at hmem
        | bind q1 =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | bind q0 =>
        cases p1 with
        | wildcard =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          subst hmem; exact heq.symm
        | bind q1 =>
          simp [consAbsEnvPrefix, Aiur.Generic.Pattern.bindingNames] at hmem ⊢
          rcases hmem with rfl | rfl
          · exact Or.inl heq.symm
          · exact Or.inr heq.symm
        | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
        | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
    have hc : (p0.bindingNames ++ p1.bindingNames).contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at hnc; cases hnc
  refine
    { stepped_fresh := fun sv bn rn hm => hM.stepped_fresh sv bn rn (List.mem_of_mem_filter hm)
      loadMap_fresh := ?_
      regular := ?_
      stepped_ok := ?_
      loadMap_ok := ?_ }
  · intro q rn hm
    cases p1 with
    | bind q1 =>
      cases useLM with
      | true =>
        simp only [↓reduceIte, List.mem_cons] at hm
        rcases hm with heq | hrest
        · injection heq with hq hr; subst hq hr
          exact ⟨hNotZbsP1 q rfl, k, hk, rfl⟩
        · exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hrest)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hm
        exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | wildcard => exact hM.loadMap_fresh q rn (List.mem_of_mem_filter hm)
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
  · intro x t vOpt hxZbs hlm henv hopt
    cases p0 with
    | wildcard =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals] at hopt
        dsimp only [consAbsEnvPrefix] at henv
        dsimp only [consOptHeap] at hM ⊢
        simp only [Aiur.Generic.Pattern.bindingNames, List.append_nil] at hlm
        rw [lookup_dropBoundLoadMap] at hlm
        simp only [List.contains_nil, Bool.not_false, ↓reduceIte] at hlm
        simp only [List.nil_append] at henv
        simpa [consArmBinds] using hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        cases useLM with
        | true =>
          dsimp only [consOptLocals] at hopt
          dsimp only [consOptHeap] at hM ⊢
          simp only [↓reduceIte, List.lookup] at hlm
          cases hxq1 : (x == q1) with
          | true => rw [hxq1] at hlm; simp at hlm
          | false =>
            rw [hxq1] at hlm; dsimp only at hlm
            have hne1 : x ≠ q1 := beq_eq_false_iff_ne.mp hxq1
            rw [lookup_dropBoundLoadMap] at hlm
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hne1]
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            exact hM.regular x t vOpt hxZbs hlm henv hopt
        | false =>
          dsimp only [consOptLocals] at hopt
          dsimp only [consOptHeap] at hM hbs1 ⊢
          by_cases hxq1 : x = q1
          · subst hxq1
            dsimp only [consAbsEnvPrefix] at henv
            simp only [List.nil_append, List.cons_append, List.lookup, beq_self_eq_true,
              Option.some.injEq] at henv
            subst henv
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
            · simp [consArmBinds]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
              have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hdl
              refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum]) ?_
                hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
              simp [rewriteCoreTy, hTyR]
            · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
              have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
              exact ValHasAbsTy.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.wildcard Nat).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq1]
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne1'] at hopt
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            simp only [Bool.false_eq_true, ↓reduceIte] at hlm
            rw [lookup_dropBoundLoadMap] at hlm
            simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
            exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | bind q0 =>
      cases p1 with
      | wildcard =>
        dsimp only [consOptLocals] at hopt
        dsimp only [consOptHeap] at hM ⊢
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix] at henv
          simp only [List.append_nil, List.cons_append, List.lookup, beq_self_eq_true,
            Option.some.injEq] at henv
          subst henv
          simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
            true_and] at hopt
          subst hopt
          exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
        · have hne0' : q0 ≠ x := Ne.symm hxq0
          have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.wildcard Nat).bindingNames).contains x = false := by
            simp [Aiur.Generic.Pattern.bindingNames, hxq0]
          simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
          rw [hSkipEnv x hnc] at henv
          rw [hSkipOrig x hnc]
          rw [lookup_dropBoundLoadMap] at hlm
          simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
          exact hM.regular x t vOpt hxZbs hlm henv hopt
      | bind q1 =>
        dsimp only [simpleByteListPatsNe] at hNe01
        by_cases hxq0 : x = q0
        · subst hxq0
          dsimp only [consAbsEnvPrefix] at henv
          simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at henv
          subst henv
          have hne10 : q1 ≠ x := Ne.symm hNe01
          cases useLM with
          | true =>
            dsimp only [consOptLocals] at hopt
            simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
              true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
          | false =>
            dsimp only [consOptLocals] at hopt
            simp only [List.find?, beq_eq_false_iff_ne.mpr hne10, beq_self_eq_true,
              Option.some.injEq, Prod.mk.injEq, true_and] at hopt
            subst hopt
            exact ⟨.field (b.toNat : F), by simp [consArmBinds], .field _, .pf (by simp [Value.pointerFree])⟩
        · by_cases hxq1 : x = q1
          · subst hxq1
            cases useLM with
            | true =>
              simp only [↓reduceIte, List.lookup, beq_self_eq_true] at hlm
              cases hlm
            | false =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consAbsEnvPrefix] at henv
              dsimp only [consOptHeap] at hbs1 ⊢
              have hne01' : q0 ≠ x := hNe01
              simp only [List.cons_append, List.nil_append, List.lookup,
                beq_eq_false_iff_ne.mpr hxq0, beq_self_eq_true, Option.some.injEq] at henv
              subst henv
              simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                true_and] at hopt
              subst hopt
              refine ⟨.ptr (.enum (qualified d.enumName)) tailAddr, ?_, ?_, ?_⟩
              · simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hne01']
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
                have hTyO : vTailOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hdl
                refine StreamValRel.ptr (by simp [coreTyNoByteStream, qualified_ne_byteStreamEnum]) ?_
                  hAtOpt hgetOrig rfl hTyO (.byteList hbs1 hdl)
                simp [rewriteCoreTy, hTyR]
              · have hAtOpt : (hOpt ++ [rVal])[hOpt.length]? = some rVal := by simp
                have hTyR : rVal.type = .ptr (.enum Blake3Spec.byteStreamEnum) := byteStreamRel_type hbs
                exact ValHasAbsTy.ptr (by rw [hTyR]; intro h; cases h) hAtOpt rfl (.byteList hbs1)
          · have hne0' : q0 ≠ x := Ne.symm hxq0
            have hne1' : q1 ≠ x := Ne.symm hxq1
            have hnc : ((@Aiur.Generic.Pattern.bind Nat q0).bindingNames ++ (@Aiur.Generic.Pattern.bind Nat q1).bindingNames).contains x = false := by
              simp [Aiur.Generic.Pattern.bindingNames, hxq0, hxq1]
            rw [hSkipEnv x hnc] at henv
            rw [hSkipOrig x hnc]
            cases useLM with
            | true =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consOptHeap] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [↓reduceIte, List.lookup, beq_eq_false_iff_ne.mpr hxq1] at hlm
              rw [lookup_dropBoundLoadMap] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
            | false =>
              dsimp only [consOptLocals] at hopt
              dsimp only [consOptHeap] at hM ⊢
              simp only [List.find?, beq_eq_false_iff_ne.mpr hne1',
                beq_eq_false_iff_ne.mpr hne0'] at hopt
              simp only [Bool.false_eq_true, ↓reduceIte] at hlm
              rw [lookup_dropBoundLoadMap] at hlm
              simp only [hnc, Bool.not_false, ↓reduceIte] at hlm
              exact hM.regular x t vOpt hxZbs hlm henv hopt
      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
  · intro sv bn rn hst
    rw [lookup_dropBoundStepped] at hst
    cases hbc : (p0.bindingNames ++ p1.bindingNames).contains sv with
    | true => rw [hbc] at hst; simp at hst
    | false =>
      simp only [hbc, Bool.not_false, ↓reduceIte] at hst
      obtain ⟨_, k', _, rfl, rfl⟩ := hM.stepped_fresh sv bn rn (lookup_mem hst)
      obtain ⟨b', rest', rVal', tailAddr', vTailOrig', hb', hr', hbs', hs', hget', hdl'⟩ :=
        hM.stepped_ok sv (zbsByteVar k') (zbsRestVar k') hst
      refine ⟨b', rest', rVal', tailAddr', vTailOrig', ?_, ?_, hbs', ?_, hget', hdl'⟩
      · rw [hFindZbs _ (isZbsName_zbsByteVar k')]; exact hb'
      · rw [hFindZbs _ (isZbsName_zbsRestVar k')]; exact hr'
      · rw [hSkipOrig sv hbc]; exact hs'
  · intro q rn hlm
    have hOld : ∀ hlm0 : (dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup q = some rn,
        (consAbsEnvPrefix d p0 p1 ++ env).lookup q = some (.ptr (.enum d.enumName)) ∧
        ∃ rest' rVal' tailAddr' vTailOrig',
          (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt).find? (·.1 == rn) =
            some (rn, rVal') ∧
          ByteStreamRel (consOptHeap p1 useLM hOpt rVal) rest' rVal' ∧
          (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++ localsOrig).find? (·.1 == q) =
            some (q, .ptr (.enum (qualified d.enumName)) tailAddr') ∧
          hOrig[tailAddr']? = some vTailOrig' ∧
          WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor hOrig rest' vTailOrig' := by
      intro hlm0
      rw [lookup_dropBoundLoadMap] at hlm0
      cases hbc : (p0.bindingNames ++ p1.bindingNames).contains q with
      | true => rw [hbc] at hlm0; simp at hlm0
      | false =>
        simp only [hbc, Bool.not_false, ↓reduceIte] at hlm0
        obtain ⟨_, k', _, rfl⟩ := hM.loadMap_fresh q rn (lookup_mem hlm0)
        obtain ⟨henv', rest', rVal', tailAddr', vTailOrig', hr', hbs', hq', hget', hdl'⟩ :=
          hM.loadMap_ok q (zbsRestVar k') hlm0
        refine ⟨by rw [hSkipEnv q hbc]; exact henv', rest', rVal', tailAddr', vTailOrig',
          by rw [hFindZbs _ (isZbsName_zbsRestVar k')]; exact hr', hbs',
          by rw [hSkipOrig q hbc]; exact hq', hget', hdl'⟩
    cases p1 with
    | wildcard => exact hOld hlm
    | bind q1 =>
      cases useLM with
      | false => exact hOld hlm
      | true =>
        simp only [↓reduceIte, List.lookup] at hlm
        cases hqq1 : (q == q1) with
        | true =>
          rw [hqq1] at hlm; injection hlm with hrEq; subst hrEq
          have hqEq : q = q1 := beq_iff_eq.mp hqq1
          subst hqEq
          refine ⟨?_, rest, rVal, tailAddr, vTailOrig,
            by rw [hFindZbs _ (isZbsName_zbsRestVar k)]; exact hrOpt, hbs1, ?_, hgetOrig, hdl⟩
          · cases p0 with
            | wildcard => simp [consAbsEnvPrefix]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe] at hNe01
              simp [consAbsEnvPrefix, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hNe01)]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
          · cases p0 with
            | wildcard => simp [consArmBinds]
            | bind q0 =>
              dsimp only [simpleByteListPatsNe] at hNe01
              simp [consArmBinds, List.find?, beq_eq_false_iff_ne.mpr hNe01]
            | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
            | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h0
        | false =>
          rw [hqq1] at hlm; exact hOld hlm
    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at h1

/-- World bridge linking a `rewriteByteListProgram d prog` execution world `worldOpt` back to
the original `prog` execution world `worldOrig`. -/
structure StreamWorldBridge (prog : Aiur.Generic.Program Nat)
    (d : WitnessIO.DataByteListDesc) (worldOpt worldOrig : World F) : Prop where
  elig : canElimByteList d prog = true
  ixvm : WitnessIO.IxVMIOWorld worldOpt
  progOpt : ∀ f ∈ prog.functions,
    WorldHasFn worldOpt (qualified f.name) (f.params.map Prod.fst)
      (qualifyExprF F (rewriteByteListFn d f).body)
  progOrig : ∀ f ∈ prog.functions,
    ∀ {hOpt hOrig : Heap F} {argsOpt argsOrig : List (SourceValue F)},
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
        (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt →
      worldOrig.prepare (qualified f.name) argsOrig =
        .ok ([], (f.params.map Prod.fst).zip argsOrig, qualifyExprF F f.body)
  hint_typed : ∀ t c, isHintSafeTy d t = true →
    worldOpt.typed (Lower.qualifyTy t).toCore c = true →
    worldOrig.typed (Lower.qualifyTy t).toCore c = true ∧
    ConstantSafeForByteList d c ∧
    ValHasAbsTy d prog.enums ([] : Heap F) (absTyOfLower prog.enums t) (c.toValue : SourceValue F)
  ext_call : ∀ fnName args hOpt hOrig r hOpt',
    (prog.functions.find? (·.name == fnName)).isNone →
    hasDoubleColon fnName.toList = true →
    !isProgQualified fnName = true →
    (∀ a ∈ args, a.pointerFree = true) →
    EvalFn worldOpt fnName args hOpt r hOpt' →
    ∃ hOrig', EvalFn worldOrig fnName args hOrig r hOrig' ∧
      Heap.Extends hOpt hOpt' ∧ Heap.Extends hOrig hOrig' ∧
      r.pointerFree = true ∧ StreamValRel d hOpt' hOrig' r r

private theorem evalExprN_let_tuple3_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {x y z : String} {e b : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals
      (.letValue (.tuple [.bind x, .bind y, .bind z]) e b) h r h') :
    ∃ vx vy vz hm,
      EvalExprN world depth [] locals e h (.tuple [vx, vy, vz]) hm ∧
      EvalExprN world depth [] ((x, vx) :: (y, vy) :: (z, vz) :: locals) b hm r h' := by
  cases ev with
  | letValue hv hm hb =>
    rename_i inp _ bindings
    cases inp with
    | tuple vs =>
      rcases vs with _ | ⟨vx, _ | ⟨vy, _ | ⟨vz, _ | _⟩⟩⟩ <;>
        simp [World.matchPattern, matchPatternWith, matchListWith] at hm
      subst hm
      exact ⟨vx, vy, vz, _, hv, hb⟩
    | field _ | ptr _ _ | construct _ _ _ => simp [World.matchPattern, matchPatternWith] at hm

private theorem evalExprN_call0_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) []) h r h') :
    ∃ d', d' < depth ∧ EvalFnN world d' name [] h r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs
  exact ⟨d', hlt, hcal⟩

private theorem evalExprN_call1_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0]) h r h') :
    ∃ d' v0 h1, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalFnN world d' name [v0] h1 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0
  exact ⟨d', _, _, hlt, h0, hcal⟩

private theorem evalExprN_call2_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {name : String} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.call name (some []) [e0, e1]) h r h') :
    ∃ d' v0 v1 h1 h2, d' < depth ∧
      EvalExprN world depth [] locals e0 h v0 h1 ∧
      EvalExprN world depth [] locals e1 h1 v1 h2 ∧
      EvalFnN world d' name [v0, v1] h2 r h' := by
  obtain ⟨d', vs, hm, hlt, hargs, hcal⟩ := evalExprN_call_inv ev
  cases hargs with | cons h0 t0 =>
  cases t0 with | cons h1 t1 =>
  cases t1
  exact ⟨d', _, _, _, _, hlt, h0, h1, hcal⟩

private theorem evalExprN_assertEq_inv_z {world : World F} {depth : Nat}
    {locals : Environment F Nat} {a : Aiur.Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExprN world depth [] locals (.builtin (.assertEq a) [e0, e1]) h r h') :
    ∃ v h1, EvalExprN world depth [] locals e0 h v h1 ∧
      EvalExprN world depth [] locals e1 h1 v h' ∧ r = .tuple [] := by
  cases ev with
  | builtin hargs happ =>
    cases hargs with | cons ev0 t1 =>
    cases t1 with | cons ev1 t2 =>
    cases t2
    simp only [Builtin.apply] at happ
    obtain ⟨_, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
    subst heq
    exact ⟨_, _, ev0, ev1, rfl⟩

omit [DecidableEq F] in
private theorem streamEnvRel_init_params {d : WitnessIO.DataByteListDesc}
    {enums : List Aiur.Generic.EnumDecl}
    {hOpt hOrig : Heap F} :
    ∀ {params : List (String × Lower.Ty)} {argsOpt argsOrig : List (SourceValue F)},
      (params.map Prod.fst).Nodup →
      List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig →
      List.Forall₂ (ValHasAbsTy d enums hOpt) (absTyOfLowerList enums (params.map Prod.snd)) argsOpt →
      StreamEnvRel d enums 0 [] []
        (params.map fun (nm, ty) => (nm, absTyOfLower enums ty))
        hOpt hOrig
        ((params.map Prod.fst).zip argsOpt)
        ((params.map Prod.fst).zip argsOrig) := by
  intro params argsOpt argsOrig hnd hRel hTy
  clear hnd
  refine
    { stepped_fresh := fun _ _ _ h => by cases h
      loadMap_fresh := fun _ _ h => by cases h
      regular := ?_
      stepped_ok := fun _ _ _ h => by simp [List.lookup] at h
      loadMap_ok := fun _ _ h => by simp [List.lookup] at h }
  intro x t vOpt _ _ henv hopt
  induction params generalizing argsOpt argsOrig with
  | nil => simp at henv
  | cons p rest ih =>
    rcases p with ⟨nm, pty⟩
    cases hTy with | cons ht1 htRest =>
    cases hRel with | cons hr1 hrRest =>
    simp only [List.map_cons, List.zip_cons_cons, List.find?] at hopt ⊢
    simp only [List.map_cons, List.lookup] at henv
    by_cases hEq : nm = x
    · subst hEq
      simp only [beq_self_eq_true, Option.some.injEq, Prod.mk.injEq, true_and] at hopt henv
      subst hopt henv
      exact ⟨_, by simp, hr1, ht1⟩
    · have hne1 : (nm == x) = false := beq_eq_false_iff_ne.mpr hEq
      have hne2 : (x == nm) = false := beq_eq_false_iff_ne.mpr (Ne.symm hEq)
      rw [hne1] at hopt ⊢
      rw [hne2] at henv
      exact ih hrRest htRest henv hopt

set_option maxHeartbeats 1600000 in
/-- Core inductive backward simulation for `rewriteByteListExpr`: every evaluation of the
zero-copy rewritten expression in `worldOpt` simulates back to an evaluation of the original
expression in `worldOrig`, preserving `StreamValRel` and `ValHasAbsTy`. -/
private theorem evalExprN_rewriteByteList_backward {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig) :
    ∀ (depth : Nat) (e : Expr)
      (stepped : List (String × String × String))
      (loadMap : List (String × String)) (c : Nat)
      (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
      (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
      (vOpt : SourceValue F) (hOpt' : Heap F),
      exprSafeForByteListElim d e = true →
      inferAbsTy? prog d env e = some tOut →
      (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
      StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
      EvalExprN worldOpt depth [] localsOpt
        (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
      ∃ vOrig hOrig',
        EvalExpr worldOrig [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
        Heap.Extends hOpt hOpt' ∧
        Heap.Extends hOrig hOrig' ∧
        StreamValRel d hOpt' hOrig' vOpt vOrig ∧
        ValHasAbsTy d prog.enums hOpt' tOut vOpt := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hElig
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hDesc, hNoColD⟩, hNeCtor⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hEnumsAll⟩, _⟩, hFnsAll⟩ := hElig
  have hEnumsAll' : ∀ ed ∈ prog.enums,
      hasDoubleColon ed.name.toList = false ∧ ed.name.toList.contains '$' = false ∧
      (ed.constructors.map (·.name)).Nodup := by
    intro ed hed
    have h := List.all_eq_true.mp hEnumsAll ed hed
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1, h.1.2, namesNodup_iff_nodup.mp h.2⟩
  have hFnsAll' : ∀ f ∈ prog.functions,
      hasDoubleColon f.name.toList = false ∧
      f.typeParams.isEmpty = true ∧
      (f.params.map Prod.fst).Nodup ∧
      exprSafeForByteListElim d f.body = true ∧
      inferAbsTy? prog d (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
        some (absTyOfLower prog.enums f.result) := by
    intro f hf
    have h := List.all_eq_true.mp hFnsAll f hf
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, namesNodup_iff_nodup.mp h.1.1.1.1.2, h.1.2, h.2⟩
  obtain ⟨hEnAnyD, hNilF, hConsF⟩ :=
    findDataByteListDesc_ctors hDesc (fun ed hed => (hEnumsAll' ed hed).2.2)
  have hEnSomeD : (prog.enums.find? (·.name == d.enumName)).isSome = true := by
    obtain ⟨ed, hed, hnm⟩ := List.any_eq_true.mp hEnAnyD
    exact List.find?_isSome.mpr ⟨ed, hed, hnm⟩
  intro depth
  induction depth using Nat.strongRecOn with
  | _ depth ihDepth =>
    suffices hMain : ∀ (sz : Nat) (e : Expr), sizeOf e ≤ sz →
        ∀ (stepped : List (String × String × String))
          (loadMap : List (String × String)) (c : Nat)
          (env : List (String × ByteListAbsTy)) (tOut : ByteListAbsTy)
          (localsOpt localsOrig : Environment F Nat) (hOpt hOrig : Heap F)
          (vOpt : SourceValue F) (hOpt' : Heap F),
        exprSafeForByteListElim d e = true →
        inferAbsTy? prog d env e = some tOut →
        (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v e = true) →
        StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
        EvalExprN worldOpt depth [] localsOpt
          (qualifyExprF F (rewriteByteListExpr d stepped loadMap c e).1) hOpt vOpt hOpt' →
        ∃ vOrig hOrig',
          EvalExpr worldOrig [] localsOrig (qualifyExprF F e) hOrig vOrig hOrig' ∧
          Heap.Extends hOpt hOpt' ∧
          Heap.Extends hOrig hOrig' ∧
          StreamValRel d hOpt' hOrig' vOpt vOrig ∧
          ValHasAbsTy d prog.enums hOpt' tOut vOpt by
      intro e stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt' hS hT hL hE ev
      exact hMain (sizeOf e) e (Nat.le_refl _) stepped loadMap c env tOut localsOpt localsOrig
        hOpt hOrig vOpt hOpt' hS hT hL hE ev
    intro sz
    induction sz using Nat.strongRecOn with
    | _ sz ihSz =>
      have evalList : ∀ {xs : List Expr} {ts : List ByteListAbsTy}
          {stepped : List (String × String × String)} {loadMap : List (String × String)}
          {c : Nat} {env : List (String × ByteListAbsTy)}
          {localsOpt localsOrig : Environment F Nat} {hOpt hOrig : Heap F}
          {vsOpt : List (SourceValue F)} {hOpt' : Heap F},
          sizeOf xs < sz →
          exprListSafeForByteListElim d xs = true →
          inferAbsTyList? prog d env xs = some ts →
          (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true) →
          StreamEnvRel d prog.enums c stepped loadMap env hOpt hOrig localsOpt localsOrig →
          EvalArgsN worldOpt depth [] localsOpt
            ((rewriteByteListExprList d stepped loadMap c xs).1.map (qualifyExprF F))
            hOpt vsOpt hOpt' →
          ∃ vsOrig hOrig',
            EvalArgs worldOrig [] localsOrig (xs.map (qualifyExprF F)) hOrig vsOrig hOrig' ∧
            Heap.Extends hOpt hOpt' ∧
            Heap.Extends hOrig hOrig' ∧
            List.Forall₂ (StreamValRel d hOpt' hOrig') vsOpt vsOrig ∧
            List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts vsOpt := by
        intro xs
        induction xs with
        | nil =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt' _ _ hT _ _ evA
          simp only [inferAbsTyList?, Option.some.injEq] at hT; subst hT
          simp only [rewriteByteListExprList, List.map_nil] at evA
          cases evA
          exact ⟨[], hOrig, .nil, Heap.Extends.refl _, Heap.Extends.refl _, .nil, .nil⟩
        | cons x xs ihL =>
          intro ts stepped loadMap c env localsOpt localsOrig hOpt hOrig vsOpt hOpt'
            hszL hS hT hL hE evA
          simp only [exprListSafeForByteListElim, Bool.and_eq_true] at hS
          simp only [inferAbsTyList?] at hT
          cases ht1 : inferAbsTy? prog d env x with
          | none => rw [ht1] at hT; simp at hT
          | some t1 =>
            rw [ht1] at hT
            cases hts : inferAbsTyList? prog d env xs with
            | none => rw [hts] at hT; simp at hT
            | some ts1 =>
              rw [hts] at hT; dsimp only at hT; simp only [Option.some.injEq] at hT; subst hT
              simp only [rewriteByteListExprList, List.map_cons] at evA
              cases evA with | cons evX evXs =>
              have hSzX : sizeOf x < sz := by simp at hszL; omega
              have hSzXs : sizeOf xs < sz := by simp at hszL; omega
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.1
              have hLMxs : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInList v xs = true := by
                intro v hv
                have := hL v hv
                simp only [varOnlyLoadedInList, Bool.and_eq_true] at this
                exact this.2
              obtain ⟨vOrig1, hOrig1, evOrig1, extOpt1, extOrig1, hRel1, hTy1⟩ :=
                ihSz (sizeOf x) hSzX x (Nat.le_refl _) stepped loadMap c env t1
                  localsOpt localsOrig hOpt hOrig _ _ hS.1 ht1 hLMx hE evX
              have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c x).2 :=
                (rewriteByteListExpr_plain d stepped loadMap c x (exprSafeForByteListElim_plain hS.1)).2
              obtain ⟨vsOrig1, hOrig2, evOrigRest, extOpt2, extOrig2, hRelRest, hTyRest⟩ :=
                ihL hSzXs hS.2 hts hLMxs ((hE.mono extOpt1 extOrig1).weaken_c hcLe) evXs
              exact ⟨vOrig1 :: vsOrig1, hOrig2, .cons evOrig1 evOrigRest,
                extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                .cons (hRel1.mono extOpt2 extOrig2) hRelRest,
                .cons (hTy1.mono extOpt2) hTyRest⟩
      intro e hsz stepped loadMap c env tOut localsOpt localsOrig hOpt hOrig vOpt hOpt'
        hSafe hTy hLM hEnv ev
      cases e with
      | literal n =>
        simp only [inferAbsTy?, Option.some.injEq] at hTy; subst hTy
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨rfl, rfl⟩ := evalExprN_literal_inv ev
        exact ⟨.field (n : F), hOrig, .literal, Heap.Extends.refl _, Heap.Extends.refl _,
          .field _, .pf (by simp [Value.pointerFree])⟩
      | var x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        have hLMNone : loadMap.lookup x = none := by
          cases hlk : loadMap.lookup x with
          | none => rfl
          | some _ =>
            have hv := hLM x (by simp [hlk])
            simp [varOnlyLoadedIn] at hv
        simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
        obtain ⟨hfind, rfl⟩ := evalExprN_var_inv ev
        obtain ⟨vOrig, horig, hr, ht⟩ := hEnv.regular x tOut vOpt (by simpa using hSafe) hLMNone hTy hfind
        exact ⟨vOrig, hOrig, .var horig, Heap.Extends.refl _, Heap.Extends.refl _, hr, ht⟩
      | tuple xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | tuple evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          refine ⟨.tuple vsOrig, hOrig', .tuple evArgsO, extOpt, extOrig, .tuple hRelA, ?_⟩
          split
          · next hall =>
            exact .pf (pointerFree_tuple_iff.mpr (valHasAbsTy_all_pf hall hTyA))
          · exact .tuple hTyA
      | array xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | array evArgs =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          refine ⟨.tuple vsOrig, hOrig', .array evArgsO, extOpt, extOrig, .tuple hRelA, ?_⟩
          split
          · next hall =>
            exact .pf (pointerFree_tuple_iff.mpr (valHasAbsTy_all_pf hall hTyA))
          · exact .tuple hTyA
      | index x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | index evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .index evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                have hpf := pointerFree_tuple_iff.mp hTyX.pf_inv
                exact .pf (hpf wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                cases hTyX with | tuple htw =>
                have hgetTy : ∀ {j : Nat} {ts' : List ByteListAbsTy} {vs' : List (SourceValue F)}
                    {t' : ByteListAbsTy} {w' : SourceValue F},
                    List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts' vs' →
                    ts'[j]? = some t' → vs'[j]? = some w' →
                    ValHasAbsTy d prog.enums hOpt' t' w' := by
                  intro j
                  induction j with
                  | zero =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons hd _ => simp at h2 h3; subst h2 h3; exact hd
                  | succ j ihj =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons _ tl => exact ihj tl h2 h3
                exact hgetTy htw hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | project x i =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | project evX hproj =>
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, hTyX⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
          cases hRelX with
          | tuple hvsRel =>
            rename_i vsOpt vsOrig
            simp only [projectValue, pure, Except.pure, throw] at hproj
            cases hget : vsOpt[i]? with
            | none => rw [hget] at hproj; simp at hproj
            | some wOpt =>
              rw [hget] at hproj; simp only [Except.ok.injEq] at hproj; subst hproj
              have hgetRel : ∀ {j : Nat} {a b : List (SourceValue F)} {w : SourceValue F},
                  List.Forall₂ (StreamValRel d hOpt' hOrig') a b → a[j]? = some w →
                  ∃ u, b[j]? = some u ∧ StreamValRel d hOpt' hOrig' w u := by
                intro j
                induction j with
                | zero =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons hd _ => simp at hg; subst hg; exact ⟨_, rfl, hd⟩
                | succ j ihj =>
                  intro a b w hr hg
                  cases hr with
                  | nil => simp at hg
                  | cons _ tl => exact ihj tl hg
              obtain ⟨wOrig, hgetO, hRelW⟩ := hgetRel hvsRel hget
              refine ⟨wOrig, hOrig', .project evXO (by simp [projectValue, hgetO, pure, Except.pure]),
                extOpt, extOrig, hRelW, ?_⟩
              cases tx with
              | pf =>
                simp only [Option.some.injEq] at hTy; subst hTy
                have hpf := pointerFree_tuple_iff.mp hTyX.pf_inv
                exact .pf (hpf wOpt (List.mem_of_getElem? hget))
              | tuple ts =>
                cases hTyX with | tuple htw =>
                have hgetTy : ∀ {j : Nat} {ts' : List ByteListAbsTy} {vs' : List (SourceValue F)}
                    {t' : ByteListAbsTy} {w' : SourceValue F},
                    List.Forall₂ (ValHasAbsTy d prog.enums hOpt') ts' vs' →
                    ts'[j]? = some t' → vs'[j]? = some w' →
                    ValHasAbsTy d prog.enums hOpt' t' w' := by
                  intro j
                  induction j with
                  | zero =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons hd _ => simp at h2 h3; subst h2 h3; exact hd
                  | succ j ihj =>
                    intro ts' vs' t' w' h1 h2 h3
                    cases h1 with
                    | nil => simp at h2
                    | cons _ tl => exact ihj tl h2 h3
                exact hgetTy htw hTy hget
              | ptr _ | «enum» _ => simp at hTy
          | field _ | ptr _ _ _ _ _ _ _ | construct _ _ _ =>
            simp [projectValue, throw] at hproj
          | byteList hs _ =>
            cases hs <;> simp [projectValue, throw] at hproj
      | store x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy; simp only [Option.some.injEq] at hTy; subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          obtain ⟨uOpt, hOpt1, evX, rfl, rfl⟩ := evalExprN_store_inv ev
          have hszX : sizeOf x < sz := by simp at hsz; omega
          obtain ⟨uOrig, hOrig1, evXO, extOpt1, extOrig1, hRelU, hTyU⟩ :=
            ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env tx
              localsOpt localsOrig hOpt hOrig uOpt hOpt1 hSafe htx hLM hEnv evX
          have hno : coreTyNoByteStream uOrig.type :=
            hRelU.orig_noByteStream (qualified_ne_byteStreamEnum d.enumName)
          have htyEq : uOpt.type = rewriteCoreTy d uOrig.type := hRelU.type_eq
          have hNeBS : uOpt.type ≠ .enum Blake3Spec.byteStreamEnum := by
            rw [htyEq]; exact rewriteCoreTy_ne_byteStreamEnum d hno
          have extOpt : Heap.Extends hOpt (hOpt1 ++ [uOpt]) := extOpt1.trans (Heap.Extends.snoc _ _)
          have extOrig : Heap.Extends hOrig (hOrig1 ++ [uOrig]) := extOrig1.trans (Heap.Extends.snoc _ _)
          refine ⟨.ptr uOrig.type hOrig1.length, hOrig1 ++ [uOrig], .store evXO, extOpt, extOrig,
            .ptr hno htyEq (by simp) (by simp) rfl rfl
              (hRelU.mono (Heap.Extends.snoc _ _) (Heap.Extends.snoc _ _)),
            .ptr hNeBS (by simp) rfl (hTyU.mono (Heap.Extends.snoc _ _))⟩
      | load x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | ptr tInner =>
            simp only [Option.some.injEq] at hTy; subst hTy
            by_cases hVarX : ∃ vName, x = .var vName
            · obtain ⟨vName, rfl⟩ := hVarX
              simp only [rewriteByteListExpr] at ev
              cases hlk : loadMap.lookup vName with
              | some rNm =>
                rw [hlk] at ev
                simp only [vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨hfindR, rfl⟩ := evalExprN_var_inv ev
                obtain ⟨henvV, rest, rVal, tailAddr, vTailOrig, hrOpt, hbs, hfindOrig, hgetOrig, hdl⟩ :=
                  hEnv.loadMap_ok vName rNm hlk
                simp only [inferAbsTy?] at htx
                rw [henvV] at htx; injection htx with hp; injection hp with htEq; subst htEq
                rw [hrOpt] at hfindR; injection hfindR with hp2; injection hp2 with _ hrEq; subst hrEq
                refine ⟨vTailOrig, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, dataByteListRel_type hdl, bind, Except.bind, pure, Except.pure]),
                  Heap.Extends.refl _, Heap.Extends.refl _, .byteList hbs hdl, .byteList hbs⟩
              | none =>
                rw [hlk] at ev
                simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
                obtain ⟨vPtrOpt, evV, hload⟩ := evalExprN_load_inv ev
                obtain ⟨hfindOpt, rfl⟩ := evalExprN_var_inv evV
                simp only [exprSafeForByteListElim] at hSafe
                simp only [inferAbsTy?] at htx
                obtain ⟨vPtrOrig, hfindOrig, hRelP, hTyP⟩ :=
                  hEnv.regular vName (.ptr tInner) vPtrOpt (by simpa using hSafe) hlk htx hfindOpt
                obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv
                simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
                subst hload
                cases hRelP with
                | byteList hs _ =>
                  cases hs <;> exact absurd rfl hNeBS
                | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                  rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                  exact ⟨_, hOrig, .load (.var hfindOrig)
                    (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                    Heap.Extends.refl _, Heap.Extends.refl _, hRelU, hTyU⟩
            · rw [rewriteByteListExpr_load_nonVar d stepped loadMap c (fun vName hv => hVarX ⟨vName, hv⟩)] at ev
              have hLMx : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v x = true := by
                intro v hv
                have := hLM v hv
                cases x with
                | var vName => exact absurd ⟨vName, rfl⟩ hVarX
                | _ => exact this
              simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
              obtain ⟨vPtrOpt, evX, hload⟩ := evalExprN_load_inv ev
              have hszX : sizeOf x < sz := by simp at hsz; omega
              obtain ⟨vPtrOrig, hOrig', evXO, extOpt, extOrig, hRelP, hTyP⟩ :=
                ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env (.ptr tInner)
                  localsOpt localsOrig hOpt hOrig vPtrOpt hOpt' hSafe htx hLMx hEnv evX
              obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyP.ptr_inv
              simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hload
              subst hload
              cases hRelP with
              | byteList hs _ =>
                cases hs <;> exact absurd rfl hNeBS
              | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                exact ⟨_, hOrig', .load evXO
                  (by simp [loadValue, hgetOrig, htyOrig, bind, Except.bind, pure, Except.pure]),
                  extOpt, extOrig, hRelU, hTyU⟩
          | pf | tuple _ | «enum» _ => simp at hTy
      | hint t k ch =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htk : inferAbsTy? prog d env k with
        | none => rw [htk] at hTy; simp at hTy
        | some tk =>
          rw [htk] at hTy
          simp only [hSafe.1, Option.isSome_some, Bool.and_self, ↓reduceIte, Option.some.injEq] at hTy
          subst hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
          cases ev with | hint evK htyped =>
          have hszK : sizeOf k < sz := by simp at hsz; omega
          obtain ⟨vKOrig, hOrig', evKO, extOpt, extOrig, _, _⟩ :=
            ihSz (sizeOf k) hszK k (Nat.le_refl _) stepped loadMap c env tk
              localsOpt localsOrig hOpt hOrig _ _ hSafe.2 htk hLM hEnv evK
          rw [ty_subst_nil] at htyped
          obtain ⟨htypedO, hSafeC, hAbsC⟩ := hBridge.hint_typed t _ hSafe.1 htyped
          have hExtNil : Heap.Extends ([] : Heap F) hOpt' := ⟨hOpt', rfl⟩
          refine ⟨_, hOrig', .hint evKO ?_, extOpt, extOrig,
            constantSafeForByteList_streamValRel hSafeC, hAbsC.mono hExtNil⟩
          rwa [ty_subst_nil]
      | neg x =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htx : inferAbsTy? prog d env x with
        | none => rw [htx] at hTy; simp at hTy
        | some tx =>
          rw [htx] at hTy
          cases tx with
          | pf =>
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hTy; subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | neg evX hneg =>
            have hszX : sizeOf x < sz := by simp at hsz; omega
            obtain ⟨vXOrig, hOrig', evXO, extOpt, extOrig, hRelX, _⟩ :=
              ihSz (sizeOf x) hszX x (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig _ _ hSafe htx hLM hEnv evX
            cases hRelX with
            | field a =>
              simp only [evalNeg, Except.ok.injEq] at hneg; subst hneg
              exact ⟨.field (-a), hOrig', .neg evXO rfl, extOpt, extOrig, .field _, .pf (by simp [Value.pointerFree])⟩
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalNeg] at hneg
            | byteList hs _ => cases hs <;> simp [evalNeg] at hneg
          | tuple _ | ptr _ | «enum» _ => simp at hTy
      | binary op l r =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        simp only [inferAbsTy?] at hTy
        cases htl : inferAbsTy? prog d env l with
        | none => rw [htl] at hTy; simp at hTy
        | some tl =>
          cases htr : inferAbsTy? prog d env r with
          | none => rw [htl, htr] at hTy; simp at hTy
          | some tr =>
            rw [htl, htr] at hTy
            cases tl <;> cases tr <;> simp at hTy
            subst hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            obtain ⟨vLOpt, vROpt, hOpt1, evL, evR, hop⟩ := evalExprN_binary_inv ev
            have hszL : sizeOf l < sz := by simp at hsz; omega
            have hszR : sizeOf r < sz := by simp at hsz; omega
            have hLMl : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v l = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            have hLMr : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v r = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
            obtain ⟨vLOrig, hOrig1, evLO, extOpt1, extOrig1, hRelL, _⟩ :=
              ihSz (sizeOf l) hszL l (Nat.le_refl _) stepped loadMap c env .pf
                localsOpt localsOrig hOpt hOrig vLOpt hOpt1 hSafe.1 htl hLMl hEnv evL
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c l).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c l (exprSafeForByteListElim_plain hSafe.1)).2
            obtain ⟨vROrig, hOrig2, evRO, extOpt2, extOrig2, hRelR, _⟩ :=
              ihSz (sizeOf r) hszR r (Nat.le_refl _) stepped loadMap _ env .pf
                localsOpt localsOrig hOpt1 hOrig1 vROpt hOpt' hSafe.2 htr hLMr
                ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evR
            cases hRelL with
            | field a =>
              cases hRelR with
              | field b =>
                have hvField : ∃ y : F, vOpt = .field y := by
                  cases op with
                  | add | sub | mul => simp [evalBinOp] at hop; exact ⟨_, hop.symm⟩
                  | div =>
                    simp only [evalBinOp] at hop
                    split at hop
                    · cases hop
                    · injection hop with h; exact ⟨_, h.symm⟩
                obtain ⟨y, rfl⟩ := hvField
                exact ⟨.field y, hOrig2, .binary evLO evRO hop,
                  extOpt1.trans extOpt2, extOrig1.trans extOrig2, .field y, .pf (by simp [Value.pointerFree])⟩
              | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
              | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
            | tuple _ | ptr _ _ _ _ _ _ _ | construct _ _ _ => simp [evalBinOp] at hop
            | byteList hs _ => cases hs <;> simp [evalBinOp] at hop
      | builtin op xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          cases ev with | builtin evArgs happ =>
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
            evalList hszXs hSafe hts hLM hEnv evArgs
          cases op with
          | ascribe tyA =>
            cases ts with
            | nil => simp at hTy
            | cons t1 ts1 =>
              cases ts1 with
              | cons _ _ => simp at hTy
              | nil =>
                simp only [Option.some.injEq] at hTy; subst hTy
                cases hTyA with | cons ht1 hnil =>
                cases hnil
                cases hRelA with | cons hr1 hnil2 =>
                cases hnil2
                simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
                exact ⟨_, hOrig', .builtin evArgsO rfl, extOpt, extOrig, hr1, ht1⟩
          | debug msg =>
            simp only [Option.some.injEq] at hTy; subst hTy
            simp only [Builtin.apply, Except.ok.injEq] at happ; subst happ
            exact ⟨.tuple [], hOrig', .builtin evArgsO rfl, extOpt, extOrig, .tuple .nil, .pf (by simp [Value.pointerFree])⟩
          | assertEq msg =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩ <;> simp at hTy
            subst hTy
            cases hTyA with | cons _ tT1 =>
            cases tT1 with | cons _ tT2 =>
            cases tT2
            cases hRelA with | cons hr1 tR1 =>
            cases tR1 with | cons hr2 tR2 =>
            cases tR2
            simp only [Builtin.apply] at happ
            obtain ⟨hpf, heq, rfl⟩ := Aiur.evalAssertEq_ok.mp happ
            subst heq
            obtain ⟨rfl, hpfO⟩ := hr1.pointerFree_eq hpf
            obtain ⟨rfl, _⟩ := hr2.pointerFree_eq hpf
            exact ⟨.tuple [], hOrig',
              .builtin evArgsO (by simp [Builtin.apply, Aiur.evalAssertEq_ok, hpfO]),
              extOpt, extOrig, .tuple .nil, .pf (by simp [Value.pointerFree])⟩
          | ptrEq =>
            rcases ts with _ | ⟨t1, _ | ⟨t2, _ | _⟩⟩
            · simp at hTy
            · simp at hTy
            · cases t1 <;> cases t2 <;> simp at hTy
              subst hTy
              cases hTyA with | cons ht1 tT1 =>
              cases tT1 with | cons ht2 tT2 =>
              cases tT2
              cases hRelA with | cons hr1 tR1 =>
              cases tR1 with | cons hr2 tR2 =>
              cases tR2
              obtain ⟨tyOpt1, aOpt1, uOpt1, rfl, hNeBS1, _, _, _⟩ := ht1.ptr_inv
              obtain ⟨tyOpt2, aOpt2, uOpt2, rfl, hNeBS2, _, _, _⟩ := ht2.ptr_inv
              simp only [Builtin.ptrEqEval] at happ
              obtain ⟨htyEq, _, _, eqB, rfl, heqImp⟩ := happ
              subst htyEq
              cases hr1 with
              | byteList hs _ => cases hs <;> exact absurd rfl hNeBS1
              | ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1 =>
                cases hr2 with
                | byteList hs _ => cases hs <;> exact absurd rfl hNeBS2
                | ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2 =>
                  have htyOrigEq := rewriteCoreTy_inj d hno1 hno2 (hty1.symm.trans hty2)
                  subst htyOrigEq
                  have ha1Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR1).1
                  have ha2Lt : _ < hOrig'.length := (List.getElem?_eq_some_iff.mp hR2).1
                  refine ⟨.field (if eqB then 1 else 0), hOrig',
                    .builtin evArgsO ⟨rfl, ha1Lt, ha2Lt, eqB, rfl, fun heqT => ?_⟩,
                    extOpt, extOrig, .field _, .pf (by simp [Value.pointerFree])⟩
                  exact StreamValRel.heapValueEq
                    (.ptr hno1 hty1 hO1 hR1 htO1 htR1 hru1)
                    (.ptr hno2 hty2 hO2 hR2 htO2 htR2 hru2)
                    (heqImp heqT)
            · simp at hTy
      | construct nm targs ctor xs =>
        simp only [exprSafeForByteListElim] at hSafe
        simp only [inferAbsTy?] at hTy
        cases hta : (targs != some []) with
        | true => rw [hta] at hTy; simp at hTy
        | false =>
          rw [hta] at hTy; simp only [Bool.false_eq_true, ite_false] at hTy
          have htargsEq : targs = some [] := by simpa using hta
          subst htargsEq
          cases hts : inferAbsTyList? prog d env xs with
          | none => rw [hts] at hTy; simp at hTy
          | some ts =>
            rw [hts] at hTy; dsimp only at hTy
            by_cases hnmD : nm = d.enumName
            · subst hnmD
              simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, Bool.and_eq_true,
                Bool.or_eq_true, beq_iff_eq] at hSafe
              rcases hSafe with ⟨hNilOrCons, hXsSafe⟩
              rcases hNilOrCons with ⟨rfl, hEmpty⟩ | ⟨rfl, hLen2⟩
              · have hXsNil : xs = [] := List.isEmpty_iff.mp hEmpty
                subst hXsNil
                simp only [inferAbsTyList?, Option.some.injEq] at hts; subst hts
                simp only [hNilF, absTyOfLowerList, beq_self_eq_true, ↓reduceIte,
                  Option.some.injEq] at hTy; subst hTy
                rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
                simp only [beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
                  ↓reduceIte, callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map] at ev ⊢
                have hqNil : qualifyName "IxVMIO::stream_nil" = "IxVMIO::stream_nil" := rfl
                rw [hqNil] at ev
                obtain ⟨_, _, hcal⟩ := evalExprN_call0_inv_z ev
                obtain ⟨extOpt, hBS⟩ := WitnessIO.ixvmIo_stream_nil_sound hBridge.ixvm hcal.toEvalFn
                refine ⟨.construct (qualified d.enumName) d.nilCtor [], hOrig, ?_,
                  extOpt, Heap.Extends.refl _, .byteList hBS .nil, .byteList hBS⟩
                have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                  simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon hNoColD]
                rw [← hinst]
                exact .construct .nil
              · rcases xs with _ | ⟨eB, _ | ⟨eTail, _ | _⟩⟩ <;> simp at hLen2
                simp only [hConsF] at hTy
                have hAbsC : absTyOfLowerList prog.enums [.field, .ptr (.named d.enumName [])] =
                    [.pf, .ptr (.enum d.enumName)] := by
                  simp [absTyOfLowerList, absTyOfLower, hEnAnyD]
                rw [hAbsC] at hTy
                split at hTy
                · next htsEq =>
                  simp only [Option.some.injEq] at hTy; subst hTy
                  have htsEq' : ts = [.pf, .ptr (.enum d.enumName)] := beq_iff_eq.mp htsEq
                  subst htsEq'
                  simp only [inferAbsTyList?] at hts
                  cases htB : inferAbsTy? prog d env eB with
                  | none => rw [htB] at hts; simp at hts
                  | some tB =>
                    cases htT : inferAbsTy? prog d env eTail with
                    | none => rw [htB, htT] at hts; simp at hts
                    | some tT =>
                      rw [htB, htT] at hts
                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hts
                      rcases hts with ⟨rfl, rfl⟩
                      simp only [exprListSafeForByteListElim, Bool.and_true, Bool.and_eq_true] at hXsSafe
                      have hLMb : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eB = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.1
                      have hLMt : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eTail = true := by
                        intro v hv; have := hLM v hv; simp [varOnlyLoadedIn, varOnlyLoadedInList] at this; exact this.2
                      have hqCons : qualifyName "IxVMIO::stream_cons" = "IxVMIO::stream_cons" := rfl
                      have hinst : instanceName [] (qualifyName d.enumName) (some []) = qualified d.enumName := by
                        simp [instanceName, Aiur.Generic.Instance.symbol, qualifyName_eq_qualified_of_noColon hNoColD]
                      by_cases hStTail : ∃ eT, eTail = .store eT
                      · obtain ⟨eT, rfl⟩ := hStTail
                        have hRWConsSt : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, .store eT])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eT).1] := by
                          rw [rewriteByteListExpr.eq_def]; dsimp only
                          simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWConsSt] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, vTOpt, hOpt1, hOpt2, _, evB, evT, hcal⟩ := evalExprN_call2_inv_z ev
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eT < sz := by simp at hsz; omega
                        simp only [exprSafeForByteListElim] at hXsSafe
                        simp only [inferAbsTy?] at htT
                        cases htT0 : inferAbsTy? prog d env eT with
                        | none => rw [htT0] at htT; simp at htT
                        | some tT0 =>
                          rw [htT0] at htT; simp only [Option.some.injEq, ByteListAbsTy.ptr.injEq] at htT
                          subst htT
                          obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _⟩ :=
                            ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                              localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 htB hLMb hEnv evB
                          have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                            (rewriteByteListExpr_plain d stepped loadMap c eB
                              (exprSafeForByteListElim_plain hXsSafe.1)).2
                          obtain ⟨vTOrig, hOrig2, evTO, extOpt2, extOrig2, hRelT, hTyT⟩ :=
                            ihSz (sizeOf eT) hszT eT (Nat.le_refl _) stepped loadMap _ env (.enum d.enumName)
                              localsOpt localsOrig hOpt1 hOrig1 vTOpt hOpt2 hXsSafe.2 htT0 hLMt
                              ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evT
                          obtain ⟨bs0, hBS0⟩ := hTyT.byteList_inv
                          have hPtrBS : ∃ addr, vTOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelT.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hDL' : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              (hOrig2 ++ [vTOrig]) (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) hOrig2.length]) :=
                            .cons (by simp) (hDL.mono (Heap.Extends.snoc _ _))
                          refine ⟨_, hOrig2 ++ [vTOrig], ?_,
                            (extOpt1.trans extOpt2).trans extOpt3,
                            (extOrig1.trans extOrig2).trans (Heap.Extends.snoc _ _),
                            .byteList hBS' hDL', .byteList hBS'⟩
                          dsimp only [Option.map, List.map]
                          have hTyO : vTOrig.type = .enum (qualified d.enumName) := dataByteListRel_type hDL
                          have hEv := EvalExpr.construct (name := qualifyName d.enumName) (args := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons (.store evTO) .nil))
                          simpa only [hinst, hTyO, qualifyExprF] using hEv
                      · have hRWCons : (rewriteByteListExpr d stepped loadMap c
                            (.construct d.enumName (some []) d.consCtor [eB, eTail])).1 =
                            callE "IxVMIO::stream_cons"
                              [(rewriteByteListExpr d stepped loadMap c eB).1,
                               .load (rewriteByteListExpr d stepped loadMap
                                 (rewriteByteListExpr d stepped loadMap c eB).2 eTail).1] := by
                          cases eTail with
                          | store eT => exact absurd ⟨eT, rfl⟩ hStTail
                          | _ =>
                            rw [rewriteByteListExpr.eq_def]; dsimp only
                            simp [beq_eq_false_iff_ne.mpr (Ne.symm hNeCtor)]
                        rw [hRWCons] at ev
                        simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqCons] at ev ⊢
                        obtain ⟨_, vBOpt, uTailOpt, hOpt1, hOpt2, _, evB, evLoadT, hcal⟩ :=
                          evalExprN_call2_inv_z ev
                        obtain ⟨vPtrOpt, evTail, hloadT⟩ := evalExprN_load_inv evLoadT
                        have hszB : sizeOf eB < sz := by simp at hsz; omega
                        have hszT : sizeOf eTail < sz := by simp at hsz; omega
                        obtain ⟨vBOrig, hOrig1, evBO, extOpt1, extOrig1, hRelB, _⟩ :=
                          ihSz (sizeOf eB) hszB eB (Nat.le_refl _) stepped loadMap c env .pf
                            localsOpt localsOrig hOpt hOrig vBOpt hOpt1 hXsSafe.1 htB hLMb hEnv evB
                        have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c eB).2 :=
                          (rewriteByteListExpr_plain d stepped loadMap c eB
                            (exprSafeForByteListElim_plain hXsSafe.1)).2
                        obtain ⟨vPtrOrig, hOrig2, evTO, extOpt2, extOrig2, hRelPtr, hTyPtr⟩ :=
                          ihSz (sizeOf eTail) hszT eTail (Nat.le_refl _) stepped loadMap _ env (.ptr (.enum d.enumName))
                            localsOpt localsOrig hOpt1 hOrig1 vPtrOpt hOpt2 hXsSafe.2 htT hLMt
                            ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe) evTail
                        obtain ⟨tyOpt, aOpt, uOpt, rfl, hNeBS, hgetOpt, htyOpt, hTyU⟩ := hTyPtr.ptr_inv
                        simp [loadValue, hgetOpt, htyOpt, bind, Except.bind, pure, Except.pure] at hloadT
                        subst hloadT
                        cases hRelPtr with
                        | byteList hs _ => cases hs <;> exact absurd rfl hNeBS
                        | ptr _ _ hgetOpt' hgetOrig _ htyOrig hRelU =>
                          rw [hgetOpt] at hgetOpt'; injection hgetOpt' with huEq; subst huEq
                          obtain ⟨bs0, hBS0⟩ := hTyU.byteList_inv
                          have hPtrBS : ∃ addr, uOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                            cases hBS0 <;> exact ⟨_, rfl⟩
                          obtain ⟨addr, rfl⟩ := hPtrBS
                          obtain ⟨bs, hBS, hDL⟩ := hRelU.byteStream_inv
                          obtain ⟨extOpt3, b, rfl, hBS'⟩ :=
                            WitnessIO.ixvmIo_stream_cons_sound hBridge.ixvm hBS hcal.toEvalFn
                          have hVBOrig : vBOrig = .field (b.toNat : F) := by
                            cases hRelB with
                            | field _ => rfl
                            | byteList hs _ => cases hs
                          subst hVBOrig
                          have hTyOrigEq : _ = Aiur.Ty.enum (qualified d.enumName) :=
                            htyOrig.symm.trans (dataByteListRel_type hDL)
                          rw [hTyOrigEq] at evTO
                          have hDL' : WitnessIO.DataByteListRel (qualified d.enumName) d.nilCtor d.consCtor
                              hOrig2 (b :: bs)
                              (.construct (qualified d.enumName) d.consCtor
                                [.field (b.toNat : F), .ptr (.enum (qualified d.enumName)) _]) :=
                            .cons hgetOrig hDL
                          refine ⟨_, hOrig2, ?_,
                            (extOpt1.trans extOpt2).trans extOpt3, extOrig1.trans extOrig2,
                            .byteList hBS' hDL', .byteList hBS'⟩
                          dsimp only [Option.map, List.map]
                          have hEv := EvalExpr.construct (name := qualifyName d.enumName) (args := some [])
                            (ctor := d.consCtor) (.cons evBO (.cons evTO .nil))
                          simpa only [hinst, qualifyExprF] using hEv
                · cases hTy
            · simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_eq_true, ite_false,
                Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hSafe
              obtain ⟨⟨⟨_, hneQ⟩, hNoDol⟩, hXsSafe⟩ := hSafe
              rw [rewriteByteListExpr.eq_def] at ev; dsimp only at ev
              simp only [beq_eq_false_iff_ne.mpr hnmD, Bool.false_and,
                Bool.false_eq_true, ite_false, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
                List.map_map, Function.comp_def] at ev ⊢
              obtain ⟨vsOpt, evArgs, rfl⟩ := evalExprN_construct_inv ev
              have hszXs : sizeOf xs < sz := by simp at hsz; omega
              obtain ⟨vsOrig, hOrig', evArgsO, extOpt, extOrig, hRelA, hTyA⟩ :=
                evalList hszXs hXsSafe hts hLM hEnv evArgs
              have hQNe := qualifyName_ne_of_safe hnmD hneQ hNoDol
              have hinst : instanceName [] (qualifyName nm) (some []) = qualifyName nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              dsimp only [Option.map, List.map]
              refine ⟨.construct (qualifyName nm) ctor vsOrig, hOrig', ?_, extOpt, extOrig,
                .construct hQNe.1 hQNe.2 hRelA, ?_⟩
              · have hEv := EvalExpr.construct (name := qualifyName nm) (args := some [])
                  (ctor := ctor) evArgsO
                have hmap : List.map (qualifyExprF F) xs =
                    List.map (fun x => Aiur.Generic.Expr.map Nat.cast (qualifyExpr x)) xs := rfl
                simpa only [hinst, hmap] using hEv
              · cases hF : findEnumCtorFields prog.enums nm ctor with
                | some fields =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next htsEq =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    have htsEq' : ts = absTyOfLowerList prog.enums fields := beq_iff_eq.mp htsEq
                    subst htsEq'
                    unfold findEnumCtorFields at hF
                    cases hed : prog.enums.find? (·.name == nm) with
                    | none => rw [hed] at hF; simp at hF
                    | some ed =>
                      rw [hed] at hF; dsimp only at hF
                      cases hc : ed.constructors.find? (·.name == ctor) with
                      | none => rw [hc] at hF; simp at hF
                      | some ctorDecl =>
                        rw [hc] at hF; simp only [Option.some.injEq] at hF; subst hF
                        have hEdNm : ed.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hed)
                        have hNoColNm : hasDoubleColon nm.toList = false := by
                          rw [← hEdNm]; exact (hEnumsAll' ed (List.mem_of_find?_eq_some hed)).1
                        rw [qualifyName_eq_qualified_of_noColon hNoColNm]
                        exact .enum hnmD hed hc hTyA
                  · cases hTy
                | none =>
                  rw [hF] at hTy; dsimp only at hTy
                  split at hTy
                  · next hcond =>
                    simp only [Option.some.injEq] at hTy; subst hTy
                    simp only [Bool.and_eq_true] at hcond
                    exact .pf (pointerFree_construct_iff.mpr (valHasAbsTy_all_pf hcond.2 hTyA))
                  · cases hTy
      | call nm targs xs =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true, beq_iff_eq] at hSafe
        obtain ⟨rfl, hXsSafe⟩ := hSafe
        simp only [inferAbsTy?, bne_self_eq_false, Bool.false_eq_true, ite_false] at hTy
        cases hts : inferAbsTyList? prog d env xs with
        | none => rw [hts] at hTy; simp at hTy
        | some ts =>
          rw [hts] at hTy; dsimp only at hTy
          simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map,
            List.map_map, Function.comp_def] at ev ⊢
          obtain ⟨d', vsOpt, hOpt1, hlt, evArgs, hcal⟩ := evalExprN_call_inv ev
          have hszXs : sizeOf xs < sz := by simp at hsz; omega
          obtain ⟨vsOrig, hOrig1, evArgsO, extOpt1, extOrig1, hRelA, hTyA⟩ :=
            evalList hszXs hXsSafe hts hLM hEnv evArgs
          cases hfn : prog.functions.find? (·.name == nm) with
          | some fnDecl =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next htsEq =>
              simp only [Option.some.injEq] at hTy; subst hTy
              have htsEq' : ts = absTyOfLowerList prog.enums (fnDecl.params.map Prod.snd) := beq_iff_eq.mp htsEq
              subst htsEq'
              have hFnMem : fnDecl ∈ prog.functions := List.mem_of_find?_eq_some hfn
              have hFnNm : fnDecl.name = nm := beq_iff_eq.mp (by simpa using List.find?_some hfn)
              subst hFnNm
              obtain ⟨hNoColF, _, hParamNd, hBodySafe, hBodyTy⟩ := hFnsAll' fnDecl hFnMem
              rw [qualifyName_eq_qualified_of_noColon hNoColF] at hcal ⊢
              have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d fnDecl).body) = true := by
                rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
                exact (rewriteByteListExpr_plain d [] [] 0 fnDecl.body
                  (exprSafeForByteListElim_plain hBodySafe)).1
              obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt fnDecl hFnMem) hPlainBody hcal
              have hEnvInit := streamEnvRel_init_params hParamNd hRelA hTyA
              obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                ihDepth d' hlt fnDecl.body [] [] 0
                  (fnDecl.params.map fun (pnm, pty) => (pnm, absTyOfLower prog.enums pty))
                  (absTyOfLower prog.enums fnDecl.result)
                  ((fnDecl.params.map Prod.fst).zip vsOpt)
                  ((fnDecl.params.map Prod.fst).zip vsOrig)
                  hOpt1 hOrig1 vOpt hOpt' hBodySafe hBodyTy
                  (fun _ hv => by simp [List.lookup] at hv) hEnvInit evBody
              have hEvalFnO : EvalFn worldOrig (qualified fnDecl.name) vsOrig hOrig1 vOrig hOrig2 :=
                .intro (hBridge.progOrig fnDecl hFnMem hRelA hTyA) evBodyO
              refine ⟨vOrig, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
              have hinstQ : instanceName [] (qualified fnDecl.name) (some []) = qualified fnDecl.name := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstQ])
            · cases hTy
          | none =>
            rw [hfn] at hTy; dsimp only at hTy
            split at hTy
            · next hcond =>
              simp only [Option.some.injEq] at hTy; subst hTy
              simp only [Bool.and_eq_true] at hcond
              obtain ⟨⟨hCol, hNotProg⟩, hAllPf⟩ := hcond
              rw [qualifyName_eq_self_of_colon hCol] at hcal ⊢
              have hPfArgs : ∀ a ∈ vsOpt, a.pointerFree = true := valHasAbsTy_all_pf hAllPf hTyA
              have hArgsEq : vsOrig = vsOpt := by
                clear hcal hBridge evArgs evArgsO hTyA hAllPf
                induction hRelA with
                | nil => rfl
                | cons hd _ ih =>
                  have h1 := hd.pointerFree_eq (hPfArgs _ List.mem_cons_self)
                  rw [h1.1, ih (fun a ha => hPfArgs a (List.mem_cons_of_mem _ ha))]
              subst hArgsEq
              obtain ⟨hOrig2, hEvalFnO, extOpt2, extOrig2, hPfRes, hRelRes⟩ :=
                hBridge.ext_call nm vsOrig hOpt1 hOrig1 vOpt hOpt'
                  (by simp [hfn]) hCol (by simpa using hNotProg) hPfArgs hcal.toEvalFn
              refine ⟨vOpt, hOrig2, ?_, extOpt1.trans extOpt2, extOrig1.trans extOrig2,
                hRelRes, .pf hPfRes⟩
              have hinstN : instanceName [] nm (some []) = nm := by
                simp [instanceName, Aiur.Generic.Instance.symbol]
              exact .call evArgsO (by dsimp only [Option.map, List.map]; rwa [hinstN])
            · cases hTy
      | letValue pat val body =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hPatSafe, hValSafe⟩, hBodySafe⟩ := hSafe
        simp only [inferAbsTy?] at hTy
        cases htVal : inferAbsTy? prog d env val with
        | none => rw [htVal] at hTy; simp at hTy
        | some tVal =>
          rw [htVal] at hTy; dsimp only at hTy
          cases hBind : bindPatAbsTy? prog.enums pat tVal env with
          | none => rw [hBind] at hTy; simp at hTy
          | some env1 =>
            rw [hBind] at hTy; dsimp only at hTy
            simp only [rewriteByteListExpr, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at ev ⊢
            cases ev with | letValue evVal hMatch evBody =>
            rename_i vValOpt hOpt1 bindsOpt
            have hszVal : sizeOf val < sz := by simp at hsz; omega
            have hszBody : sizeOf body < sz := by simp at hsz; omega
            have hLMval : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v val = true := by
              intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
            obtain ⟨vValOrig, hOrig1, evValO, extOpt1, extOrig1, hRelVal, hTyVal⟩ :=
              ihSz (sizeOf val) hszVal val (Nat.le_refl _) stepped loadMap c env tVal
                localsOpt localsOrig hOpt hOrig vValOpt hOpt1 hValSafe htVal hLMval hEnv evVal
            obtain ⟨bindsOrig, hMatchO, hRelBinds, hZbsBinds, hNamesBinds⟩ :=
              (StreamValRel.matchPattern_sim hPatSafe hRelVal).1 bindsOpt hMatch
            obtain ⟨bindsAbs, rfl, hTyBinds⟩ :=
              ValHasAbsTy.matchPattern_bind hPatSafe hTyVal hBind hMatch
            have hcLe : c ≤ (rewriteByteListExpr d stepped loadMap c val).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c val
                (exprSafeForByteListElim_plain hValSafe)).2
            have hEnv1 := ((hEnv.mono extOpt1 extOrig1).weaken_c hcLe).extend_pat
              hRelBinds hTyBinds hZbsBinds hNamesBinds
            have hLMbody : ∀ v, ((dropBoundLoadMap pat.bindingNames loadMap).lookup v).isSome →
                varOnlyLoadedIn v body = true := by
              intro v hv
              rw [lookup_dropBoundLoadMap] at hv
              cases hct : pat.bindingNames.contains v with
              | true => rw [hct] at hv; simp at hv
              | false =>
                simp only [hct, Bool.not_false, ↓reduceIte] at hv
                have hlv := hLM v hv
                simp only [varOnlyLoadedIn, hct, Bool.false_or, Bool.and_eq_true] at hlv
                exact hlv.2
            obtain ⟨vOrig, hOrig2, evBodyO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
              ihSz (sizeOf body) hszBody body (Nat.le_refl _)
                (dropBoundStepped pat.bindingNames stepped)
                (dropBoundLoadMap pat.bindingNames loadMap)
                _ (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBodySafe hTy hLMbody hEnv1 evBody
            exact ⟨vOrig, hOrig2, .letValue evValO hMatchO evBodyO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
      | matchValue scrut arms =>
        simp only [exprSafeForByteListElim, Bool.and_eq_true] at hSafe
        obtain ⟨⟨hScrutSafe, hArmsCond⟩, hArmsSafe⟩ := hSafe
        simp only [inferAbsTy?] at hTy
        cases htScrut : inferAbsTy? prog d env scrut with
        | none => rw [htScrut] at hTy; simp at hTy
        | some tScrut =>
          rw [htScrut] at hTy; dsimp only at hTy
          have hszScrut : sizeOf scrut < sz := by simp at hsz; omega
          have hLMscrut : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v scrut = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.1
          have hLMarms : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v arms = true := by
            intro v hv; have := hLM v hv; simp [varOnlyLoadedIn] at this; exact this.2
          by_cases hBLArms : armsMatchByteList d arms = true
          · simp only [hBLArms, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hArmsCond
            obtain ⟨hValidArms, hHasArm⟩ := hArmsCond
            have htScrutEq : tScrut = .enum d.enumName :=
              armsMatchByteList_scrutTy hEnSomeD hBLArms hValidArms hTy
            subst htScrutEq
            have hqStep : qualifyName "IxVMIO::stream_step" = "IxVMIO::stream_step" := rfl
            cases hNil : firstNilArm d arms with
            | some eNil =>
              cases hCons : firstConsArm d arms with
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_some_some d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.matchE, vE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evMatch⟩ := evalExprN_let_tuple3_inv_z ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evMatch
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                cases bs with
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilTy hLMnil hEnvNil evArmM
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm hNoColD hNeCtor hValidArms hNil) evNilO
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                  cases evMatch with | matchValue evHVar hSelM evArmM =>
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evArmM
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  simp only [SourceSemantics.selectArm, World.matchPattern, matchPatternWith,
                    Aiur.Pattern.bindings, zero_ne_one, ↓reduceIte, bind, Except.bind,
                    pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hSelM
                  rcases hSelM with ⟨rfl, rfl⟩
                  obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                    firstConsArm_safe_ty hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                  obtain ⟨hNilSafe, _⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hc3Le : c1 + 1 ≤ (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap (c1 + 1) eNil
                      (exprSafeForByteListElim_plain hNilSafe)).2
                  have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                      some (zbsByteVar c1, .field (b.toNat : F)) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar c1 c1)]
                  have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                      (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                      some (zbsRestVar c1, vR) := by
                    simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar c1 c1),
                      beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar c1 c1)]
                  have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar c1)
                    hBFind hRFind evArmM
                  have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                  let stepped0 : List (String × String × String) := (match scrut with
                    | .var sVar => if (loadMap.lookup sVar).isNone then
                        (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                    | _ => stepped)
                  let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                  let loadMap1 : List (String × String) := (match p1 with
                    | .bind q1 =>
                      if useLM
                      then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                    | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                  have hEnvStepped : StreamEnvRel d prog.enums (c1 + 1)
                      stepped0
                      loadMap env hOpt1a hOrig1a
                      ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                    dsimp only [stepped0]
                    cases scrut with
                    | var sVar =>
                      dsimp only
                      split
                      · simp only [exprSafeForByteListElim] at hScrutSafe
                        simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                        obtain ⟨hfindOrigS, _⟩ := evalExpr_var_inv evScrutO
                        exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                          hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                      · exact hEnvBase
                    | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                    | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                    | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                    | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                      exact hEnvBase
                  have hEnvCons := (hEnvStepped.weaken_c hc3Le).extend_cons
                    (k := c1) (b := b) (useLM := useLM)
                    (Nat.lt_of_lt_of_le (Nat.lt_succ_self c1) hc3Le) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                  have hEnvCons' : StreamEnvRel d prog.enums
                      (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2
                      (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                      loadMap1
                      (consAbsEnvPrefix d p0 p1 ++ env)
                      (consOptHeap p1 useLM hOpt1a vR) hOrig1a
                      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                        localsOrig) := by
                    cases p1 with
                    | wildcard => exact hEnvCons
                    | bind q1 => exact hEnvCons
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hszCons : sizeOf eCons < sz := by
                    have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                  have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                      varOnlyLoadedIn v eCons = true := by
                    intro v hv
                    have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                        varOnlyLoadedIn v eCons = true := by
                      intro hv0
                      rw [lookup_dropBoundLoadMap] at hv0
                      cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                      | true => rw [hct] at hv0; simp at hv0
                      | false =>
                        simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                        rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                        · rw [hmem] at hct; cases hct
                        · exact hok
                    cases p1 with
                    | wildcard => exact hOldLM hv
                    | bind q1 =>
                      dsimp only [loadMap1, useLM] at hv
                      cases hvol : varOnlyLoadedIn q1 eCons with
                      | false =>
                        simp only [hvol] at hv
                        simp only [Bool.false_eq_true, ↓reduceIte] at hv
                        exact hOldLM hv
                      | true =>
                        simp only [hvol] at hv
                        simp only [↓reduceIte, List.lookup] at hv
                        cases hvq : (v == q1) with
                        | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                        | false => rw [hvq] at hv; exact hOldLM hv
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap p1 u hOpt1a vR) := by
                    intro u; cases p1 <;> cases u <;>
                      first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                  have evBody' : EvalExprN worldOpt depth []
                      (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt))
                      (qualifyExprF F (rewriteByteListExpr d
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (rewriteByteListExpr d stepped loadMap (c1 + 1) eNil).2 eCons).1)
                      (consOptHeap p1 useLM hOpt1a vR)
                      vOpt hOpt' := by
                    cases p1 with
                    | wildcard => cases scrut <;> exact evBody
                    | bind q1 => cases scrut <;> exact evBody
                    | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                    | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                  obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                      hConsSafe hConsTy hLMcons hEnvCons' evBody'
                  refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                    extOrig1a.trans extOrig2, hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
              | none =>
                rw [rewriteByteListExpr_matchValue_some_none d stepped loadMap c hBLArms hNil hCons] at ev
                dsimp only at ev
                simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                  Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_zero] at ev
                obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_z ev
                obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                  ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                    localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                  (rewriteByteListExpr_plain d stepped loadMap c scrut
                    (exprSafeForByteListElim_plain hScrutSafe)).2
                obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                  cases hBS0 <;> exact ⟨_, rfl⟩
                obtain ⟨addr, rfl⟩ := hPtrS
                obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                obtain ⟨hEqStep, hStepRes⟩ :=
                  WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                rw [hEqStep] at evSeq
                set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                obtain ⟨_, hOpt1b, evAssert, evNilBody⟩ := evalExprN_let_wildcard_inv evSeq
                obtain ⟨vEq, hOpt1c, evHVar, evZero, _⟩ := evalExprN_assertEq_inv_z evAssert
                obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                rw [hEqH] at evZero
                simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                  true_and] at hfindH; subst hfindH
                obtain ⟨hEq0, hEqZ⟩ := evalExprN_literal_inv evZero
                rw [hEqZ] at evNilBody
                cases bs with
                | cons b rest =>
                  obtain ⟨rPtr, hTupEq, _⟩ := hStepRes
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                  rcases hTupEq with ⟨rfl, rfl, rfl⟩
                  exact absurd (Value.field.inj hEq0) one_ne_zero
                | nil =>
                  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                  rcases hStepRes with ⟨rfl, rfl, rfl⟩
                  cases hDL
                  obtain ⟨hNilSafe, hNilTy⟩ := firstNilArm_safe_ty hNilF hArmsSafe hValidArms hTy hNil
                  have hszNil : sizeOf eNil < sz := by
                    have := sizeOf_firstNilArm_lt hNil; simp at hsz; omega
                  have hLMnil : ∀ v, (loadMap.lookup v).isSome → varOnlyLoadedIn v eNil = true :=
                    fun v hv => varOnlyLoadedIn_firstNilArm (hLMarms v hv) hNil
                  have hEnvNil := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                    (vH := .field 0) (vB := .field 0) (vR := .ptr (.enum Blake3Spec.byteStreamEnum) addr)
                  obtain ⟨vOrig, hOrig2, evNilO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                    ihSz (sizeOf eNil) hszNil eNil (Nat.le_refl _) stepped loadMap (c1 + 1) env tOut
                      _ localsOrig hOpt1a hOrig1a vOpt hOpt' hNilSafe hNilTy hLMnil hEnvNil evNilBody
                  refine ⟨vOrig, hOrig2, ?_, extOpt1a.trans extOpt2, extOrig1a.trans extOrig2,
                    hRelRes, hTyRes⟩
                  simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                    Function.comp_def]
                  exact .matchValue evScrutO
                    (firstNilArm_selectArm hNoColD hNeCtor hValidArms hNil) evNilO
            | none =>
              cases hCons : firstConsArm d arms with
              | none =>
                simp [hNil, hCons] at hHasArm
              | some pCons =>
                rcases pCons with ⟨p0, p1, eCons⟩
                rw [rewriteByteListExpr_matchValue_none_some d stepped loadMap c hBLArms hNil hCons] at ev
                obtain ⟨hs0, hs1, hNe01, hConsSafe, hConsTy⟩ :=
                  firstConsArm_safe_ty hEnAnyD hConsF hArmsSafe hValidArms hTy hCons
                have hszCons : sizeOf eCons < sz := by
                  have := sizeOf_firstConsArm_lt hCons; simp at hsz; omega
                cases hHit : lookupSteppedScrut stepped scrut with
                | some pair =>
                  rcases pair with ⟨bNm, rNm⟩
                  rw [hHit] at ev
                  cases scrut with
                  | var sVar =>
                    simp only [lookupSteppedScrut] at hHit
                    obtain ⟨_, k, hk, rfl, rfl⟩ := hEnv.stepped_fresh sVar bNm rNm (lookup_mem hHit)
                    obtain ⟨b, rest, rVal, tailAddr, vTailOrig, hBFind, hRFind, hBSRest,
                      hfindOrigS, hgetTail, hDLRest⟩ := hEnv.stepped_ok sVar _ _ hHit
                    have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar k)
                      hBFind hRFind ev
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar k) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvCons := hEnv.extend_cons (k := k) (b := b) (useLM := useLM)
                      hk hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel d prog.enums c
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                        loadMap1
                        (consAbsEnvPrefix d p0 p1 ++ env)
                        (consOptHeap p1 useLM hOpt rVal) hOrig
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt (consOptHeap p1 u hOpt rVal) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) rVal hOpt.length localsOpt)
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped)
                          loadMap1 c eCons).1)
                        (consOptHeap p1 useLM hOpt rVal)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => exact evBody
                      | bind q1 => exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ c _ tOut _ _ _ hOrig vOpt hOpt'
                        hConsSafe hConsTy hLMcons hEnvCons' evBody'
                    refine ⟨vOrig, hOrig2, ?_, (hExtStep useLM).trans extOpt2, extOrig2, hRelRes, hTyRes⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue (.var hfindOrigS)
                      (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
                  | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                  | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                  | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                  | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                    simp [lookupSteppedScrut] at hHit
                | none =>
                  rw [hHit] at ev
                  dsimp only at ev
                  simp only [callE, Lower.seqE, vE, litE, qualifyExprF, qualifyExpr, qualifyPat,
                    Aiur.Generic.Expr.map, Aiur.Generic.Pattern.map, List.map, hqStep, Nat.cast_one] at ev
                  obtain ⟨vH, vB, vR, hOpt1, evStep, evSeq⟩ := evalExprN_let_tuple3_inv_z ev
                  obtain ⟨_, vSOpt, hOpt1a, _, evScrut, hcalStep⟩ := evalExprN_call1_inv_z evStep
                  obtain ⟨vSOrig, hOrig1a, evScrutO, extOpt1a, extOrig1a, hRelS, hTyS⟩ :=
                    ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env (.enum d.enumName)
                      localsOpt localsOrig hOpt hOrig vSOpt hOpt1a hScrutSafe htScrut hLMscrut hEnv evScrut
                  have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
                    (rewriteByteListExpr_plain d stepped loadMap c scrut
                      (exprSafeForByteListElim_plain hScrutSafe)).2
                  obtain ⟨bs0, hBS0⟩ := hTyS.byteList_inv
                  have hPtrS : ∃ addr, vSOpt = .ptr (.enum Blake3Spec.byteStreamEnum) addr := by
                    cases hBS0 <;> exact ⟨_, rfl⟩
                  obtain ⟨addr, rfl⟩ := hPtrS
                  obtain ⟨bs, hBS, hDL⟩ := hRelS.byteStream_inv
                  obtain ⟨hEqStep, hStepRes⟩ :=
                    WitnessIO.ixvmIo_stream_step_sound hBridge.ixvm hBS hcalStep.toEvalFn
                  rw [hEqStep] at evSeq
                  set c1 := (rewriteByteListExpr d stepped loadMap c scrut).2
                  obtain ⟨_, hOpt1b, evAssert, evConsWrap⟩ := evalExprN_let_wildcard_inv evSeq
                  obtain ⟨vEq, hOpt1c, evHVar, evOne, _⟩ := evalExprN_assertEq_inv_z evAssert
                  obtain ⟨hfindH, hEqH⟩ := evalExprN_var_inv evHVar
                  rw [hEqH] at evOne
                  simp only [List.find?, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
                    true_and] at hfindH; subst hfindH
                  obtain ⟨hEq1, hEqZ⟩ := evalExprN_literal_inv evOne
                  rw [hEqZ] at evConsWrap
                  cases bs with
                  | nil =>
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hStepRes
                    rcases hStepRes with ⟨rfl, rfl, rfl⟩
                    exact absurd (Value.field.inj hEq1) zero_ne_one
                  | cons b rest =>
                    obtain ⟨rPtr, hTupEq, hBSRest⟩ := hStepRes
                    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hTupEq
                    rcases hTupEq with ⟨rfl, rfl, rfl⟩
                    cases hDL with | @cons _ _ tailAddr _ hgetTail hDLRest =>
                    have hBFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsByteVar c1) =
                        some (zbsByteVar c1, .field (b.toNat : F)) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsByteVar c1 c1)]
                    have hRFind : ((zbsHasVar c1, Value.field 1) :: (zbsByteVar c1, Value.field (b.toNat : F)) ::
                        (zbsRestVar c1, vR) :: localsOpt).find? (·.1 == zbsRestVar c1) =
                        some (zbsRestVar c1, vR) := by
                      simp [List.find?, beq_eq_false_iff_ne.mpr (zbsHasVar_ne_zbsRestVar c1 c1),
                        beq_eq_false_iff_ne.mpr (zbsByteVar_ne_zbsRestVar c1 c1)]
                    have evBody := wrapConsPat_backward hs0 hs1 (isZbsName_zbsRestVar c1)
                      hBFind hRFind evConsWrap
                    have hEnvBase := ((hEnv.mono extOpt1a extOrig1a).weaken_c hc1Le).bind_zbs3
                      (vH := .field 1) (vB := .field (b.toNat : F)) (vR := vR)
                    let stepped0 : List (String × String × String) := (match scrut with
                      | .var sVar => if (loadMap.lookup sVar).isNone then
                          (sVar, zbsByteVar c1, zbsRestVar c1) :: stepped else stepped
                      | _ => stepped)
                    let useLM : Bool := (match p1 with | .bind q1 => varOnlyLoadedIn q1 eCons | _ => false)
                    let loadMap1 : List (String × String) := (match p1 with
                      | .bind q1 =>
                        if useLM
                        then (q1, zbsRestVar c1) :: dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                        else dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap
                      | _ => dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap)
                    have hEnvStepped : StreamEnvRel d prog.enums (c1 + 1)
                        stepped0
                        loadMap env hOpt1a hOrig1a
                        ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                          (zbsRestVar c1, vR) :: localsOpt) localsOrig := by
                      dsimp only [stepped0]
                      cases scrut with
                      | var sVar =>
                        dsimp only
                        split
                        · simp only [exprSafeForByteListElim] at hScrutSafe
                          simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at evScrutO
                          obtain ⟨hfindOrigS, _⟩ := evalExpr_var_inv evScrutO
                          exact hEnvBase.add_stepped (Nat.lt_succ_self c1) (by simpa using hScrutSafe)
                            hBFind hRFind hBSRest hfindOrigS hgetTail hDLRest
                        · exact hEnvBase
                      | literal _ | global _ _ | tuple _ | array _ | «repeat» _ _ | index _ _ | slice _ _ _
                      | builtin _ _ | update _ _ | record _ _ | member _ _ | construct _ _ _ _
                      | constructAs _ _ _ _ | project _ _ | letValue _ _ _ | store _ | load _ | hint _ _ _
                      | neg _ | binary _ _ _ | call _ _ _ | matchValue _ _ | control _ _ =>
                        exact hEnvBase
                    have hEnvCons := hEnvStepped.extend_cons
                      (k := c1) (b := b) (useLM := useLM)
                      (Nat.lt_succ_self c1) hs0 hs1 hNe01 hRFind hBSRest hgetTail hDLRest
                    have hEnvCons' : StreamEnvRel d prog.enums (c1 + 1)
                        (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                        loadMap1
                        (consAbsEnvPrefix d p0 p1 ++ env)
                        (consOptHeap p1 useLM hOpt1a vR) hOrig1a
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (consArmBinds p0 p1 (.field (b.toNat : F)) (.ptr (.enum (qualified d.enumName)) tailAddr) ++
                          localsOrig) := by
                      cases p1 with
                      | wildcard => exact hEnvCons
                      | bind q1 => exact hEnvCons
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hLMcons : ∀ v, (loadMap1.lookup v).isSome →
                        varOnlyLoadedIn v eCons = true := by
                      intro v hv
                      have hOldLM : ∀ hv0 : ((dropBoundLoadMap (p0.bindingNames ++ p1.bindingNames) loadMap).lookup v).isSome,
                          varOnlyLoadedIn v eCons = true := by
                        intro hv0
                        rw [lookup_dropBoundLoadMap] at hv0
                        cases hct : (p0.bindingNames ++ p1.bindingNames).contains v with
                        | true => rw [hct] at hv0; simp at hv0
                        | false =>
                          simp only [hct, Bool.not_false, ↓reduceIte] at hv0
                          rcases varOnlyLoadedIn_firstConsArm (hLMarms v hv0) hCons with hmem | hok
                          · rw [hmem] at hct; cases hct
                          · exact hok
                      cases p1 with
                      | wildcard => exact hOldLM hv
                      | bind q1 =>
                        dsimp only [loadMap1, useLM] at hv
                        cases hvol : varOnlyLoadedIn q1 eCons with
                        | false =>
                          simp only [hvol] at hv
                          simp only [Bool.false_eq_true, ↓reduceIte] at hv
                          exact hOldLM hv
                        | true =>
                          simp only [hvol] at hv
                          simp only [↓reduceIte, List.lookup] at hv
                          cases hvq : (v == q1) with
                          | true => have := beq_iff_eq.mp hvq; subst this; exact hvol
                          | false => rw [hvq] at hv; exact hOldLM hv
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    have hExtStep : ∀ (u : Bool), Heap.Extends hOpt1a (consOptHeap p1 u hOpt1a vR) := by
                      intro u; cases p1 <;> cases u <;>
                        first | exact Heap.Extends.refl _ | exact Heap.Extends.snoc _ _
                    have evBody' : EvalExprN worldOpt depth []
                        (consOptLocals p0 p1 useLM (.field (b.toNat : F)) vR hOpt1a.length
                          ((zbsHasVar c1, .field 1) :: (zbsByteVar c1, .field (b.toNat : F)) ::
                            (zbsRestVar c1, vR) :: localsOpt))
                        (qualifyExprF F (rewriteByteListExpr d
                          (dropBoundStepped (p0.bindingNames ++ p1.bindingNames) stepped0)
                          loadMap1 (c1 + 1) eCons).1)
                        (consOptHeap p1 useLM hOpt1a vR)
                        vOpt hOpt' := by
                      cases p1 with
                      | wildcard => cases scrut <;> exact evBody
                      | bind q1 => cases scrut <;> exact evBody
                      | literal _ | global _ _ | load _ | orElse _ _ _ | tuple _ | array _ | «repeat» _ _
                      | record _ _ | construct _ _ _ | constructAs _ _ _ _ => simp [isSimpleByteListPat] at hs1
                    obtain ⟨vOrig, hOrig2, evConsO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
                      ihSz (sizeOf eCons) hszCons eCons (Nat.le_refl _) _ _ _ _ tOut _ _ _ hOrig1a vOpt hOpt'
                        hConsSafe hConsTy hLMcons hEnvCons' evBody'
                    refine ⟨vOrig, hOrig2, ?_, (extOpt1a.trans (hExtStep useLM)).trans extOpt2,
                      extOrig1a.trans extOrig2, hRelRes, hTyRes⟩
                    simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
                      Function.comp_def]
                    exact .matchValue evScrutO
                      (firstConsArm_selectArm hNoColD hNeCtor hValidArms hCons) evConsO
          · have hBLFalse : armsMatchByteList d arms = false := by
              cases h : armsMatchByteList d arms <;> simp_all
            simp only [hBLFalse, Bool.false_eq_true, ↓reduceIte] at hArmsCond
            rw [rewriteByteListExpr_matchValue_false d stepped loadMap c hBLFalse] at ev
            simp only [qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map_map,
              Function.comp_def] at ev ⊢
            cases ev with | matchValue evScrut hSel evBranch =>
            rename_i vSOpt hOpt1 bindsOpt armBodyOpt
            obtain ⟨vSOrig, hOrig1, evScrutO, extOpt1, extOrig1, hRelS, hTyS⟩ :=
              ihSz (sizeOf scrut) hszScrut scrut (Nat.le_refl _) stepped loadMap c env tScrut
                localsOpt localsOrig hOpt hOrig vSOpt hOpt1 hScrutSafe htScrut hLMscrut hEnv evScrut
            have hc1Le : c ≤ (rewriteByteListExpr d stepped loadMap c scrut).2 :=
              (rewriteByteListExpr_plain d stepped loadMap c scrut
                (exprSafeForByteListElim_plain hScrutSafe)).2
            have hSelSim : ∀ {as : List (Pat × Expr)} {c0 : Nat},
                sizeOf as < sz →
                as.all (fun a => patSafeForByteListElim d a.1) = true →
                armsSafeForByteListElim d as = true →
                inferArmsAbsTy? prog d env tScrut as = some tOut →
                (∀ v, (loadMap.lookup v).isSome → varOnlyLoadedInArms v as = true) →
                SourceSemantics.selectArm worldOpt [] hOpt1 vSOpt
                  ((rewriteByteListArms d stepped loadMap c0 as).1.map fun a =>
                    (qualifyPatF F a.1, qualifyExprF F a.2)) =
                  .ok (some (bindsOpt, armBodyOpt)) →
                ∃ (p : Pat) (b : Expr) (cArm : Nat) (bindsOrig : Environment F Nat)
                  (bindsAbs : List (String × ByteListAbsTy)),
                  c0 ≤ cArm ∧ sizeOf b < sz ∧
                  armBodyOpt = qualifyExprF F (rewriteByteListExpr d
                    (dropBoundStepped p.bindingNames stepped)
                    (dropBoundLoadMap p.bindingNames loadMap) cArm b).1 ∧
                  exprSafeForByteListElim d b = true ∧
                  inferAbsTy? prog d (bindsAbs ++ env) b = some tOut ∧
                  (∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                    varOnlyLoadedIn v b = true) ∧
                  SourceSemantics.selectArm worldOrig [] hOrig1 vSOrig
                    (as.map fun a => (qualifyPatF F a.1, qualifyExprF F a.2)) =
                    .ok (some (bindsOrig, qualifyExprF F b)) ∧
                  List.Forall₂ (fun a b => a.1 = b.1 ∧ StreamValRel d hOpt1 hOrig1 a.2 b.2)
                    bindsOpt bindsOrig ∧
                  List.Forall₂ (fun b a => b.1 = a.1 ∧ ValHasAbsTy d prog.enums hOpt1 a.2 b.2)
                    bindsOpt bindsAbs ∧
                  (∀ b ∈ bindsOpt, !isZbsName b.1 = true) ∧
                  bindsOpt.map Prod.fst = p.bindingNames := by
              intro as
              induction as with
              | nil =>
                intro c0 _ _ _ _ _ hs
                simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
              | cons arm rest ihA =>
                rcases arm with ⟨p, b⟩
                intro c0 hszA hPAll hASafe hATy hALM hs
                simp only [List.all_cons, Bool.and_eq_true] at hPAll
                simp only [armsSafeForByteListElim, Bool.and_eq_true] at hASafe
                unfold inferArmsAbsTy? at hATy
                cases hbind : bindPatAbsTy? prog.enums p tScrut env with
                | none => rw [hbind] at hATy; simp at hATy
                | some env' =>
                  rw [hbind] at hATy; dsimp only at hATy
                  cases htb : inferAbsTy? prog d env' b with
                  | none => rw [htb] at hATy; simp at hATy
                  | some t1 =>
                    rw [htb] at hATy; dsimp only at hATy
                    have hArmRes : t1 = tOut ∧
                        (rest ≠ [] → inferArmsAbsTy? prog d env tScrut rest = some tOut) := by
                      cases rest with
                      | nil => simp only [Option.some.injEq] at hATy; exact ⟨hATy, fun h => absurd rfl h⟩
                      | cons a1 as1 =>
                        cases ht2 : inferArmsAbsTy? prog d env tScrut (a1 :: as1) with
                        | none => rw [ht2] at hATy; simp at hATy
                        | some t2 =>
                          rw [ht2] at hATy; dsimp only at hATy
                          split at hATy
                          · next heq =>
                            simp only [Option.some.injEq] at hATy
                            have heq' : t1 = t2 := beq_iff_eq.mp heq
                            exact ⟨hATy, fun _ => by rw [← heq', hATy]⟩
                          · cases hATy
                    simp only [rewriteByteListArms, List.map_cons, SourceSemantics.selectArm,
                      bind, Except.bind, pure, Except.pure] at hs ⊢
                    cases hmOpt : worldOpt.matchPattern [] hOpt1 (qualifyPatF F p) vSOpt with
                    | error _ => rw [hmOpt] at hs; cases hs
                    | ok optB =>
                      rw [hmOpt] at hs
                      cases optB with
                      | some bOpt =>
                        simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
                        rcases hs with ⟨rfl, rfl⟩
                        obtain ⟨bOrig, hmOrig, hRelB, hZbsB, hNmsB⟩ :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).1 bOpt hmOpt
                        obtain ⟨bAbs, rfl, hTyB⟩ :=
                          ValHasAbsTy.matchPattern_bind hPAll.1 hTyS hbind hmOpt
                        rw [hmOrig]
                        have hszB : sizeOf b < sz := by simp at hszA; omega
                        have hLMB : ∀ v, ((dropBoundLoadMap p.bindingNames loadMap).lookup v).isSome →
                            varOnlyLoadedIn v b = true := by
                          intro v hv
                          rw [lookup_dropBoundLoadMap] at hv
                          cases hct : p.bindingNames.contains v with
                          | true => rw [hct] at hv; simp at hv
                          | false =>
                            simp only [hct, Bool.not_false, ↓reduceIte] at hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, hct, Bool.false_or, Bool.and_eq_true] at ha
                            exact ha.1
                        exact ⟨p, b, c0, bOrig, bAbs, Nat.le_refl _, hszB, rfl, hASafe.1,
                          by rw [htb, hArmRes.1], hLMB, rfl, hRelB, hTyB, hZbsB, hNmsB⟩
                      | none =>
                        simp only at hs
                        have hmOrig : worldOrig.matchPattern [] hOrig1 (qualifyPatF F p) vSOrig = Except.ok none :=
                          (StreamValRel.matchPattern_sim hPAll.1 hRelS).2 hmOpt
                        rw [hmOrig]; simp only
                        cases rest with
                        | nil =>
                          simp [rewriteByteListArms, SourceSemantics.selectArm, pure, Except.pure] at hs
                        | cons a1 as1 =>
                          have hszRest : sizeOf (a1 :: as1) < sz := by simp at hszA ⊢; omega
                          have hcBLe : c0 ≤ (rewriteByteListExpr d
                              (dropBoundStepped p.bindingNames stepped)
                              (dropBoundLoadMap p.bindingNames loadMap) c0 b).2 :=
                            (rewriteByteListExpr_plain d _ _ c0 b
                              (exprSafeForByteListElim_plain hASafe.1)).2
                          have hLMR : ∀ v, (loadMap.lookup v).isSome →
                              varOnlyLoadedInArms v (a1 :: as1) = true := by
                            intro v hv
                            have ha := hALM v hv
                            simp only [varOnlyLoadedInArms, Bool.and_eq_true] at ha
                            simpa only [varOnlyLoadedInArms, Bool.and_eq_true] using ha.2
                          obtain ⟨p', b', cArm, bOrig, bAbs, hcArmLe, hszB', hBodyEq, hBSafe',
                            hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
                            ihA hszRest hPAll.2 hASafe.2 (hArmRes.2 (by simp)) hLMR hs
                          exact ⟨p', b', cArm, bOrig, bAbs, Nat.le_trans hcBLe hcArmLe, hszB',
                            hBodyEq, hBSafe', hBTy', hLMB', hSelO, hRelB, hTyB, hZbsB, hNmsB⟩
            have hszArms : sizeOf arms < sz := by simp at hsz; omega
            obtain ⟨p, b, cArm, bindsOrig, bindsAbs, hcArmLe, hszB, rfl, hBSafe, hBTy, hLMB,
              hSelO, hRelB, hTyB, hZbsB, hNmsB⟩ :=
              hSelSim hszArms hArmsCond hArmsSafe hTy hLMarms hSel
            have hEnvArm := ((hEnv.mono extOpt1 extOrig1).weaken_c (Nat.le_trans hc1Le hcArmLe)).extend_pat
              hRelB hTyB hZbsB hNmsB
            obtain ⟨vOrig, hOrig2, evBranchO, extOpt2, extOrig2, hRelRes, hTyRes⟩ :=
              ihSz (sizeOf b) hszB b (Nat.le_refl _)
                (dropBoundStepped p.bindingNames stepped)
                (dropBoundLoadMap p.bindingNames loadMap)
                cArm (bindsAbs ++ env) tOut
                (bindsOpt ++ localsOpt) (bindsOrig ++ localsOrig)
                hOpt1 hOrig1 vOpt hOpt' hBSafe hBTy hLMB hEnvArm evBranch
            exact ⟨vOrig, hOrig2, .matchValue evScrutO hSelO evBranchO,
              extOpt1.trans extOpt2, extOrig1.trans extOrig2, hRelRes, hTyRes⟩
      | global _ _ | control _ _ | constructAs _ _ _ _ | record _ _
      | member _ _ | update _ _ | «repeat» _ _ | slice _ _ _ =>
        simp [exprSafeForByteListElim] at hSafe

/-- **Certified whole-program backward soundness of zero-copy `ByteList` → `Bytes::Stream`
elimination (`rewriteByteListProgram`)**: any `EvalFn` derivation of any function `f ∈ prog.functions`
in `worldOpt` (on `StreamValRel`-related and `ValHasAbsTy`-typed arguments) simulates back to
an `EvalFn` derivation of `f` in `worldOrig`, preserving `StreamValRel` and `ValHasAbsTy`. -/
theorem rewriteByteListProgram_backward {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    {argsOpt argsOrig : List (SourceValue F)} {hOpt hOrig : Heap F}
    {rOpt : SourceValue F} {hOpt' : Heap F}
    (hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) argsOpt argsOrig)
    (hTyArgs : List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) argsOpt)
    (ev : EvalFn worldOpt (qualified f.name) argsOpt hOpt rOpt hOpt') :
    ∃ rOrig hOrig',
      EvalFn worldOrig (qualified f.name) argsOrig hOrig rOrig hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      StreamValRel d hOpt' hOrig' rOpt rOrig ∧
      ValHasAbsTy d prog.enums hOpt' (absTyOfLower prog.enums f.result) rOpt := by
  have hElig := hBridge.elig
  simp only [canElimByteList, Bool.and_eq_true] at hElig
  have hfAll := List.all_eq_true.mp hElig.2 f hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hfAll
  have hParamNd : (f.params.map Prod.fst).Nodup := namesNodup_iff_nodup.mp hfAll.1.1.1.1.2
  have hBodySafe : exprSafeForByteListElim d f.body = true := hfAll.1.2
  have hBodyTy : inferAbsTy? prog d
      (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty)) f.body =
      some (absTyOfLower prog.enums f.result) := hfAll.2
  obtain ⟨depth, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  have hPlainBody : isPlainExpr (qualifyExprF F (rewriteByteListFn d f).body) = true := by
    rw [qualifyExprF, Lower.isPlainExpr_map, Lower.isPlainExpr_qualifyExpr]
    exact (rewriteByteListExpr_plain d [] [] 0 f.body
      (exprSafeForByteListElim_plain hBodySafe)).1
  obtain ⟨_, evBody⟩ := evalFnN_plain_inv (hBridge.progOpt f hf) hPlainBody evN
  have hEnvInit := streamEnvRel_init_params hParamNd hRelArgs hTyArgs
  obtain ⟨rOrig, hOrig', evBodyO, extOpt, extOrig, hRelRes, hTyRes⟩ :=
    evalExprN_rewriteByteList_backward hBridge depth f.body [] [] 0
      (f.params.map fun (nm, ty) => (nm, absTyOfLower prog.enums ty))
      (absTyOfLower prog.enums f.result)
      ((f.params.map Prod.fst).zip argsOpt)
      ((f.params.map Prod.fst).zip argsOrig)
      hOpt hOrig rOpt hOpt' hBodySafe hBodyTy
      (fun _ hv => by simp [List.lookup] at hv) hEnvInit evBody
  exact ⟨rOrig, hOrig', .intro (hBridge.progOrig f hf hRelArgs hTyArgs) evBodyO,
    extOpt, extOrig, hRelRes, hTyRes⟩

/-- **Certified public-entrypoint specialization of `rewriteByteListProgram_backward`**: for any
field-input, field-output entrypoint `f ∈ prog.functions` (such as `main0` / `IxVM::verify_claim`),
every `EvalFn` derivation on `worldOpt` produces the **exact same** pointer-free result `r`
in `worldOrig`. -/
theorem rewriteByteListProgram_backward_fields {prog : Aiur.Generic.Program Nat}
    {d : WitnessIO.DataByteListDesc} {worldOpt worldOrig : World F}
    (hBridge : StreamWorldBridge prog d worldOpt worldOrig)
    {f : Fn} (hf : f ∈ prog.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    {hOpt hOrig : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn worldOpt (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig',
      EvalFn worldOrig (qualified f.name) (xs.map Value.field) hOrig r hOrig' ∧
      Heap.Extends hOpt hOpt' ∧
      Heap.Extends hOrig hOrig' ∧
      r.pointerFree = true := by
  have hRelArgs : List.Forall₂ (StreamValRel d hOpt hOrig) (xs.map Value.field) (xs.map Value.field) := by
    have go : ∀ ys : List F,
        List.Forall₂ (StreamValRel d hOpt hOrig) (ys.map Value.field) (ys.map Value.field) := by
      intro ys
      induction ys with
      | nil => exact .nil
      | cons y yt ih => exact .cons (.field y) ih
    exact go xs
  have hTyArgs : List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
      (absTyOfLowerList prog.enums (f.params.map Prod.snd)) (xs.map Value.field) := by
    have go : ∀ {ps : List (String × Lower.Ty)} {ys : List F},
        ps.all (fun p => p.2 == .field) = true → ys.length = ps.length →
        List.Forall₂ (ValHasAbsTy d prog.enums hOpt)
          (absTyOfLowerList prog.enums (ps.map Prod.snd)) (ys.map Value.field) := by
      intro ps
      induction ps with
      | nil =>
        intro ys _ hl; cases ys <;> simp at hl; exact .nil
      | cons p rest ih =>
        intro ys hall hl
        cases ys with
        | nil => simp at hl
        | cons y yt =>
          simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
          simp only [List.length_cons, Nat.succ.injEq] at hl
          simp only [List.map_cons, absTyOfLowerList, hall.1, absTyOfLower]
          exact .cons (.pf (by simp [Value.pointerFree])) (ih hall.2 hl)
    exact go hFieldParams hlen
  obtain ⟨rOrig, hOrig', evO, extOpt, extOrig, hRelRes, hTyRes⟩ :=
    rewriteByteListProgram_backward hBridge hf hRelArgs hTyArgs ev
  rw [hFieldRes, absTyOfLower] at hTyRes
  obtain ⟨rfl, hpf⟩ := hRelRes.pointerFree_eq hTyRes.pf_inv
  exact ⟨hOrig', evO, extOpt, extOrig, hpf⟩

end ZeroCopyByteListBackward

/-! ### 7.4 Axiom Fences for Zero-Copy `ByteList` → `Bytes::Stream` -/

section ZeroCopyAxiomFences

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_blake3_hash_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3_hash_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_authStream_zeroCopy_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_authStream_zeroCopy_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_read_channel_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_read_channel_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_read_tag_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_read_tag_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.rewriteByteListProgram_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.rewriteByteListProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rewriteByteListProgram_backward_fields

end ZeroCopyAxiomFences

/-! ## Section 8: Whole-Program `lowerCompressionProgram_backward` & Relational `OracleBackwardSim` -/

section OracleBackwardSimulation

variable {F : Type} [Field F] [DecidableEq F]

/-! ### 8.1 `DigestWords8` & Exact `Blake3.Pure.digest` ↔ `Aiur.Library.Blake3.packDigest` Bridge -/

/-- Generic 8 × 32-bit little-endian BLAKE3 digest words (independent of `IxVM.Wire`,
bridged isomorphically to `IxVM.Wire.DigestWords` in `IxCCAiur.IxVM.Soundness`). -/
structure DigestWords8 where
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  w5 : Nat
  w6 : Nat
  w7 : Nat
  deriving DecidableEq, Repr, Inhabited

/-- All 8 words of a `DigestWords8` fit strictly below `2^32`. -/
def DigestWords8.allLt32 (d : DigestWords8) : Prop :=
  d.w0 < 2 ^ 32 ∧ d.w1 < 2 ^ 32 ∧ d.w2 < 2 ^ 32 ∧ d.w3 < 2 ^ 32 ∧
  d.w4 < 2 ^ 32 ∧ d.w5 < 2 ^ 32 ∧ d.w6 < 2 ^ 32 ∧ d.w7 < 2 ^ 32

/-- List view of the 8 words of a `DigestWords8`. -/
def DigestWords8.toList (d : DigestWords8) : List Nat :=
  [d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7]

theorem DigestWords8.toList_length (d : DigestWords8) : d.toList.length = 8 := rfl

theorem DigestWords8.allLt32_iff_mem (d : DigestWords8) :
    d.allLt32 ↔ ∀ w ∈ d.toList, w < 2 ^ 32 := by
  cases d
  simp only [DigestWords8.allLt32, DigestWords8.toList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ w hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp),
           h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩

/-- Pack 4 little-endian bytes into one 32-bit word (`< 2^32`). -/
def packWordLE4 (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))

theorem packWordLE4_lt_u32 (b0 b1 b2 b3 : UInt8) : packWordLE4 b0 b1 b2 b3 < 2 ^ 32 := by
  unfold packWordLE4
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  omega

/-- Pack a 32-byte `Blake3.Pure.Digest` into 8 little-endian 32-bit words. -/
def digestBytesToWords8 (d : Blake3.Pure.Digest) : DigestWords8 :=
  { w0 := packWordLE4 d[0] d[1] d[2] d[3]
    w1 := packWordLE4 d[4] d[5] d[6] d[7]
    w2 := packWordLE4 d[8] d[9] d[10] d[11]
    w3 := packWordLE4 d[12] d[13] d[14] d[15]
    w4 := packWordLE4 d[16] d[17] d[18] d[19]
    w5 := packWordLE4 d[20] d[21] d[22] d[23]
    w6 := packWordLE4 d[24] d[25] d[26] d[27]
    w7 := packWordLE4 d[28] d[29] d[30] d[31] }

/-- Extract the 8 `Nat` words from a BLAKE3 chaining value `CV`. -/
def cvToDigestWords8 (cv : Blake3.Pure.CV) : DigestWords8 :=
  { w0 := cv[0].toNat, w1 := cv[1].toNat, w2 := cv[2].toNat, w3 := cv[3].toNat
    w4 := cv[4].toNat, w5 := cv[5].toNat, w6 := cv[6].toNat, w7 := cv[7].toNat }

/-- Real pure-Lean BLAKE3 digest of `bs : List UInt8` packed into 8 little-endian u32 words. -/
def blake3PureWords8 (bs : List UInt8) : DigestWords8 :=
  digestBytesToWords8 (Blake3.Pure.digest bs)

theorem blake3PureWords8_allLt32 (bs : List UInt8) : (blake3PureWords8 bs).allLt32 := by
  unfold blake3PureWords8 digestBytesToWords8 DigestWords8.allLt32
  exact ⟨packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _,
         packWordLE4_lt_u32 _ _ _ _, packWordLE4_lt_u32 _ _ _ _⟩

private theorem packWordLE4_wordBytes (w : UInt32) :
    packWordLE4 (Blake3.Pure.wordBytes w)[0] (Blake3.Pure.wordBytes w)[1]
      (Blake3.Pure.wordBytes w)[2] (Blake3.Pure.wordBytes w)[3] = w.toNat := by
  unfold packWordLE4 Blake3.Pure.wordBytes
  simp only [Vector.getElem_ofFn, UInt8.toNat_ofNat']
  have hw := w.toNat_lt
  omega

/-- Exact word-level identity between a chaining value `cv` and the LE packing of `cvBytes cv`. -/
theorem cvToDigestWords8_eq_digestBytesToWords8 (cv : Blake3.Pure.CV) :
    cvToDigestWords8 cv = digestBytesToWords8 (Blake3.Pure.cvBytes cv) := by
  unfold cvToDigestWords8 digestBytesToWords8 Blake3.Pure.cvBytes
  simp only [Vector.getElem_ofFn]
  congr 1 <;> exact (packWordLE4_wordBytes _).symm

/-- For every `Blake3.Pure.NativeInput bs`, `Aiur.Library.Blake3.packDigest F (hashModel bs)`
equals the exact field-cast of `blake3PureWords8 bs`. -/
theorem packDigest_eq_blake3PureWords8 {bs : List UInt8} (hNat : Blake3.Pure.NativeInput bs) :
    (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList =
      (blake3PureWords8 bs).toList.map (Nat.cast : Nat → F) := by
  have hdig : Blake3.Pure.cvBytes (Aiur.Library.Blake3.hashModel bs) = Blake3.Pure.digest bs :=
    Aiur.Library.Blake3.hash_model_spec bs hNat
  have hwEq : cvToDigestWords8 (Aiur.Library.Blake3.hashModel bs) = blake3PureWords8 bs := by
    rw [cvToDigestWords8_eq_digestBytesToWords8, hdig]; rfl
  rw [← hwEq]
  set cv := Aiur.Library.Blake3.hashModel bs
  have hlen : (Aiur.Library.Blake3.packDigest F cv).toList.length = 8 := Vector.length_toList
  have hget : ∀ i (hi : i < 8),
      (Aiur.Library.Blake3.packDigest F cv).toList[i]'(hlen ▸ hi) = ((cv[i]'hi).toNat : F) := by
    intro i hi
    simp [Aiur.Library.Blake3.packDigest]
  apply List.ext_getElem
  · simp [hlen, DigestWords8.toList]
  · intro i hi1 hi2
    have hi : i < 8 := by simpa [hlen] using hi1
    rw [hget i hi]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | rfl | omega

/-- Under `U32.Compatible F`, if the 8 field elements of `packDigest F (hashModel bs)` equal the
field casts of `expected : DigestWords8` (with `expected.allLt32` and `NativeInput bs`), then
`blake3PureWords8 bs = expected` mathematically in `Nat` (real `Blake3.Pure.digest` binding!). -/
theorem packDigest_eq_expected_implies_blake3PureWords8
    (hc : Aiur.Library.U32.Compatible F)
    {bs : List UInt8} (hNat : Blake3.Pure.NativeInput bs)
    {expected : DigestWords8} (hLt : expected.allLt32)
    (heq : ∀ j (hj : j < 8),
      ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList[j]'(by
        rw [Vector.length_toList]; exact hj)) =
      (((expected.toList[j]'(by simp [DigestWords8.toList]; exact hj)) : Nat) : F)) :
    blake3PureWords8 bs = expected := by
  have hpd := packDigest_eq_blake3PureWords8 (F := F) hNat
  have hLtHash := blake3PureWords8_allLt32 bs
  have hword : ∀ j (hj : j < 8),
      (blake3PureWords8 bs).toList[j]'(by simp [DigestWords8.toList]; exact hj) =
      expected.toList[j]'(by simp [DigestWords8.toList]; exact hj) := by
    intro j hj
    have hjL : j < (blake3PureWords8 bs).toList.length := by simp [DigestWords8.toList]; exact hj
    have hjE : j < expected.toList.length := by simp [DigestWords8.toList]; exact hj
    have h1 := heq j hj
    have h2 : (Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bs)).toList[j]'(by
        rw [Vector.length_toList]; exact hj) =
      (((blake3PureWords8 bs).toList[j]'hjL : Nat) : F) := by
      simp only [hpd, List.getElem_map]
    rw [h2] at h1
    have hlt1 : (blake3PureWords8 bs).toList[j]'hjL < 3 * Aiur.Library.U32.base := by
      have hm := (DigestWords8.allLt32_iff_mem _).mp hLtHash _ (List.getElem_mem hjL)
      unfold Aiur.Library.U32.base; omega
    have hlt2 : expected.toList[j]'hjE < 3 * Aiur.Library.U32.base := by
      have hm := (DigestWords8.allLt32_iff_mem _).mp hLt _ (List.getElem_mem hjE)
      unfold Aiur.Library.U32.base; omega
    exact hc hlt1 hlt2 h1
  cases hb : blake3PureWords8 bs
  cases expected
  have hw0 := hword 0 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_zero] at hw0
  have hw1 := hword 1 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw1
  have hw2 := hword 2 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw2
  have hw3 := hword 3 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw3
  have hw4 := hword 4 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw4
  have hw5 := hword 5 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw5
  have hw6 := hword 6 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw6
  have hw7 := hword 7 (by omega); simp only [hb, DigestWords8.toList, List.getElem_cons_succ, List.getElem_cons_zero] at hw7
  congr

/-! ### 8.2 Authenticated Oracle Events, Consistency, Collision Extraction & Constructive `IxVMOracleStore` -/

/-- A single authenticated witness-I/O or BLAKE3 oracle observation recorded during an `IxVM`
circuit execution trace. Authenticated reads carry explicit `NativeInput` and
`blake3PureWords8 bs = key` proofs; tag reads carry explicit `< 2^56` bounds. -/
inductive OracleEvent : Type where
  | readClaim (key : DigestWords8) (bs : List UInt8)
  | readAuthClaim (key : DigestWords8) (bs : List UInt8)
      (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = key)
  | readChannel (ch : Nat) (key : DigestWords8) (bs : List UInt8)
  | readAuthChannel (ch : Nat) (key : DigestWords8) (bs : List UInt8)
      (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = key)
  | readTag (ch : Nat) (key : DigestWords8) (tag : Nat) (hLt : tag < 2 ^ 56)
  | readStream (ch idx len : Nat) (bs : List UInt8)
  | blake3Hash (inp : List UInt8) (out : List UInt8)
      (hNat : Blake3.Pure.NativeInput inp) (hOut : out = (Blake3.Pure.digest inp).toList)
  | blake3HashWords (inp : List UInt8) (out : DigestWords8)
      (hNat : Blake3.Pure.NativeInput inp) (hOut : out = blake3PureWords8 inp)

/-- Finite chronologically ordered log of oracle events observed in an `EvalFn` derivation. -/
abbrev OracleLog := List OracleEvent

/-- Key-response projection of an `OracleEvent` onto the 7 `IxVM` logical channels:
- `ch = 0`: claim bytes (`readClaim` / `readAuthClaim` / `readChannel 0` / `readAuthChannel 0`)
- `ch = 1`: assumption trees (`readChannel 1` / `readAuthChannel 1`)
- `ch = 2`: constants (`readChannel 2` / `readAuthChannel 2`)
- `ch = 4`: blobs (`readChannel 4` / `readAuthChannel 4`)
- `ch = 6`: role tables (`readChannel 6` / `readAuthChannel 6`)
- `ch = 7`: model hints (`readChannel 7` / `readAuthChannel 7`). -/
def OracleEvent.byteResp? : OracleEvent → Option (Nat × DigestWords8 × List UInt8)
  | .readClaim k bs => some (0, k, bs)
  | .readAuthClaim k bs _ _ => some (0, k, bs)
  | .readChannel ch k bs => some (ch, k, bs)
  | .readAuthChannel ch k bs _ _ => some (ch, k, bs)
  | .readTag _ _ _ _ | .readStream _ _ _ _ | .blake3Hash _ _ _ _ | .blake3HashWords _ _ _ _ => none

/-- Tag projection of an `OracleEvent` (`ch = 3`). -/
def OracleEvent.tagResp? : OracleEvent → Option (Nat × DigestWords8 × Nat)
  | .readTag ch k t _ => some (ch, k, t)
  | _ => none

/-- Every authenticated event on channels `0, 2, 4, 6` carries a real `blake3PureWords8` proof.
`RawAuthOk L` holds automatically whenever raw (unauthenticated) `readClaim`/`readChannel`
reads on channels `0, 2, 4, 6` are hash-verified (or absent, as when using `readAuthClaim` /
`readAuthChannel`). -/
def OracleLog.RawAuthOk (L : OracleLog) : Prop :=
  ∀ e ∈ L, ∀ ch k bs, e.byteResp? = some (ch, k, bs) →
    (ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6) → blake3PureWords8 bs = k

/-- Channel consistency of an oracle log: querying the same `(channel, key)` twice yields the
same byte payload (or tag). Note that on authenticated channels `0, 2, 4, 6`, any inconsistency
constructively exhibits an explicit BLAKE3-256 collision! -/
def OracleLog.ChannelConsistent (L : OracleLog) : Prop :=
  (∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k bs1 bs2,
    e1.byteResp? = some (ch, k, bs1) → e2.byteResp? = some (ch, k, bs2) → bs1 = bs2) ∧
  (∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k t1 t2,
    e1.tagResp? = some (ch, k, t1) → e2.tagResp? = some (ch, k, t2) → t1 = t2)

/-- **Cryptographic Collision Theorem**: if an execution log records two distinct byte payloads
`bs1 ≠ bs2` for the same key `k` on an authenticated channel (`readAuthClaim` or
`readAuthChannel`), they form an explicit BLAKE3-256 collision (`blake3PureWords8 bs1 =
blake3PureWords8 bs2`). -/
theorem OracleLog.authChannel_inconsistent_implies_blake3_collision {L : OracleLog}
    {e1 e2 : OracleEvent} (h1 : e1 ∈ L) (h2 : e2 ∈ L)
    {ch : Nat} {k : DigestWords8} {bs1 bs2 : List UInt8}
    (hAuth : L.RawAuthOk)
    (hch : ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6)
    (hr1 : e1.byteResp? = some (ch, k, bs1))
    (hr2 : e2.byteResp? = some (ch, k, bs2))
    (hne : bs1 ≠ bs2) :
    bs1 ≠ bs2 ∧ blake3PureWords8 bs1 = blake3PureWords8 bs2 :=
  ⟨hne, (hAuth e1 h1 ch k bs1 hr1 hch).trans (hAuth e2 h2 ch k bs2 hr2 hch).symm⟩

/-- Finite authenticated oracle store extracted from an `EvalFn` execution trace, carrying
exact `blake3PureWords8` authenticity invariants on all content-addressed channels
(`claim` ch 0, `consts` ch 2, `blobs` ch 4, `roles` ch 6) and the `< 2^56` bound on `tags` (ch 3). -/
structure IxVMOracleStore where
  claim : DigestWords8 → Option (List UInt8)
  trees : DigestWords8 → Option (List UInt8)
  consts : DigestWords8 → Option (List UInt8)
  tags : DigestWords8 → Nat
  blobs : DigestWords8 → Option (List UInt8)
  roles : DigestWords8 → Option (List UInt8)
  models : DigestWords8 → Option (List UInt8)
  claimAuth : ∀ k bs, claim k = some bs → blake3PureWords8 bs = k
  constAuth : ∀ k bs, consts k = some bs → blake3PureWords8 bs = k
  blobAuth : ∀ k bs, blobs k = some bs → blake3PureWords8 bs = k
  roleAuth : ∀ k bs, roles k = some bs → blake3PureWords8 bs = k
  tagBound : ∀ k, tags k < 2 ^ 56

/-- Empty `IxVMOracleStore`. -/
def IxVMOracleStore.empty : IxVMOracleStore where
  claim := fun _ => none
  trees := fun _ => none
  consts := fun _ => none
  tags := fun _ => 0
  blobs := fun _ => none
  roles := fun _ => none
  models := fun _ => none
  claimAuth := fun _ _ h => nomatch h
  constAuth := fun _ _ h => nomatch h
  blobAuth := fun _ _ h => nomatch h
  roleAuth := fun _ _ h => nomatch h
  tagBound := fun _ => by decide

/-- Lookup the first byte response in `L` matching `(ch, k)`. -/
def OracleLog.lookupBytes (L : OracleLog) (ch : Nat) (k : DigestWords8) : Option (List UInt8) :=
  L.findSome? fun e =>
    match e.byteResp? with
    | some (ch', k', bs) => if ch' == ch && k' == k then some bs else none
    | none => none

/-- Lookup the first tag response in `L` matching `(ch, k)` (defaulting to `0`). -/
def OracleLog.lookupTag (L : OracleLog) (ch : Nat) (k : DigestWords8) : Nat :=
  (L.findSome? fun e =>
    match e.tagResp? with
    | some (ch', k', t) => if ch' == ch && k' == k then some t else none
    | none => none).getD 0

private theorem lookupBytes_eq_some_inv {L : OracleLog} {ch : Nat} {k : DigestWords8}
    {bs : List UInt8} (h : L.lookupBytes ch k = some bs) :
    ∃ e ∈ L, e.byteResp? = some (ch, k, bs) := by
  induction L with
  | nil => simp [OracleLog.lookupBytes] at h
  | cons e rest ih =>
    simp only [OracleLog.lookupBytes, List.findSome?_cons] at h
    cases hr : e.byteResp? with
    | none =>
      rw [hr] at h; dsimp only at h
      obtain ⟨e', hm, hr'⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem _ hm, hr'⟩
    | some p =>
      rcases p with ⟨ch', k', bs'⟩
      rw [hr] at h; dsimp only at h
      by_cases hcond : (ch' == ch && k' == k) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq, h] at hr
        exact ⟨e, List.mem_cons_self, hr⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨e', hm, hr'⟩ := ih h
        exact ⟨e', List.mem_cons_of_mem _ hm, hr'⟩

private theorem lookupBytes_of_mem {L : OracleLog} (hCons : L.ChannelConsistent)
    {e : OracleEvent} (he : e ∈ L) {ch : Nat} {k : DigestWords8} {bs : List UInt8}
    (hr : e.byteResp? = some (ch, k, bs)) :
    L.lookupBytes ch k = some bs := by
  induction L with
  | nil => cases he
  | cons e0 rest ih =>
    simp only [OracleLog.lookupBytes, List.findSome?_cons]
    cases hr0 : e0.byteResp? with
    | none =>
      rcases List.mem_cons.mp he with heEq | htl
      · rw [heEq] at hr; rw [hr] at hr0; cases hr0
      · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                  fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl
    | some p =>
      rcases p with ⟨ch0, k0, bs0⟩
      by_cases hcond : (ch0 == ch && k0 == k) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq] at hr0
        exact hCons.1 e0 List.mem_cons_self e he ch k bs0 bs hr0 hr
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp he with heEq | htl
        · rw [heEq] at hr; rw [hr] at hr0
          injection hr0 with hp; simp only [Prod.mk.injEq] at hp
          obtain ⟨hchEq, hkEq, _⟩ := hp
          rw [hchEq, hkEq] at hcond
          simp at hcond
        · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                    fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl

private theorem lookupTag_lt (L : OracleLog) (ch : Nat) (k : DigestWords8) :
    L.lookupTag ch k < 2 ^ 56 := by
  induction L with
  | nil => unfold OracleLog.lookupTag; norm_num
  | cons e rest ih =>
    unfold OracleLog.lookupTag
    simp only [List.findSome?_cons]
    cases e with
    | readTag ch' k' t hlt =>
      simp only [OracleEvent.tagResp?]
      by_cases hcond : (ch' == ch && k' == k) = true
      · simp only [hcond, ↓reduceIte, Option.getD_some]; exact hlt
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; exact ih
    | _ => simp only [OracleEvent.tagResp?]; exact ih

private theorem lookupTag_of_mem {L : OracleLog} (hCons : L.ChannelConsistent)
    {e : OracleEvent} (he : e ∈ L) {ch : Nat} {k : DigestWords8} {t : Nat}
    (hr : e.tagResp? = some (ch, k, t)) :
    L.lookupTag ch k = t := by
  induction L with
  | nil => cases he
  | cons e0 rest ih =>
    unfold OracleLog.lookupTag
    simp only [List.findSome?_cons]
    cases hr0 : e0.tagResp? with
    | none =>
      rcases List.mem_cons.mp he with heEq | htl
      · rw [heEq] at hr; rw [hr] at hr0; cases hr0
      · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                  fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl
    | some p =>
      rcases p with ⟨ch0, k0, t0⟩
      by_cases hcond : (ch0 == ch && k0 == k) = true
      · simp only [hcond, ↓reduceIte, Option.getD_some]
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hchEq, hkEq⟩ := hcond
        rw [hchEq, hkEq] at hr0
        exact hCons.2 e0 List.mem_cons_self e he ch k t0 t hr0 hr
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp he with heEq | htl
        · rw [heEq] at hr; rw [hr] at hr0
          injection hr0 with hp; simp only [Prod.mk.injEq] at hp
          obtain ⟨hchEq, hkEq, _⟩ := hp
          rw [hchEq, hkEq] at hcond
          simp at hcond
        · exact ih ⟨fun a ha b hb => hCons.1 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb),
                    fun a ha b hb => hCons.2 a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩ htl

/-- Constructive finite `IxVMOracleStore` condensed directly from a `RawAuthOk` oracle log `L`. -/
def IxVMOracleStore.ofLog (L : OracleLog) (hAuth : L.RawAuthOk) : IxVMOracleStore where
  claim := L.lookupBytes 0
  trees := L.lookupBytes 1
  consts := L.lookupBytes 2
  tags := L.lookupTag 3
  blobs := L.lookupBytes 4
  roles := L.lookupBytes 6
  models := L.lookupBytes 7
  claimAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 0 k bs hr (Or.inl rfl)
  constAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 2 k bs hr (Or.inr (Or.inl rfl))
  blobAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 4 k bs hr (Or.inr (Or.inr (Or.inl rfl)))
  roleAuth := fun k bs h => by
    obtain ⟨e, hm, hr⟩ := lookupBytes_eq_some_inv h
    exact hAuth e hm 6 k bs hr (Or.inr (Or.inr (Or.inr rfl)))
  tagBound := fun k => lookupTag_lt L 3 k

/-- Agreement of an `OracleEvent` with an authenticated `IxVMOracleStore`. -/
def OracleEvent.MatchesStore (S : IxVMOracleStore) : OracleEvent → Prop
  | .readClaim k bs => S.claim k = some bs
  | .readAuthClaim k bs _ _ => S.claim k = some bs ∧ blake3PureWords8 bs = k
  | .readChannel ch k bs =>
    (ch = 0 → S.claim k = some bs) ∧
    (ch = 1 → S.trees k = some bs) ∧
    (ch = 2 → S.consts k = some bs) ∧
    (ch = 4 → S.blobs k = some bs) ∧
    (ch = 6 → S.roles k = some bs) ∧
    (ch = 7 → S.models k = some bs)
  | .readAuthChannel ch k bs _ _ =>
    blake3PureWords8 bs = k ∧
    (ch = 0 → S.claim k = some bs) ∧
    (ch = 1 → S.trees k = some bs) ∧
    (ch = 2 → S.consts k = some bs) ∧
    (ch = 4 → S.blobs k = some bs) ∧
    (ch = 6 → S.roles k = some bs) ∧
    (ch = 7 → S.models k = some bs)
  | .readTag ch k t _ => ch = 3 → S.tags k = t
  | .readStream _ _ _ _ => True
  | .blake3Hash inp out _ _ => out = (Blake3.Pure.digest inp).toList
  | .blake3HashWords inp out _ _ => out = blake3PureWords8 inp

/-- **Constructive Finite Store Condensation Theorem**: every channel-consistent, authentic
`OracleLog` condenses to an explicit finite `S : IxVMOracleStore` matching every event in `L`. -/
theorem OracleLog.exists_authStore {L : OracleLog}
    (hCons : L.ChannelConsistent) (hAuth : L.RawAuthOk) :
    ∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S := by
  refine ⟨IxVMOracleStore.ofLog L hAuth, fun e he => ?_⟩
  cases e with
  | readClaim k bs =>
    exact lookupBytes_of_mem hCons he (e := .readClaim k bs) rfl
  | readAuthClaim k bs hNat ha =>
    exact ⟨lookupBytes_of_mem hCons he (e := .readAuthClaim k bs hNat ha) rfl, ha⟩
  | readChannel ch k bs =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hch <;> subst hch <;>
      exact lookupBytes_of_mem hCons he (e := .readChannel _ k bs) rfl
  | readAuthChannel ch k bs hNat ha =>
    refine ⟨ha, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro hch <;> subst hch <;>
      exact lookupBytes_of_mem hCons he (e := .readAuthChannel _ k bs hNat ha) rfl
  | readTag ch k t hlt =>
    intro hch; subst hch
    exact lookupTag_of_mem hCons he (e := .readTag 3 k t hlt) rfl
  | readStream _ _ _ _ => trivial
  | blake3Hash _ _ _ hout => exact hout
  | blake3HashWords _ _ _ hout => exact hout

/-! #### 8.2.1 Deriving consistency on authenticated channels modulo a run-relative BLAKE3 collision -/

/-- The content-addressed (BLAKE3-authenticated) `IxVM` byte channels: claim `0`, consts `2`,
blobs `4`, roles `6`. -/
def isAuthChannel (ch : Nat) : Prop := ch = 0 ∨ ch = 2 ∨ ch = 4 ∨ ch = 6

/-- Byte payload observed (returned on a byte channel or hashed by a BLAKE3 oracle call) by `ev`. -/
def OracleEvent.observedBytes? : OracleEvent → Option (List UInt8)
  | .readClaim _ bs => some bs
  | .readAuthClaim _ bs _ _ => some bs
  | .readChannel _ _ bs => some bs
  | .readAuthChannel _ _ bs _ _ => some bs
  | .blake3Hash inp _ _ _ => some inp
  | .blake3HashWords inp _ _ _ => some inp
  | .readTag _ _ _ _ | .readStream _ _ _ _ => none

theorem OracleEvent.observedBytes?_of_byteResp? {e : OracleEvent} {ch : Nat}
    {k : DigestWords8} {bs : List UInt8} (h : e.byteResp? = some (ch, k, bs)) :
    e.observedBytes? = some bs := by
  cases e with
  | readClaim _ _ | readAuthClaim _ _ _ _ | readChannel _ _ _ | readAuthChannel _ _ _ _ =>
    simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
  | readTag _ _ _ _ | readStream _ _ _ _ | blake3Hash _ _ _ _ | blake3HashWords _ _ _ _ =>
    cases h

/-- A run-relative BLAKE3-256 collision witnessed directly by two events recorded in `L`:
two distinct byte strings `bs1 ≠ bs2` actually observed during the execution producing `L` with
equal `blake3PureWords8` digests. Unlike a global existential over all `List UInt8` (which holds
vacuously by pigeonhole), this predicate is strictly scoped to the finite log `L`. -/
def OracleLog.HasBlake3Collision8 (L : OracleLog) : Prop :=
  ∃ e1 ∈ L, ∃ e2 ∈ L, ∃ bs1 bs2 : List UInt8,
    e1.observedBytes? = some bs1 ∧ e2.observedBytes? = some bs2 ∧
    bs1 ≠ bs2 ∧ blake3PureWords8 bs1 = blake3PureWords8 bs2

theorem OracleLog.not_hasBlake3Collision8_nil : ¬ OracleLog.HasBlake3Collision8 [] := by
  intro h
  obtain ⟨_, h1, _⟩ := h
  cases h1

theorem OracleLog.not_hasBlake3Collision8_singleton (e : OracleEvent) :
    ¬ OracleLog.HasBlake3Collision8 [e] := by
  intro h
  obtain ⟨e1, h1, e2, h2, bs1, bs2, ho1, ho2, hne, _⟩ := h
  simp only [List.mem_singleton] at h1 h2
  subst h1; subst h2
  rw [ho1, Option.some.injEq] at ho2
  exact hne ho2

/-- Byte-response consistency of a log restricted to channels satisfying `P`. -/
def OracleLog.ByteConsistentOn (L : OracleLog) (P : Nat → Prop) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k bs1 bs2, P ch →
    e1.byteResp? = some (ch, k, bs1) → e2.byteResp? = some (ch, k, bs2) → bs1 = bs2

/-- Tag-response consistency of a log. -/
def OracleLog.TagConsistent (L : OracleLog) : Prop :=
  ∀ e1 ∈ L, ∀ e2 ∈ L, ∀ ch k t1 t2,
    e1.tagResp? = some (ch, k, t1) → e2.tagResp? = some (ch, k, t2) → t1 = t2

/-- Per-event authenticity: every byte response on an authenticated channel carries
`blake3PureWords8 bs = k`. Holds for every `readAuthClaim` / `readAuthChannel` event and for
every non-byte event; fails only for raw reads on channels `0, 2, 4, 6` with a mismatching key. -/
def OracleEvent.AuthOk (ev : OracleEvent) : Prop :=
  ∀ ch k bs, ev.byteResp? = some (ch, k, bs) → isAuthChannel ch → blake3PureWords8 bs = k

theorem OracleEvent.authOk_readAuthClaim {k : DigestWords8} {bs : List UInt8}
    (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = k) :
    (OracleEvent.readAuthClaim k bs hNat hAuth).AuthOk := by
  intro ch k' bs' hr _
  simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl, rfl⟩ := hr
  exact hAuth

theorem OracleEvent.authOk_readAuthChannel {ch : Nat} {k : DigestWords8} {bs : List UInt8}
    (hNat : Blake3.Pure.NativeInput bs) (hAuth : blake3PureWords8 bs = k) :
    (OracleEvent.readAuthChannel ch k bs hNat hAuth).AuthOk := by
  intro ch' k' bs' hr _
  simp only [OracleEvent.byteResp?, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨_, rfl, rfl⟩ := hr
  exact hAuth

theorem OracleLog.rawAuthOk_of_forall_authOk {L : OracleLog}
    (h : ∀ e ∈ L, e.AuthOk) : L.RawAuthOk :=
  fun e he ch k bs hr hch => h e he ch k bs hr hch

/-- **Consistency on authenticated channels, modulo a run-relative BLAKE3 collision**: any
authentic log `L` is byte-consistent on channels `0, 2, 4, 6`, or `L` itself witnesses two
distinct observed byte payloads with equal `blake3PureWords8` digests. -/
theorem OracleLog.authConsistent_or_collision {L : OracleLog} (hAuth : L.RawAuthOk) :
    L.ByteConsistentOn isAuthChannel ∨ L.HasBlake3Collision8 := by
  by_cases hcol : L.HasBlake3Collision8
  · exact Or.inr hcol
  · refine Or.inl fun e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2 => ?_
    by_contra hne
    exact hcol ⟨e1, h1, e2, h2, bs1, bs2,
      OracleEvent.observedBytes?_of_byteResp? hr1,
      OracleEvent.observedBytes?_of_byteResp? hr2,
      hne,
      (hAuth e1 h1 ch k bs1 hr1 hch).trans (hAuth e2 h2 ch k bs2 hr2 hch).symm⟩

theorem OracleLog.channelConsistent_of_parts {L : OracleLog}
    (hA : L.ByteConsistentOn isAuthChannel)
    (hN : L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch))
    (hT : L.TagConsistent) : L.ChannelConsistent := by
  refine ⟨fun e1 h1 e2 h2 ch k bs1 bs2 hr1 hr2 => ?_, hT⟩
  by_cases hch : isAuthChannel ch
  · exact hA e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2
  · exact hN e1 h1 e2 h2 ch k bs1 bs2 hch hr1 hr2

/-- **Store condensation, modulo a run-relative BLAKE3 collision**: an authentic log `L` that is
consistent on the non-authenticated byte channels and on tags condenses to a finite
`IxVMOracleStore` matching every event, unless `L` itself witnesses a BLAKE3-256 collision. -/
theorem OracleLog.exists_authStore_or_collision {L : OracleLog}
    (hAuth : L.RawAuthOk)
    (hN : L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch))
    (hT : L.TagConsistent) :
    (∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S) ∨ L.HasBlake3Collision8 := by
  rcases OracleLog.authConsistent_or_collision hAuth with hA | hcol
  · exact Or.inl (OracleLog.exists_authStore (OracleLog.channelConsistent_of_parts hA hN hT) hAuth)
  · exact Or.inr hcol

/-! ### 8.3 Per-Op Lowered Soundness for All 10 IxVM / BLAKE3 Intrinsics -/

/-- Certified soundness of `ixvm.io.read_auth_claim` (zero-copy `Bytes::Stream` return):
extracts a finite `bs : List UInt8` represented by `r` (`ByteStreamRel h' bs r`) AND, under
`U32.Compatible F` + `NativeInput bs`, proves **`blake3PureWords8 bs = key`**! -/
theorem evalExpr_ixvm_readAuthClaim_stream_sound {world : World F}
    (hc : Aiur.Library.U32.Compatible F)
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat}
    {wVars : List String} (hlenW : wVars.length = 8)
    {key : DigestWords8} (hKeyLt : key.allLt32)
    (hFindW : ∀ j (hj : j < 8),
      locals.find? (·.1 == wVars[j]'(hlenW ▸ hj)) =
        some (wVars[j]'(hlenW ▸ hj), .field ((key.toList[j]'(by simp [DigestWords8.toList]; exact hj) : Nat) : F)))
    (hNeAuth : ∀ v ∈ wVars, v ≠ "_auth_dig" ∧ v ≠ "_auth_s")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr
        (callE "IxVMIO::read_claim" (wVars.map vE))
        (wVars.map vE) (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      (Blake3.Pure.NativeInput bs → blake3PureWords8 bs = key) := by
  have hRaw : ∀ vS h1,
      EvalExpr world [] locals (qualifyExprF F (callE "IxVMIO::read_claim" (wVars.map vE))) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
    intro vS h1 evC
    have hqC : qualifyName "IxVMIO::read_claim" = "IxVMIO::read_claim" := rfl
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqC] at evC
    obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evC
    have hvlen : vals.length = 8 := by
      have := evalArgs_length eva
      simp [hlenW] at this; exact this
    have hextA : Heap.Extends h hm := by
      obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva
      exact evAN.heap_extends
    rcases vals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hvlen
    obtain ⟨hextR, bs, hStream, _⟩ := ixvmIo_read_claim_sound hix hcal
    exact ⟨hextA.trans hextR, bs, hStream⟩
  obtain ⟨ext, bs, hStream, hValid, hWords⟩ := evalExpr_authStream_zeroCopy_sound hb3 hRaw ev
  refine ⟨ext, bs, hStream, hValid, fun hNat => ?_⟩
  refine packDigest_eq_expected_implies_blake3PureWords8 hc hNat hKeyLt fun j hj => ?_
  have hjMap : j < (wVars.map vE).length := by simp [hlenW, hj]
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hjMap
  simp only [List.getElem_map, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at hev
  obtain ⟨hfind, _⟩ := evalExpr_var_inv hev
  have hne := hNeAuth (wVars[j]'(hlenW ▸ hj)) (List.getElem_mem _)
  have hb1 : ("_auth_dig" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.1]
  have hb2 : ("_auth_s" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.2]
  simp only [List.find?_cons, hb1, hb2] at hfind
  rw [hFindW j hj] at hfind
  injection hfind with hp; injection hp with _ hveq
  exact (Value.field.inj hveq).symm

/-- Certified soundness of `ixvm.io.read_auth_channel` (zero-copy `Bytes::Stream` return):
extracts a finite `bs : List UInt8` represented by `r` (`ByteStreamRel h' bs r`) AND, under
`U32.Compatible F` + `NativeInput bs`, proves **`blake3PureWords8 bs = key`**! -/
theorem evalExpr_ixvm_readAuthChannel_stream_sound {world : World F}
    (hc : Aiur.Library.U32.Compatible F)
    (hb3 : Blake3Contracts world) (hix : IxVMIOWorld world)
    {locals : Environment F Nat}
    {chE : Expr} {wVars : List String} (hlenW : wVars.length = 8)
    {key : DigestWords8} (hKeyLt : key.allLt32)
    (hFindW : ∀ j (hj : j < 8),
      locals.find? (·.1 == wVars[j]'(hlenW ▸ hj)) =
        some (wVars[j]'(hlenW ▸ hj), .field ((key.toList[j]'(by simp [DigestWords8.toList]; exact hj) : Nat) : F)))
    (hNeAuth : ∀ v ∈ wVars, v ≠ "_auth_dig" ∧ v ≠ "_auth_s")
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (authStreamExpr
        (callE "IxVMIO::read_info_words" (chE :: wVars.map vE))
        (wVars.map vE) (vE "_auth_s"))) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8,
      ByteStreamRel h' bs r ∧
      isValidByteList (bs.map UInt8.toNat) ∧
      (Blake3.Pure.NativeInput bs → blake3PureWords8 bs = key) := by
  have hRaw : ∀ vS h1,
      EvalExpr world [] locals
        (qualifyExprF F (callE "IxVMIO::read_info_words" (chE :: wVars.map vE))) h vS h1 →
      Heap.Extends h h1 ∧ ∃ bs : List UInt8, ByteStreamRel h1 bs vS := by
    intro vS h1 evC
    have hqC : qualifyName "IxVMIO::read_info_words" = "IxVMIO::read_info_words" := rfl
    simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hqC] at evC
    obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv evC
    have hvlen : vals.length = 9 := by
      have := evalArgs_length eva
      simp [hlenW] at this; exact this
    have hextA : Heap.Extends h hm := by
      obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva
      exact evAN.heap_extends
    rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp at hvlen
    obtain ⟨hextR, bs, hStream, _⟩ := WitnessIO.ixvmIo_read_info_words_sound hix hcal
    exact ⟨hextA.trans hextR, bs, hStream⟩
  obtain ⟨ext, bs, hStream, hValid, hWords⟩ := evalExpr_authStream_zeroCopy_sound hb3 hRaw ev
  refine ⟨ext, bs, hStream, hValid, fun hNat => ?_⟩
  refine packDigest_eq_expected_implies_blake3PureWords8 hc hNat hKeyLt fun j hj => ?_
  have hjMap : j < (wVars.map vE).length := by simp [hlenW, hj]
  obtain ⟨hm1, hm2, hlt, hev⟩ := hWords j hjMap
  simp only [List.getElem_map, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map] at hev
  obtain ⟨hfind, _⟩ := evalExpr_var_inv hev
  have hne := hNeAuth (wVars[j]'(hlenW ▸ hj)) (List.getElem_mem _)
  have hb1 : ("_auth_dig" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.1]
  have hb2 : ("_auth_s" == wVars[j]'(hlenW ▸ hj)) = false := by
    simp [beq_eq_false_iff_ne, Ne.symm hne.2]
  simp only [List.find?_cons, hb1, hb2] at hfind
  rw [hFindW j hj] at hfind
  injection hfind with hp; injection hp with _ hveq
  exact (Value.field.inj hveq).symm

/-- Certified soundness of `blake3.hash_words` on `Bytes::Stream` returning `[Field; 8]`:
returns the exact field-cast of `blake3PureWords8 bs` under `NativeInput bs`. -/
theorem evalExpr_blake3_hashWords_stream_sound {world : World F}
    (hb3 : Blake3Contracts world)
    {locals : Environment F Nat} {bsVar : String}
    {bytes : List UInt8} {vBs r : SourceValue F} {h h' : Heap F}
    (hFind : locals.find? (·.1 == bsVar) = some (bsVar, vBs))
    (hStream : ByteStreamRel h bytes vBs)
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "Blake3::pack_digest" [callE "Blake3::hash" [vE bsVar]])) h r h') :
    Heap.Extends h h' ∧
    r = .tuple ((Aiur.Library.Blake3.packDigest F (Aiur.Library.Blake3.hashModel bytes)).toList.map .field) ∧
    (Blake3.Pure.NativeInput bytes →
      r = .tuple (((blake3PureWords8 bytes).toList.map (Nat.cast : Nat → F)).map .field)) := by
  have hqP : qualifyName "Blake3::pack_digest" = "Blake3::pack_digest" := rfl
  have hqH : qualifyName "Blake3::hash" = "Blake3::hash" := rfl
  simp only [callE, vE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hqP, hqH] at ev
  obtain ⟨vCv, h1, evHash, hcalP⟩ := evalExpr_call1_inv ev
  obtain ⟨vArg, h0, evVar, hcalH⟩ := evalExpr_call1_inv evHash
  obtain ⟨hl, rfl⟩ := evalExpr_var_inv evVar
  rw [hFind] at hl; injection hl with hp; injection hp with _ hEq; subst hEq
  obtain ⟨ext1, rfl⟩ := hb3.hash hStream hcalH
  obtain ⟨rfl, rfl⟩ := hb3.pack_digest hcalP
  exact ⟨ext1, rfl, fun hNat => by rw [packDigest_eq_blake3PureWords8 hNat]⟩

/-- Certified soundness of `ixvm.io.read_claim` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readClaim_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 8)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (qualifyExprF F (callE "IxVMIO::read_claim" argEs)) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_claim" = "IxVMIO::read_claim" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 8 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨hextR, bs, hStream, hVal⟩ := ixvmIo_read_claim_sound hix hcal
  exact ⟨hextA.trans hextR, bs, hStream, hVal⟩

/-- Certified soundness of `ixvm.io.read_channel_words` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readChannelWords_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 9)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_info_words" argEs)) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_info_words" = "IxVMIO::read_info_words" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 9 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨hextR, bs, hStream, hVal⟩ := WitnessIO.ixvmIo_read_info_words_sound hix hcal
  exact ⟨hextA.trans hextR, bs, hStream, hVal⟩

/-- Certified soundness of `ixvm.io.read_tag_words` (returning a canonical `< 2^56` field tag). -/
theorem evalExpr_ixvm_readTagWords_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {argEs : List Expr} (hlen : argEs.length = 9)
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_tag_words" argEs)) h r h') :
    Heap.Extends h h' ∧ ∃ n : Nat, n < 2 ^ 56 ∧ r = .field (n : F) := by
  have hq : qualifyName "IxVMIO::read_tag_words" = "IxVMIO::read_tag_words" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, hq] at ev
  obtain ⟨vals, hm, eva, hcal⟩ := evalExpr_call_inv ev
  have hvlen : vals.length = 9 := by
    have := evalArgs_length eva; simp [hlen] at this; exact this
  have hextA : Heap.Extends h hm := by
    obtain ⟨dA, evAN⟩ := Backward.EvalArgsN.ofEvalArgs eva; exact evAN.heap_extends
  rcases vals with _ | ⟨vc, _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ | ⟨v7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hvlen
  obtain ⟨heqH, n, hlt, hr⟩ := WitnessIO.ixvmIo_read_tag_words_sound hix hcal
  subst heqH
  exact ⟨hextA, n, hlt, hr⟩

/-- Certified soundness of `ixvm.io.read_stream` (raw `Bytes::Stream` form). -/
theorem evalExpr_ixvm_readStream_stream_sound {world : World F}
    (hix : IxVMIOWorld world)
    {locals : Environment F Nat} {eCh eIdx eLen : Expr}
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (qualifyExprF F (callE "IxVMIO::read_stream" [eCh, eIdx, eLen])) h r h') :
    Heap.Extends h h' ∧
    ∃ bs : List UInt8, ByteStreamRel h' bs r ∧ isValidByteList (bs.map UInt8.toNat) := by
  have hq : qualifyName "IxVMIO::read_stream" = "IxVMIO::read_stream" := rfl
  simp only [callE, qualifyExprF, qualifyExpr, Aiur.Generic.Expr.map, List.map, hq] at ev
  obtain ⟨v0, v1, v2, h1, h2, h3, e0, e1, e2, hcal⟩ := evalExpr_call3_inv ev
  have ext1 : Heap.Extends h h1 := (Backward.EvalExprN.ofEvalExpr e0).choose_spec.heap_extends
  have ext2 : Heap.Extends h1 h2 := (Backward.EvalExprN.ofEvalExpr e1).choose_spec.heap_extends
  have ext3 : Heap.Extends h2 h3 := (Backward.EvalExprN.ofEvalExpr e2).choose_spec.heap_extends
  obtain ⟨extR, bs, hStream, hVal⟩ := ixvmIo_read_stream_sound hix hcal
  exact ⟨ext1.trans (ext2.trans (ext3.trans extR)), bs, hStream, hVal⟩

/-! ### 8.4 Relational `OracleBackwardSim` (`EvalOracleFn` → Existential `S : IxVMOracleStore`) -/

/-- Oracle-step relation assigning an authenticated `OracleEvent` to each oracle-function call
`(nm, args, h, r, h')` executed in the lowered world. -/
abbrev OracleStepRel (F : Type) :=
  String → List (SourceValue F) → Heap F → SourceValue F → Heap F → OracleEvent → Prop

mutual

/-- Relational oracle-instrumented expression evaluation in `wOrig`: mirrors `EvalExpr wOrig`
step-for-step while delegating oracle-intrinsic calls (`nm ∈ oracleNames`) to `step` and
accumulating the exact chronological `OracleLog` of every oracle/BLAKE3 observation! -/
inductive EvalOracleExpr (wOrig : World F) (step : OracleStepRel F) :
    Aiur.Generic.SourceSemantics.Types → Environment F Nat → Aiur.Generic.Expr F →
    Heap F → SourceValue F → Heap F → OracleLog → Prop where
  | literal {ts loc c h} :
      EvalOracleExpr wOrig step ts loc (.literal c) h (.field c) h []
  | var {ts loc x v h} :
      loc.find? (·.1 == x) = some (x, v) →
      EvalOracleExpr wOrig step ts loc (.var x) h v h []
  | global {ts loc nm type pat body v h h' L} :
      wOrig.constant nm (type.subst ts) = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      EvalOracleExpr wOrig step [] [] body h v h' L →
      EvalOracleExpr wOrig step ts loc (.global nm (some type)) h v h' L
  | tuple {ts loc xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.tuple xs) h (.tuple vs) h' L
  | array {ts loc xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.array xs) h (.tuple vs) h' L
  | «repeat» {ts loc x n v h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      EvalOracleExpr wOrig step ts loc (.repeat x n) h (.tuple (List.replicate n v)) h' L
  | index {ts loc x i v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      projectValue v i = .ok w →
      EvalOracleExpr wOrig step ts loc (.index x i) h w h' L
  | slice {ts loc x a b v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      sliceValue v a b = .ok w →
      EvalOracleExpr wOrig step ts loc (.slice x a b) h w h' L
  | builtin {ts loc op xs vs r h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      Aiur.Generic.Builtin.rec (motive := fun _ => Prop)
        (fun t => (Aiur.Generic.Builtin.ascribe t).apply vs = .ok r)
        (fun l => (Aiur.Generic.Builtin.debug l).apply vs = .ok r)
        (fun a => (Aiur.Generic.Builtin.assertEq a).apply vs = .ok r)
        (Aiur.Generic.Builtin.ptrEqEval h' vs r)
        op →
      EvalOracleExpr wOrig step ts loc (.builtin op xs) h r h' L
  | update {ts loc paths xs vs r h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      Aiur.Generic.Update.value ts paths vs = .ok r →
      EvalOracleExpr wOrig step ts loc (.update paths xs) h r h' L
  | record {ts loc head xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.record head xs) h
        (.construct (constructorName ts head.type) Aiur.Generic.structConstructor
          (head.order vs (.tuple []))) h' L
  | member {ts loc x f v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      Aiur.Generic.SourceSemantics.memberValue ts f v = .ok w →
      EvalOracleExpr wOrig step ts loc (.member x f) h w h' L
  | construct {ts loc ty targs ctor xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.construct ty targs ctor xs) h
        (.construct (instanceName ts ty targs) ctor vs) h' L
  | constructAs {ts loc params t ctor xs vs h h' L} :
      EvalOracleArgs wOrig step ts loc xs h vs h' L →
      EvalOracleExpr wOrig step ts loc (.constructAs params t ctor xs) h
        (.construct (constructorName ts t) ctor vs) h' L
  | project {ts loc x i v w h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      projectValue v i = .ok w →
      EvalOracleExpr wOrig step ts loc (.project x i) h w h' L
  | letValue {ts loc pat x b v binds r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h v h1 L1 →
      wOrig.matchPattern ts h1 pat v = .ok (some binds) →
      EvalOracleExpr wOrig step ts (binds ++ loc) b h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.letValue pat x b) h r h2 (L1 ++ L2)
  | store {ts loc x v h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      EvalOracleExpr wOrig step ts loc (.store x) h (.ptr v.type h'.length) (h' ++ [v]) L
  | load {ts loc x p v h h' L} :
      EvalOracleExpr wOrig step ts loc x h p h' L →
      loadValue h' p = .ok v →
      EvalOracleExpr wOrig step ts loc (.load x) h v h' L
  | hint {ts loc ty x ch v c h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      wOrig.typed (ty.subst ts).toCore c = true →
      EvalOracleExpr wOrig step ts loc (.hint ty x ch) h c.toValue h' L
  | neg {ts loc x v r h h' L} :
      EvalOracleExpr wOrig step ts loc x h v h' L →
      evalNeg v = .ok r →
      EvalOracleExpr wOrig step ts loc (.neg x) h r h' L
  | binary {ts loc op x y vx vy r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h vx h1 L1 →
      EvalOracleExpr wOrig step ts loc y h1 vy h2 L2 →
      evalBinOp op vx vy = .ok r →
      EvalOracleExpr wOrig step ts loc (.binary op x y) h r h2 (L1 ++ L2)
  | call {ts loc nm targs xs vs r h h1 h2 L1 L2} :
      EvalOracleArgs wOrig step ts loc xs h vs h1 L1 →
      EvalOracleFn wOrig step (instanceName ts nm targs) vs h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.call nm targs xs) h r h2 (L1 ++ L2)
  | matchValue {ts loc s arms v binds body r h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc s h v h1 L1 →
      SourceSemantics.selectArm wOrig ts h1 v arms = .ok (some (binds, body)) →
      EvalOracleExpr wOrig step ts (binds ++ loc) body h1 r h2 L2 →
      EvalOracleExpr wOrig step ts loc (.matchValue s arms) h r h2 (L1 ++ L2)

inductive EvalOracleArgs (wOrig : World F) (step : OracleStepRel F) :
    Aiur.Generic.SourceSemantics.Types → Environment F Nat → List (Aiur.Generic.Expr F) →
    Heap F → List (SourceValue F) → Heap F → OracleLog → Prop where
  | nil {ts loc h} :
      EvalOracleArgs wOrig step ts loc [] h [] h []
  | cons {ts loc x xs v vs h h1 h2 L1 L2} :
      EvalOracleExpr wOrig step ts loc x h v h1 L1 →
      EvalOracleArgs wOrig step ts loc xs h1 vs h2 L2 →
      EvalOracleArgs wOrig step ts loc (x :: xs) h (v :: vs) h2 (L1 ++ L2)

inductive EvalOracleFn (wOrig : World F) (step : OracleStepRel F) :
    String → List (SourceValue F) → Heap F → SourceValue F → Heap F → OracleLog → Prop where
  | oracle {nm args h r h' ev} :
      step nm args h r h' ev →
      EvalOracleFn wOrig step nm args h r h' [ev]
  | intro {nm args ts loc body h r h' L} :
      wOrig.prepare nm args = .ok (ts, loc, body) →
      EvalOracleExpr wOrig step ts loc body h r h' L →
      EvalOracleFn wOrig step nm args h r h' L

end

/-- Structural specification linking a lowered world `wMid` (containing `IxVMIO::*`, `Blake3::*`,
and any synthesized adapters) back to a clean reference world `wOrig` plus an oracle-event
handler `step : OracleStepRel F` on `oracleFns` (the bound `ixvm.io.*` / `blake3.*` functions). -/
structure OracleWorldSpec (wMid wOrig : World F) (oracleFns : List String)
    (step : OracleStepRel F) : Prop where
  aux : SameAuxWorld wMid wOrig
  plainMid : ∀ nm args ts loc body,
    nm ∉ oracleFns →
    wMid.prepare nm args = .ok (ts, loc, body) →
    isPlainExpr body = true
  plainConst : ∀ nm ty pat body,
    wMid.constant nm ty = .ok pat →
    Aiur.Generic.Consts.toExpr pat = .ok body →
    isPlainExpr body = true
  nonOracleAgree : ∀ nm args res,
    nm ∉ oracleFns →
    wMid.prepare nm args = .ok res →
    wOrig.prepare nm args = .ok res
  oracleSound : ∀ nm ∈ oracleFns, ∀ args h r h',
    EvalFn wMid nm args h r h' →
    ∃ ev : OracleEvent, step nm args h r h' ev

omit [Field F] in
private theorem selectArm_plain {w : World F} {ts : Aiur.Generic.SourceSemantics.Types}
    {h : Heap F} {v : SourceValue F} :
    ∀ {arms : List (Aiur.Generic.Pattern F × Aiur.Generic.Expr F)}
      {bs : Environment F Nat} {body : Aiur.Generic.Expr F},
      isPlainArms arms = true →
      SourceSemantics.selectArm w ts h v arms = .ok (some (bs, body)) →
      isPlainExpr body = true
  | [], _, _, _, hs => by simp [SourceSemantics.selectArm] at hs
  | (pat, b) :: rest, bs, body, hp, hs => by
    simp only [isPlainArms, Bool.and_eq_true] at hp
    simp only [SourceSemantics.selectArm, bind, Except.bind] at hs
    cases hm : w.matchPattern ts h pat v with
    | error _ => rw [hm] at hs; cases hs
    | ok o =>
      rw [hm] at hs
      cases o with
      | some binds =>
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨_, rfl⟩ := hs
        exact hp.1
      | none => exact selectArm_plain hp.2 hs

mutual

private theorem evalExprN_oracle_sim {wMid wOrig : World F} {step : OracleStepRel F} {d : Nat}
    (haux : SameAuxWorld wMid wOrig)
    (hconst : ∀ nm ty pat body,
      wMid.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      isPlainExpr body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h',
      Backward.EvalFnN wMid d' nm args h r h' →
      ∃ L, EvalOracleFn wOrig step nm args h r h' L) :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F},
      isPlainExpr e = true →
      Backward.EvalExprN wMid d ts loc e h r h' →
      ∃ L, EvalOracleExpr wOrig step ts loc e h r h' L
  | _, _, _, _, _, _, _, .literal => ⟨[], .literal⟩
  | _, _, _, _, _, _, _, .var hl => ⟨[], .var hl⟩
  | _, _, _, _, _, _, _, .global hl hi v => by
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall (hconst _ _ _ _ hl hi) v
    exact ⟨L, .global (by rw [← haux.constant_eq]; exact hl) hi hL⟩
  | _, _, _, _, _, _, hp, .tuple xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .tuple hL⟩
  | _, _, _, _, _, _, hp, .array xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .array hL⟩
  | _, _, _, _, _, _, hp, .repeat v => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .«repeat» hL⟩
  | _, _, _, _, _, _, hp, .index v hi => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .index hL hi⟩
  | _, _, _, _, _, _, hp, .slice v hs => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .slice hL hs⟩
  | _, _, _, _, _, _, hp, .builtin xs ha => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .builtin hL ha⟩
  | _, _, _, _, _, _, hp, .update xs ha => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .update hL ha⟩
  | _, _, _, _, _, _, hp, .record xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .record hL⟩
  | _, _, _, _, _, _, hp, .member v hm => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .member hL hm⟩
  | _, _, _, _, _, _, hp, .construct xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .construct hL⟩
  | _, _, _, _, _, _, hp, .constructAs xs => by
    obtain ⟨L, hL⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    exact ⟨L, .constructAs hL⟩
  | _, _, _, _, _, _, hp, .project v hi => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .project hL hi⟩
  | _, _, _, _, _, _, hp, .letValue v hm b => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 v
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall hp.2 b
    exact ⟨L1 ++ L2, .letValue hL1 (by rw [← haux.matchPattern_eq]; exact hm) hL2⟩
  | _, _, _, _, _, _, hp, .store v => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .store hL⟩
  | _, _, _, _, _, _, hp, .load v hl => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .load hL hl⟩
  | _, _, _, _, _, _, hp, .hint k ht => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp k
    exact ⟨L, .hint hL (by rw [← haux.typed_eq]; exact ht)⟩
  | _, _, _, _, _, _, hp, .neg v hop => by
    simp only [isPlainExpr] at hp
    obtain ⟨L, hL⟩ := evalExprN_oracle_sim haux hconst hcall hp v
    exact ⟨L, .neg hL hop⟩
  | _, _, _, _, _, _, hp, .binary l r hop => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 l
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall hp.2 r
    exact ⟨L1 ++ L2, .binary hL1 hL2 hop⟩
  | _, _, _, _, _, _, hp, .call hlt xs cal => by
    obtain ⟨L1, hL1⟩ := evalArgsN_oracle_sim haux hconst hcall hp xs
    obtain ⟨L2, hL2⟩ := hcall _ hlt _ _ _ _ _ cal
    exact ⟨L1 ++ L2, .call hL1 hL2⟩
  | _, _, _, _, _, _, hp, .matchValue v hs b => by
    simp only [isPlainExpr, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 v
    obtain ⟨L2, hL2⟩ := evalExprN_oracle_sim haux hconst hcall (selectArm_plain hp.2 hs) b
    exact ⟨L1 ++ L2, .matchValue hL1 (by rw [← haux.selectArm_eq]; exact hs) hL2⟩
  | _, _, _, _, _, _, hp, .block _ => by simp [isPlainExpr] at hp
  | _, _, _, _, _, _, hp, .blockExit _ => by simp [isPlainExpr] at hp

private theorem evalArgsN_oracle_sim {wMid wOrig : World F} {step : OracleStepRel F} {d : Nat}
    (haux : SameAuxWorld wMid wOrig)
    (hconst : ∀ nm ty pat body,
      wMid.constant nm ty = .ok pat →
      Aiur.Generic.Consts.toExpr pat = .ok body →
      isPlainExpr body = true)
    (hcall : ∀ d' < d, ∀ nm args h r h',
      Backward.EvalFnN wMid d' nm args h r h' →
      ∃ L, EvalOracleFn wOrig step nm args h r h' L) :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)},
      isPlainList es = true →
      Backward.EvalArgsN wMid d ts loc es h vs h' →
      ∃ L, EvalOracleArgs wOrig step ts loc es h vs h' L
  | _, _, _, _, _, _, _, .nil => ⟨[], .nil⟩
  | _, _, _, _, _, _, hp, .cons hd tl => by
    simp only [isPlainList, Bool.and_eq_true] at hp
    obtain ⟨L1, hL1⟩ := evalExprN_oracle_sim haux hconst hcall hp.1 hd
    obtain ⟨L2, hL2⟩ := evalArgsN_oracle_sim haux hconst hcall hp.2 tl
    exact ⟨L1 ++ L2, .cons hL1 hL2⟩

end

/-- **Relational `OracleBackwardSim` (Core Trace Extraction Theorem)**:
any accepted `EvalFn` derivation in the lowered world `wMid` (containing `IxVMIO::*` + `Blake3::*`
+ adapters) simulates backward into an `EvalOracleFn` derivation in `wOrig` producing an exact
finite chronological `L : OracleLog` recording every oracle/BLAKE3 observation made during
execution! -/
theorem oracleBackwardSim_core {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalFn wMid nm args h r h') :
    ∃ L : OracleLog, EvalOracleFn wOrig step nm args h r h' L := by
  obtain ⟨d, evN⟩ := Backward.EvalFnN.ofEvalFn ev
  revert nm args h h' r ev evN
  induction d using Nat.strongRecOn with
  | _ d ih =>
    intro nm args h h' r ev evN
    by_cases hor : nm ∈ oracleFns
    · obtain ⟨oEv, hoEv⟩ := hSpec.oracleSound nm hor args h r h' ev
      exact ⟨[oEv], .oracle hoEv⟩
    · have hcall : ∀ d' < d, ∀ nm' args' h1 r1 h2,
          Backward.EvalFnN wMid d' nm' args' h1 r1 h2 →
          ∃ L, EvalOracleFn wOrig step nm' args' h1 r1 h2 L :=
        fun d' hlt nm' args' h1 r1 h2 e => ih d' hlt e.toEvalFn e
      cases evN with
      | intro prep body =>
        have hpl := hSpec.plainMid nm args _ _ _ hor prep
        obtain ⟨L, hL⟩ := evalExprN_oracle_sim hSpec.aux hSpec.plainConst hcall hpl body
        exact ⟨L, .intro (hSpec.nonOracleAgree nm args _ hor prep) hL⟩
      | returned prep body =>
        have hpl := hSpec.plainMid nm args _ _ _ hor prep
        exact False.elim (Gadgets.no_evalExit_of_plain hpl body.toEvalExit)

/-- **Relational `OracleBackwardSim` with Existential Finite `IxVMOracleStore`**:
combines `oracleBackwardSim_core` with `OracleLog.exists_authStore` so every accepted `EvalFn`
derivation (whose recorded oracle log is channel-consistent and hash-authentic on channels
`0, 2, 4, 6`) yields BOTH an exact `EvalOracleFn` trace `L` AND an explicit finite
`S : IxVMOracleStore` agreeing with every event in `L` and carrying real `blake3PureWords8`
authenticity invariants! -/
theorem oracleBackwardSim_exists_store {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hLogOk : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ChannelConsistent ∧ L.RawAuthOk)
    (ev : EvalFn wMid nm args h r h') :
    ∃ (S : IxVMOracleStore) (L : OracleLog),
      EvalOracleFn wOrig step nm args h r h' L ∧
      ∀ e ∈ L, e.MatchesStore S := by
  obtain ⟨L, hEval⟩ := oracleBackwardSim_core hSpec ev
  obtain ⟨hCons, hAuth⟩ := hLogOk L hEval
  obtain ⟨S, hMatch⟩ := OracleLog.exists_authStore hCons hAuth
  exact ⟨S, L, hEval, hMatch⟩

/-- **Pruned Relational `OracleBackwardSim` with Existential Finite `IxVMOracleStore`**:
composes `pruneUnreachable_backward` (from `wPruned` to `wMid`) directly with
`oracleBackwardSim_exists_store`! -/
theorem oracleBackwardSim_pruned_exists_store {wPruned wMid wOrig : World F}
    {fnsPruned fnsMid : List Fn} {roots : List String}
    (hPrunedEq : fnsPruned = pruneUnreachable roots fnsMid)
    (hauxPM : SameAuxWorld wPruned wMid)
    (hPrunedHas : WorldHasFns wPruned fnsPruned)
    (hMidProv : WorldProvidesFns wMid fnsMid)
    (hExtPM : ∀ nm args res,
      (∀ f ∈ fnsPruned, qualified f.name ≠ nm) →
      wPruned.prepare nm args = .ok res → wMid.prepare nm args = .ok res)
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hLogOk : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ChannelConsistent ∧ L.RawAuthOk)
    (ev : EvalFn wPruned nm args h r h') :
    ∃ (S : IxVMOracleStore) (L : OracleLog),
      EvalOracleFn wOrig step nm args h r h' L ∧
      ∀ e ∈ L, e.MatchesStore S := by
  subst hPrunedEq
  have evMid : EvalFn wMid nm args h r h' :=
    pruneUnreachable_backward hauxPM hPrunedHas hMidProv hExtPM ev
  exact oracleBackwardSim_exists_store hSpec hLogOk evMid

/-! #### 8.4.1 Every recorded event comes from the oracle step relation -/

/-- Every event of `L` is produced by one `step` instance. -/
def StepLog (step : OracleStepRel F) (L : OracleLog) : Prop :=
  ∀ ev ∈ L, ∃ nm args h r h', step nm args h r h' ev

omit [Field F] [DecidableEq F] in
theorem StepLog.nil (step : OracleStepRel F) : StepLog step [] := fun _ h => nomatch h

omit [Field F] [DecidableEq F] in
theorem StepLog.append {step : OracleStepRel F} {L1 L2 : OracleLog}
    (h1 : StepLog step L1) (h2 : StepLog step L2) : StepLog step (L1 ++ L2) := by
  intro ev hev
  rcases List.mem_append.mp hev with h | h
  · exact h1 ev h
  · exact h2 ev h

mutual

theorem EvalOracleExpr.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {e : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {L : OracleLog},
      EvalOracleExpr wOrig step ts loc e h r h' L → StepLog step L
  | _, _, _, _, _, _, _, .literal => StepLog.nil step
  | _, _, _, _, _, _, _, .var _ => StepLog.nil step
  | _, _, _, _, _, _, _, .global _ _ d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .tuple d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .array d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .«repeat» d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .index d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .slice d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .builtin d _ => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .update d _ => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .record d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .member d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .construct d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .constructAs d => EvalOracleArgs.stepLog d
  | _, _, _, _, _, _, _, .project d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .letValue d1 _ d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)
  | _, _, _, _, _, _, _, .store d => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .load d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .hint d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .neg d _ => EvalOracleExpr.stepLog d
  | _, _, _, _, _, _, _, .binary d1 d2 _ =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)
  | _, _, _, _, _, _, _, .call d1 d2 =>
    StepLog.append (EvalOracleArgs.stepLog d1) (EvalOracleFn.stepLog d2)
  | _, _, _, _, _, _, _, .matchValue d1 _ d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleExpr.stepLog d2)

theorem EvalOracleArgs.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {ts : Aiur.Generic.SourceSemantics.Types} {loc : Environment F Nat}
      {es : List (Aiur.Generic.Expr F)} {h h' : Heap F} {vs : List (SourceValue F)} {L : OracleLog},
      EvalOracleArgs wOrig step ts loc es h vs h' L → StepLog step L
  | _, _, _, _, _, _, _, .nil => StepLog.nil step
  | _, _, _, _, _, _, _, .cons d1 d2 =>
    StepLog.append (EvalOracleExpr.stepLog d1) (EvalOracleArgs.stepLog d2)

theorem EvalOracleFn.stepLog {wOrig : World F} {step : OracleStepRel F} :
    ∀ {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
      {L : OracleLog},
      EvalOracleFn wOrig step nm args h r h' L → StepLog step L
  | _, _, _, _, _, _, .oracle hs => fun ev hev => by
    simp only [List.mem_singleton] at hev
    subst hev
    exact ⟨_, _, _, _, _, hs⟩
  | _, _, _, _, _, _, .intro _ d => EvalOracleExpr.stepLog d

end

/-- The oracle step relation only emits authentic events (`OracleEvent.AuthOk`): every byte
response on channels `0, 2, 4, 6` is BLAKE3-bound to its key. -/
def StepAuthOk (step : OracleStepRel F) : Prop :=
  ∀ nm args h r h' ev, step nm args h r h' ev → ev.AuthOk

omit [Field F] [DecidableEq F] in
theorem StepLog.rawAuthOk {step : OracleStepRel F} {L : OracleLog}
    (hStep : StepAuthOk step) (hL : StepLog step L) : L.RawAuthOk :=
  OracleLog.rawAuthOk_of_forall_authOk fun ev hev => by
    obtain ⟨_, _, _, _, _, hs⟩ := hL ev hev
    exact hStep _ _ _ _ _ _ hs

/-- **Relational `OracleBackwardSim` with `RawAuthOk` derived and authenticated-channel consistency
replaced by a run-relative BLAKE3-collision disjunct**: compared with
`oracleBackwardSim_exists_store`, the hypothesis `hLogOk` is replaced by (i) `StepAuthOk step`
(a per-step property of the oracle handler) and (ii) consistency on the *non-authenticated* byte
channels (`1, 3, 5, 7, …`) and on tags. Authentication (`RawAuthOk`) of the recorded trace `L` is
derived; either `L` condenses to a finite `IxVMOracleStore` matching every event, or `L` itself
witnesses two distinct observed byte payloads with equal `blake3PureWords8` digests. -/
theorem oracleBackwardSim_exists_store_or_collision {wMid wOrig : World F}
    {oracleFns : List String} {step : OracleStepRel F}
    (hSpec : OracleWorldSpec wMid wOrig oracleFns step)
    (hStep : StepAuthOk step)
    {nm : String} {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (hOff : ∀ L, EvalOracleFn wOrig step nm args h r h' L →
      L.ByteConsistentOn (fun ch => ¬ isAuthChannel ch) ∧ L.TagConsistent)
    (ev : EvalFn wMid nm args h r h') :
    ∃ L : OracleLog,
      EvalOracleFn wOrig step nm args h r h' L ∧
      ((∃ S : IxVMOracleStore, ∀ e ∈ L, e.MatchesStore S) ∨ L.HasBlake3Collision8) := by
  obtain ⟨L, hEval⟩ := oracleBackwardSim_core hSpec ev
  have hAuth := (EvalOracleFn.stepLog hEval).rawAuthOk hStep
  obtain ⟨hN, hT⟩ := hOff L hEval
  exact ⟨L, hEval, OracleLog.exists_authStore_or_collision hAuth hN hT⟩

/-! ### 8.5 Whole-Program `lowerCompressionProgram` Backward Soundness (Both Branches) -/

/-- Structural bridge covering BOTH branches of `lowerCompressionProgram cfg lp`:
- `pureBL? = some d` (zero-copy `ByteList` → `Bytes::Stream` elimination + `lowerCompressionOpsCoreWith`
  + optional `pruneUnreachable`), composing `rewriteByteListProgram_backward_fields` with
  `lowerCompressionOpsCoreWith_backward`;
- `pureBL? = none` (direct `lowerCompressionOps` with arbitrary `cfg.enums ≠ []`), delegating to
  `CompressionLowerBridgeGen.backward`. -/
theorem lowerCompressionProgram_backward_fields
    {cfg : CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wStream wOrig : World F}
    {f : Fn} (hf : f ∈ lp.program.functions)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hNotAdap : ∀ {enums active fns objBL},
      notAdapterCall (demandedAdapterFns enums active fns objBL) (qualified f.name) = true)
    -- Branch 1 (`pureBL? = some d`): zero-copy stream rewrite + compression lowering
    (hZeroCopy : ∀ d,
      canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wFinal (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      StreamWorldBridge lp.program d wStream wOrig)
    -- Branch 2 (`pureBL? = none`): general enum-enabled `CompressionLowerBridgeGen`
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionLowerBridgeGen wFinal cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' := by
  let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
  let active := cfg'.bindings.filter (fun b => compressionOpEnabled cfg' b.op)
  let activePairs := active.map fun b => (b.fnName, b.op)
  have hAdapOk : notAdapterCall (compressionAdapters cfg' lp.program.functions) (qualified f.name) = true := by
    unfold compressionAdapters
    by_cases hEmpty : (activeCompressionBindings cfg').isEmpty = true
    · simp only [hEmpty, ↓reduceIte]; rfl
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]; exact hNotAdap
  by_cases hActEmpty : active.isEmpty = true
  · exact ⟨hOpt', hDirect.backward hAdapOk ev⟩
  · cases hInf : inferPureByteListDesc? cfg'.enums lp.program.functions activePairs with
    | none => exact ⟨hOpt', hDirect.backward hAdapOk ev⟩
    | some d =>
      by_cases hCan : canElimByteList d lp.program = true
      · obtain ⟨hStep1, hSB⟩ := hZeroCopy d hCan
        have evS := hStep1 ev
        obtain ⟨hOrig', evO, _, _, _⟩ :=
          rewriteByteListProgram_backward_fields hSB hf hFieldParams hFieldRes hlen (hOrig := hOpt) evS
        exact ⟨hOrig', evO⟩
      · exact ⟨hOpt', hDirect.backward hAdapOk ev⟩

/-- `lowerCompressionProgram_backward_fields` for the exported entry `Prog::main<i>`, with the
adapter-disjointness hypothesis `hNotAdap` discharged (`entryName_ne_demandedAdapter`: every
demanded adapter is named `_ixvm_…`). -/
theorem lowerCompressionProgram_backward_entry
    {cfg : CompressionConfig} {lp : TypedLower.LoweredProgram}
    {wFinal wStream wOrig : World F}
    {i : Nat} {f : Fn} (hf : f ∈ lp.program.functions) (hName : f.name = Lower.entryName i)
    (hFieldParams : f.params.all (fun p => p.2 == .field) = true)
    (hFieldRes : f.result = .field)
    {xs : List F} (hlen : xs.length = f.params.length)
    (hZeroCopy : ∀ d,
      canElimByteList d lp.program = true →
      (∀ {h0 h1 r0},
        EvalFn wFinal (qualified f.name) (xs.map Value.field) h0 r0 h1 →
        EvalFn wStream (qualified f.name) (xs.map Value.field) h0 r0 h1) ∧
      StreamWorldBridge lp.program d wStream wOrig)
    (hDirect :
      let cfg' := if cfg.enums.isEmpty then { cfg with enums := lp.program.enums } else cfg
      CompressionLowerBridgeGen wFinal cfg' lp.program.functions wOrig)
    {hOpt : Heap F} {r : SourceValue F} {hOpt' : Heap F}
    (ev : EvalFn wFinal (qualified f.name) (xs.map Value.field) hOpt r hOpt') :
    ∃ hOrig', EvalFn wOrig (qualified f.name) (xs.map Value.field) hOpt r hOrig' :=
  lowerCompressionProgram_backward_fields hf hFieldParams hFieldRes hlen
    (fun {_ _ _ _} => notAdapterCall_iff.mpr fun _ ha => by
      rw [hName]; exact entryName_ne_demandedAdapter i ha)
    hZeroCopy hDirect ev

end OracleBackwardSimulation

/-! ### 8.6 Kernel-Checked Axiom Fences for Sections 4.1 & 8 -/

section OracleAxiomFences

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.checkCompressionWorld_ixvmIO_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkCompressionWorld_ixvmIO_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOpsCoreWith_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOpsCoreWith_backward

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionOps_backward_general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionOps_backward_general

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.CompressionLowerBridgeGen.backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CompressionLowerBridgeGen.backward_entry

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.packDigest_eq_blake3PureWords8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest_eq_blake3PureWords8

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.packDigest_eq_expected_implies_blake3PureWords8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest_eq_expected_implies_blake3PureWords8

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authChannel_inconsistent_implies_blake3_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.authChannel_inconsistent_implies_blake3_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.exists_authStore

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_readAuthClaim_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_readAuthClaim_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_ixvm_readAuthChannel_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_ixvm_readAuthChannel_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.evalExpr_blake3_hashWords_stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExpr_blake3_hashWords_stream_sound

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_core

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_exists_store

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_pruned_exists_store' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_pruned_exists_store

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.authConsistent_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.authConsistent_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.OracleLog.exists_authStore_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OracleLog.exists_authStore_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.oracleBackwardSim_exists_store_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oracleBackwardSim_exists_store_or_collision

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionProgram_backward_entry

/-- info: 'IxCC.AiurBackend.CompressionIntrinsicsProof.lowerCompressionProgram_backward_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerCompressionProgram_backward_fields

end OracleAxiomFences

end IxCC.AiurBackend.CompressionIntrinsicsProof
