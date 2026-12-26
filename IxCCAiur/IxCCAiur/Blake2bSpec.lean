import IxCCAiur.Blake3Spec
import Aiur.Library.Blake2b512
import Cryptix.CertiBlake2b
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Standalone Operational `EvalFn` Contracts for `Aiur.Library.Blake2b512` (`IxCCAiur.Blake2bSpec`)

Certified Tier-1 compiler-intrinsic contracts for RFC 7693 `BLAKE2b-512` (`Aiur.Library.Blake2b512`)
directly over `Aiur.Generic.SourceSemantics.EvalFn`, with zero dependency on `IxVM`, `IxVM_A`,
`IxVMRefinement`, or `MultiStarkSource` (preserving Fence 1 disjointness) and zero new lookup
tables (reusing 100% of `UInt8`'s existing `pair_xors` + `pair_xor_parts7` tables checked by
`Blake3Spec.checkBlake3World`).

This module provides:
1. **Value representations**: `digest64V`, `block128V`, `state16V` over `Blake3Spec.u64v` (`[U8; 8]`).
2. **Pure 64-bit byte-level arithmetic & rotation identities**:
   `u64OfBytes`, `u64_lo32_toNat`, `u64_hi32_toNat`, `u64_lo_hi_decomp`, `u64_xor_bytes`,
   `rotR64_toNat`, `u64_rotr{32,24,16,63}_bytes`, and field-general carry soundness
   `u64_add3_sound` / `u64_add2_sound` valid over ANY `[Field F] [DecidableEq F]` with
   `Aiur.Library.U32.Compatible F` (covering `Gadgets.FieldCompatible F`, Goldilocks, BN254 `Fr`,
   and BLS12-381 `Fr`) — **with zero hint-honesty assumptions**.
3. **Decidably checkable world verification (`checkBlake2b512Functions`, `checkBlake2b512World`)**:
   verifies all byte/U64 constants and all 11 elaborated `Blake2b512::*` functions (`lo32`,
   `hi32`, `u64_xor`, `add3_xor_rotr32`, `add2_xor_rotr24`, `add3_xor_rotr16`, `add2_xor_rotr63`,
   `g_fn`, `blake2b_round`, `iv`, `compress`) atop `Blake3Spec.checkBlake3World`.
4. **Complete operational `EvalFn` contracts (`Blake2b512Contracts`)**:
   `eval_compress` proving `Blake2b512::compress` matches `Cryptix.CertiBlake2b.compress` for
   arbitrary `isLast : F` (`isLast ≠ 0`), verified with compile-time Goldilocks elaboration
   smoke check `#guard smokeCheckBlake2b512Elab == "ok"` and `#guard_msgs #print axioms`.

Strictly pure Lean 4, total (zero `partial`), zero `sorry`, zero `admit`, zero `axiom`,
zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace IxCC.AiurBackend.Blake2bSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open Cryptix.CertiBlake2b
  (Digest64 Block State iv rotR64 mix roundCol roundDiag round initCompressState
   finalizeCompress compress)
open IxCC.AiurBackend.Gadgets
  (WorldHasFn evalExpr_literal_inv evalExpr_var_inv evalExpr_binary_inv
   evalExpr_index_inv evalExpr_call_inv evalExpr_call1_inv evalExpr_call2_inv
   evalExpr_tuple2_inv evalExpr_let_wildcard_inv evalExpr_let_bind_inv
   evalExpr_let_tuple2_inv evalExpr_assertEq_inv evalExpr_hint_inv)
open IxCC.AiurBackend.World (worldHasFn_of_check)
open IxCC.AiurBackend.Blake3Spec
  (bv u64v u64v_eq u64b u64b_toNat
   byte_lt hasNoControl evalFn_noControl_inv
   evalExpr_var_eq evalExpr_call0_inv evalExpr_match_inv
   selectArm_cons_inv proj_inv binop_add binop_sub binop_mul binop_div
   Blake3LibraryWorld checkBlake3World blake3LibraryWorld_of_check
   eval_u8_to_field eval_u8_xor eval_u8_xor_check_right
   eval_u8_xor_split7_check_right eval_u8_join7)

/-! ## Section 1: Value Representations & Pure 64-Bit Arithmetic Identities -/

theorem u64b_0 (w : UInt64) : (u64b w 0).toNat = w.toNat % 256 := by
  simpa using u64b_toNat w 0
theorem u64b_1 (w : UInt64) : (u64b w 1).toNat = (w.toNat / 256) % 256 := by
  simpa using u64b_toNat w 1
theorem u64b_2 (w : UInt64) : (u64b w 2).toNat = (w.toNat / 65536) % 256 := by
  simpa using u64b_toNat w 2
theorem u64b_3 (w : UInt64) : (u64b w 3).toNat = (w.toNat / 16777216) % 256 := by
  simpa using u64b_toNat w 3
theorem u64b_4 (w : UInt64) : (u64b w 4).toNat = (w.toNat / 4294967296) % 256 := by
  simpa using u64b_toNat w 4
theorem u64b_5 (w : UInt64) : (u64b w 5).toNat = (w.toNat / 1099511627776) % 256 := by
  simpa using u64b_toNat w 5
theorem u64b_6 (w : UInt64) : (u64b w 6).toNat = (w.toNat / 281474976710656) % 256 := by
  simpa using u64b_toNat w 6
theorem u64b_7 (w : UInt64) : (u64b w 7).toNat = (w.toNat / 72057594037927936) % 256 := by
  simpa using u64b_toNat w 7

/-- Canonical `SourceValue F` representation of `Blake2b512::Digest64 = [U64; 8]`. -/
def digest64V {F : Type} [Field F] (d : Digest64) : SourceValue F :=
  .tuple [u64v d.w0, u64v d.w1, u64v d.w2, u64v d.w3,
          u64v d.w4, u64v d.w5, u64v d.w6, u64v d.w7]

/-- Canonical `SourceValue F` representation of `Blake2b512::Block128 = [U64; 16]`. -/
def block128V {F : Type} [Field F] (m : Block) : SourceValue F :=
  .tuple [u64v m.m0, u64v m.m1, u64v m.m2, u64v m.m3,
          u64v m.m4, u64v m.m5, u64v m.m6, u64v m.m7,
          u64v m.m8, u64v m.m9, u64v m.m10, u64v m.m11,
          u64v m.m12, u64v m.m13, u64v m.m14, u64v m.m15]

/-- Canonical `SourceValue F` representation of 16-word `BLAKE2b` working state `[U64; 16]`. -/
def state16V {F : Type} [Field F] (s : State) : SourceValue F :=
  .tuple [u64v s.v0, u64v s.v1, u64v s.v2, u64v s.v3,
          u64v s.v4, u64v s.v5, u64v s.v6, u64v s.v7,
          u64v s.v8, u64v s.v9, u64v s.v10, u64v s.v11,
          u64v s.v12, u64v s.v13, u64v s.v14, u64v s.v15]

/-- Construct a `UInt64` from eight little-endian bytes. -/
def u64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat (U64.pack b0.toNat b1.toNat b2.toNat b3.toNat
    b4.toNat b5.toNat b6.toNat b7.toNat)

theorem u64OfBytes_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat +
      281474976710656 * b6.toNat + 72057594037927936 * b7.toNat := by
  unfold u64OfBytes U64.pack
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64OfBytes_u64b (w : UInt64) :
    u64OfBytes (u64b w 0) (u64b w 1) (u64b w 2) (u64b w 3)
      (u64b w 4) (u64b w 5) (u64b w 6) (u64b w 7) = w := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64b_u64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Nat) (hk : k < 8) :
    u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) k =
      (#[b0, b1, b2, b3, b4, b5, b6, b7])[k]'hk := by
  apply UInt8.toNat_inj.mp
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  have hu := u64OfBytes_toNat b0 b1 b2 b3 b4 b5 b6 b7
  interval_cases k
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 0).toNat = b0.toNat; rw [u64b_0, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 1).toNat = b1.toNat; rw [u64b_1, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 2).toNat = b2.toNat; rw [u64b_2, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 3).toNat = b3.toNat; rw [u64b_3, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 4).toNat = b4.toNat; rw [u64b_4, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 5).toNat = b5.toNat; rw [u64b_5, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 6).toNat = b6.toNat; rw [u64b_6, hu]; omega
  · change (u64b (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) 7).toNat = b7.toNat; rw [u64b_7, hu]; omega

theorem u64v_ofBytes {F : Type} [Field F] (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (u64v (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) : SourceValue F) =
      .tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] := by
  have h := u64OfBytes_toNat b0 b1 b2 b3 b4 b5 b6 b7
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  rw [u64v_eq]
  simp only [bv, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply congrArg (fun n : Nat => (n : F))
    first
    | (rw [u64b_0, h]; omega)
    | (rw [u64b_1, h]; omega)
    | (rw [u64b_2, h]; omega)
    | (rw [u64b_3, h]; omega)
    | (rw [u64b_4, h]; omega)
    | (rw [u64b_5, h]; omega)
    | (rw [u64b_6, h]; omega)
    | (rw [u64b_7, h]; omega)

theorem u64_lo32_toNat (w : UInt64) :
    w.toUInt32.toNat =
      (u64b w 0).toNat + 256 * (u64b w 1).toNat +
      65536 * (u64b w 2).toNat + 16777216 * (u64b w 3).toNat := by
  rw [UInt64.toUInt32_toNat, u64b_0, u64b_1, u64b_2, u64b_3]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64_hi32_toNat (w : UInt64) :
    (w >>> 32).toUInt32.toNat =
      (u64b w 4).toNat + 256 * (u64b w 5).toNat +
      65536 * (u64b w 6).toNat + 16777216 * (u64b w 7).toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
    u64b_4, u64b_5, u64b_6, u64b_7]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64_lo_hi_decomp (w : UInt64) :
    w.toNat = w.toUInt32.toNat + 4294967296 * (w >>> 32).toUInt32.toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toUInt32_toNat, UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, h32,
    Nat.shiftRight_eq_div_pow]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64_xor_bytes (a b : UInt64) :
    u64OfBytes (u64b a 0 ^^^ u64b b 0) (u64b a 1 ^^^ u64b b 1)
      (u64b a 2 ^^^ u64b b 2) (u64b a 3 ^^^ u64b b 3)
      (u64b a 4 ^^^ u64b b 4) (u64b a 5 ^^^ u64b b 5)
      (u64b a 6 ^^^ u64b b 6) (u64b a 7 ^^^ u64b b 7) = a ^^^ b := by
  have hbyte : ∀ (x : UInt64) (k i : Nat), k < 8 → i < 8 →
      (u64b x k).toNat.testBit i = x.toNat.testBit (8 * k + i) := by
    intro x k i hk hi
    have hdiv : (u64b x k).toNat = (x.toNat / 2 ^ (8 * k)) % 256 := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [u64b_0]
      · simp [u64b_1]
      · simp [u64b_2]
      · simp [u64b_3]
      · simp [u64b_4]
      · simp [u64b_5]
      · simp [u64b_6]
      · simp [u64b_7]
    rw [hdiv, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow,
      decide_eq_true hi, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  rw [UInt64.toNat_xor, Nat.testBit_xor]
  by_cases hj : j < 64
  · have hk : j / 8 < 8 := by omega
    have hi : j % 8 < 8 := by omega
    have hsum : 8 * (j / 8) + j % 8 = j := by omega
    have hlhs : (u64OfBytes (u64b a 0 ^^^ u64b b 0) (u64b a 1 ^^^ u64b b 1)
        (u64b a 2 ^^^ u64b b 2) (u64b a 3 ^^^ u64b b 3)
        (u64b a 4 ^^^ u64b b 4) (u64b a 5 ^^^ u64b b 5)
        (u64b a 6 ^^^ u64b b 6) (u64b a 7 ^^^ u64b b 7)).toNat.testBit j =
        (u64b a (j / 8) ^^^ u64b b (j / 8)).toNat.testBit (j % 8) := by
      set res := u64OfBytes (u64b a 0 ^^^ u64b b 0) (u64b a 1 ^^^ u64b b 1)
        (u64b a 2 ^^^ u64b b 2) (u64b a 3 ^^^ u64b b 3)
        (u64b a 4 ^^^ u64b b 4) (u64b a 5 ^^^ u64b b 5)
        (u64b a 6 ^^^ u64b b 6) (u64b a 7 ^^^ u64b b 7)
      have hres := u64OfBytes_toNat (u64b a 0 ^^^ u64b b 0) (u64b a 1 ^^^ u64b b 1)
        (u64b a 2 ^^^ u64b b 2) (u64b a 3 ^^^ u64b b 3)
        (u64b a 4 ^^^ u64b b 4) (u64b a 5 ^^^ u64b b 5)
        (u64b a 6 ^^^ u64b b 6) (u64b a 7 ^^^ u64b b 7)
      change res.toNat = _ at hres
      conv_lhs => rw [← hsum]
      rw [← hbyte res (j / 8) (j % 8) hk hi]
      congr 1
      have h0 := (u64b a 0 ^^^ u64b b 0).toNat_lt
      have h1 := (u64b a 1 ^^^ u64b b 1).toNat_lt
      have h2 := (u64b a 2 ^^^ u64b b 2).toNat_lt
      have h3 := (u64b a 3 ^^^ u64b b 3).toNat_lt
      have h4 := (u64b a 4 ^^^ u64b b 4).toNat_lt
      have h5 := (u64b a 5 ^^^ u64b b 5).toNat_lt
      have h6 := (u64b a 6 ^^^ u64b b 6).toNat_lt
      have h7 := (u64b a 7 ^^^ u64b b 7).toNat_lt
      rcases (by omega : j / 8 = 0 ∨ j / 8 = 1 ∨ j / 8 = 2 ∨ j / 8 = 3 ∨
          j / 8 = 4 ∨ j / 8 = 5 ∨ j / 8 = 6 ∨ j / 8 = 7) with
        hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 | hk0 <;> rw [hk0]
      · rw [u64b_0, hres]; omega
      · rw [u64b_1, hres]; omega
      · rw [u64b_2, hres]; omega
      · rw [u64b_3, hres]; omega
      · rw [u64b_4, hres]; omega
      · rw [u64b_5, hres]; omega
      · rw [u64b_6, hres]; omega
      · rw [u64b_7, hres]; omega
    rw [hlhs, UInt8.toNat_xor, Nat.testBit_xor, hbyte a (j / 8) (j % 8) hk hi,
      hbyte b (j / 8) (j % 8) hk hi, hsum]
  · have hl : (u64OfBytes (u64b a 0 ^^^ u64b b 0) (u64b a 1 ^^^ u64b b 1)
        (u64b a 2 ^^^ u64b b 2) (u64b a 3 ^^^ u64b b 3)
        (u64b a 4 ^^^ u64b b 4) (u64b a 5 ^^^ u64b b 5)
        (u64b a 6 ^^^ u64b b 6) (u64b a 7 ^^^ u64b b 7)).toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have ha : a.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hb : b.toNat < 2 ^ j :=
      Nat.lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow hl, Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hb]
    rfl

theorem u64b_xor (a b : UInt64) (k : Nat) (hk : k < 8) :
    u64b (a ^^^ b) k = u64b a k ^^^ u64b b k := by
  rw [← u64_xor_bytes a b, u64b_u64OfBytes _ _ _ _ _ _ _ _ k hk]
  interval_cases k <;> rfl

private theorem nat_lor_shift_eq (a b k : Nat) (ha : a < 2 ^ k) :
    a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < k
  · have hlow : (b * 2 ^ k).testBit i = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
      simp [show ¬ k ≤ i by omega]
    have hadd : (a + b * 2 ^ k).testBit i = a.testBit i := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
      have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
        rw [hk, ← Nat.mul_assoc, Nat.mul_comm b (2 ^ i), Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (k - i) :=
        Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 (by omega))
      obtain ⟨m, hm⟩ := heven
      rw [← Nat.zero_add i, ← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow,
        Nat.testBit_zero, Nat.testBit_zero, hdiv, hm, ← Nat.mul_assoc, Nat.mul_comm b 2,
        Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hlow, Bool.or_false, hadd]
  · have hlow : a.testBit i = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a + b * 2 ^ k) / 2 ^ k = b := by
      rw [Nat.mul_comm b (2 ^ k), Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [hlow, Bool.false_or, Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul]
    simp only [show k ≤ i by omega, decide_true, Bool.true_and]
    rw [Nat.mul_comm (2 ^ k) b, ← Nat.sub_add_cancel (show k ≤ i by omega),
      ← Nat.testBit_div_two_pow, Nat.sub_add_cancel (show k ≤ i by omega), hdiv]

theorem rotR64_toNat (w : UInt64) (r : Nat) (hr0 : 0 < r) (hr64 : r < 64) :
    (rotR64 w (UInt64.ofNat r)).toNat =
      w.toNat / 2 ^ r + (w.toNat % 2 ^ r) * 2 ^ (64 - r) := by
  unfold rotR64
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft]
  have hr_toNat : (UInt64.ofNat r).toNat = r := by
    simp only [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  have hr_mod : (UInt64.ofNat r).toNat % 64 = r := by
    rw [hr_toNat]; exact Nat.mod_eq_of_lt hr64
  have hsub : (64 - UInt64.ofNat r).toNat % 64 = 64 - r := by
    have hsubEq : (UInt64.ofNat 64 - UInt64.ofNat r).toNat = 64 - r := by
      rw [UInt64.toNat_sub_of_le]
      · simp only [UInt64.toNat_ofNat']; omega
      · show (UInt64.ofNat r).toNat ≤ (UInt64.ofNat 64).toNat
        simp only [UInt64.toNat_ofNat']; omega
    change (UInt64.ofNat 64 - UInt64.ofNat r).toNat % 64 = 64 - r
    rw [hsubEq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hr_mod, hsub, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hmod : (w.toNat * 2 ^ (64 - r)) % 2 ^ 64 = (w.toNat % 2 ^ r) * 2 ^ (64 - r) := by
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mul_mod_mul_right]
  have hlt : w.toNat / 2 ^ r < 2 ^ (64 - r) := by
    have hpow : 2 ^ 64 = 2 ^ r * 2 ^ (64 - r) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    have hw : w.toNat < 2 ^ r * 2 ^ (64 - r) := by rw [← hpow]; exact w.toNat_lt
    exact Nat.div_lt_of_lt_mul hw
  rw [hmod]
  exact nat_lor_shift_eq _ _ (64 - r) hlt

theorem u64_rotr32_bytes (w : UInt64) :
    u64OfBytes (u64b w 4) (u64b w 5) (u64b w 6) (u64b w 7)
      (u64b w 0) (u64b w 1) (u64b w 2) (u64b w 3) = rotR64 w 32 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 32)).toNat
  rw [rotR64_toNat w 32 (by omega) (by omega)]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64_rotr24_bytes (w : UInt64) :
    u64OfBytes (u64b w 3) (u64b w 4) (u64b w 5) (u64b w 6)
      (u64b w 7) (u64b w 0) (u64b w 1) (u64b w 2) = rotR64 w 24 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 24)).toNat
  rw [rotR64_toNat w 24 (by omega) (by omega)]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

theorem u64_rotr16_bytes (w : UInt64) :
    u64OfBytes (u64b w 2) (u64b w 3) (u64b w 4) (u64b w 5)
      (u64b w 6) (u64b w 7) (u64b w 0) (u64b w 1) = rotR64 w 16 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 16)).toNat
  rw [rotR64_toNat w 16 (by omega) (by omega)]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

/-- Byte-level `join7` for `rotR64 w 63` (= `rotl1 w`). -/
def join7b (prev curr : UInt8) : UInt8 :=
  UInt8.ofNat (prev.toNat / 128 + (curr.toNat % 128) * 2)

theorem join7b_toNat (prev curr : UInt8) :
    (join7b prev curr).toNat = prev.toNat / 128 + (curr.toNat % 128) * 2 := by
  unfold join7b
  have hp := prev.toNat_lt
  have hc := curr.toNat_lt
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64_rotr63_bytes (w : UInt64) :
    u64OfBytes (join7b (u64b w 7) (u64b w 0)) (join7b (u64b w 0) (u64b w 1))
      (join7b (u64b w 1) (u64b w 2)) (join7b (u64b w 2) (u64b w 3))
      (join7b (u64b w 3) (u64b w 4)) (join7b (u64b w 4) (u64b w 5))
      (join7b (u64b w 5) (u64b w 6)) (join7b (u64b w 6) (u64b w 7)) = rotR64 w 63 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, join7b_toNat, join7b_toNat, join7b_toNat, join7b_toNat,
    join7b_toNat, join7b_toNat, join7b_toNat, join7b_toNat,
    u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 63)).toNat
  rw [rotR64_toNat w 63 (by omega) (by omega)]
  have hw : w.toNat < 2 ^ 64 := w.toNat_lt
  omega

/-- Field-general 64-bit `add3` carry soundness over ANY field with `U32.Compatible F`
(`p ≥ 3 * 2^32`, covering `FieldCompatible F`, Goldilocks, BN254 `Fr`, BLS12-381 `Fr`). -/
theorem u64_add3_sound {F : Type} [Field F] (hc : U32.Compatible F)
    (a b x res : UInt64) (c_lo c_hi : F)
    (hlo_def : c_lo =
      (((a.toUInt32.toNat : F) + (b.toUInt32.toNat : F) + (x.toUInt32.toNat : F)) -
        (res.toUInt32.toNat : F)) / (4294967296 : F))
    (hlo_poly : c_lo * (c_lo - 1) * (c_lo - 2) = 0)
    (hhi_def : c_hi =
      ((((a >>> 32).toUInt32.toNat : F) + ((b >>> 32).toUInt32.toNat : F) +
        ((x >>> 32).toUInt32.toNat : F) + c_lo) -
        ((res >>> 32).toUInt32.toNat : F)) / (4294967296 : F))
    (hhi_poly : c_hi * (c_hi - 1) * (c_hi - 2) = 0) :
    res = a + b + x := by
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      hc (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (by simpa using h0)
    omega
  have hcarry : ∀ c : F, c * (c - 1) * (c - 2) = 0 →
      ∃ k : Nat, k ≤ 2 ∧ c = (k : F) := by
    intro c hcp
    rcases mul_eq_zero.mp hcp with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by omega, by simpa using h0⟩
      · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
    · exact ⟨2, by omega, by simpa using sub_eq_zero.mp h2⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ hbase_ne] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ hbase_ne] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have ha : a.toUInt32.toNat < 4294967296 := a.toUInt32.toNat_lt
    have hb : b.toUInt32.toNat < 4294967296 := b.toUInt32.toNat_lt
    have hx : x.toUInt32.toNat < 4294967296 := x.toUInt32.toNat_lt
    have hr : res.toUInt32.toNat < 4294967296 := res.toUInt32.toNat_lt
    exact hc (show _ < 3 * U32.base by unfold U32.base; omega)
             (show _ < 3 * U32.base by unfold U32.base; omega) hlo_f
  have hhi_nat : (a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have ha : (a >>> 32).toUInt32.toNat < 4294967296 := (a >>> 32).toUInt32.toNat_lt
    have hb : (b >>> 32).toUInt32.toNat < 4294967296 := (b >>> 32).toUInt32.toNat_lt
    have hx : (x >>> 32).toUInt32.toNat < 4294967296 := (x >>> 32).toUInt32.toNat_lt
    have hr : (res >>> 32).toUInt32.toNat < 4294967296 := (res >>> 32).toUInt32.toNat_lt
    exact hc (show _ < 3 * U32.base by unfold U32.base; omega)
             (show _ < 3 * U32.base by unfold U32.base; omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add]
  have ha := u64_lo_hi_decomp a; have hb := u64_lo_hi_decomp b
  have hx := u64_lo_hi_decomp x; have hr := u64_lo_hi_decomp res
  have hrlt : res.toNat < 2 ^ 64 := res.toNat_lt
  omega

/-- Field-general 64-bit `add2` carry soundness over ANY field with `U32.Compatible F`. -/
theorem u64_add2_sound {F : Type} [Field F] (hc : U32.Compatible F)
    (c d res : UInt64) (c_lo c_hi : F)
    (hlo_def : c_lo =
      (((c.toUInt32.toNat : F) + (d.toUInt32.toNat : F)) -
        (res.toUInt32.toNat : F)) / (4294967296 : F))
    (hlo_poly : c_lo * (c_lo - 1) = 0)
    (hhi_def : c_hi =
      ((((c >>> 32).toUInt32.toNat : F) + ((d >>> 32).toUInt32.toNat : F) + c_lo) -
        ((res >>> 32).toUInt32.toNat : F)) / (4294967296 : F))
    (hhi_poly : c_hi * (c_hi - 1) = 0) :
    res = c + d := by
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      hc (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (by simpa using h0)
    omega
  have hcarry : ∀ x : F, x * (x - 1) = 0 → ∃ k : Nat, k ≤ 1 ∧ x = (k : F) := by
    intro x hxp
    rcases mul_eq_zero.mp hxp with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((c.toUInt32.toNat + d.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ hbase_ne] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ hbase_ne] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : c.toUInt32.toNat + d.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have hc' : c.toUInt32.toNat < 4294967296 := c.toUInt32.toNat_lt
    have hd' : d.toUInt32.toNat < 4294967296 := d.toUInt32.toNat_lt
    have hr' : res.toUInt32.toNat < 4294967296 := res.toUInt32.toNat_lt
    exact hc (show _ < 3 * U32.base by unfold U32.base; omega)
             (show _ < 3 * U32.base by unfold U32.base; omega) hlo_f
  have hhi_nat : (c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have hc' : (c >>> 32).toUInt32.toNat < 4294967296 := (c >>> 32).toUInt32.toNat_lt
    have hd' : (d >>> 32).toUInt32.toNat < 4294967296 := (d >>> 32).toUInt32.toNat_lt
    have hr' : (res >>> 32).toUInt32.toNat < 4294967296 := (res >>> 32).toUInt32.toNat_lt
    exact hc (show _ < 3 * U32.base by unfold U32.base; omega)
             (show _ < 3 * U32.base by unfold U32.base; omega) hhi_f
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  have hc' := u64_lo_hi_decomp c; have hd' := u64_lo_hi_decomp d
  have hr' := u64_lo_hi_decomp res; have hrlt : res.toNat < 2 ^ 64 := res.toNat_lt
  omega

/-! ## Section 2: Expected Elaborated ASTs for `Aiur.Library.Blake2b512` & Computable World Checker -/

section WorldDefs

variable {F : Type} [Field F] [DecidableEq F]

/-- All `UInt8::BYTE_N` indices referenced by `Blake2b512::iv`, `UInt64::ZERO`, and `UInt64::MAX`. -/
def blake2bByteNums : List Nat :=
  [0, 255,
   8, 201, 188, 243, 103, 230, 9, 106,
   59, 167, 202, 132, 133, 174, 187,
   43, 248, 148, 254, 114, 110, 60,
   241, 54, 29, 95, 58, 245, 79, 165,
   209, 130, 173, 127, 82, 14, 81,
   31, 108, 62, 140, 104, 5, 155,
   107, 189, 65, 251, 171, 217, 131,
   121, 33, 126, 19, 25, 205, 224, 91]

/-- The 8 little-endian byte octuples of RFC 7693 `BLAKE2b` `IV[0..7]`. -/
def blake2bIvWordBytes : List (List Nat) :=
  [ [8, 201, 188, 243, 103, 230, 9, 106]
  , [59, 167, 202, 132, 133, 174, 103, 187]
  , [43, 248, 148, 254, 114, 243, 110, 60]
  , [241, 54, 29, 95, 58, 245, 79, 165]
  , [209, 130, 230, 173, 127, 82, 14, 81]
  , [31, 108, 62, 43, 140, 104, 5, 155]
  , [107, 189, 65, 251, 171, 217, 131, 31]
  , [121, 33, 126, 19, 25, 205, 224, 91] ]

private abbrev gByte (n : Nat) : Aiur.Generic.Expr F :=
  .global s!"UInt8::BYTE_{n}" (some .field)

private abbrev u8f (e : Aiur.Generic.Expr F) : Aiur.Generic.Expr F :=
  .call "UInt8::to_field" (some []) [e]

private def b2Lo32Body : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "w") 0))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "w") 1))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "w") 2))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "w") 3)))

private def b2Hi32Body : Aiur.Generic.Expr F :=
  .binary .add
    (.binary .add
      (.binary .add (u8f (.index (.var "w") 4))
        (.binary .mul (.literal (256 : F)) (u8f (.index (.var "w") 5))))
      (.binary .mul (.literal (65536 : F)) (u8f (.index (.var "w") 6))))
    (.binary .mul (.literal (16777216 : F)) (u8f (.index (.var "w") 7)))

private def b2U64XorBody : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun i =>
    .call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i])

private def u64WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array ((List.range 8).map fun i => u8f (.index (.var v) i))

private def b2Add3XorRotrBody (xName msgLo msgHi : String) (o0 o1 o2 o3 o4 o5 o6 o7 : String) :
    Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "a", u64WordFieldsExpr "b", u64WordFieldsExpr xName]) "u64.add3") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "d") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::lo32" (some []) [.var "a"])
                        (.call "Blake2b512::lo32" (some []) [.var "b"]))
          (.call "Blake2b512::lo32" (some []) [.var xName]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgLo, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))))
         (.binary .sub (.var "c_lo") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add
            (.binary .add (.call "Blake2b512::hi32" (some []) [.var "a"])
                          (.call "Blake2b512::hi32" (some []) [.var "b"]))
            (.call "Blake2b512::hi32" (some []) [.var xName]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some msgHi, runtimeCheck := false })
      [.binary .mul
         (.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))))
         (.binary .sub (.var "c_hi") (.literal (2 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "res",
    .array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7]]

private def b2Add3XorRotr32Body : Aiur.Generic.Expr F :=
  b2Add3XorRotrBody "x" "blake2b add3 c_lo" "blake2b add3 c_hi"
    "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3"

private def b2Add3XorRotr16Body : Aiur.Generic.Expr F :=
  b2Add3XorRotrBody "y" "blake2b add3b c_lo" "blake2b add3b c_hi"
    "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1"

private def b2Add2XorRotr24Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "x0", .bind "r0"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "x1", .bind "r1"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "x2", .bind "r2"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "x3", .bind "r3"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "x4", .bind "r4"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "x5", .bind "r5"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "x6", .bind "r6"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "x7", .bind "r7"])
    (.call "UInt8::xor_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "Blake2b512::lo32" (some []) [.var "c"])
                      (.call "Blake2b512::lo32" (some []) [.var "d"]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2 c_lo", runtimeCheck := false })
      [.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::hi32" (some []) [.var "c"])
                        (.call "Blake2b512::hi32" (some []) [.var "d"]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2 c_hi", runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .tuple [.var "res",
    .array [.var "x3", .var "x4", .var "x5", .var "x6", .var "x7", .var "x0", .var "x1", .var "x2"]]

private def b2Add2XorRotr63Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8)
      (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
  .letValue (.tuple [.bind "p0", .bind "r0"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 0, .index (.var "raw") 0]) <|
  .letValue (.tuple [.bind "p1", .bind "r1"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 1, .index (.var "raw") 1]) <|
  .letValue (.tuple [.bind "p2", .bind "r2"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 2, .index (.var "raw") 2]) <|
  .letValue (.tuple [.bind "p3", .bind "r3"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 3, .index (.var "raw") 3]) <|
  .letValue (.tuple [.bind "p4", .bind "r4"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 4, .index (.var "raw") 4]) <|
  .letValue (.tuple [.bind "p5", .bind "r5"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 5, .index (.var "raw") 5]) <|
  .letValue (.tuple [.bind "p6", .bind "r6"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 6, .index (.var "raw") 6]) <|
  .letValue (.tuple [.bind "p7", .bind "r7"])
    (.call "UInt8::xor_split7_check_right" (some []) [.index (.var "b") 7, .index (.var "raw") 7]) <|
  .letValue (.bind "res")
    (.array [.var "r0", .var "r1", .var "r2", .var "r3", .var "r4", .var "r5", .var "r6", .var "r7"]) <|
  .letValue (.bind "c_lo")
    (.binary .div
      (.binary .sub
        (.binary .add (.call "Blake2b512::lo32" (some []) [.var "c"])
                      (.call "Blake2b512::lo32" (some []) [.var "d"]))
        (.call "Blake2b512::lo32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2b c_lo", runtimeCheck := false })
      [.binary .mul (.var "c_lo") (.binary .sub (.var "c_lo") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "c_hi")
    (.binary .div
      (.binary .sub
        (.binary .add
          (.binary .add (.call "Blake2b512::hi32" (some []) [.var "c"])
                        (.call "Blake2b512::hi32" (some []) [.var "d"]))
          (.var "c_lo"))
        (.call "Blake2b512::hi32" (some []) [.var "res"]))
      (.literal (4294967296 : F))) <|
  .letValue .wildcard
    (.builtin (.assertEq { message := some "blake2b add2b c_hi", runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  .letValue (.bind "rot")
    (.array
      [.call "UInt8::join7" (some []) [.var "p7", .var "p0"],
       .call "UInt8::join7" (some []) [.var "p0", .var "p1"],
       .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
       .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
       .call "UInt8::join7" (some []) [.var "p3", .var "p4"],
       .call "UInt8::join7" (some []) [.var "p4", .var "p5"],
       .call "UInt8::join7" (some []) [.var "p5", .var "p6"],
       .call "UInt8::join7" (some []) [.var "p6", .var "p7"]]) <|
  .tuple [.var "res", .var "rot"]

private def b2GFnBody : Aiur.Generic.Expr F :=
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "Blake2b512::add3_xor_rotr32" (some []) [.var "a", .var "b", .var "x", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "Blake2b512::add2_xor_rotr24" (some []) [.var "c", .var "d", .var "b"]) <|
  .letValue (.tuple [.bind "a", .bind "d"])
    (.call "Blake2b512::add3_xor_rotr16" (some []) [.var "a", .var "b", .var "y", .var "d"]) <|
  .letValue (.tuple [.bind "c", .bind "b"])
    (.call "Blake2b512::add2_xor_rotr63" (some []) [.var "c", .var "d", .var "b"]) <|
  .array [.var "a", .var "b", .var "c", .var "d"]

private def b2RoundBody : Aiur.Generic.Expr F :=
  .letValue (.array [.bind "v0", .bind "v4", .bind "v8", .bind "v12"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 0, .index (.var "v") 4, .index (.var "v") 8, .index (.var "v") 12,
       .index (.var "m") 0, .index (.var "m") 1]) <|
  .letValue (.array [.bind "v1", .bind "v5", .bind "v9", .bind "v13"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 1, .index (.var "v") 5, .index (.var "v") 9, .index (.var "v") 13,
       .index (.var "m") 2, .index (.var "m") 3]) <|
  .letValue (.array [.bind "v2", .bind "v6", .bind "v10", .bind "v14"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 2, .index (.var "v") 6, .index (.var "v") 10, .index (.var "v") 14,
       .index (.var "m") 4, .index (.var "m") 5]) <|
  .letValue (.array [.bind "v3", .bind "v7", .bind "v11", .bind "v15"])
    (.call "Blake2b512::g_fn" (some [])
      [.index (.var "v") 3, .index (.var "v") 7, .index (.var "v") 11, .index (.var "v") 15,
       .index (.var "m") 6, .index (.var "m") 7]) <|
  .letValue (.array [.bind "v0", .bind "v5", .bind "v10", .bind "v15"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v0", .var "v5", .var "v10", .var "v15", .index (.var "m") 8, .index (.var "m") 9]) <|
  .letValue (.array [.bind "v1", .bind "v6", .bind "v11", .bind "v12"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v1", .var "v6", .var "v11", .var "v12", .index (.var "m") 10, .index (.var "m") 11]) <|
  .letValue (.array [.bind "v2", .bind "v7", .bind "v8", .bind "v13"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v2", .var "v7", .var "v8", .var "v13", .index (.var "m") 12, .index (.var "m") 13]) <|
  .letValue (.array [.bind "v3", .bind "v4", .bind "v9", .bind "v14"])
    (.call "Blake2b512::g_fn" (some [])
      [.var "v3", .var "v4", .var "v9", .var "v14", .index (.var "m") 14, .index (.var "m") 15]) <|
  .array [.var "v0", .var "v1", .var "v2", .var "v3",
          .var "v4", .var "v5", .var "v6", .var "v7",
          .var "v8", .var "v9", .var "v10", .var "v11",
          .var "v12", .var "v13", .var "v14", .var "v15"]

private def b2IvBody : Aiur.Generic.Expr F :=
  .array (blake2bIvWordBytes.map fun bs => .array (bs.map gByte))

private def b2PermM (idxs : List Nat) : Aiur.Generic.Expr F :=
  .array (idxs.map fun i => .index (.var "m") i)

private def b2CompressBody : Aiur.Generic.Expr F :=
  .letValue (.bind "iv_w") (.call "Blake2b512::iv" (some []) []) <|
  .letValue (.bind "v12")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 4, .var "t_lo"]) <|
  .letValue (.bind "v13")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 5, .var "t_hi"]) <|
  .letValue (.bind "f0")
    (.matchValue (.var "is_last")
      [ (.literal (0 : F), .global "UInt64::ZERO" (some (.array .field 8)))
      , (.wildcard, .global "UInt64::MAX" (some (.array .field 8))) ]) <|
  .letValue (.bind "v14")
    (.call "Blake2b512::u64_xor" (some []) [.index (.var "iv_w") 6, .var "f0"]) <|
  .letValue (.bind "v")
    (.builtin (.ascribe (.array (.array .field 8) 16))
      [.array
        [.index (.var "h") 0, .index (.var "h") 1, .index (.var "h") 2, .index (.var "h") 3,
         .index (.var "h") 4, .index (.var "h") 5, .index (.var "h") 6, .index (.var "h") 7,
         .index (.var "iv_w") 0, .index (.var "iv_w") 1, .index (.var "iv_w") 2, .index (.var "iv_w") 3,
         .var "v12", .var "v13", .var "v14", .index (.var "iv_w") 7]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0]]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"]) <|
  .letValue (.bind "v") (.call "Blake2b512::blake2b_round" (some [])
    [.var "v", b2PermM [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3]]) <|
  .array ((List.range 8).map fun i =>
    .call "Blake2b512::u64_xor" (some [])
      [.index (.var "h") i,
       .call "Blake2b512::u64_xor" (some []) [.index (.var "v") i, .index (.var "v") (i + 8)]])

/-- World hypothesis for a Formal Aiur world containing `Aiur.Library.Blake2b512` atop
`Blake3LibraryWorld` (reusing its `UInt8` maps and helper functions). -/
structure Blake2b512LibraryWorld (world : World F) : Prop where
  b3 : Blake3LibraryWorld world
  const_bytes : ∀ n ∈ blake2bByteNums,
    world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F))
  const_u64_zero : world.constant "UInt64::ZERO" (.array .field 8) =
    .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8)
  const_u64_max : world.constant "UInt64::MAX" (.array .field 8) =
    .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8)
  lo32 : WorldHasFn world "Blake2b512::lo32" ["w"] b2Lo32Body
  hi32 : WorldHasFn world "Blake2b512::hi32" ["w"] b2Hi32Body
  u64_xor : WorldHasFn world "Blake2b512::u64_xor" ["a", "b"] b2U64XorBody
  add3_xor_rotr32 : WorldHasFn world "Blake2b512::add3_xor_rotr32" ["a", "b", "x", "d"] b2Add3XorRotr32Body
  add2_xor_rotr24 : WorldHasFn world "Blake2b512::add2_xor_rotr24" ["c", "d", "b"] b2Add2XorRotr24Body
  add3_xor_rotr16 : WorldHasFn world "Blake2b512::add3_xor_rotr16" ["a", "b", "y", "d"] b2Add3XorRotr16Body
  add2_xor_rotr63 : WorldHasFn world "Blake2b512::add2_xor_rotr63" ["c", "d", "b"] b2Add2XorRotr63Body
  g_fn : WorldHasFn world "Blake2b512::g_fn" ["a", "b", "c", "d", "x", "y"] b2GFnBody
  blake2b_round : WorldHasFn world "Blake2b512::blake2b_round" ["v", "m"] b2RoundBody
  iv : WorldHasFn world "Blake2b512::iv" [] b2IvBody
  compress : WorldHasFn world "Blake2b512::compress" ["h", "m", "t_lo", "t_hi", "is_last"] b2CompressBody

/-- Computable checker verifying all constants and all 11 elaborated `Blake2b512::*` functions. -/
def checkBlake2b512Functions (s : Generic.Source F) : Bool :=
  let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr F) : Bool :=
    match s.program.findFunction? nm with
    | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
    | none => false
  let checkBytes : Bool :=
    blake2bByteNums.all fun n =>
      match elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
      | .ok p => p == .literal (n : F)
      | .error _ => false
  let checkU64Zero : Bool :=
    match elaborateConst s.program "UInt64::ZERO" (.array .field 8) with
    | .ok p => p == .repeat (.global "UInt8::BYTE_0" (some .field)) 8
    | .error _ => false
  let checkU64Max : Bool :=
    match elaborateConst s.program "UInt64::MAX" (.array .field 8) with
    | .ok p => p == .repeat (.global "UInt8::BYTE_255" (some .field)) 8
    | .error _ => false
  checkBytes && checkU64Zero && checkU64Max &&
  checkFn "Blake2b512::lo32" ["w"] b2Lo32Body &&
  checkFn "Blake2b512::hi32" ["w"] b2Hi32Body &&
  checkFn "Blake2b512::u64_xor" ["a", "b"] b2U64XorBody &&
  checkFn "Blake2b512::add3_xor_rotr32" ["a", "b", "x", "d"] b2Add3XorRotr32Body &&
  checkFn "Blake2b512::add2_xor_rotr24" ["c", "d", "b"] b2Add2XorRotr24Body &&
  checkFn "Blake2b512::add3_xor_rotr16" ["a", "b", "y", "d"] b2Add3XorRotr16Body &&
  checkFn "Blake2b512::add2_xor_rotr63" ["c", "d", "b"] b2Add2XorRotr63Body &&
  checkFn "Blake2b512::g_fn" ["a", "b", "c", "d", "x", "y"] b2GFnBody &&
  checkFn "Blake2b512::blake2b_round" ["v", "m"] b2RoundBody &&
  checkFn "Blake2b512::iv" [] b2IvBody &&
  checkFn "Blake2b512::compress" ["h", "m", "t_lo", "t_hi", "is_last"] b2CompressBody

/-- Complete executable world check for `Aiur.Library.Blake2b512` (atop `checkBlake3World`). -/
def checkBlake2b512World (s : Generic.Source F) : Bool :=
  checkBlake3World s && checkBlake2b512Functions s

theorem blake2b512LibraryWorld_of_check {s : Generic.Source F}
    (h : checkBlake2b512World s = true) : Blake2b512LibraryWorld s.world := by
  simp only [checkBlake2b512World, Bool.and_eq_true] at h
  obtain ⟨hb3, hfn⟩ := h
  have b3 := blake3LibraryWorld_of_check hb3
  simp only [checkBlake2b512Functions, Bool.and_eq_true, and_assoc] at hfn
  obtain ⟨hBytes, hU64Z, hU64M,
    hLo, hHi, hXor, hA3_32, hA2_24, hA3_16, hA2_63, hG, hRnd, hIv, hComp⟩ := hfn
  have constBytes : ∀ n ∈ blake2bByteNums,
      s.world.constant s!"UInt8::BYTE_{n}" .field = .ok (.literal (n : F)) := by
    intro n hn
    have hall := List.all_eq_true.mp hBytes n hn
    cases hel : elaborateConst s.program s!"UInt8::BYTE_{n}" .field with
    | error _ => rw [hel] at hall; cases hall
    | ok p =>
      rw [hel] at hall
      have hp : p = .literal (n : F) := beq_iff_eq.mp hall
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  have constZ : s.world.constant "UInt64::ZERO" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) := by
    cases hel : elaborateConst s.program "UInt64::ZERO" (.array .field 8) with
    | error _ => rw [hel] at hU64Z; cases hU64Z
    | ok p =>
      rw [hel] at hU64Z
      have hp := beq_iff_eq.mp hU64Z
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  have constM : s.world.constant "UInt64::MAX" (.array .field 8) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) := by
    cases hel : elaborateConst s.program "UInt64::MAX" (.array .field 8) with
    | error _ => rw [hel] at hU64M; cases hU64M
    | ok p =>
      rw [hel] at hU64M
      have hp := beq_iff_eq.mp hU64M
      subst hp
      simpa [Generic.Source.world, sourceWorld] using hel
  exact
    { b3 := b3
      const_bytes := constBytes
      const_u64_zero := constZ
      const_u64_max := constM
      lo32 := worldHasFn_of_check s (by decide) hLo
      hi32 := worldHasFn_of_check s (by decide) hHi
      u64_xor := worldHasFn_of_check s (by decide) hXor
      add3_xor_rotr32 := worldHasFn_of_check s (by decide) hA3_32
      add2_xor_rotr24 := worldHasFn_of_check s (by decide) hA2_24
      add3_xor_rotr16 := worldHasFn_of_check s (by decide) hA3_16
      add2_xor_rotr63 := worldHasFn_of_check s (by decide) hA2_63
      g_fn := worldHasFn_of_check s (by decide) hG
      blake2b_round := worldHasFn_of_check s (by decide) hRnd
      iv := worldHasFn_of_check s (by decide) hIv
      compress := worldHasFn_of_check s (by decide) hComp }

end WorldDefs

/-! ## Section 3: Operational `EvalFn` Soundness Proofs -/

section OperationalProofs

variable {F : Type} [Field F] [DecidableEq F]
variable {world : World F} (hc : U32.Compatible F) (lib : Blake2b512LibraryWorld world)

omit [Field F] [DecidableEq F] in
private theorem find_head {k : String} {v : SourceValue F} {rest : Environment F Nat} :
    ((k, v) :: rest).find? (·.1 == k) = some (k, v) := by
  simp

omit [Field F] [DecidableEq F] in
private theorem find_tail {k k' : String} {v r : SourceValue F} {rest : Environment F Nat}
    (hne : (k' == k) = false) (h : rest.find? (·.1 == k) = some (k, r)) :
    ((k', v) :: rest).find? (·.1 == k) = some (k, r) := by
  simp [hne, h]

local macro "find_loc" : tactic =>
  `(tactic| repeat (first | exact find_head | apply find_tail (by decide)))

private theorem evalExpr_idx_var_inv {locals : Environment F Nat} {name : String}
    {v r : SourceValue F} {i : Nat} {h h' : Heap F}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (ev : EvalExpr world [] locals (.index (.var name) i) h r h') :
    projectValue v i = .ok r ∧ h' = h := by
  obtain ⟨inp, dv, hpr⟩ := evalExpr_index_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hlook dv
  exact ⟨hpr, rfl⟩

private theorem evalExpr_call3_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2]) h r h') :
    ∃ v0 v1 v2 h1 h2 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 hm ∧
      EvalFn world name [v0, v1, v2] hm r h' := by
  obtain ⟨vs, hm, args, cal⟩ := evalExpr_call_inv ev
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3
  exact ⟨_, _, _, _, _, _, d0, d1, d2, cal⟩

private theorem evalExpr_call4_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3]) h r h') :
    ∃ v0 v1 v2 v3 h1 h2 h3 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 hm ∧
      EvalFn world name [v0, v1, v2, v3] hm r h' := by
  obtain ⟨vs, hm, args, cal⟩ := evalExpr_call_inv ev
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4
  exact ⟨_, _, _, _, _, _, _, _, d0, d1, d2, d3, cal⟩

private theorem evalExpr_call6_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.call name (some []) [e0, e1, e2, e3, e4, e5]) h r h') :
    ∃ v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm,
      EvalExpr world [] locals e0 h v0 h1 ∧
      EvalExpr world [] locals e1 h1 v1 h2 ∧
      EvalExpr world [] locals e2 h2 v2 h3 ∧
      EvalExpr world [] locals e3 h3 v3 h4 ∧
      EvalExpr world [] locals e4 h4 v4 h5 ∧
      EvalExpr world [] locals e5 h5 v5 hm ∧
      EvalFn world name [v0, v1, v2, v3, v4, v5] hm r h' := by
  obtain ⟨vs, hm, args, cal⟩ := evalExpr_call_inv ev
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, d0, d1, d2, d3, d4, d5, cal⟩

private theorem evalExpr_let_array4_inv {locals : Environment F Nat}
    {x0 x1 x2 x3 : String} {e body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals
      (.letValue (.array [.bind x0, .bind x1, .bind x2, .bind x3]) e body) h r h') :
    ∃ v0 v1 v2 v3 hm,
      EvalExpr world [] locals e h (.tuple [v0, v1, v2, v3]) hm ∧
      EvalExpr world [] ((x0, v0) :: (x1, v1) :: (x2, v2) :: (x3, v3) :: locals) body hm r h' := by
  cases ev with
  | letValue de hmt db =>
    rename_i v hm bs
    cases v with
    | tuple vs =>
      simp only [World.matchPattern, matchPatternWith] at hmt
      rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
        simp [matchListWith, matchPatternWith, bind, Except.bind, pure, Except.pure] at hmt
      subst hmt
      exact ⟨v0, v1, v2, v3, hm, de, db⟩
    | field _ | ptr _ _ | construct _ _ _ =>
      simp [World.matchPattern, matchPatternWith] at hmt

omit [DecidableEq F] in
private theorem proj_u64v {w : UInt64} {i : Nat} (hi : i < 8) :
    projectValue (u64v (F := F) w) i = .ok (bv (u64b w i)) := by
  rw [u64v_eq]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [DecidableEq F] in
private theorem proj_digest64V (d : Digest64) (i : Nat) (hi : i < 8) :
    projectValue (digest64V (F := F) d) i =
      .ok (u64v ((#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7])[i]'hi)) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

omit [DecidableEq F] in
private theorem proj_block128V (m : Block) (i : Nat) (hi : i < 16) :
    projectValue (block128V (F := F) m) i =
      .ok (u64v ((#[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                    m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15])[i]'hi)) := by
  interval_cases i <;> rfl

omit [DecidableEq F] in
private theorem proj_state16V (s : State) (i : Nat) (hi : i < 16) :
    projectValue (state16V (F := F) s) i =
      .ok (u64v ((#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                    s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15])[i]'hi)) := by
  interval_cases i <;> rfl

private theorem ok_inj {α β : Type*} {a b : β} (h : (Except.ok a : Except α β) = .ok b) : a = b :=
  Except.ok.inj h

include lib in
private theorem eval_gByte (n : Nat) (hn : n ∈ blake2bByteNums)
    {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (gByte n) h r h') :
    r = .field (n : F) ∧ h' = h := by
  cases ev with
  | global lookup interp val =>
    simp only [Ty.subst] at lookup
    rw [lib.const_bytes n hn] at lookup
    cases lookup
    simp only [Consts.toExpr, pure, Except.pure] at interp
    cases interp
    exact evalExpr_literal_inv val

include lib in
private theorem eval_global_u64Zero {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.global "UInt64::ZERO" (some (.array .field 8))) h r h') :
    r = u64v 0 ∧ h' = h := by
  cases ev with
  | global lookup interp val =>
    simp only [Ty.subst] at lookup
    rw [lib.const_u64_zero] at lookup
    cases lookup
    have hto : Consts.toExpr (.repeat (.global "UInt8::BYTE_0" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interp
    cases interp
    cases val with
    | «repeat» dv =>
      obtain ⟨rfl, rfl⟩ := eval_gByte lib 0 (by decide) dv
      have hu : u64OfBytes 0 0 0 0 0 0 0 0 = 0 := by decide
      rw [← hu, u64v_ofBytes]
      exact ⟨rfl, rfl⟩

include lib in
private theorem eval_global_u64Max {locals : Environment F Nat} {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (.global "UInt64::MAX" (some (.array .field 8))) h r h') :
    r = u64v 0xffffffffffffffff ∧ h' = h := by
  cases ev with
  | global lookup interp val =>
    simp only [Ty.subst] at lookup
    rw [lib.const_u64_max] at lookup
    cases lookup
    have hto : Consts.toExpr (.repeat (.global "UInt8::BYTE_255" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interp
    cases interp
    cases val with
    | «repeat» dv =>
      obtain ⟨rfl, rfl⟩ := eval_gByte lib 255 (by decide) dv
      have hu : u64OfBytes 255 255 255 255 255 255 255 255 = 0xffffffffffffffff := by decide
      rw [← hu, u64v_ofBytes]
      exact ⟨rfl, rfl⟩

/-! ### `Blake2b512::{lo32, hi32, u64_xor, iv}` -/

include lib in
theorem eval_lo32 {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::lo32" [u64v w] h r h') :
    r = .field ((w.toUInt32.toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.lo32 rfl ev
  unfold b2Lo32Body at body
  obtain ⟨_, _, _, da2, dm3, opa3⟩ := evalExpr_binary_inv body
  obtain ⟨_, _, _, da1, dm2, opa2⟩ := evalExpr_binary_inv da2
  obtain ⟨_, _, _, df0, dm1, opa1⟩ := evalExpr_binary_inv da1
  obtain ⟨_, _, _, dl1, df1, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨_, _, _, dl2, df2, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨_, _, _, dl3, df3, opm3⟩ := evalExpr_binary_inv dm3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl3
  obtain ⟨_, _, di0, ev0⟩ := evalExpr_call1_inv df0
  obtain ⟨_, _, di1, ev1⟩ := evalExpr_call1_inv df1
  obtain ⟨_, _, di2, ev2⟩ := evalExpr_call1_inv df2
  obtain ⟨_, _, di3, ev3⟩ := evalExpr_call1_inv df3
  obtain ⟨pr0, rfl⟩ := evalExpr_idx_var_inv find_head di0
  obtain ⟨pr1, rfl⟩ := evalExpr_idx_var_inv find_head di1
  obtain ⟨pr2, rfl⟩ := evalExpr_idx_var_inv find_head di2
  obtain ⟨pr3, rfl⟩ := evalExpr_idx_var_inv find_head di3
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr0)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr1)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr2)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr3)
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev0
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev1
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev2
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev3
  obtain rfl := binop_mul opm1; obtain rfl := binop_add opa1
  obtain rfl := binop_mul opm2; obtain rfl := binop_add opa2
  obtain rfl := binop_mul opm3; obtain rfl := binop_add opa3
  refine ⟨?_, rfl⟩
  rw [u64_lo32_toNat]; congr 1; push_cast; ring

include lib in
theorem eval_hi32 {w : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::hi32" [u64v w] h r h') :
    r = .field (((w >>> 32).toUInt32.toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.hi32 rfl ev
  unfold b2Hi32Body at body
  obtain ⟨_, _, _, da2, dm3, opa3⟩ := evalExpr_binary_inv body
  obtain ⟨_, _, _, da1, dm2, opa2⟩ := evalExpr_binary_inv da2
  obtain ⟨_, _, _, df4, dm1, opa1⟩ := evalExpr_binary_inv da1
  obtain ⟨_, _, _, dl1, df5, opm1⟩ := evalExpr_binary_inv dm1
  obtain ⟨_, _, _, dl2, df6, opm2⟩ := evalExpr_binary_inv dm2
  obtain ⟨_, _, _, dl3, df7, opm3⟩ := evalExpr_binary_inv dm3
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl1
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl2
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dl3
  obtain ⟨_, _, di4, ev4⟩ := evalExpr_call1_inv df4
  obtain ⟨_, _, di5, ev5⟩ := evalExpr_call1_inv df5
  obtain ⟨_, _, di6, ev6⟩ := evalExpr_call1_inv df6
  obtain ⟨_, _, di7, ev7⟩ := evalExpr_call1_inv df7
  obtain ⟨pr4, rfl⟩ := evalExpr_idx_var_inv find_head di4
  obtain ⟨pr5, rfl⟩ := evalExpr_idx_var_inv find_head di5
  obtain ⟨pr6, rfl⟩ := evalExpr_idx_var_inv find_head di6
  obtain ⟨pr7, rfl⟩ := evalExpr_idx_var_inv find_head di7
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr4)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr5)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr6)
  obtain rfl := ok_inj ((proj_u64v (w := w) (by decide)).symm.trans pr7)
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev4
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev5
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev6
  obtain ⟨rfl, rfl⟩ := eval_u8_to_field lib.b3 ev7
  obtain rfl := binop_mul opm1; obtain rfl := binop_add opa1
  obtain rfl := binop_mul opm2; obtain rfl := binop_add opa2
  obtain rfl := binop_mul opm3; obtain rfl := binop_add opa3
  refine ⟨?_, rfl⟩
  rw [u64_hi32_toNat]; congr 1; push_cast; ring

include hc lib in
theorem eval_u64_xor {a b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::u64_xor" [u64v a, u64v b] h r h') :
    r = u64v (a ^^^ b) ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.u64_xor rfl ev
  unfold b2U64XorBody at body
  cases body with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  have step : ∀ {i : Nat} (hi : i < 8) {hb he : Heap F} {u : SourceValue F},
      EvalExpr world [] [("a", u64v a), ("b", u64v b)]
        (.call "UInt8::xor" (some []) [.index (.var "a") i, .index (.var "b") i]) hb u he →
      u = bv (u64b a i ^^^ u64b b i) ∧ he = hb := by
    intro i hi hb he u dc
    obtain ⟨_, _, _, _, da, db, evx⟩ := evalExpr_call2_inv dc
    obtain ⟨pa, rfl⟩ := evalExpr_idx_var_inv find_head da
    obtain rfl := ok_inj ((proj_u64v (w := a) hi).symm.trans pa)
    obtain ⟨pb, rfl⟩ := evalExpr_idx_var_inv (by find_loc) db
    obtain rfl := ok_inj ((proj_u64v (w := b) hi).symm.trans pb)
    exact eval_u8_xor hc lib.b3 evx
  obtain ⟨rfl, rfl⟩ := step (i := 0) (by decide) d0
  obtain ⟨rfl, rfl⟩ := step (i := 1) (by decide) d1
  obtain ⟨rfl, rfl⟩ := step (i := 2) (by decide) d2
  obtain ⟨rfl, rfl⟩ := step (i := 3) (by decide) d3
  obtain ⟨rfl, rfl⟩ := step (i := 4) (by decide) d4
  obtain ⟨rfl, rfl⟩ := step (i := 5) (by decide) d5
  obtain ⟨rfl, rfl⟩ := step (i := 6) (by decide) d6
  obtain ⟨rfl, rfl⟩ := step (i := 7) (by decide) d7
  rw [← u64_xor_bytes a b, u64v_ofBytes]
  exact ⟨rfl, rfl⟩

include lib in
theorem eval_iv {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::iv" [] h r h') :
    r = digest64V iv ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.iv rfl ev
  unfold b2IvBody blake2bIvWordBytes at body
  have wordStep : ∀ (b0 b1 b2 b3 b4 b5 b6 b7 : Nat) (w : UInt64)
      (h0 : b0 ∈ blake2bByteNums) (h1 : b1 ∈ blake2bByteNums) (h2 : b2 ∈ blake2bByteNums)
      (h3 : b3 ∈ blake2bByteNums) (h4 : b4 ∈ blake2bByteNums) (h5 : b5 ∈ blake2bByteNums)
      (h6 : b6 ∈ blake2bByteNums) (h7 : b7 ∈ blake2bByteNums)
      (hw : u64OfBytes (UInt8.ofNat b0) (UInt8.ofNat b1) (UInt8.ofNat b2) (UInt8.ofNat b3)
              (UInt8.ofNat b4) (UInt8.ofNat b5) (UInt8.ofNat b6) (UInt8.ofNat b7) = w)
      (hl0 : b0 < 256) (hl1 : b1 < 256) (hl2 : b2 < 256) (hl3 : b3 < 256)
      (hl4 : b4 < 256) (hl5 : b5 < 256) (hl6 : b6 < 256) (hl7 : b7 < 256)
      {hb he : Heap F} {u : SourceValue F},
      EvalExpr world [] []
        (.array [gByte b0, gByte b1, gByte b2, gByte b3,
                 gByte b4, gByte b5, gByte b6, gByte b7]) hb u he →
      u = u64v w ∧ he = hb := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 w h0 h1 h2 h3 h4 h5 h6 h7 hw
      hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7 hb he u de
    cases de with | array as =>
    cases as with | cons e0 a1 =>
    cases a1 with | cons e1 a2 =>
    cases a2 with | cons e2 a3 =>
    cases a3 with | cons e3 a4 =>
    cases a4 with | cons e4 a5 =>
    cases a5 with | cons e5 a6 =>
    cases a6 with | cons e6 a7 =>
    cases a7 with | cons e7 a8 =>
    cases a8
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b0 h0 e0
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b1 h1 e1
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b2 h2 e2
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b3 h3 e3
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b4 h4 e4
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b5 h5 e5
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b6 h6 e6
    obtain ⟨rfl, rfl⟩ := eval_gByte lib b7 h7 e7
    rw [← hw, u64v_ofBytes]
    simp only [bv, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hl0, Nat.mod_eq_of_lt hl1,
      Nat.mod_eq_of_lt hl2, Nat.mod_eq_of_lt hl3, Nat.mod_eq_of_lt hl4,
      Nat.mod_eq_of_lt hl5, Nat.mod_eq_of_lt hl6, Nat.mod_eq_of_lt hl7, and_self]
  cases body with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  obtain ⟨rfl, rfl⟩ := wordStep 8 201 188 243 103 230 9 106 iv.w0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d0
  obtain ⟨rfl, rfl⟩ := wordStep 59 167 202 132 133 174 103 187 iv.w1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d1
  obtain ⟨rfl, rfl⟩ := wordStep 43 248 148 254 114 243 110 60 iv.w2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d2
  obtain ⟨rfl, rfl⟩ := wordStep 241 54 29 95 58 245 79 165 iv.w3
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d3
  obtain ⟨rfl, rfl⟩ := wordStep 209 130 230 173 127 82 14 81 iv.w4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d4
  obtain ⟨rfl, rfl⟩ := wordStep 31 108 62 43 140 104 5 155 iv.w5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d5
  obtain ⟨rfl, rfl⟩ := wordStep 107 189 65 251 171 217 131 31 iv.w6
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d6
  obtain ⟨rfl, rfl⟩ := wordStep 121 33 126 19 25 205 224 91 iv.w7
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d7
  exact ⟨rfl, rfl⟩

/-! ### Fused 64-Bit Add + XOR + Rotate Helpers -/

include lib in
private theorem evalU64WordFields_heap {locals : Environment F Nat} {v : String} {w : UInt64}
    (hv : locals.find? (·.1 == v) = some (v, u64v w))
    {h h' : Heap F} {r : SourceValue F}
    (ev : EvalExpr world [] locals (u64WordFieldsExpr v) h r h') : h' = h := by
  unfold u64WordFieldsExpr at ev
  cases ev with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  have step : ∀ {i : Nat} {hb he : Heap F} {u : SourceValue F},
      EvalExpr world [] locals (u8f (.index (.var v) i)) hb u he → he = hb := by
    intro i hb he u dc
    obtain ⟨_, _, di, evc⟩ := evalExpr_call1_inv dc
    obtain ⟨-, rfl⟩ := evalExpr_idx_var_inv hv di
    exact (eval_u8_to_field lib.b3 evc).2
  rw [step d7, step d6, step d5, step d4, step d3, step d2, step d1, step d0]

private theorem evalArray8_vars_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F}
    {h h' : Heap F}
    (h0 : locals.find? (·.1 == n0) = some (n0, v0))
    (h1 : locals.find? (·.1 == n1) = some (n1, v1))
    (h2 : locals.find? (·.1 == n2) = some (n2, v2))
    (h3 : locals.find? (·.1 == n3) = some (n3, v3))
    (h4 : locals.find? (·.1 == n4) = some (n4, v4))
    (h5 : locals.find? (·.1 == n5) = some (n5, v5))
    (h6 : locals.find? (·.1 == n6) = some (n6, v6))
    (h7 : locals.find? (·.1 == n7) = some (n7, v7))
    (ev : EvalExpr world [] locals
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h r h') :
    r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] ∧ h' = h := by
  cases ev with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 d0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 d1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 d2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 d3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h4 d4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h5 d5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h6 d6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h7 d7
  exact ⟨rfl, rfl⟩

include hc lib in
private theorem evalXorCheckStep_inv {locals : Environment F Nat}
    {vname : String} {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {xi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hw : locals.find? (·.1 == vname) = some (vname, u64v w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind xi, .bind ri])
        (.call "UInt8::xor_check_right" (some [])
          [.index (.var vname) i, .index (.var "raw") i])
        body) h r h') :
    ∃ b : UInt8,
      EvalExpr world [] ((xi, bv (u64b w i ^^^ b)) :: (ri, bv b) :: locals) body h r h' := by
  obtain ⟨vx, vr, hm, dc, db⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨u0, u1, h1, h2, du0, du1, evc⟩ := evalExpr_call2_inv dc
  obtain ⟨pr0, rfl⟩ := evalExpr_idx_var_inv hw du0
  obtain rfl := ok_inj ((proj_u64v (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := evalExpr_idx_var_inv hraw du1
  obtain ⟨b, -, hr, rfl⟩ := eval_u8_xor_check_right hc lib.b3 evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, db⟩

include hc lib in
private theorem evalXorSplit7CheckStep_inv {locals : Environment F Nat}
    {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {pi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    (hw : locals.find? (·.1 == "b") = some ("b", u64v w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : EvalExpr world [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split7_check_right" (some [])
          [.index (.var "b") i, .index (.var "raw") i])
        body) h r h') :
    ∃ b : UInt8,
      EvalExpr world []
        ((pi, .tuple [.field (((u64b w i ^^^ b).toNat / 128 : Nat) : F),
                      .field ((((u64b w i ^^^ b).toNat % 128) * 2 : Nat) : F)]) ::
         (ri, bv b) :: locals) body h r h' := by
  obtain ⟨vp, vr, hm, dc, db⟩ := evalExpr_let_tuple2_inv ev
  obtain ⟨u0, u1, h1, h2, du0, du1, evc⟩ := evalExpr_call2_inv dc
  obtain ⟨pr0, rfl⟩ := evalExpr_idx_var_inv hw du0
  obtain rfl := ok_inj ((proj_u64v (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := evalExpr_idx_var_inv hraw du1
  obtain ⟨b, -, hr, rfl⟩ := eval_u8_xor_split7_check_right hc lib.b3 evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, db⟩

include lib in
private theorem evalJoin7_inv {locals : Environment F Nat} {n0 n1 : String}
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F}
    (h0 : locals.find? (·.1 == n0) = some (n0, .tuple [.field x0, .field x1]))
    (h1 : locals.find? (·.1 == n1) = some (n1, .tuple [.field y0, .field y1]))
    (ev : EvalExpr world [] locals (.call "UInt8::join7" (some []) [.var n0, .var n1]) h r h') :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, _, _, _, d0, d1, evc⟩ := evalExpr_call2_inv ev
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 d0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 d1
  exact eval_u8_join7 lib.b3 evc

include hc lib in
private theorem evalAdd3XorRotr_inv {a b x d : UInt64}
    {xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    (hx_ne_a : ("a" == xName) = false) (hx_ne_b : ("b" == xName) = false)
    (hx_ne_d : (xName == "d") = false)
    (hx_ne_raw : ("raw" == xName) = false) (hx_ne_res : ("res" == xName) = false)
    (hx_ne_clo : ("c_lo" == xName) = false)
    (hx_ne_x : ∀ s ∈ ["x0","r0","x1","r1","x2","r2","x3","r3","x4","r4","x5","r5","x6","r6","x7","r7"],
      (s == xName) = false)
    {r : SourceValue F} {h h' : Heap F}
    (d0 : EvalExpr world [] [("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)]
      (b2Add3XorRotrBody xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7) h r h') :
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 rawV : SourceValue F) (cloF chiF : F),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [u64v (a + b + x), v2] ∧
      EvalExpr world []
        (("c_hi", .field chiF) :: ("c_lo", .field cloF) :: ("res", u64v (a + b + x)) ::
         ("x7", bv (u64b d 7 ^^^ r7)) :: ("r7", bv r7) ::
         ("x6", bv (u64b d 6 ^^^ r6)) :: ("r6", bv r6) ::
         ("x5", bv (u64b d 5 ^^^ r5)) :: ("r5", bv r5) ::
         ("x4", bv (u64b d 4 ^^^ r4)) :: ("r4", bv r4) ::
         ("x3", bv (u64b d 3 ^^^ r3)) :: ("r3", bv r3) ::
         ("x2", bv (u64b d 2 ^^^ r2)) :: ("r2", bv r2) ::
         ("x1", bv (u64b d 1 ^^^ r1)) :: ("r1", bv r1) ::
         ("x0", bv (u64b d 0 ^^^ r0)) :: ("r0", bv r0) ::
         ("raw", rawV) :: [("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)])
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' := by
  have hx0 : ([("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)] :
      Environment F Nat).find? (·.1 == xName) = some (xName, u64v x) :=
    find_tail hx_ne_a (find_tail hx_ne_b find_head)
  have hd0 : ([("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)] :
      Environment F Nat).find? (·.1 == "d") = some ("d", u64v d) :=
    find_tail (by decide) (find_tail (by decide) (find_tail hx_ne_d find_head))
  unfold b2Add3XorRotrBody at d0
  obtain ⟨rawV, _, dhint, d1⟩ := evalExpr_let_bind_inv d0
  obtain ⟨_, dkey⟩ := evalExpr_hint_inv dhint
  cases dkey with | tuple dtargs =>
  cases dtargs with | cons dwfa dt1 =>
  cases dt1 with | cons dwfb dt2 =>
  cases dt2 with | cons dwfx dt3 =>
  cases dt3
  have h1a := evalU64WordFields_heap lib (by find_loc) dwfa
  have h1b := evalU64WordFields_heap lib (by find_loc) dwfb
  have h1x := evalU64WordFields_heap lib hx0 dwfx
  subst h1a; subst h1b; subst h1x
  have hdx : ∀ (l : Environment F Nat),
      (∀ p ∈ l, (p.1 == "d") = false) →
      (l ++ [("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)]).find? (·.1 == "d") =
        some ("d", u64v d) := by
    intro l hl
    induction l with
    | nil => exact hd0
    | cons p rest ih =>
      exact find_tail (hl p (List.mem_cons_self ..))
        (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))
  obtain ⟨r0, d2⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [("raw", rawV)] (by simp)) find_head d1
  obtain ⟨r1, d3⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, ("raw", rawV)] (by simp)) (by find_loc) d2
  obtain ⟨r2, d4⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d3
  obtain ⟨r3, d5⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d4
  obtain ⟨r4, d6⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, _, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d5
  obtain ⟨r5, d7⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, _, _, _, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d6
  obtain ⟨r6, d8⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, _, _, _, _, _, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d7
  obtain ⟨r7, d9⟩ := evalXorCheckStep_inv hc lib (by decide)
    (hdx [_, _, _, _, _, _, _, _, _, _, _, _, _, _, ("raw", rawV)] (by simp)) (by find_loc) d8
  obtain ⟨resV, _, dres, d10⟩ := evalExpr_let_bind_inv d9
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dres
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv r0, bv r1, bv r2, bv r3, bv r4, bv r5, bv r6, bv r7] : SourceValue F) =
      u64v resW := (u64v_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  have hx_at_10 :
      (("res", u64v resW) ::
       ("x7", bv (u64b d 7 ^^^ r7)) :: ("r7", bv r7) ::
       ("x6", bv (u64b d 6 ^^^ r6)) :: ("r6", bv r6) ::
       ("x5", bv (u64b d 5 ^^^ r5)) :: ("r5", bv r5) ::
       ("x4", bv (u64b d 4 ^^^ r4)) :: ("r4", bv r4) ::
       ("x3", bv (u64b d 3 ^^^ r3)) :: ("r3", bv r3) ::
       ("x2", bv (u64b d 2 ^^^ r2)) :: ("r2", bv r2) ::
       ("x1", bv (u64b d 1 ^^^ r1)) :: ("r1", bv r1) ::
       ("x0", bv (u64b d 0 ^^^ r0)) :: ("r0", bv r0) ::
       ("raw", rawV) :: [("a", u64v a), ("b", u64v b), (xName, u64v x), ("d", u64v d)]).find?
        (·.1 == xName) = some (xName, u64v x) :=
    find_tail hx_ne_res <|
    find_tail (hx_ne_x "x7" (by simp)) <| find_tail (hx_ne_x "r7" (by simp)) <|
    find_tail (hx_ne_x "x6" (by simp)) <| find_tail (hx_ne_x "r6" (by simp)) <|
    find_tail (hx_ne_x "x5" (by simp)) <| find_tail (hx_ne_x "r5" (by simp)) <|
    find_tail (hx_ne_x "x4" (by simp)) <| find_tail (hx_ne_x "r4" (by simp)) <|
    find_tail (hx_ne_x "x3" (by simp)) <| find_tail (hx_ne_x "r3" (by simp)) <|
    find_tail (hx_ne_x "x2" (by simp)) <| find_tail (hx_ne_x "r2" (by simp)) <|
    find_tail (hx_ne_x "x1" (by simp)) <| find_tail (hx_ne_x "r1" (by simp)) <|
    find_tail (hx_ne_x "x0" (by simp)) <| find_tail (hx_ne_x "r0" (by simp)) <|
    find_tail hx_ne_raw hx0
  -- c_lo
  obtain ⟨cloV, _, dclo, d11⟩ := evalExpr_let_bind_inv d10
  obtain ⟨_, _, _, dsub_lo, dbase_lo, opdiv_lo⟩ := evalExpr_binary_inv dclo
  obtain ⟨_, _, _, dadd_abx, dlo_res, opsub_lo⟩ := evalExpr_binary_inv dsub_lo
  obtain ⟨_, _, _, dadd_ab, dlo_x, opadd2_lo⟩ := evalExpr_binary_inv dadd_abx
  obtain ⟨_, _, _, dlo_a, dlo_b, opadd1_lo⟩ := evalExpr_binary_inv dadd_ab
  obtain ⟨_, _, dva, eva⟩ := evalExpr_call1_inv dlo_a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dva
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib eva
  obtain ⟨_, _, dvb, evb⟩ := evalExpr_call1_inv dlo_b
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvb
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evb
  obtain rfl := binop_add opadd1_lo
  obtain ⟨_, _, dvx, evx⟩ := evalExpr_call1_inv dlo_x
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx_at_10 dvx
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evx
  obtain rfl := binop_add opadd2_lo
  obtain ⟨_, _, dvres, evres⟩ := evalExpr_call1_inv dlo_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dvres
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evres
  obtain rfl := binop_sub opsub_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_lo
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      hc (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (by simpa using h0)
    omega
  obtain rfl := binop_div hbase_ne opdiv_lo
  set cloF : F :=
    (((a.toUInt32.toNat : F) + (b.toUInt32.toNat : F) + (x.toUInt32.toNat : F)) -
      (resW.toUInt32.toNat : F)) / (4294967296 : F)
  -- assertEq c_lo * (c_lo - 1) * (c_lo - 2) = 0
  obtain ⟨_, _, dass_lo, d12⟩ := evalExpr_let_wildcard_inv d11
  obtain ⟨_, _, _, dpoly_lo, dzero_lo, hlo_eq, _⟩ := evalExpr_assertEq_inv dass_lo
  obtain ⟨_, _, _, dmul1_lo, dsub2_lo, opm2_lo⟩ := evalExpr_binary_inv dpoly_lo
  obtain ⟨_, _, _, dc1_lo, dsub1_lo, opm1_lo⟩ := evalExpr_binary_inv dmul1_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_lo
  obtain ⟨_, _, _, dc2_lo, dlit1_lo, ops1_lo⟩ := evalExpr_binary_inv dsub1_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_lo
  obtain rfl := binop_sub ops1_lo
  obtain rfl := binop_mul opm1_lo
  obtain ⟨_, _, _, dc3_lo, dlit2_lo, ops2_lo⟩ := evalExpr_binary_inv dsub2_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc3_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit2_lo
  obtain rfl := binop_sub ops2_lo
  obtain rfl := binop_mul opm2_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_lo
  have hlo_poly : cloF * (cloF - 1) * (cloF - 2) = 0 := by
    have := Value.field.inj hlo_eq; simpa using this
  -- c_hi
  have hx_at_12 := find_tail (v := .field cloF) hx_ne_clo hx_at_10
  obtain ⟨chiV, _, dchi, d13⟩ := evalExpr_let_bind_inv d12
  obtain ⟨_, _, _, dsub_hi, dbase_hi, opdiv_hi⟩ := evalExpr_binary_inv dchi
  obtain ⟨_, _, _, dadd_abxc, dhi_res, opsub_hi⟩ := evalExpr_binary_inv dsub_hi
  obtain ⟨_, _, _, dadd_abx_hi, dclo_var, opadd3_hi⟩ := evalExpr_binary_inv dadd_abxc
  obtain ⟨_, _, _, dadd_ab_hi, dhi_x, opadd2_hi⟩ := evalExpr_binary_inv dadd_abx_hi
  obtain ⟨_, _, _, dhi_a, dhi_b, opadd1_hi⟩ := evalExpr_binary_inv dadd_ab_hi
  obtain ⟨_, _, dva', eva'⟩ := evalExpr_call1_inv dhi_a
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dva'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib eva'
  obtain ⟨_, _, dvb', evb'⟩ := evalExpr_call1_inv dhi_b
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvb'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evb'
  obtain rfl := binop_add opadd1_hi
  obtain ⟨_, _, dvx', evx'⟩ := evalExpr_call1_inv dhi_x
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hx_at_12 dvx'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evx'
  obtain rfl := binop_add opadd2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dclo_var
  obtain rfl := binop_add opadd3_hi
  obtain ⟨_, _, dvres', evres'⟩ := evalExpr_call1_inv dhi_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvres'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evres'
  obtain rfl := binop_sub opsub_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_hi
  obtain rfl := binop_div hbase_ne opdiv_hi
  set chiF : F :=
    ((((a >>> 32).toUInt32.toNat : F) + ((b >>> 32).toUInt32.toNat : F) +
      ((x >>> 32).toUInt32.toNat : F) + cloF) -
      ((resW >>> 32).toUInt32.toNat : F)) / (4294967296 : F)
  -- assertEq c_hi * (c_hi - 1) * (c_hi - 2) = 0
  obtain ⟨_, _, dass_hi, d14⟩ := evalExpr_let_wildcard_inv d13
  obtain ⟨_, _, _, dpoly_hi, dzero_hi, hhi_eq, _⟩ := evalExpr_assertEq_inv dass_hi
  obtain ⟨_, _, _, dmul1_hi, dsub2_hi, opm2_hi⟩ := evalExpr_binary_inv dpoly_hi
  obtain ⟨_, _, _, dc1_hi, dsub1_hi, opm1_hi⟩ := evalExpr_binary_inv dmul1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_hi
  obtain ⟨_, _, _, dc2_hi, dlit1_hi, ops1_hi⟩ := evalExpr_binary_inv dsub1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_hi
  obtain rfl := binop_sub ops1_hi
  obtain rfl := binop_mul opm1_hi
  obtain ⟨_, _, _, dc3_hi, dlit2_hi, ops2_hi⟩ := evalExpr_binary_inv dsub2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc3_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit2_hi
  obtain rfl := binop_sub ops2_hi
  obtain rfl := binop_mul opm2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_hi
  have hhi_poly : chiF * (chiF - 1) * (chiF - 2) = 0 := by
    have := Value.field.inj hhi_eq; simpa using this
  have hsum : resW = a + b + x :=
    u64_add3_sound hc a b x resW cloF chiF rfl hlo_poly rfl hhi_poly
  obtain ⟨v1, v2, _, dv1, dv2, rfl⟩ := evalExpr_tuple2_inv d14
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv1
  rw [hsum] at dv2 ⊢
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawV, cloF, chiF, hsum, rfl, dv2⟩

include hc lib in
theorem eval_add3_xor_rotr32 {a b x d : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::add3_xor_rotr32" [u64v a, u64v b, u64v x, u64v d] h r h') :
    r = .tuple [u64v (a + b + x), u64v (rotR64 (d ^^^ (a + b + x)) 32)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.add3_xor_rotr32 rfl ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawV, cloF, chiF, hsum, rfl, dv2⟩ :=
    evalAdd3XorRotr_inv hc lib (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      body
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dv2
  have hbx : ∀ k (hk : k < 8), u64b (d ^^^ (a + b + x)) k =
      u64b d k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := fun k hk => by
    rw [u64b_xor d (a + b + x) k hk, ← hsum, u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk]
  rw [← u64_rotr32_bytes (d ^^^ (a + b + x)), u64v_ofBytes]
  simp only [hbx 0 (by decide), hbx 1 (by decide), hbx 2 (by decide), hbx 3 (by decide),
    hbx 4 (by decide), hbx 5 (by decide), hbx 6 (by decide), hbx 7 (by decide)]
  exact ⟨rfl, trivial⟩

include hc lib in
theorem eval_add3_xor_rotr16 {a b y d : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::add3_xor_rotr16" [u64v a, u64v b, u64v y, u64v d] h r h') :
    r = .tuple [u64v (a + b + y), u64v (rotR64 (d ^^^ (a + b + y)) 16)] ∧ h' = h := by
  obtain ⟨_, body⟩ := evalFn_noControl_inv lib.add3_xor_rotr16 rfl ev
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawV, cloF, chiF, hsum, rfl, dv2⟩ :=
    evalAdd3XorRotr_inv hc lib (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      body
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dv2
  have hbx : ∀ k (hk : k < 8), u64b (d ^^^ (a + b + y)) k =
      u64b d k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := fun k hk => by
    rw [u64b_xor d (a + b + y) k hk, ← hsum, u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk]
  rw [← u64_rotr16_bytes (d ^^^ (a + b + y)), u64v_ofBytes]
  simp only [hbx 0 (by decide), hbx 1 (by decide), hbx 2 (by decide), hbx 3 (by decide),
    hbx 4 (by decide), hbx 5 (by decide), hbx 6 (by decide), hbx 7 (by decide)]
  exact ⟨rfl, trivial⟩

include hc lib in
theorem eval_add2_xor_rotr24 {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::add2_xor_rotr24" [u64v c, u64v d, u64v b] h r h') :
    r = .tuple [u64v (c + d), u64v (rotR64 (b ^^^ (c + d)) 24)] ∧ h' = h := by
  obtain ⟨_, d0⟩ := evalFn_noControl_inv lib.add2_xor_rotr24 rfl ev
  unfold b2Add2XorRotr24Body at d0
  obtain ⟨rawV, _, dhint, d1⟩ := evalExpr_let_bind_inv d0
  obtain ⟨_, dkey⟩ := evalExpr_hint_inv dhint
  obtain ⟨_, _, _, dwfc, dwfd, _⟩ := evalExpr_tuple2_inv dkey
  have h1c := evalU64WordFields_heap lib find_head dwfc
  have h1d := evalU64WordFields_heap lib (by find_loc) dwfd
  subst h1c; subst h1d
  obtain ⟨r0, d2⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) find_head d1
  obtain ⟨r1, d3⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, d4⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, d5⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨r4, d6⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d5
  obtain ⟨r5, d7⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d6
  obtain ⟨r6, d8⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d7
  obtain ⟨r7, d9⟩ := evalXorCheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d8
  obtain ⟨resV, _, dres, d10⟩ := evalExpr_let_bind_inv d9
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dres
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv r0, bv r1, bv r2, bv r3, bv r4, bv r5, bv r6, bv r7] : SourceValue F) =
      u64v resW := (u64v_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  -- c_lo
  obtain ⟨cloV, _, dclo, d11⟩ := evalExpr_let_bind_inv d10
  obtain ⟨_, _, _, dsub_lo, dbase_lo, opdiv_lo⟩ := evalExpr_binary_inv dclo
  obtain ⟨_, _, _, dadd_cd, dlo_res, opsub_lo⟩ := evalExpr_binary_inv dsub_lo
  obtain ⟨_, _, _, dlo_c, dlo_d, opadd_lo⟩ := evalExpr_binary_inv dadd_cd
  obtain ⟨_, _, dvc, evc⟩ := evalExpr_call1_inv dlo_c
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvc
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evc
  obtain ⟨_, _, dvd, evd⟩ := evalExpr_call1_inv dlo_d
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvd
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evd
  obtain rfl := binop_add opadd_lo
  obtain ⟨_, _, dvres, evres⟩ := evalExpr_call1_inv dlo_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dvres
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evres
  obtain rfl := binop_sub opsub_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_lo
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      hc (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (by simpa using h0)
    omega
  obtain rfl := binop_div hbase_ne opdiv_lo
  set cloF : F :=
    (((c.toUInt32.toNat : F) + (d.toUInt32.toNat : F)) -
      (resW.toUInt32.toNat : F)) / (4294967296 : F)
  obtain ⟨_, _, dass_lo, d12⟩ := evalExpr_let_wildcard_inv d11
  obtain ⟨_, _, _, dpoly_lo, dzero_lo, hlo_eq, _⟩ := evalExpr_assertEq_inv dass_lo
  obtain ⟨_, _, _, dc1_lo, dsub1_lo, opm_lo⟩ := evalExpr_binary_inv dpoly_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_lo
  obtain ⟨_, _, _, dc2_lo, dlit1_lo, ops1_lo⟩ := evalExpr_binary_inv dsub1_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_lo
  obtain rfl := binop_sub ops1_lo
  obtain rfl := binop_mul opm_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_lo
  have hlo_poly : cloF * (cloF - 1) = 0 := by
    have := Value.field.inj hlo_eq; simpa using this
  -- c_hi
  obtain ⟨chiV, _, dchi, d13⟩ := evalExpr_let_bind_inv d12
  obtain ⟨_, _, _, dsub_hi, dbase_hi, opdiv_hi⟩ := evalExpr_binary_inv dchi
  obtain ⟨_, _, _, dadd_cdc, dhi_res, opsub_hi⟩ := evalExpr_binary_inv dsub_hi
  obtain ⟨_, _, _, dadd_cd_hi, dclo_var, opadd2_hi⟩ := evalExpr_binary_inv dadd_cdc
  obtain ⟨_, _, _, dhi_c, dhi_d, opadd1_hi⟩ := evalExpr_binary_inv dadd_cd_hi
  obtain ⟨_, _, dvc', evc'⟩ := evalExpr_call1_inv dhi_c
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvc'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evc'
  obtain ⟨_, _, dvd', evd'⟩ := evalExpr_call1_inv dhi_d
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvd'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evd'
  obtain rfl := binop_add opadd1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dclo_var
  obtain rfl := binop_add opadd2_hi
  obtain ⟨_, _, dvres', evres'⟩ := evalExpr_call1_inv dhi_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvres'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evres'
  obtain rfl := binop_sub opsub_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_hi
  obtain rfl := binop_div hbase_ne opdiv_hi
  set chiF : F :=
    ((((c >>> 32).toUInt32.toNat : F) + ((d >>> 32).toUInt32.toNat : F) + cloF) -
      ((resW >>> 32).toUInt32.toNat : F)) / (4294967296 : F)
  obtain ⟨_, _, dass_hi, d14⟩ := evalExpr_let_wildcard_inv d13
  obtain ⟨_, _, _, dpoly_hi, dzero_hi, hhi_eq, _⟩ := evalExpr_assertEq_inv dass_hi
  obtain ⟨_, _, _, dc1_hi, dsub1_hi, opm_hi⟩ := evalExpr_binary_inv dpoly_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_hi
  obtain ⟨_, _, _, dc2_hi, dlit1_hi, ops1_hi⟩ := evalExpr_binary_inv dsub1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_hi
  obtain rfl := binop_sub ops1_hi
  obtain rfl := binop_mul opm_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_hi
  have hhi_poly : chiF * (chiF - 1) = 0 := by
    have := Value.field.inj hhi_eq; simpa using this
  have hsum : resW = c + d :=
    u64_add2_sound hc c d resW cloF chiF rfl hlo_poly rfl hhi_poly
  obtain ⟨v1, v2, _, dv1, dv2, rfl⟩ := evalExpr_tuple2_inv d14
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv1
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dv2
  have hbx : ∀ k (hk : k < 8), u64b (b ^^^ (c + d)) k =
      u64b b k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := fun k hk => by
    rw [u64b_xor b (c + d) k hk, ← hsum, u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk]
  rw [hsum, ← u64_rotr24_bytes (b ^^^ (c + d)), u64v_ofBytes]
  simp only [hbx 0 (by decide), hbx 1 (by decide), hbx 2 (by decide), hbx 3 (by decide),
    hbx 4 (by decide), hbx 5 (by decide), hbx 6 (by decide), hbx 7 (by decide)]
  exact ⟨rfl, trivial⟩

include hc lib in
theorem eval_add2_xor_rotr63 {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::add2_xor_rotr63" [u64v c, u64v d, u64v b] h r h') :
    r = .tuple [u64v (c + d), u64v (rotR64 (b ^^^ (c + d)) 63)] ∧ h' = h := by
  obtain ⟨_, d0⟩ := evalFn_noControl_inv lib.add2_xor_rotr63 rfl ev
  unfold b2Add2XorRotr63Body at d0
  obtain ⟨rawV, _, dhint, d1⟩ := evalExpr_let_bind_inv d0
  obtain ⟨_, dkey⟩ := evalExpr_hint_inv dhint
  obtain ⟨_, _, _, dwfc, dwfd, _⟩ := evalExpr_tuple2_inv dkey
  have h1c := evalU64WordFields_heap lib find_head dwfc
  have h1d := evalU64WordFields_heap lib (by find_loc) dwfd
  subst h1c; subst h1d
  obtain ⟨r0, d2⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) find_head d1
  obtain ⟨r1, d3⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, d4⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, d5⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨r4, d6⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d5
  obtain ⟨r5, d7⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d6
  obtain ⟨r6, d8⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d7
  obtain ⟨r7, d9⟩ := evalXorSplit7CheckStep_inv hc lib (by decide) (by find_loc) (by find_loc) d8
  obtain ⟨resV, _, dres, d10⟩ := evalExpr_let_bind_inv d9
  obtain ⟨rfl, rfl⟩ := evalArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dres
  let resW : UInt64 := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv r0, bv r1, bv r2, bv r3, bv r4, bv r5, bv r6, bv r7] : SourceValue F) =
      u64v resW := (u64v_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  -- c_lo
  obtain ⟨cloV, _, dclo, d11⟩ := evalExpr_let_bind_inv d10
  obtain ⟨_, _, _, dsub_lo, dbase_lo, opdiv_lo⟩ := evalExpr_binary_inv dclo
  obtain ⟨_, _, _, dadd_cd, dlo_res, opsub_lo⟩ := evalExpr_binary_inv dsub_lo
  obtain ⟨_, _, _, dlo_c, dlo_d, opadd_lo⟩ := evalExpr_binary_inv dadd_cd
  obtain ⟨_, _, dvc, evc⟩ := evalExpr_call1_inv dlo_c
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvc
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evc
  obtain ⟨_, _, dvd, evd⟩ := evalExpr_call1_inv dlo_d
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvd
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evd
  obtain rfl := binop_add opadd_lo
  obtain ⟨_, _, dvres, evres⟩ := evalExpr_call1_inv dlo_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dvres
  obtain ⟨rfl, rfl⟩ := eval_lo32 lib evres
  obtain rfl := binop_sub opsub_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_lo
  have hbase_ne : (4294967296 : F) ≠ 0 := by
    intro h0
    have heq : (4294967296 : Nat) = 0 :=
      hc (show (4294967296 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (show (0 : Nat) < 3 * U32.base by unfold U32.base; omega)
         (by simpa using h0)
    omega
  obtain rfl := binop_div hbase_ne opdiv_lo
  set cloF : F :=
    (((c.toUInt32.toNat : F) + (d.toUInt32.toNat : F)) -
      (resW.toUInt32.toNat : F)) / (4294967296 : F)
  obtain ⟨_, _, dass_lo, d12⟩ := evalExpr_let_wildcard_inv d11
  obtain ⟨_, _, _, dpoly_lo, dzero_lo, hlo_eq, _⟩ := evalExpr_assertEq_inv dass_lo
  obtain ⟨_, _, _, dc1_lo, dsub1_lo, opm_lo⟩ := evalExpr_binary_inv dpoly_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_lo
  obtain ⟨_, _, _, dc2_lo, dlit1_lo, ops1_lo⟩ := evalExpr_binary_inv dsub1_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_lo
  obtain rfl := binop_sub ops1_lo
  obtain rfl := binop_mul opm_lo
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_lo
  have hlo_poly : cloF * (cloF - 1) = 0 := by
    have := Value.field.inj hlo_eq; simpa using this
  -- c_hi
  obtain ⟨chiV, _, dchi, d13⟩ := evalExpr_let_bind_inv d12
  obtain ⟨_, _, _, dsub_hi, dbase_hi, opdiv_hi⟩ := evalExpr_binary_inv dchi
  obtain ⟨_, _, _, dadd_cdc, dhi_res, opsub_hi⟩ := evalExpr_binary_inv dsub_hi
  obtain ⟨_, _, _, dadd_cd_hi, dclo_var, opadd2_hi⟩ := evalExpr_binary_inv dadd_cdc
  obtain ⟨_, _, _, dhi_c, dhi_d, opadd1_hi⟩ := evalExpr_binary_inv dadd_cd_hi
  obtain ⟨_, _, dvc', evc'⟩ := evalExpr_call1_inv dhi_c
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvc'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evc'
  obtain ⟨_, _, dvd', evd'⟩ := evalExpr_call1_inv dhi_d
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvd'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evd'
  obtain rfl := binop_add opadd1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dclo_var
  obtain rfl := binop_add opadd2_hi
  obtain ⟨_, _, dvres', evres'⟩ := evalExpr_call1_inv dhi_res
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dvres'
  obtain ⟨rfl, rfl⟩ := eval_hi32 lib evres'
  obtain rfl := binop_sub opsub_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dbase_hi
  obtain rfl := binop_div hbase_ne opdiv_hi
  set chiF : F :=
    ((((c >>> 32).toUInt32.toNat : F) + ((d >>> 32).toUInt32.toNat : F) + cloF) -
      ((resW >>> 32).toUInt32.toNat : F)) / (4294967296 : F)
  obtain ⟨_, _, dass_hi, d14⟩ := evalExpr_let_wildcard_inv d13
  obtain ⟨_, _, _, dpoly_hi, dzero_hi, hhi_eq, _⟩ := evalExpr_assertEq_inv dass_hi
  obtain ⟨_, _, _, dc1_hi, dsub1_hi, opm_hi⟩ := evalExpr_binary_inv dpoly_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc1_hi
  obtain ⟨_, _, _, dc2_hi, dlit1_hi, ops1_hi⟩ := evalExpr_binary_inv dsub1_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dc2_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dlit1_hi
  obtain rfl := binop_sub ops1_hi
  obtain rfl := binop_mul opm_hi
  obtain ⟨rfl, rfl⟩ := evalExpr_literal_inv dzero_hi
  have hhi_poly : chiF * (chiF - 1) = 0 := by
    have := Value.field.inj hhi_eq; simpa using this
  have hsum : resW = c + d :=
    u64_add2_sound hc c d resW cloF chiF rfl hlo_poly rfl hhi_poly
  -- rot
  obtain ⟨rotV, _, drot, d15⟩ := evalExpr_let_bind_inv d14
  cases drot with | array rargs =>
  cases rargs with | cons dj0 a1 =>
  cases a1 with | cons dj1 a2 =>
  cases a2 with | cons dj2 a3 =>
  cases a3 with | cons dj3 a4 =>
  cases a4 with | cons dj4 a5 =>
  cases a5 with | cons dj5 a6 =>
  cases a6 with | cons dj6 a7 =>
  cases a7 with | cons dj7 a8 =>
  cases a8
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj0
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj1
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj2
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj3
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj4
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj5
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj6
  obtain ⟨rfl, rfl⟩ := evalJoin7_inv lib (by find_loc) (by find_loc) dj7
  obtain ⟨v1, v2, _, dv1, dv2, rfl⟩ := evalExpr_tuple2_inv d15
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head dv2
  have hbx : ∀ k (hk : k < 8), u64b (b ^^^ (c + d)) k =
      u64b b k ^^^ (#[r0, r1, r2, r3, r4, r5, r6, r7])[k]'hk := fun k hk => by
    rw [u64b_xor b (c + d) k hk, ← hsum, u64b_u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 k hk]
  have hjoin_f : ∀ prev curr : UInt8,
      (.field (((prev.toNat / 128 : Nat) : F) + (((curr.toNat % 128) * 2 : Nat) : F)) : SourceValue F) =
        bv (join7b prev curr) := by
    intro prev curr
    rw [bv, join7b_toNat]; congr 1; push_cast; rfl
  rw [hsum, ← u64_rotr63_bytes (b ^^^ (c + d)), u64v_ofBytes]
  simp only [hbx 0 (by decide), hbx 1 (by decide), hbx 2 (by decide), hbx 3 (by decide),
    hbx 4 (by decide), hbx 5 (by decide), hbx 6 (by decide), hbx 7 (by decide), hjoin_f]
  exact ⟨rfl, trivial⟩

/-! ### `Blake2b512::{g_fn, blake2b_round, compress}` -/

include hc lib in
theorem eval_g_fn {a b c d x y : UInt64} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::g_fn"
      [u64v a, u64v b, u64v c, u64v d, u64v x, u64v y] h r h') :
    let g := mix a b c d x y
    r = .tuple [u64v g.1, u64v g.2.1, u64v g.2.2.1, u64v g.2.2.2] ∧ h' = h := by
  obtain ⟨_, d0⟩ := evalFn_noControl_inv lib.g_fn rfl ev
  unfold b2GFnBody at d0
  obtain ⟨_, _, _, dc1, d1⟩ := evalExpr_let_tuple2_inv d0
  obtain ⟨_, _, _, _, _, _, _, _, da1, db1, dx1, dd1, ev1⟩ := evalExpr_call4_inv dc1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head da1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dx1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dd1
  obtain ⟨h1, rfl⟩ := eval_add3_xor_rotr32 hc lib ev1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1
  rcases h1 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, dc2, d2⟩ := evalExpr_let_tuple2_inv d1
  obtain ⟨_, _, _, _, _, _, dc2', dd2', db2', ev2⟩ := evalExpr_call3_inv dc2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dc2'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dd2'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db2'
  obtain ⟨h2, rfl⟩ := eval_add2_xor_rotr24 hc lib ev2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  rcases h2 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, dc3, d3⟩ := evalExpr_let_tuple2_inv d2
  obtain ⟨_, _, _, _, _, _, _, _, da3, db3, dy3, dd3, ev3⟩ := evalExpr_call4_inv dc3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) da3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dy3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dd3
  obtain ⟨h3, rfl⟩ := eval_add3_xor_rotr16 hc lib ev3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  rcases h3 with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, dc4, d4⟩ := evalExpr_let_tuple2_inv d3
  obtain ⟨_, _, _, _, _, _, dc4', dd4', db4', ev4⟩ := evalExpr_call3_inv dc4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dc4'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dd4'
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db4'
  obtain ⟨h4, rfl⟩ := eval_add2_xor_rotr63 hc lib ev4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h4
  rcases h4 with ⟨rfl, rfl⟩
  cases d4 with | array args =>
  cases args with | cons da a1 =>
  cases a1 with | cons db a2 =>
  cases a2 with | cons dc a3 =>
  cases a3 with | cons dd a4 =>
  cases a4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) da
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dd
  exact ⟨rfl, rfl⟩

include hc lib in
theorem eval_blake2b_round {s : State} {pm : Block} {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::blake2b_round" [state16V s, block128V pm] h r h') :
    r = state16V (roundDiag (roundCol s pm) pm) ∧ h' = h := by
  obtain ⟨_, d0⟩ := evalFn_noControl_inv lib.blake2b_round rfl ev
  unfold b2RoundBody at d0
  have colStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i0 i1 i2 i3 j0 j1 : Nat}
      (hi0 : i0 < 16) (hi1 : i1 < 16) (hi2 : i2 < 16) (hi3 : i3 < 16)
      (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == "v") = some ("v", state16V s) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      EvalExpr world [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.index (.var "v") i0, .index (.var "v") i1,
             .index (.var "v") i2, .index (.var "v") i3,
             .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he →
      let sv := #[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                  s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix sv[i0] sv[i1] sv[i2] sv[i3] mv[j0] mv[j1]
      EvalExpr world [] ((n0, u64v g.1) :: (n1, u64v g.2.1) ::
        (n2, u64v g.2.2.1) :: (n3, u64v g.2.2.2) :: locals) body hb res he := by
    intro locals n0 n1 n2 n3 i0 i1 i2 i3 j0 j1 hi0 hi1 hi2 hi3 hj0 hj1 body hb he res hv hm de
    obtain ⟨v0, v1, v2, v3, _, dc, db⟩ := evalExpr_let_array4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, da0, da1, da2, da3, da4, da5, evg⟩ :=
      evalExpr_call6_inv dc
    obtain ⟨p0, rfl⟩ := evalExpr_idx_var_inv hv da0; obtain rfl := ok_inj ((proj_state16V s i0 hi0).symm.trans p0)
    obtain ⟨p1, rfl⟩ := evalExpr_idx_var_inv hv da1; obtain rfl := ok_inj ((proj_state16V s i1 hi1).symm.trans p1)
    obtain ⟨p2, rfl⟩ := evalExpr_idx_var_inv hv da2; obtain rfl := ok_inj ((proj_state16V s i2 hi2).symm.trans p2)
    obtain ⟨p3, rfl⟩ := evalExpr_idx_var_inv hv da3; obtain rfl := ok_inj ((proj_state16V s i3 hi3).symm.trans p3)
    obtain ⟨p4, rfl⟩ := evalExpr_idx_var_inv hm da4; obtain rfl := ok_inj ((proj_block128V pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := evalExpr_idx_var_inv hm da5; obtain rfl := ok_inj ((proj_block128V pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := eval_g_fn hc lib evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact db
  have diagStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {w0 w1 w2 w3 : UInt64} {j0 j1 : Nat} (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F},
      locals.find? (·.1 == n0) = some (n0, u64v w0) →
      locals.find? (·.1 == n1) = some (n1, u64v w1) →
      locals.find? (·.1 == n2) = some (n2, u64v w2) →
      locals.find? (·.1 == n3) = some (n3, u64v w3) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      EvalExpr world [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3, .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he →
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix w0 w1 w2 w3 mv[j0] mv[j1]
      EvalExpr world [] ((n0, u64v g.1) :: (n1, u64v g.2.1) ::
        (n2, u64v g.2.2.1) :: (n3, u64v g.2.2.2) :: locals) body hb res he := by
    intro locals n0 n1 n2 n3 w0 w1 w2 w3 j0 j1 hj0 hj1 body hb he res h0 h1 h2 h3 hm de
    obtain ⟨v0, v1, v2, v3, _, dc, db⟩ := evalExpr_let_array4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, da0, da1, da2, da3, da4, da5, evg⟩ :=
      evalExpr_call6_inv dc
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h0 da0
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h1 da1
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h2 da2
    obtain ⟨rfl, rfl⟩ := evalExpr_var_eq h3 da3
    obtain ⟨p4, rfl⟩ := evalExpr_idx_var_inv hm da4; obtain rfl := ok_inj ((proj_block128V pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := evalExpr_idx_var_inv hm da5; obtain rfl := ok_inj ((proj_block128V pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := eval_g_fn hc lib evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact db
  have d1 := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d0
  have d2 := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d1
  have d3 := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d2
  have d4 := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d3
  have d5 := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d4
  have d6 := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d5
  have d7 := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d6
  have d8 := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d7
  cases d8 with | array args =>
  cases args with | cons dv0 a1 =>
  cases a1 with | cons dv1 a2 =>
  cases a2 with | cons dv2 a3 =>
  cases a3 with | cons dv3 a4 =>
  cases a4 with | cons dv4 a5 =>
  cases a5 with | cons dv5 a6 =>
  cases a6 with | cons dv6 a7 =>
  cases a7 with | cons dv7 a8 =>
  cases a8 with | cons dv8 a9 =>
  cases a9 with | cons dv9 a10 =>
  cases a10 with | cons dv10 a11 =>
  cases a11 with | cons dv11 a12 =>
  cases a12 with | cons dv12 a13 =>
  cases a13 with | cons dv13 a14 =>
  cases a14 with | cons dv14 a15 =>
  cases a15 with | cons dv15 a16 =>
  cases a16
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv0
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv1
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv2
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv3
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv4
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv5
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv6
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv7
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv8
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv9
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv10
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv11
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv12
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv13
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv14
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) dv15
  exact ⟨rfl, rfl⟩

include hc lib in
private theorem evalRoundPerm_inv {locals : Environment F Nat} {s : State} {m : Block}
    {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
    (h0 : i0 < 16) (h1 : i1 < 16) (h2 : i2 < 16) (h3 : i3 < 16)
    (h4 : i4 < 16) (h5 : i5 < 16) (h6 : i6 < 16) (h7 : i7 < 16)
    (h8 : i8 < 16) (h9 : i9 < 16) (h10 : i10 < 16) (h11 : i11 < 16)
    (h12 : i12 < 16) (h13 : i13 < 16) (h14 : i14 < 16) (h15 : i15 < 16)
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : EvalExpr world [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some [])
          [.var "v",
           b2PermM [i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15]])
        body) hb res he) :
    let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
    let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                       mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
    EvalExpr world [] (("v", state16V (roundDiag (roundCol s pm) pm)) :: locals) body hb res he := by
  obtain ⟨_, _, dc, db⟩ := evalExpr_let_bind_inv d
  obtain ⟨_, _, _, _, dv, darr, evr⟩ := evalExpr_call2_inv dc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv dv
  unfold b2PermM at darr
  cases darr with | array args =>
  cases args with | cons d0 a1 =>
  cases a1 with | cons d1 a2 =>
  cases a2 with | cons d2 a3 =>
  cases a3 with | cons d3 a4 =>
  cases a4 with | cons d4 a5 =>
  cases a5 with | cons d5 a6 =>
  cases a6 with | cons d6 a7 =>
  cases a7 with | cons d7 a8 =>
  cases a8 with | cons d8 a9 =>
  cases a9 with | cons d9 a10 =>
  cases a10 with | cons d10 a11 =>
  cases a11 with | cons d11 a12 =>
  cases a12 with | cons d12 a13 =>
  cases a13 with | cons d13 a14 =>
  cases a14 with | cons d14 a15 =>
  cases a15 with | cons d15 a16 =>
  cases a16
  obtain ⟨p0, rfl⟩ := evalExpr_idx_var_inv hm d0; obtain rfl := ok_inj ((proj_block128V m i0 h0).symm.trans p0)
  obtain ⟨p1, rfl⟩ := evalExpr_idx_var_inv hm d1; obtain rfl := ok_inj ((proj_block128V m i1 h1).symm.trans p1)
  obtain ⟨p2, rfl⟩ := evalExpr_idx_var_inv hm d2; obtain rfl := ok_inj ((proj_block128V m i2 h2).symm.trans p2)
  obtain ⟨p3, rfl⟩ := evalExpr_idx_var_inv hm d3; obtain rfl := ok_inj ((proj_block128V m i3 h3).symm.trans p3)
  obtain ⟨p4, rfl⟩ := evalExpr_idx_var_inv hm d4; obtain rfl := ok_inj ((proj_block128V m i4 h4).symm.trans p4)
  obtain ⟨p5, rfl⟩ := evalExpr_idx_var_inv hm d5; obtain rfl := ok_inj ((proj_block128V m i5 h5).symm.trans p5)
  obtain ⟨p6, rfl⟩ := evalExpr_idx_var_inv hm d6; obtain rfl := ok_inj ((proj_block128V m i6 h6).symm.trans p6)
  obtain ⟨p7, rfl⟩ := evalExpr_idx_var_inv hm d7; obtain rfl := ok_inj ((proj_block128V m i7 h7).symm.trans p7)
  obtain ⟨p8, rfl⟩ := evalExpr_idx_var_inv hm d8; obtain rfl := ok_inj ((proj_block128V m i8 h8).symm.trans p8)
  obtain ⟨p9, rfl⟩ := evalExpr_idx_var_inv hm d9; obtain rfl := ok_inj ((proj_block128V m i9 h9).symm.trans p9)
  obtain ⟨p10, rfl⟩ := evalExpr_idx_var_inv hm d10; obtain rfl := ok_inj ((proj_block128V m i10 h10).symm.trans p10)
  obtain ⟨p11, rfl⟩ := evalExpr_idx_var_inv hm d11; obtain rfl := ok_inj ((proj_block128V m i11 h11).symm.trans p11)
  obtain ⟨p12, rfl⟩ := evalExpr_idx_var_inv hm d12; obtain rfl := ok_inj ((proj_block128V m i12 h12).symm.trans p12)
  obtain ⟨p13, rfl⟩ := evalExpr_idx_var_inv hm d13; obtain rfl := ok_inj ((proj_block128V m i13 h13).symm.trans p13)
  obtain ⟨p14, rfl⟩ := evalExpr_idx_var_inv hm d14; obtain rfl := ok_inj ((proj_block128V m i14 h14).symm.trans p14)
  obtain ⟨p15, rfl⟩ := evalExpr_idx_var_inv hm d15; obtain rfl := ok_inj ((proj_block128V m i15 h15).symm.trans p15)
  let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
              m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
  let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                     mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
  change EvalFn world "Blake2b512::blake2b_round" [state16V s, block128V pm] _ _ _ at evr
  obtain ⟨rfl, rfl⟩ := eval_blake2b_round hc lib evr
  exact db

include hc lib in
private theorem evalRoundDirect_inv {locals : Environment F Nat} {s : State} {m : Block}
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : EvalExpr world [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"])
        body) hb res he) :
    EvalExpr world [] (("v", state16V (roundDiag (roundCol s m) m)) :: locals) body hb res he := by
  obtain ⟨_, _, dc, db⟩ := evalExpr_let_bind_inv d
  obtain ⟨_, _, _, _, dv, dm, evr⟩ := evalExpr_call2_inv dc
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hv dv
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq hm dm
  obtain ⟨rfl, rfl⟩ := eval_blake2b_round hc lib evr
  exact db

include hc lib in
private theorem evalFinXor_inv {locals : Environment F Nat} {hd : Digest64} {s : State}
    {i : Nat} (hi : i < 8) {hb he : Heap F} {res : SourceValue F}
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (d : EvalExpr world [] locals
      (.call "Blake2b512::u64_xor" (some [])
        [.index (.var "h") i,
         .call "Blake2b512::u64_xor" (some []) [.index (.var "v") i, .index (.var "v") (i + 8)]])
      hb res he) :
    let hv' : Vector UInt64 8 := ⟨#[hd.w0, hd.w1, hd.w2, hd.w3, hd.w4, hd.w5, hd.w6, hd.w7], rfl⟩
    let sv : Vector UInt64 16 := ⟨#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15], rfl⟩
    res = u64v (hv'[i] ^^^ (sv[i]'(by omega) ^^^ sv[i + 8]'(by omega))) ∧ he = hb := by
  obtain ⟨_, _, _, _, dhi, dinner, evouter⟩ := evalExpr_call2_inv d
  obtain ⟨phi, rfl⟩ := evalExpr_idx_var_inv hh dhi
  obtain rfl := ok_inj ((proj_digest64V hd i hi).symm.trans phi)
  obtain ⟨_, _, _, _, dvi, dvi8, evin⟩ := evalExpr_call2_inv dinner
  obtain ⟨pvi, rfl⟩ := evalExpr_idx_var_inv hv dvi
  obtain rfl := ok_inj ((proj_state16V s i (by omega)).symm.trans pvi)
  obtain ⟨pvi8, rfl⟩ := evalExpr_idx_var_inv hv dvi8
  obtain rfl := ok_inj ((proj_state16V s (i + 8) (by omega)).symm.trans pvi8)
  obtain ⟨rfl, rfl⟩ := eval_u64_xor hc lib evin
  exact eval_u64_xor hc lib evouter

include hc lib in
/-- **Headline Contract:** `Blake2b512::compress` computes exact RFC 7693 §3.2
`Cryptix.CertiBlake2b.compress` for ANY field element `isLastF : F` (`isLast = decide (isLastF ≠ 0)`)
over ANY field `F` satisfying `U32.Compatible F`. -/
theorem eval_compress {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLastF : F}
    {r : SourceValue F} {h h' : Heap F}
    (ev : EvalFn world "Blake2b512::compress"
      [digest64V hd, block128V m, u64v tLo, u64v tHi, .field isLastF] h r h') :
    r = digest64V (compress hd m tLo tHi (decide (isLastF ≠ 0))) ∧ h' = h := by
  obtain ⟨_, d0⟩ := evalFn_noControl_inv lib.compress rfl ev
  unfold b2CompressBody at d0
  -- iv_w
  obtain ⟨_, h1, div, d1⟩ := evalExpr_let_bind_inv d0
  have eviv := evalExpr_call0_inv div
  obtain ⟨rfl, hh1⟩ := eval_iv lib eviv; subst h1
  -- v12
  obtain ⟨_, h2, dv12, d2⟩ := evalExpr_let_bind_inv d1
  obtain ⟨_, _, _, _, da12, db12, ev12⟩ := evalExpr_call2_inv dv12
  obtain ⟨p12, rfl⟩ := evalExpr_idx_var_inv find_head da12
  obtain rfl := ok_inj ((proj_digest64V iv 4 (by decide)).symm.trans p12)
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db12
  obtain ⟨rfl, hh2⟩ := eval_u64_xor hc lib ev12; subst h2
  -- v13
  obtain ⟨_, h3, dv13, d3⟩ := evalExpr_let_bind_inv d2
  obtain ⟨_, _, _, _, da13, db13, ev13⟩ := evalExpr_call2_inv dv13
  obtain ⟨p13, rfl⟩ := evalExpr_idx_var_inv (by find_loc) da13
  obtain rfl := ok_inj ((proj_digest64V iv 5 (by decide)).symm.trans p13)
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) db13
  obtain ⟨rfl, hh3⟩ := eval_u64_xor hc lib ev13; subst h3
  -- f0
  obtain ⟨f0V, hf0, df0, d4⟩ := evalExpr_let_bind_inv d3
  obtain ⟨sv, hsc, bs, bodyArm, dsc, sel, dbr⟩ := evalExpr_match_inv df0
  obtain ⟨rfl, hhsc⟩ := evalExpr_var_eq (by find_loc) dsc
  let isLast : Bool := decide (isLastF ≠ 0)
  have hf0_eq : f0V = u64v (if isLast then 0xffffffffffffffff else 0) ∧ hf0 = hsc := by
    by_cases h0 : isLastF = 0
    · have his : isLast = false := by simp [isLast, h0]
      rw [his]; simp only [Bool.false_eq_true, ↓reduceIte]
      subst h0
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at mt; subst mt
        exact eval_global_u64Zero lib dbr
      · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings] at nm
    · have his : isLast = true := by simp [isLast, h0]
      rw [his]; simp only [↓reduceIte]
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · simp [World.matchPattern, matchPatternWith, Aiur.Pattern.bindings, Ne.symm h0] at mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
        · simp [World.matchPattern, matchPatternWith] at mt2; subst mt2
          exact eval_global_u64Max lib dbr
        · simp [World.matchPattern, matchPatternWith] at nm2
  rcases hf0_eq with ⟨rfl, rfl⟩
  subst hhsc
  -- v14
  obtain ⟨_, _, dv14, d5⟩ := evalExpr_let_bind_inv d4
  obtain ⟨_, _, _, _, da14, db14, ev14⟩ := evalExpr_call2_inv dv14
  obtain ⟨p14, rfl⟩ := evalExpr_idx_var_inv (by find_loc) da14
  obtain rfl := ok_inj ((proj_digest64V iv 6 (by decide)).symm.trans p14)
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq find_head db14
  obtain ⟨rfl, rfl⟩ := eval_u64_xor hc lib ev14
  -- initial v : [U64; 16]
  obtain ⟨vInit, _, dvInit, d6⟩ := evalExpr_let_bind_inv d5
  cases dvInit with | builtin dbi hap =>
  cases dbi with | cons darr daend =>
  cases daend
  simp [Builtin.apply] at hap
  subst hap
  cases darr with | array args =>
  cases args with | cons di0 b1 =>
  cases b1 with | cons di1 b2 =>
  cases b2 with | cons di2 b3 =>
  cases b3 with | cons di3 b4 =>
  cases b4 with | cons di4 b5 =>
  cases b5 with | cons di5 b6 =>
  cases b6 with | cons di6 b7 =>
  cases b7 with | cons di7 b8 =>
  cases b8 with | cons di8 b9 =>
  cases b9 with | cons di9 b10 =>
  cases b10 with | cons di10 b11 =>
  cases b11 with | cons di11 b12 =>
  cases b12 with | cons di12 b13 =>
  cases b13 with | cons di13 b14 =>
  cases b14 with | cons di14 b15 =>
  cases b15 with | cons di15 b16 =>
  cases b16
  obtain ⟨q0, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di0; obtain rfl := ok_inj ((proj_digest64V hd 0 (by decide)).symm.trans q0)
  obtain ⟨q1, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di1; obtain rfl := ok_inj ((proj_digest64V hd 1 (by decide)).symm.trans q1)
  obtain ⟨q2, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di2; obtain rfl := ok_inj ((proj_digest64V hd 2 (by decide)).symm.trans q2)
  obtain ⟨q3, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di3; obtain rfl := ok_inj ((proj_digest64V hd 3 (by decide)).symm.trans q3)
  obtain ⟨q4, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di4; obtain rfl := ok_inj ((proj_digest64V hd 4 (by decide)).symm.trans q4)
  obtain ⟨q5, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di5; obtain rfl := ok_inj ((proj_digest64V hd 5 (by decide)).symm.trans q5)
  obtain ⟨q6, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di6; obtain rfl := ok_inj ((proj_digest64V hd 6 (by decide)).symm.trans q6)
  obtain ⟨q7, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di7; obtain rfl := ok_inj ((proj_digest64V hd 7 (by decide)).symm.trans q7)
  obtain ⟨q8, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di8; obtain rfl := ok_inj ((proj_digest64V iv 0 (by decide)).symm.trans q8)
  obtain ⟨q9, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di9; obtain rfl := ok_inj ((proj_digest64V iv 1 (by decide)).symm.trans q9)
  obtain ⟨q10, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di10; obtain rfl := ok_inj ((proj_digest64V iv 2 (by decide)).symm.trans q10)
  obtain ⟨q11, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di11; obtain rfl := ok_inj ((proj_digest64V iv 3 (by decide)).symm.trans q11)
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) di12
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) di13
  obtain ⟨rfl, rfl⟩ := evalExpr_var_eq (by find_loc) di14
  obtain ⟨q15, rfl⟩ := evalExpr_idx_var_inv (by find_loc) di15; obtain rfl := ok_inj ((proj_digest64V iv 7 (by decide)).symm.trans q15)
  -- Keep rounds opaque via `let` bindings so kernel never unfolds 12 rounds of `mix`
  let s0 := initCompressState hd tLo tHi isLast
  let s1 := round 0 s0 m; let s2 := round 1 s1 m; let s3 := round 2 s2 m
  let s4 := round 3 s3 m; let s5 := round 4 s4 m; let s6 := round 5 s5 m
  let s7 := round 6 s6 m; let s8 := round 7 s7 m; let s9 := round 8 s8 m
  let s10 := round 9 s9 m; let s11 := round 10 s10 m; let s12 := round 11 s11 m
  change EvalExpr world [] (("v", state16V s0) :: _) _ _ _ _ at d6
  have dr0 := evalRoundDirect_inv hc lib find_head (by find_loc) d6
  change EvalExpr world [] (("v", state16V s1) :: _) _ _ _ _ at dr0
  have dr1 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr0
  change EvalExpr world [] (("v", state16V s2) :: _) _ _ _ _ at dr1
  have dr2 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr1
  change EvalExpr world [] (("v", state16V s3) :: _) _ _ _ _ at dr2
  have dr3 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr2
  change EvalExpr world [] (("v", state16V s4) :: _) _ _ _ _ at dr3
  have dr4 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr3
  change EvalExpr world [] (("v", state16V s5) :: _) _ _ _ _ at dr4
  have dr5 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr4
  change EvalExpr world [] (("v", state16V s6) :: _) _ _ _ _ at dr5
  have dr6 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr5
  change EvalExpr world [] (("v", state16V s7) :: _) _ _ _ _ at dr6
  have dr7 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr6
  change EvalExpr world [] (("v", state16V s8) :: _) _ _ _ _ at dr7
  have dr8 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr7
  change EvalExpr world [] (("v", state16V s9) :: _) _ _ _ _ at dr8
  have dr9 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr8
  change EvalExpr world [] (("v", state16V s10) :: _) _ _ _ _ at dr9
  have dr10 := evalRoundDirect_inv hc lib find_head (by find_loc) dr9
  change EvalExpr world [] (("v", state16V s11) :: _) _ _ _ _ at dr10
  have dr11 := evalRoundPerm_inv hc lib (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) find_head (by find_loc) dr10
  change EvalExpr world [] (("v", state16V s12) :: _) _ _ _ _ at dr11
  -- Finalize XOR array
  cases dr11 with | array fargs =>
  cases fargs with | cons df0 fa1 =>
  cases fa1 with | cons df1 fa2 =>
  cases fa2 with | cons df2 fa3 =>
  cases fa3 with | cons df3 fa4 =>
  cases fa4 with | cons df4 fa5 =>
  cases fa5 with | cons df5 fa6 =>
  cases fa6 with | cons df6 fa7 =>
  cases fa7 with | cons df7 fa8 =>
  cases fa8
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 0) (by decide) (by find_loc) find_head df0
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 1) (by decide) (by find_loc) find_head df1
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 2) (by decide) (by find_loc) find_head df2
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 3) (by decide) (by find_loc) find_head df3
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 4) (by decide) (by find_loc) find_head df4
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 5) (by decide) (by find_loc) find_head df5
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 6) (by decide) (by find_loc) find_head df6
  obtain ⟨rfl, rfl⟩ := evalFinXor_inv hc lib (i := 7) (by decide) (by find_loc) find_head df7
  have hxor_assoc : ∀ a b c : UInt64, a ^^^ (b ^^^ c) = a ^^^ b ^^^ c := fun a b c => by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_xor]
    exact (Nat.xor_assoc a.toNat b.toNat c.toNat).symm
  have hfin : compress hd m tLo tHi isLast = finalizeCompress hd s12 := rfl
  rw [hfin]
  refine ⟨?_, rfl⟩
  simp only [finalizeCompress, digest64V, hxor_assoc]
  rfl

end OperationalProofs

/-! ## Section 4: Bundled `Blake2b512Contracts` & Compile-Time Goldilocks Smoke Check -/

/-- Bundled operational `EvalFn` contracts for `Aiur.Library.Blake2b512` over any
`U32.Compatible F` field. -/
structure Blake2b512Contracts {F : Type} [Field F] [DecidableEq F] (world : World F) : Prop where
  lo32 : ∀ {w : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::lo32" [u64v w] h r h' →
    r = .field ((w.toUInt32.toNat : Nat) : F) ∧ h' = h
  hi32 : ∀ {w : UInt64} {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::hi32" [u64v w] h r h' →
    r = .field (((w >>> 32).toUInt32.toNat : Nat) : F) ∧ h' = h
  compress : ∀ {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLastF : F}
      {r : SourceValue F} {h h' : Heap F},
    EvalFn world "Blake2b512::compress"
      [digest64V hd, block128V m, u64v tLo, u64v tHi, .field isLastF] h r h' →
    r = digest64V (compress hd m tLo tHi (decide (isLastF ≠ 0))) ∧ h' = h

theorem Blake2b512Contracts.ofCheck {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} (hc : U32.Compatible F) (h : checkBlake2b512World s = true) :
    Blake2b512Contracts s.world :=
  let lib := blake2b512LibraryWorld_of_check h
  { lo32 := eval_lo32 lib
    hi32 := eval_hi32 lib
    compress := eval_compress hc lib }

/-- Lightweight `U8.templates` variant for fast compile-time `#guard` elaboration smoke checks. -/
private def u8SmokeTemplates : Aiur.Modules.Program Nat :=
  let byteTables : List (Aiur.Generic.Table Nat) :=
    [ ⟨"byte_inputs", .tuple [.field], (List.range 256).map fun x => .tuple [.literal x]⟩
    , ⟨"byte_values", .named "U8" [], (List.range 256).map .literal⟩
    , ⟨"byte_bits", .array .field 8, (List.range 256).map fun x =>
        .array ((List.range 8).map fun i => .literal ((x / 2 ^ i) % 2))⟩ ]
  { Aiur.Library.U8.templates with
    modules := Aiur.Library.U8.templates.modules.map fun m =>
      { m with body := match m.body with
        | .definitions d => .definitions { d with
            program.tables := d.program.tables.map fun t =>
              match byteTables.find? (·.name == t.name) with
              | some st => st
              | none => t }
        | body => body } }

/-- Compile-time Goldilocks smoke test elaborating `Aiur.Library.Blake2b512.declarations`
and verifying `checkBlake2b512Functions s == true`. -/
def smokeCheckBlake2b512Elab : String :=
  let smokeMod : Aiur.Modules.Program Nat :=
    { modules := [{
        name := "Blake2bSmoke"
        body := .definitions { program := {
          functions := [{
            name := "entry"
            params := [("is_last", .field)]
            result := .field
            isInline := false
            body :=
              .letValue (.bind "h") (.call "Blake2b512::iv" (some []) []) <|
              .letValue (.bind "m") (.array (List.replicate 16 (.global "UInt64::ZERO" none))) <|
              .letValue (.bind "out") (.call "Blake2b512::compress" (some [])
                [.var "h", .var "m",
                 .global "UInt64::ZERO" none,
                 .global "UInt64::ZERO" none,
                 .var "is_last"]) <|
              .binary .add
                (.call "Blake2b512::lo32" (some []) [.index (.var "out") 0])
                (.call "Blake2b512::hi32" (some []) [.index (.var "out") 0])
          }]
        }}
      }] }
  let prog : Aiur.Modules.Program U32.Goldilocks.F :=
    ((((((((u8SmokeTemplates.append Aiur.Library.U32.declarations).append
      Aiur.Library.U64.declarations).append Aiur.Library.List.declarations).append
      Aiur.Library.Field.declarations).append Aiur.Library.Bytes.declarations).append
      Aiur.Library.Blake3.declarations).append Aiur.Library.Blake2b512.declarations).append
      smokeMod).toField U32.Goldilocks.F
  match Aiur.Modules.prepare prog ["Blake2bSmoke::entry"] with
  | .error e => s!"prepare error: {e}"
  | .ok prep =>
    let s := prep.environment.source
    if checkBlake2b512Functions s then "ok"
    else
      let checkFn (nm : String) (ps : List String) (body : Aiur.Generic.Expr U32.Goldilocks.F) : Bool :=
        match s.program.findFunction? nm with
        | some f => f.typeParams.isEmpty && (f.params.map Prod.fst == ps) && (f.body == body)
        | none => false
      let fails : List String :=
        [ (if checkFn "Blake2b512::lo32" ["w"] b2Lo32Body then "" else "lo32")
        , (if checkFn "Blake2b512::hi32" ["w"] b2Hi32Body then "" else "hi32")
        , (if checkFn "Blake2b512::u64_xor" ["a", "b"] b2U64XorBody then "" else "u64_xor")
        , (if checkFn "Blake2b512::add3_xor_rotr32" ["a", "b", "x", "d"] b2Add3XorRotr32Body then "" else "add3_32")
        , (if checkFn "Blake2b512::add2_xor_rotr24" ["c", "d", "b"] b2Add2XorRotr24Body then "" else "add2_24")
        , (if checkFn "Blake2b512::add3_xor_rotr16" ["a", "b", "y", "d"] b2Add3XorRotr16Body then "" else "add3_16")
        , (if checkFn "Blake2b512::add2_xor_rotr63" ["c", "d", "b"] b2Add2XorRotr63Body then "" else "add2_63")
        , (if checkFn "Blake2b512::g_fn" ["a", "b", "c", "d", "x", "y"] b2GFnBody then "" else "g_fn")
        , (if checkFn "Blake2b512::blake2b_round" ["v", "m"] b2RoundBody then "" else "round")
        , (if checkFn "Blake2b512::iv" [] b2IvBody then "" else "iv")
        , (if checkFn "Blake2b512::compress" ["h", "m", "t_lo", "t_hi", "is_last"] b2CompressBody then "" else "compress")
        ].filter (· != "")
      s!"checkBlake2b512Functions failed: {fails}"

#guard smokeCheckBlake2b512Elab == "ok"

/-- info: 'IxCC.AiurBackend.Blake2bSpec.Blake2b512Contracts.ofCheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Blake2b512Contracts.ofCheck

end IxCC.AiurBackend.Blake2bSpec
