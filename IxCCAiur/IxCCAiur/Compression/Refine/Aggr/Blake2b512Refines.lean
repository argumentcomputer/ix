import IxCCAiur.Compression.Refine.Aggr.B2M16Types
import Ix.Cert.MultiStarkSource.Obs.MB2M16
import Ix.Cert.MultiStarkSource.Obs.MB2M16Ext
import Ix.Cert.MultiStarkSource.Blake3

/-! # RFC 7693 `BLAKE2b-512` refinement in `MultiStarkSource.Aggregate.W`

Refines every `Blake2b512::*` function reached by `B2M16::hash` and `B2M16::bytes_to_addr`
against `Cryptix.CertiBlake2b`:

* `lo32_refines`, `hi32_refines`, `u64_xor_refines`
* `add3_xor_rotr32_refines`, `add2_xor_rotr24_refines`, `add3_xor_rotr16_refines`,
  `add2_xor_rotr63_refines` (no hint honesty assumed — every hinted byte is range-checked by
  `UInt8::xor_check_right` / `UInt8::xor_split7_check_right` and pinned by the two 32-bit
  modular carry constraints over Goldilocks)
* `g_fn_refines`, `blake2b_round_refines`, `iv_refines`
* `compress_refines` (inverted directly via `ObsFn.function_inv`), `compress_pair_refines`

Reuses `Ix.Cert.MultiStarkSource.Blake3` (`Hash.toIxVMObs`) to transfer the shared `UInt8`
table lemmas into `MultiStarkSource.Aggregate.W` without introducing any new `IxVM_A*`
import edges (`Scripts/CheckTcbDisjointness.lean`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

namespace Refine.Aggr.Blake2b512

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (source)
open MultiStarkSource.Aggregate.Obs
open Cryptix.CertiBlake2b (Digest64 Block State iv rotR64 mix sigmaBlock roundCol roundDiag round
  rounds12 roundsFrom initCompressState finalizeCompress compress pair64Block)
open IxVM.Refinement.Ingress (bv u64v u64v_eq u64b u64b_0 u64b_1 u64b_2 u64b_3 u64b_4 u64b_5
  u64b_6 u64b_7 u64_pack toNat_lt64 byte_lt ok_inj binop_add binop_sub binop_mul binop_div
  base_ne_zero proj_inv obs_find_head obs_find_tail)
open Refine.Aggr.B2M16

local macro "find_loc" : tactic =>
  `(tactic| first | rfl | repeat (first | exact obs_find_head | apply obs_find_tail (by decide)))

/-! ## `UInt8` library lemmas transferred to `MultiStarkSource.Aggregate.W` -/

theorem u8_toField_w {x r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::to_field" [x] h r h' cs) : r = x ∧ h' = h := by
  obtain ⟨_, ob⟩ := MultiStarkSource.Aggregate.Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u8_toField ob

theorem u8_xor_w {a b : UInt8} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor" [bv a, bv b] h r h' cs) : r = bv (a ^^^ b) ∧ h' = h := by
  obtain ⟨_, ob⟩ := MultiStarkSource.Aggregate.Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u8_xor ob

theorem u8_xorCheckRight_w {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_check_right" [bv a, x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧ r = .tuple [bv (a ^^^ b), bv b] ∧ h' = h := by
  obtain ⟨_, ob⟩ := MultiStarkSource.Aggregate.Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u8_xorCheckRight ob

theorem u8_xorSplit7CheckRight_w {a : UInt8} {x r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "UInt8::xor_split7_check_right" [bv a, x] h r h' cs) :
    ∃ b : UInt8, x = bv b ∧
      r = .tuple [.tuple [.field (((a ^^^ b).toNat / 128 : Nat) : F),
                          .field ((((a ^^^ b).toNat % 128) * 2 : Nat) : F)], bv b] ∧
      h' = h := by
  obtain ⟨_, ob⟩ := MultiStarkSource.Aggregate.Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u8_xorSplit7CheckRight ob

theorem u8_join7_w {r : SourceValue F} {x0 x1 y0 y1 : F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "UInt8::join7" [.tuple [.field x0, .field x1], .tuple [.field y0, .field y1]]
      h r h' cs) : r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, ob⟩ := MultiStarkSource.Aggregate.Hash.toIxVMObs (by decide +kernel) ev.erase
  exact IxVM.Refinement.Ingress.u8_join7 ob

/-! ## Pure 64-bit byte-level arithmetic and rotation identities -/

/-- Construct a `UInt64` from eight little-endian bytes. -/
def u64OfBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat (Aiur.Library.U64.pack b0.toNat b1.toNat b2.toNat b3.toNat
    b4.toNat b5.toNat b6.toNat b7.toNat)

theorem u64OfBytes_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat +
      4294967296 * b4.toNat + 1099511627776 * b5.toNat +
      281474976710656 * b6.toNat + 72057594037927936 * b7.toNat := by
  unfold u64OfBytes Aiur.Library.U64.pack
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  simp only [UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by omega)

theorem u64OfBytes_u64b (w : UInt64) :
    u64OfBytes (u64b w 0) (u64b w 1) (u64b w 2) (u64b w 3)
      (u64b w 4) (u64b w 5) (u64b w 6) (u64b w 7) = w := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  have hw := toNat_lt64 w
  omega

theorem u64W_ofBytes (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    u64W (u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7) =
      .tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] := by
  have h := u64OfBytes_toNat b0 b1 b2 b3 b4 b5 b6 b7
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have h4 := b4.toNat_lt; have h5 := b5.toNat_lt; have h6 := b6.toNat_lt; have h7 := b7.toNat_lt
  rw [u64W, u64v_eq]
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
  have hw := toNat_lt64 w
  omega

theorem u64_hi32_toNat (w : UInt64) :
    (w >>> 32).toUInt32.toNat =
      (u64b w 4).toNat + 256 * (u64b w 5).toNat +
      65536 * (u64b w 6).toNat + 16777216 * (u64b w 7).toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, h32, Nat.shiftRight_eq_div_pow,
    u64b_4, u64b_5, u64b_6, u64b_7]
  have hw := toNat_lt64 w
  omega

theorem u64_lo_hi_decomp (w : UInt64) :
    w.toNat = w.toUInt32.toNat + 4294967296 * (w >>> 32).toUInt32.toNat := by
  have h32 : (32 : UInt64).toNat % 64 = 32 := by decide
  rw [UInt64.toUInt32_toNat, UInt64.toUInt32_toNat, UInt64.toNat_shiftRight, h32,
    Nat.shiftRight_eq_div_pow]
  have hw := toNat_lt64 w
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
      have hres : res.toNat =
          (u64b a 0 ^^^ u64b b 0).toNat + 256 * (u64b a 1 ^^^ u64b b 1).toNat +
          65536 * (u64b a 2 ^^^ u64b b 2).toNat + 16777216 * (u64b a 3 ^^^ u64b b 3).toNat +
          4294967296 * (u64b a 4 ^^^ u64b b 4).toNat +
          1099511627776 * (u64b a 5 ^^^ u64b b 5).toNat +
          281474976710656 * (u64b a 6 ^^^ u64b b 6).toNat +
          72057594037927936 * (u64b a 7 ^^^ u64b b 7).toNat :=
        u64OfBytes_toNat _ _ _ _ _ _ _ _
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
  have hw := toNat_lt64 w
  omega

theorem u64_rotr24_bytes (w : UInt64) :
    u64OfBytes (u64b w 3) (u64b w 4) (u64b w 5) (u64b w 6)
      (u64b w 7) (u64b w 0) (u64b w 1) (u64b w 2) = rotR64 w 24 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 24)).toNat
  rw [rotR64_toNat w 24 (by omega) (by omega)]
  have hw := toNat_lt64 w
  omega

theorem u64_rotr16_bytes (w : UInt64) :
    u64OfBytes (u64b w 2) (u64b w 3) (u64b w 4) (u64b w 5)
      (u64b w 6) (u64b w 7) (u64b w 0) (u64b w 1) = rotR64 w 16 := by
  apply UInt64.toNat_inj.mp
  rw [u64OfBytes_toNat, u64b_0, u64b_1, u64b_2, u64b_3, u64b_4, u64b_5, u64b_6, u64b_7]
  change _ = (rotR64 w (UInt64.ofNat 16)).toNat
  rw [rotR64_toNat w 16 (by omega) (by omega)]
  have hw := toNat_lt64 w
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
  have hw := toNat_lt64 w
  omega

/-- Field-level 64-bit `add3` carry soundness over Goldilocks (`p = 2^64 - 2^32 + 1`). -/
theorem u64_add3_sound (a b x res : UInt64)
    (c_lo c_hi : F)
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
  have hcarry : ∀ c : F, c * (c - 1) * (c - 2) = 0 →
      ∃ k : Nat, k ≤ 2 ∧ c = (k : F) := by
    intro c hc
    rcases mul_eq_zero.mp hc with h01 | h2
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨0, by omega, by simpa using h0⟩
      · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
    · exact ⟨2, by omega, by simpa using sub_eq_zero.mp h2⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ base_ne_zero] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ base_ne_zero] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have ha := a.toUInt32.toNat_lt; have hb := b.toUInt32.toNat_lt
    have hx := x.toUInt32.toNat_lt; have hr := res.toUInt32.toNat_lt
    have h1 : a.toUInt32.toNat + b.toUInt32.toNat + x.toUInt32.toNat < 18446744069414584321 := by omega
    have h2 : res.toUInt32.toNat + 4294967296 * k_lo < 18446744069414584321 := by omega
    have hv := congrArg ZMod.val hlo_f
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hhi_nat : (a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
      (x >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have ha := (a >>> 32).toUInt32.toNat_lt; have hb := (b >>> 32).toUInt32.toNat_lt
    have hx := (x >>> 32).toUInt32.toNat_lt; have hr := (res >>> 32).toUInt32.toNat_lt
    have h1 : (a >>> 32).toUInt32.toNat + (b >>> 32).toUInt32.toNat +
        (x >>> 32).toUInt32.toNat + k_lo < 18446744069414584321 := by omega
    have h2 : (res >>> 32).toUInt32.toNat + 4294967296 * k_hi < 18446744069414584321 := by omega
    have hv := congrArg ZMod.val hhi_f
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_add]
  have ha := u64_lo_hi_decomp a; have hb := u64_lo_hi_decomp b
  have hx := u64_lo_hi_decomp x; have hr := u64_lo_hi_decomp res
  have hrlt := toNat_lt64 res
  omega

/-- Field-level 64-bit `add2` carry soundness over Goldilocks (`p = 2^64 - 2^32 + 1`). -/
theorem u64_add2_sound (c d res : UInt64)
    (c_lo c_hi : F)
    (hlo_def : c_lo =
      (((c.toUInt32.toNat : F) + (d.toUInt32.toNat : F)) -
        (res.toUInt32.toNat : F)) / (4294967296 : F))
    (hlo_poly : c_lo * (c_lo - 1) = 0)
    (hhi_def : c_hi =
      ((((c >>> 32).toUInt32.toNat : F) + ((d >>> 32).toUInt32.toNat : F) + c_lo) -
        ((res >>> 32).toUInt32.toNat : F)) / (4294967296 : F))
    (hhi_poly : c_hi * (c_hi - 1) = 0) :
    res = c + d := by
  have hcarry : ∀ x : F, x * (x - 1) = 0 → ∃ k : Nat, k ≤ 1 ∧ x = (k : F) := by
    intro x hx
    rcases mul_eq_zero.mp hx with h0 | h1
    · exact ⟨0, by omega, by simpa using h0⟩
    · exact ⟨1, by omega, by simpa using sub_eq_zero.mp h1⟩
  obtain ⟨k_lo, hk_lo, rfl⟩ := hcarry c_lo hlo_poly
  obtain ⟨k_hi, hk_hi, rfl⟩ := hcarry c_hi hhi_poly
  have hlo_f : ((c.toUInt32.toNat + d.toUInt32.toNat : Nat) : F) =
      ((res.toUInt32.toNat + 4294967296 * k_lo : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hlo_def
    rw [div_mul_cancel₀ _ base_ne_zero] at hmul
    push_cast
    linear_combination -hmul
  have hhi_f : (((c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo : Nat) : F) =
      (((res >>> 32).toUInt32.toNat + 4294967296 * k_hi : Nat) : F) := by
    have hmul := congrArg (· * (4294967296 : F)) hhi_def
    rw [div_mul_cancel₀ _ base_ne_zero] at hmul
    push_cast
    linear_combination -hmul
  have hlo_nat : c.toUInt32.toNat + d.toUInt32.toNat =
      res.toUInt32.toNat + 4294967296 * k_lo := by
    have hc := c.toUInt32.toNat_lt; have hd := d.toUInt32.toNat_lt
    have hr := res.toUInt32.toNat_lt
    have h1 : c.toUInt32.toNat + d.toUInt32.toNat < 18446744069414584321 := by omega
    have h2 : res.toUInt32.toNat + 4294967296 * k_lo < 18446744069414584321 := by omega
    have hv := congrArg ZMod.val hlo_f
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hhi_nat : (c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo =
      (res >>> 32).toUInt32.toNat + 4294967296 * k_hi := by
    have hc := (c >>> 32).toUInt32.toNat_lt; have hd := (d >>> 32).toUInt32.toNat_lt
    have hr := (res >>> 32).toUInt32.toNat_lt
    have h1 : (c >>> 32).toUInt32.toNat + (d >>> 32).toUInt32.toNat + k_lo < 18446744069414584321 := by omega
    have h2 : (res >>> 32).toUInt32.toNat + 4294967296 * k_hi < 18446744069414584321 := by omega
    have hv := congrArg ZMod.val hhi_f
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add]
  have hc := u64_lo_hi_decomp c; have hd := u64_lo_hi_decomp d
  have hr := u64_lo_hi_decomp res; have hrlt := toNat_lt64 res
  omega

/-! ## `Blake2b512::{lo32, hi32, u64_xor, iv}` -/

private theorem proj_u64W {w : UInt64} {i : Nat} (hi : i < 8) :
    projectValue (u64W w) i = .ok (bv (u64b w i)) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lo32_refines {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::lo32" [u64W w] h r h' cs) :
    r = .field ((w.toUInt32.toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    pr0, ev0, pr1, ev1, opm1, opa1, pr2, ev2, opm2, opa2, pr3, ev3, opm3, opa3, -⟩ :=
    «Blake2b512::lo32».obs ev
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr0)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr1)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr2)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr3)
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev0
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev1
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev2
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev3
  obtain rfl := binop_mul opm1; obtain rfl := binop_add opa1
  obtain rfl := binop_mul opm2; obtain rfl := binop_add opa2
  obtain rfl := binop_mul opm3; obtain rfl := binop_add opa3
  refine ⟨?_, rfl⟩
  rw [u64_lo32_toNat]; congr 1; push_cast; ring

theorem hi32_refines {w : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::hi32" [u64W w] h r h' cs) :
    r = .field (((w >>> 32).toUInt32.toNat : Nat) : F) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    pr4, ev4, pr5, ev5, opm5, opa5, pr6, ev6, opm6, opa6, pr7, ev7, opm7, opa7, -⟩ :=
    «Blake2b512::hi32».obs ev
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr4)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr5)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr6)
  obtain rfl := ok_inj ((proj_u64W (w := w) (by decide)).symm.trans pr7)
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev4
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev5
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev6
  obtain ⟨rfl, rfl⟩ := u8_toField_w ev7
  obtain rfl := binop_mul opm5; obtain rfl := binop_add opa5
  obtain rfl := binop_mul opm6; obtain rfl := binop_add opa6
  obtain rfl := binop_mul opm7; obtain rfl := binop_add opa7
  refine ⟨?_, rfl⟩
  rw [u64_hi32_toNat]; congr 1; push_cast; ring

theorem u64_xor_refines {a b : UInt64} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::u64_xor" [u64W a, u64W b] h r h' cs) :
    r = u64W (a ^^^ b) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl,
    pa0, pb0, ex0, pa1, pb1, ex1, pa2, pb2, ex2, pa3, pb3, ex3,
    pa4, pb4, ex4, pa5, pb5, ex5, pa6, pb6, ex6, pa7, pb7, ex7,
    rfl, -⟩ := «Blake2b512::u64_xor».obs ev
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa0)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb0)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex0
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa1)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb1)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex1
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa2)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb2)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex2
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa3)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb3)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex3
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa4)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb4)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex4
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa5)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb5)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex5
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa6)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb6)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex6
  obtain rfl := ok_inj ((proj_u64W (w := a) (by decide)).symm.trans pa7)
  obtain rfl := ok_inj ((proj_u64W (w := b) (by decide)).symm.trans pb7)
  obtain ⟨rfl, rfl⟩ := u8_xor_w ex7
  rw [← u64_xor_bytes a b, u64W_ofBytes]
  exact ⟨rfl, rfl⟩

private theorem u64W_const_b (w : UInt64) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h : u64OfBytes b0 b1 b2 b3 b4 b5 b6 b7 = w) :
    (.tuple [bv b0, bv b1, bv b2, bv b3, bv b4, bv b5, bv b6, bv b7] : SourceValue F) = u64W w := by
  rw [← h, u64W_ofBytes]

theorem iv_refines {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::iv" [] h r h' cs) :
    r = digest64V iv ∧ h' = h := by
  obtain ⟨rfl, rfl, -⟩ := «Blake2b512::iv».obs ev
  refine ⟨?_, rfl⟩
  simp only [digest64V, iv]
  rfl

/-! ## Direct `ObsExpr` inversion helpers in `MultiStarkSource.Aggregate.W` -/

private theorem obsVar_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {v r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.var name) h r h' cs) :
    r = v ∧ h' = h ∧ cs = [] := by
  obtain ⟨l, rfl, rfl⟩ := d.var_inv
  exact ⟨(Prod.mk.inj (Option.some.inj (l.symm.trans hlook))).2, rfl, rfl⟩

private theorem obsIdx_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {v r : SourceValue F} {i : Nat}
    {h h' : Heap F} {cs : List (Call F)}
    (hlook : locals.find? (·.1 == name) = some (name, v))
    (d : ObsExpr W types locals (.index (.var name) i) h r h' cs) :
    projectValue v i = .ok r ∧ h' = h := by
  obtain ⟨inp, dv, hpr⟩ := d.index_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hlook dv
  exact ⟨hpr, rfl⟩

private theorem obsLetBind_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {name : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.bind name) e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types ((name, v) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_bind_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

private theorem obsLetWild_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue .wildcard e body) h r h' cs) :
    ∃ v hm c1 c2, ObsExpr W types locals e h v hm c1 ∧
      ObsExpr W types locals body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  obtain rfl := matchPattern_wildcard_inv hmt
  exact ⟨v, hm, c1, c2, de, db⟩

private theorem obsLetTuple2_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {x0 x1 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.letValue (.tuple [.bind x0, .bind x1]) e body) h r h' cs) :
    ∃ v0 v1 hm c1 c2, ObsExpr W types locals e h (.tuple [v0, v1]) hm c1 ∧
      ObsExpr W types ((x0, v0) :: (x1, v1) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  cases v with
  | tuple vs =>
    rw [matchPattern_tuple] at hmt
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩ <;>
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at hmt
    subst hmt
    exact ⟨v0, v1, hm, c1, c2, de, db⟩
  | field _ | ptr _ _ | construct _ _ _ =>
    simp [World.matchPattern, matchPatternWith] at hmt

private theorem obsCall0_inv {locals : Environment F Nat} {name : String}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) []) h r h' cs) :
    ∃ cf, ObsFn W name [] h r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨rfl, rfl, rfl⟩ := args.nil_inv
  exact ⟨cf, evf⟩

private theorem obsCall1_inv {locals : Environment F Nat} {name : String}
    {e0 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0]) h r h' cs) :
    ∃ v0 hm c0 cf, ObsExpr W [] locals e0 h v0 hm c0 ∧ ObsFn W name [v0] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a0, -⟩ := args.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a0.nil_inv
  exact ⟨v0, hm, c0, cf, d0, evf⟩

private theorem obsCall2_inv {locals : Environment F Nat} {name : String}
    {e0 e1 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1]) h r h' cs) :
    ∃ v0 v1 h1 hm c0 c1 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 hm c1 ∧
      ObsFn W name [v0, v1] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  exact ⟨v0, v1, h1, hm, c0, c1, cf, d0, d1, evf⟩

private theorem obsAssertEq_inv {types : List (String × Aiur.Generic.Ty)}
    {locals : Environment F Nat} {a : Assertion} {e0 e1 : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W types locals (.builtin (.assertEq a) [e0, e1]) h r h' cs) :
    ∃ v h1 c0 c1, ObsExpr W types locals e0 h v h1 c0 ∧ ObsExpr W types locals e1 h1 v h' c1 := by
  obtain ⟨vs, args, hap⟩ := d.builtin_inv
  obtain ⟨v0, vs0, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, vs1, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2.nil_inv
  obtain ⟨rfl, -⟩ := Builtin.assertEq_inv hap
  exact ⟨v0, h1, c0, c1, d0, d1⟩

private def u64WordFieldsExpr (v : String) : Aiur.Generic.Expr F :=
  .array
    [.call "UInt8::to_field" (some []) [.index (.var v) 0],
     .call "UInt8::to_field" (some []) [.index (.var v) 1],
     .call "UInt8::to_field" (some []) [.index (.var v) 2],
     .call "UInt8::to_field" (some []) [.index (.var v) 3],
     .call "UInt8::to_field" (some []) [.index (.var v) 4],
     .call "UInt8::to_field" (some []) [.index (.var v) 5],
     .call "UInt8::to_field" (some []) [.index (.var v) 6],
     .call "UInt8::to_field" (some []) [.index (.var v) 7]]

private theorem obsU64WordFields_heap {locals : Environment F Nat} {v : String} {w : UInt64}
    (hv : locals.find? (·.1 == v) = some (v, u64W w))
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (u64WordFieldsExpr v) h r h' cs) : h' = h := by
  obtain ⟨vs, dargs, -⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  have step : ∀ {i : Nat} {ha hb : Heap F} {u : SourceValue F} {c : List (Call F)},
      ObsExpr W [] locals (.call "UInt8::to_field" (some []) [.index (.var v) i]) ha u hb c →
      hb = ha := by
    intro i ha hb u c dc
    obtain ⟨_, _, _, _, di, evc⟩ := obsCall1_inv dc
    obtain ⟨-, rfl⟩ := obsIdx_inv hv di
    exact (u8_toField_w evc).2
  rw [step d7, step d6, step d5, step d4, step d3, step d2, step d1, step d0]

private theorem obsArray8_vars_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 n4 n5 n6 n7 : String} {v0 v1 v2 v3 v4 v5 v6 v7 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, v0))
    (h1 : locals.find? (·.1 == n1) = some (n1, v1))
    (h2 : locals.find? (·.1 == n2) = some (n2, v2))
    (h3 : locals.find? (·.1 == n3) = some (n3, v3))
    (h4 : locals.find? (·.1 == n4) = some (n4, v4))
    (h5 : locals.find? (·.1 == n5) = some (n5, v5))
    (h6 : locals.find? (·.1 == n6) = some (n6, v6))
    (h7 : locals.find? (·.1 == n7) = some (n7, v7))
    (d : ObsExpr W [] locals
      (.array [.var n0, .var n1, .var n2, .var n3, .var n4, .var n5, .var n6, .var n7])
      h r h' cs) :
    r = .tuple [v0, v1, v2, v3, v4, v5, v6, v7] ∧ h' = h := by
  obtain ⟨vs, args, rfl⟩ := d.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 d1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h2 d2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h3 d3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h4 d4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h5 d5
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h6 d6
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h7 d7
  exact ⟨rfl, rfl⟩

private theorem obsXorCheckStep_inv {locals : Environment F Nat}
    {vname : String} {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {xi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hw : locals.find? (·.1 == vname) = some (vname, u64W w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind xi, .bind ri])
        (.call "UInt8::xor_check_right" (some [])
          [.index (.var vname) i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (b : UInt8) (c' : List (Call F)),
      ObsExpr W [] ((xi, bv (u64b w i ^^^ b)) :: (ri, bv b) :: locals) body h r h' c' := by
  obtain ⟨vx, vr, hm, _, c2, dc, db⟩ := obsLetTuple2_inv ev
  obtain ⟨u0, u1, h1, h2, _, _, _, du0, du1, evc⟩ := obsCall2_inv dc
  obtain ⟨pr0, rfl⟩ := obsIdx_inv hw du0
  obtain rfl := ok_inj ((proj_u64W (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_inv hraw du1
  obtain ⟨b, -, hr, rfl⟩ := u8_xorCheckRight_w evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, c2, db⟩

private theorem obsXorSplit7CheckStep_inv {locals : Environment F Nat}
    {w : UInt64} {rawV : SourceValue F} {i : Nat} (hi : i < 8)
    {pi ri : String} {body : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (hw : locals.find? (·.1 == "b") = some ("b", u64W w))
    (hraw : locals.find? (·.1 == "raw") = some ("raw", rawV))
    (ev : ObsExpr W [] locals
      (.letValue (.tuple [.bind pi, .bind ri])
        (.call "UInt8::xor_split7_check_right" (some [])
          [.index (.var "b") i, .index (.var "raw") i])
        body) h r h' cs) :
    ∃ (b : UInt8) (c' : List (Call F)),
      ObsExpr W []
        ((pi, .tuple [.field (((u64b w i ^^^ b).toNat / 128 : Nat) : F),
                      .field ((((u64b w i ^^^ b).toNat % 128) * 2 : Nat) : F)]) ::
         (ri, bv b) :: locals) body h r h' c' := by
  obtain ⟨vp, vr, hm, _, c2, dc, db⟩ := obsLetTuple2_inv ev
  obtain ⟨u0, u1, h1, h2, _, _, _, du0, du1, evc⟩ := obsCall2_inv dc
  obtain ⟨pr0, rfl⟩ := obsIdx_inv hw du0
  obtain rfl := ok_inj ((proj_u64W (w := w) hi).symm.trans pr0)
  obtain ⟨-, rfl⟩ := obsIdx_inv hraw du1
  obtain ⟨b, -, hr, rfl⟩ := u8_xorSplit7CheckRight_w evc
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
  rcases hr with ⟨rfl, rfl⟩
  exact ⟨b, c2, db⟩

private theorem obsJoin7_inv {locals : Environment F Nat} {n0 n1 : String}
    {x0 x1 y0 y1 : F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (h0 : locals.find? (·.1 == n0) = some (n0, .tuple [.field x0, .field x1]))
    (h1 : locals.find? (·.1 == n1) = some (n1, .tuple [.field y0, .field y1]))
    (d : ObsExpr W [] locals (.call "UInt8::join7" (some []) [.var n0, .var n1]) h r h' cs) :
    r = .field (x0 + y1) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, d0, d1, evc⟩ := obsCall2_inv d
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 d0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 d1
  exact u8_join7_w evc

/-! ## Fused 64-bit `add3`/`add2` + XOR + rotate primitives -/

private def u64Add3XorRotrBody (xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String) :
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

private theorem obsU64Add3XorRotr_inv {a b x d : UInt64}
    {xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7 : String}
    (hx_ne_a : ("a" == xName) = false) (hx_ne_b : ("b" == xName) = false)
    (hx_ne_d : (xName == "d") = false)
    (hx_ne_raw : ("raw" == xName) = false) (hx_ne_res : ("res" == xName) = false)
    (hx_ne_clo : ("c_lo" == xName) = false)
    (hx_ne_x : ∀ s ∈ ["x0","r0","x1","r1","x2","r2","x3","r3","x4","r4","x5","r5","x6","r6","x7","r7"],
      (s == xName) = false)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (d0 : ObsExpr W [] [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)]
      (u64Add3XorRotrBody xName msgLo msgHi o0 o1 o2 o3 o4 o5 o6 o7) h r h' cs) :
    ∃ (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (v2 rawV : SourceValue F) (cloF chiF : F)
      (cr : List (Call F)),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = a + b + x ∧
      r = .tuple [u64W (a + b + x), v2] ∧
      ObsExpr W []
        (("c_hi", .field chiF) :: ("c_lo", .field cloF) :: ("res", u64W (a + b + x)) ::
         ("x7", bv (u64b d 7 ^^^ r7)) :: ("r7", bv r7) ::
         ("x6", bv (u64b d 6 ^^^ r6)) :: ("r6", bv r6) ::
         ("x5", bv (u64b d 5 ^^^ r5)) :: ("r5", bv r5) ::
         ("x4", bv (u64b d 4 ^^^ r4)) :: ("r4", bv r4) ::
         ("x3", bv (u64b d 3 ^^^ r3)) :: ("r3", bv r3) ::
         ("x2", bv (u64b d 2 ^^^ r2)) :: ("r2", bv r2) ::
         ("x1", bv (u64b d 1 ^^^ r1)) :: ("r1", bv r1) ::
         ("x0", bv (u64b d 0 ^^^ r0)) :: ("r0", bv r0) ::
         ("raw", rawV) :: [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)])
        (.array [.var o0, .var o1, .var o2, .var o3, .var o4, .var o5, .var o6, .var o7])
        h v2 h' cr := by
  have hx0 : [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)].find? (·.1 == xName) =
      some (xName, u64W x) :=
    obs_find_tail hx_ne_a (obs_find_tail hx_ne_b obs_find_head)
  have hd0 : [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)].find? (·.1 == "d") =
      some ("d", u64W d) :=
    obs_find_tail (by decide) (obs_find_tail (by decide) (obs_find_tail hx_ne_d obs_find_head))
  have hx_mem : ∀ s (hs : s ∈ ["x0","r0","x1","r1","x2","r2","x3","r3","x4","r4","x5","r5","x6","r6","x7","r7"]),
      (s == xName) = false := hx_ne_x
  unfold u64Add3XorRotrBody at d0
  obtain ⟨rawV, _, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfa, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfb, dt2, -⟩ := dt1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfx, dt3, -⟩ := dt2.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt3.nil_inv
  have h1a := obsU64WordFields_heap (by find_loc) dwfa
  have h1b := obsU64WordFields_heap (by find_loc) dwfb
  have h1x := obsU64WordFields_heap hx0 dwfx
  subst h1a h1b h1x
  have hd1 := obs_find_tail (k' := "raw") (v' := rawV) (by decide) hd0
  obtain ⟨r0, _, d2⟩ := obsXorCheckStep_inv (by decide) hd1 obs_find_head d1
  obtain ⟨r1, _, d3⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide)
        (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))))) (by find_loc) d4
  obtain ⟨r4, _, d6⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide)
        (obs_find_tail (by decide) (obs_find_tail (by decide)
          (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))))))) (by find_loc) d5
  obtain ⟨r5, _, d7⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide)
        (obs_find_tail (by decide) (obs_find_tail (by decide)
          (obs_find_tail (by decide) (obs_find_tail (by decide)
            (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))))))))) (by find_loc) d6
  obtain ⟨r6, _, d8⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide)
        (obs_find_tail (by decide) (obs_find_tail (by decide)
          (obs_find_tail (by decide) (obs_find_tail (by decide)
            (obs_find_tail (by decide) (obs_find_tail (by decide)
              (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))))))))))) (by find_loc) d7
  obtain ⟨r7, _, d9⟩ := obsXorCheckStep_inv (by decide)
    (obs_find_tail (by decide) (obs_find_tail (by decide)
      (obs_find_tail (by decide) (obs_find_tail (by decide)
        (obs_find_tail (by decide) (obs_find_tail (by decide)
          (obs_find_tail (by decide) (obs_find_tail (by decide)
            (obs_find_tail (by decide) (obs_find_tail (by decide)
              (obs_find_tail (by decide) (obs_find_tail (by decide)
                (obs_find_tail (by decide) (obs_find_tail (by decide) hd1)))))))))))))) (by find_loc) d8
  obtain ⟨resV, _, _, _, dres, d10⟩ := obsLetBind_inv d9
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) dres
  let resW := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv r0, bv r1, bv r2, bv r3, bv r4, bv r5, bv r6, bv r7] : SourceValue F) =
      u64W resW := (u64W_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  have hx_res : (("res", u64W resW) ::
      ("x7", bv (u64b d 7 ^^^ r7)) :: ("r7", bv r7) ::
      ("x6", bv (u64b d 6 ^^^ r6)) :: ("r6", bv r6) ::
      ("x5", bv (u64b d 5 ^^^ r5)) :: ("r5", bv r5) ::
      ("x4", bv (u64b d 4 ^^^ r4)) :: ("r4", bv r4) ::
      ("x3", bv (u64b d 3 ^^^ r3)) :: ("r3", bv r3) ::
      ("x2", bv (u64b d 2 ^^^ r2)) :: ("r2", bv r2) ::
      ("x1", bv (u64b d 1 ^^^ r1)) :: ("r1", bv r1) ::
      ("x0", bv (u64b d 0 ^^^ r0)) :: ("r0", bv r0) ::
      ("raw", rawV) :: [("a", u64W a), ("b", u64W b), (xName, u64W x), ("d", u64W d)]).find?
        (·.1 == xName) = some (xName, u64W x) :=
    obs_find_tail hx_ne_res <|
    obs_find_tail (hx_mem "x7" (by decide)) <| obs_find_tail (hx_mem "r7" (by decide)) <|
    obs_find_tail (hx_mem "x6" (by decide)) <| obs_find_tail (hx_mem "r6" (by decide)) <|
    obs_find_tail (hx_mem "x5" (by decide)) <| obs_find_tail (hx_mem "r5" (by decide)) <|
    obs_find_tail (hx_mem "x4" (by decide)) <| obs_find_tail (hx_mem "r4" (by decide)) <|
    obs_find_tail (hx_mem "x3" (by decide)) <| obs_find_tail (hx_mem "r3" (by decide)) <|
    obs_find_tail (hx_mem "x2" (by decide)) <| obs_find_tail (hx_mem "r2" (by decide)) <|
    obs_find_tail (hx_mem "x1" (by decide)) <| obs_find_tail (hx_mem "r1" (by decide)) <|
    obs_find_tail (hx_mem "x0" (by decide)) <| obs_find_tail (hx_mem "r0" (by decide)) <|
    obs_find_tail hx_ne_raw hx0
  -- c_lo
  obtain ⟨cloV, _, _, _, dclo, d11⟩ := obsLetBind_inv d10
  obtain ⟨_, _, _, _, _, dsubL, dlitL, opdivL, -⟩ := dclo.binary_inv
  obtain ⟨_, _, _, _, _, daddL2, dlr, opsubL, -⟩ := dsubL.binary_inv
  obtain ⟨_, _, _, _, _, daddL1, dlx, opaddL2, -⟩ := daddL2.binary_inv
  obtain ⟨_, _, _, _, _, dla, dlb, opaddL1, -⟩ := daddL1.binary_inv
  obtain ⟨_, _, _, _, dva, eva⟩ := obsCall1_inv dla
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dva
  obtain ⟨rfl, rfl⟩ := lo32_refines eva
  obtain ⟨_, _, _, _, dvb, evb⟩ := obsCall1_inv dlb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvb
  obtain ⟨rfl, rfl⟩ := lo32_refines evb
  obtain rfl := binop_add opaddL1
  obtain ⟨_, _, _, _, dvx, evx⟩ := obsCall1_inv dlx
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hx_res dvx
  obtain ⟨rfl, rfl⟩ := lo32_refines evx
  obtain rfl := binop_add opaddL2
  obtain ⟨_, _, _, _, dvr, evr⟩ := obsCall1_inv dlr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dvr
  obtain ⟨rfl, rfl⟩ := lo32_refines evr
  obtain rfl := binop_sub opsubL
  obtain ⟨rfl, rfl, rfl⟩ := dlitL.literal_inv
  obtain rfl := binop_div base_ne_zero opdivL
  -- constrain_eq!(c_lo * (c_lo - 1) * (c_lo - 2), 0)
  obtain ⟨_, _, _, _, dassL, d12⟩ := obsLetWild_inv d11
  obtain ⟨_, _, _, _, dlhsL, drhsL⟩ := obsAssertEq_inv dassL
  obtain ⟨rfl, rfl, rfl⟩ := drhsL.literal_inv
  obtain ⟨_, _, _, _, _, dmulL1, dsubL2, opmulL2, -⟩ := dlhsL.binary_inv
  obtain ⟨_, _, _, _, _, dcl1, dsubL1, opmulL1, -⟩ := dmulL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcl1
  obtain ⟨_, _, _, _, _, dcl2, d1L, opsubL1, -⟩ := dsubL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcl2
  obtain ⟨rfl, rfl, rfl⟩ := d1L.literal_inv
  obtain rfl := binop_sub opsubL1; obtain rfl := binop_mul opmulL1
  obtain ⟨_, _, _, _, _, dcl3, d2L, opsubL2, -⟩ := dsubL2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcl3
  obtain ⟨rfl, rfl, rfl⟩ := d2L.literal_inv
  obtain rfl := binop_sub opsubL2
  have hclo_poly := (Value.field.inj (binop_mul opmulL2)).symm
  -- c_hi
  obtain ⟨chiV, _, _, _, dchi, d13⟩ := obsLetBind_inv d12
  obtain ⟨_, _, _, _, _, dsubH, dlitH, opdivH, -⟩ := dchi.binary_inv
  obtain ⟨_, _, _, _, _, daddH3, dhr, opsubH, -⟩ := dsubH.binary_inv
  obtain ⟨_, _, _, _, _, daddH2, dclv, opaddH3, -⟩ := daddH3.binary_inv
  obtain ⟨_, _, _, _, _, daddH1, dhx, opaddH2, -⟩ := daddH2.binary_inv
  obtain ⟨_, _, _, _, _, dha, dhb, opaddH1, -⟩ := daddH1.binary_inv
  obtain ⟨_, _, _, _, dvaH, evaH⟩ := obsCall1_inv dha
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvaH
  obtain ⟨rfl, rfl⟩ := hi32_refines evaH
  obtain ⟨_, _, _, _, dvbH, evbH⟩ := obsCall1_inv dhb
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvbH
  obtain ⟨rfl, rfl⟩ := hi32_refines evbH
  obtain rfl := binop_add opaddH1
  obtain ⟨_, _, _, _, dvxH, evxH⟩ := obsCall1_inv dhx
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail hx_ne_clo hx_res) dvxH
  obtain ⟨rfl, rfl⟩ := hi32_refines evxH
  obtain rfl := binop_add opaddH2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dclv
  obtain rfl := binop_add opaddH3
  obtain ⟨_, _, _, _, dvrH, evrH⟩ := obsCall1_inv dhr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvrH
  obtain ⟨rfl, rfl⟩ := hi32_refines evrH
  obtain rfl := binop_sub opsubH
  obtain ⟨rfl, rfl, rfl⟩ := dlitH.literal_inv
  obtain rfl := binop_div base_ne_zero opdivH
  -- constrain_eq!(c_hi * (c_hi - 1) * (c_hi - 2), 0)
  obtain ⟨_, _, _, _, dassH, d14⟩ := obsLetWild_inv d13
  obtain ⟨_, _, _, _, dlhsH, drhsH⟩ := obsAssertEq_inv dassH
  obtain ⟨rfl, rfl, rfl⟩ := drhsH.literal_inv
  obtain ⟨_, _, _, _, _, dmulH1, dsubH2, opmulH2, -⟩ := dlhsH.binary_inv
  obtain ⟨_, _, _, _, _, dch1, dsubH1, opmulH1, -⟩ := dmulH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dch1
  obtain ⟨_, _, _, _, _, dch2, d1H, opsubH1, -⟩ := dsubH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dch2
  obtain ⟨rfl, rfl, rfl⟩ := d1H.literal_inv
  obtain rfl := binop_sub opsubH1; obtain rfl := binop_mul opmulH1
  obtain ⟨_, _, _, _, _, dch3, d2H, opsubH2, -⟩ := dsubH2.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dch3
  obtain ⟨rfl, rfl, rfl⟩ := d2H.literal_inv
  obtain rfl := binop_sub opsubH2
  have hchi_poly := (Value.field.inj (binop_mul opmulH2)).symm
  -- Soundness of resW = a + b + x
  have hsum : resW = a + b + x :=
    u64_add3_sound a b x resW _ _ rfl hclo_poly rfl hchi_poly
  rw [hsum] at d14
  obtain ⟨vs, dargs, rfl⟩ := d14.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨v2, _, _, _, _, rfl, darr, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvres
  exact ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, rawV, _, _, _, hsum, rfl, darr⟩

private theorem u64b_xor_ofBytes (d : UInt64) (r0 r1 r2 r3 r4 r5 r6 r7 : UInt8) (w : UInt64)
    (hw : u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = w) :
    u64b (d ^^^ w) 0 = u64b d 0 ^^^ r0 ∧
    u64b (d ^^^ w) 1 = u64b d 1 ^^^ r1 ∧
    u64b (d ^^^ w) 2 = u64b d 2 ^^^ r2 ∧
    u64b (d ^^^ w) 3 = u64b d 3 ^^^ r3 ∧
    u64b (d ^^^ w) 4 = u64b d 4 ^^^ r4 ∧
    u64b (d ^^^ w) 5 = u64b d 5 ^^^ r5 ∧
    u64b (d ^^^ w) 6 = u64b d 6 ^^^ r6 ∧
    u64b (d ^^^ w) 7 = u64b d 7 ^^^ r7 := by
  subst hw
  have htot := u64OfBytes_toNat (u64b d 0 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 0)
    (u64b d 1 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 1)
    (u64b d 2 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 2)
    (u64b d 3 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 3)
    (u64b d 4 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 4)
    (u64b d 5 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 5)
    (u64b d 6 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 6)
    (u64b d 7 ^^^ u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 7)
  have hru := u64OfBytes_toNat r0 r1 r2 r3 r4 r5 r6 r7
  have hr0 := r0.toNat_lt; have hr1 := r1.toNat_lt; have hr2 := r2.toNat_lt; have hr3 := r3.toNat_lt
  have hr4 := r4.toNat_lt; have hr5 := r5.toNat_lt; have hr6 := r6.toNat_lt; have hr7 := r7.toNat_lt
  have hb0 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 0 = r0 := UInt8.toNat_inj.mp (by rw [u64b_0, hru]; omega)
  have hb1 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 1 = r1 := UInt8.toNat_inj.mp (by rw [u64b_1, hru]; omega)
  have hb2 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 2 = r2 := UInt8.toNat_inj.mp (by rw [u64b_2, hru]; omega)
  have hb3 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 3 = r3 := UInt8.toNat_inj.mp (by rw [u64b_3, hru]; omega)
  have hb4 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 4 = r4 := UInt8.toNat_inj.mp (by rw [u64b_4, hru]; omega)
  have hb5 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 5 = r5 := UInt8.toNat_inj.mp (by rw [u64b_5, hru]; omega)
  have hb6 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 6 = r6 := UInt8.toNat_inj.mp (by rw [u64b_6, hru]; omega)
  have hb7 : u64b (u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7) 7 = r7 := UInt8.toNat_inj.mp (by rw [u64b_7, hru]; omega)
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7] at htot
  rw [← u64_xor_bytes, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hx0 := (u64b d 0 ^^^ r0).toNat_lt; have hx1 := (u64b d 1 ^^^ r1).toNat_lt
  have hx2 := (u64b d 2 ^^^ r2).toNat_lt; have hx3 := (u64b d 3 ^^^ r3).toNat_lt
  have hx4 := (u64b d 4 ^^^ r4).toNat_lt; have hx5 := (u64b d 5 ^^^ r5).toNat_lt
  have hx6 := (u64b d 6 ^^^ r6).toNat_lt; have hx7 := (u64b d 7 ^^^ r7).toNat_lt
  refine ⟨UInt8.toNat_inj.mp (by rw [u64b_0, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_1, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_2, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_3, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_4, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_5, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_6, htot]; omega),
          UInt8.toNat_inj.mp (by rw [u64b_7, htot]; omega)⟩

theorem add3_xor_rotr32_refines {a b x d : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add3_xor_rotr32" [u64W a, u64W b, u64W x, u64W d] h r h' cs) :
    r = .tuple [u64W (a + b + x), u64W (rotR64 (d ^^^ (a + b + x)) 32)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.add3_xor_rotr32.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.add3_xor_rotr32, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", u64W a), ("b", u64W b), ("x", u64W x), ("d", u64W d)]
    (u64Add3XorRotrBody "x" "blake2b add3 c_lo" "blake2b add3 c_hi"
      "x4" "x5" "x6" "x7" "x0" "x1" "x2" "x3") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, _, _, _, hw, rfl, darr⟩ :=
    obsU64Add3XorRotr_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d0
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64b_xor_ofBytes d r0 r1 r2 r3 r4 r5 r6 r7 (a + b + x) hw
  have hrot : (.tuple [bv (u64b d 4 ^^^ r4), bv (u64b d 5 ^^^ r5), bv (u64b d 6 ^^^ r6),
      bv (u64b d 7 ^^^ r7), bv (u64b d 0 ^^^ r0), bv (u64b d 1 ^^^ r1), bv (u64b d 2 ^^^ r2),
      bv (u64b d 3 ^^^ r3)] : SourceValue F) = u64W (rotR64 (d ^^^ (a + b + x)) 32) := by
    rw [← u64W_ofBytes, ← u64_rotr32_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (a + b + x), v]) hrot, rfl⟩

theorem add3_xor_rotr16_refines {a b y d : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add3_xor_rotr16" [u64W a, u64W b, u64W y, u64W d] h r h' cs) :
    r = .tuple [u64W (a + b + y), u64W (rotR64 (d ^^^ (a + b + y)) 16)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.add3_xor_rotr16.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.add3_xor_rotr16, ControlLower.hasControl]) ev
  change ObsExpr W [] [("a", u64W a), ("b", u64W b), ("y", u64W y), ("d", u64W d)]
    (u64Add3XorRotrBody "y" "blake2b add3b c_lo" "blake2b add3b c_hi"
      "x2" "x3" "x4" "x5" "x6" "x7" "x0" "x1") h r h' cs at d0
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, v2, _, _, _, _, hw, rfl, darr⟩ :=
    obsU64Add3XorRotr_inv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) d0
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64b_xor_ofBytes d r0 r1 r2 r3 r4 r5 r6 r7 (a + b + y) hw
  have hrot : (.tuple [bv (u64b d 2 ^^^ r2), bv (u64b d 3 ^^^ r3), bv (u64b d 4 ^^^ r4),
      bv (u64b d 5 ^^^ r5), bv (u64b d 6 ^^^ r6), bv (u64b d 7 ^^^ r7), bv (u64b d 0 ^^^ r0),
      bv (u64b d 1 ^^^ r1)] : SourceValue F) = u64W (rotR64 (d ^^^ (a + b + y)) 16) := by
    rw [← u64W_ofBytes, ← u64_rotr16_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (a + b + y), v]) hrot, rfl⟩

private def u64Add2TailExpr (msgLo msgHi : String) (tail : Aiur.Generic.Expr F) :
    Aiur.Generic.Expr F :=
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
    (.builtin (.assertEq { message := some msgLo, runtimeCheck := false })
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
    (.builtin (.assertEq { message := some msgHi, runtimeCheck := false })
      [.binary .mul (.var "c_hi") (.binary .sub (.var "c_hi") (.literal (1 : F))),
       .literal (0 : F)]) <|
  tail

private theorem obsU64Add2Tail_inv {locals : Environment F Nat}
    {c d : UInt64} {r0 r1 r2 r3 r4 r5 r6 r7 : UInt8} {msgLo msgHi : String}
    {tail : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hc : locals.find? (·.1 == "c") = some ("c", u64W c))
    (hd : locals.find? (·.1 == "d") = some ("d", u64W d))
    (hr0 : locals.find? (·.1 == "r0") = some ("r0", bv r0))
    (hr1 : locals.find? (·.1 == "r1") = some ("r1", bv r1))
    (hr2 : locals.find? (·.1 == "r2") = some ("r2", bv r2))
    (hr3 : locals.find? (·.1 == "r3") = some ("r3", bv r3))
    (hr4 : locals.find? (·.1 == "r4") = some ("r4", bv r4))
    (hr5 : locals.find? (·.1 == "r5") = some ("r5", bv r5))
    (hr6 : locals.find? (·.1 == "r6") = some ("r6", bv r6))
    (hr7 : locals.find? (·.1 == "r7") = some ("r7", bv r7))
    (d9 : ObsExpr W [] locals (u64Add2TailExpr msgLo msgHi tail) h r h' cs) :
    ∃ (cloF chiF : F) (ct : List (Call F)),
      u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7 = c + d ∧
      ObsExpr W [] (("c_hi", .field chiF) :: ("c_lo", .field cloF) :: ("res", u64W (c + d)) :: locals)
        tail h r h' ct := by
  unfold u64Add2TailExpr at d9
  obtain ⟨resV, _, _, _, dres, d10⟩ := obsLetBind_inv d9
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_inv hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 dres
  let resW := u64OfBytes r0 r1 r2 r3 r4 r5 r6 r7
  have hresW : (.tuple [bv r0, bv r1, bv r2, bv r3, bv r4, bv r5, bv r6, bv r7] : SourceValue F) =
      u64W resW := (u64W_ofBytes r0 r1 r2 r3 r4 r5 r6 r7).symm
  rw [hresW] at d10
  obtain ⟨cloV, _, _, _, dclo, d11⟩ := obsLetBind_inv d10
  obtain ⟨_, _, _, _, _, dsubL, dlitL, opdivL, -⟩ := dclo.binary_inv
  obtain ⟨_, _, _, _, _, daddL, dlr, opsubL, -⟩ := dsubL.binary_inv
  obtain ⟨_, _, _, _, _, dlc, dld, opaddL, -⟩ := daddL.binary_inv
  obtain ⟨_, _, _, _, dvc, evc⟩ := obsCall1_inv dlc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) hc) dvc
  obtain ⟨rfl, rfl⟩ := lo32_refines evc
  obtain ⟨_, _, _, _, dvd, evd⟩ := obsCall1_inv dld
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) hd) dvd
  obtain ⟨rfl, rfl⟩ := lo32_refines evd
  obtain rfl := binop_add opaddL
  obtain ⟨_, _, _, _, dvr, evr⟩ := obsCall1_inv dlr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dvr
  obtain ⟨rfl, rfl⟩ := lo32_refines evr
  obtain rfl := binop_sub opsubL
  obtain ⟨rfl, rfl, rfl⟩ := dlitL.literal_inv
  obtain rfl := binop_div base_ne_zero opdivL
  obtain ⟨_, _, _, _, dassL, d12⟩ := obsLetWild_inv d11
  obtain ⟨_, _, _, _, dlhsL, drhsL⟩ := obsAssertEq_inv dassL
  obtain ⟨rfl, rfl, rfl⟩ := drhsL.literal_inv
  obtain ⟨_, _, _, _, _, dcl1, dsubL1, opmulL, -⟩ := dlhsL.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcl1
  obtain ⟨_, _, _, _, _, dcl2, d1L, opsubL1, -⟩ := dsubL1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dcl2
  obtain ⟨rfl, rfl, rfl⟩ := d1L.literal_inv
  obtain rfl := binop_sub opsubL1
  have hclo_poly := (Value.field.inj (binop_mul opmulL)).symm
  obtain ⟨chiV, _, _, _, dchi, d13⟩ := obsLetBind_inv d12
  obtain ⟨_, _, _, _, _, dsubH, dlitH, opdivH, -⟩ := dchi.binary_inv
  obtain ⟨_, _, _, _, _, daddH2, dhr, opsubH, -⟩ := dsubH.binary_inv
  obtain ⟨_, _, _, _, _, daddH1, dclv, opaddH2, -⟩ := daddH2.binary_inv
  obtain ⟨_, _, _, _, _, dhc, dhd, opaddH1, -⟩ := daddH1.binary_inv
  obtain ⟨_, _, _, _, dvcH, evcH⟩ := obsCall1_inv dhc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) (obs_find_tail (by decide) hc)) dvcH
  obtain ⟨rfl, rfl⟩ := hi32_refines evcH
  obtain ⟨_, _, _, _, dvdH, evdH⟩ := obsCall1_inv dhd
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (obs_find_tail (by decide) (obs_find_tail (by decide) hd)) dvdH
  obtain ⟨rfl, rfl⟩ := hi32_refines evdH
  obtain rfl := binop_add opaddH1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dclv
  obtain rfl := binop_add opaddH2
  obtain ⟨_, _, _, _, dvrH, evrH⟩ := obsCall1_inv dhr
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvrH
  obtain ⟨rfl, rfl⟩ := hi32_refines evrH
  obtain rfl := binop_sub opsubH
  obtain ⟨rfl, rfl, rfl⟩ := dlitH.literal_inv
  obtain rfl := binop_div base_ne_zero opdivH
  obtain ⟨_, _, _, _, dassH, d14⟩ := obsLetWild_inv d13
  obtain ⟨_, _, _, _, dlhsH, drhsH⟩ := obsAssertEq_inv dassH
  obtain ⟨rfl, rfl, rfl⟩ := drhsH.literal_inv
  obtain ⟨_, _, _, _, _, dch1, dsubH1, opmulH, -⟩ := dlhsH.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dch1
  obtain ⟨_, _, _, _, _, dch2, d1H, opsubH1, -⟩ := dsubH1.binary_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dch2
  obtain ⟨rfl, rfl, rfl⟩ := d1H.literal_inv
  obtain rfl := binop_sub opsubH1
  have hchi_poly := (Value.field.inj (binop_mul opmulH)).symm
  have hsum : resW = c + d :=
    u64_add2_sound c d resW _ _ rfl hclo_poly rfl hchi_poly
  rw [hsum] at d14
  exact ⟨_, _, _, hsum, d14⟩

private def u64Add2XorRotr24Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8) (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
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
  u64Add2TailExpr "blake2b add2 c_lo" "blake2b add2 c_hi"
    (.tuple [.var "res",
      .array [.var "x3", .var "x4", .var "x5", .var "x6", .var "x7", .var "x0", .var "x1", .var "x2"]])

theorem add2_xor_rotr24_refines {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add2_xor_rotr24" [u64W c, u64W d, u64W b] h r h' cs) :
    r = .tuple [u64W (c + d), u64W (rotR64 (b ^^^ (c + d)) 24)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.add2_xor_rotr24.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.add2_xor_rotr24, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", u64W c), ("d", u64W d), ("b", u64W b)]
    u64Add2XorRotr24Body h r h' cs at d0
  unfold u64Add2XorRotr24Body at d0
  obtain ⟨rawV, _, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1c := obsU64WordFields_heap (by find_loc) dwfc
  have h1d := obsU64WordFields_heap (by find_loc) dwfd
  subst h1c h1d
  obtain ⟨r0, _, d2⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d1
  obtain ⟨r1, _, d3⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨r4, _, d6⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d5
  obtain ⟨r5, _, d7⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d6
  obtain ⟨r6, _, d8⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d7
  obtain ⟨r7, _, d9⟩ := obsXorCheckStep_inv (by decide) (by find_loc) (by find_loc) d8
  obtain ⟨_, _, _, hw, dtail⟩ := obsU64Add2Tail_inv (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) d9
  obtain ⟨vs, dargs, rfl⟩ := dtail.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dargs1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, darr, dargs2, -⟩ := dargs1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dargs2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvres
  obtain ⟨rfl, rfl⟩ := obsArray8_vars_inv (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) darr
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64b_xor_ofBytes b r0 r1 r2 r3 r4 r5 r6 r7 (c + d) hw
  have hrot : (.tuple [bv (u64b b 3 ^^^ r3), bv (u64b b 4 ^^^ r4), bv (u64b b 5 ^^^ r5),
      bv (u64b b 6 ^^^ r6), bv (u64b b 7 ^^^ r7), bv (u64b b 0 ^^^ r0), bv (u64b b 1 ^^^ r1),
      bv (u64b b 2 ^^^ r2)] : SourceValue F) = u64W (rotR64 (b ^^^ (c + d)) 24) := by
    rw [← u64W_ofBytes, ← u64_rotr24_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (c + d), v]) hrot, rfl⟩

private def u64Add2XorRotr63Body : Aiur.Generic.Expr F :=
  .letValue (.bind "raw")
    (.hint (.array .field 8) (.tuple [u64WordFieldsExpr "c", u64WordFieldsExpr "d"]) "u64.add2") <|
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
  u64Add2TailExpr "blake2b add2b c_lo" "blake2b add2b c_hi"
    (.letValue (.bind "rot")
      (.array
        [.call "UInt8::join7" (some []) [.var "p7", .var "p0"],
         .call "UInt8::join7" (some []) [.var "p0", .var "p1"],
         .call "UInt8::join7" (some []) [.var "p1", .var "p2"],
         .call "UInt8::join7" (some []) [.var "p2", .var "p3"],
         .call "UInt8::join7" (some []) [.var "p3", .var "p4"],
         .call "UInt8::join7" (some []) [.var "p4", .var "p5"],
         .call "UInt8::join7" (some []) [.var "p5", .var "p6"],
         .call "UInt8::join7" (some []) [.var "p6", .var "p7"]])
      (.tuple [.var "res", .var "rot"]))

theorem add2_xor_rotr63_refines {c d b : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::add2_xor_rotr63" [u64W c, u64W d, u64W b] h r h' cs) :
    r = .tuple [u64W (c + d), u64W (rotR64 (b ^^^ (c + d)) 63)] ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.add2_xor_rotr63.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.add2_xor_rotr63, ControlLower.hasControl]) ev
  change ObsExpr W [] [("c", u64W c), ("d", u64W d), ("b", u64W b)]
    u64Add2XorRotr63Body h r h' cs at d0
  unfold u64Add2XorRotr63Body at d0
  obtain ⟨rawV, _, _, _, dhint, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, _, dkey, -, -⟩ := dhint.hint_inv
  obtain ⟨_, dtargs, -⟩ := dkey.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dwfc, dt1, -⟩ := dtargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dwfd, dt2, -⟩ := dt1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dt2.nil_inv
  have h1c := obsU64WordFields_heap (by find_loc) dwfc
  have h1d := obsU64WordFields_heap (by find_loc) dwfd
  subst h1c h1d
  obtain ⟨r0, _, d2⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d1
  obtain ⟨r1, _, d3⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d2
  obtain ⟨r2, _, d4⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d3
  obtain ⟨r3, _, d5⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d4
  obtain ⟨r4, _, d6⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d5
  obtain ⟨r5, _, d7⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d6
  obtain ⟨r6, _, d8⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d7
  obtain ⟨r7, _, d9⟩ := obsXorSplit7CheckStep_inv (by decide) (by find_loc) (by find_loc) d8
  obtain ⟨_, _, _, hw, dtail⟩ := obsU64Add2Tail_inv (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) (by find_loc) (by find_loc) d9
  obtain ⟨rotV, _, _, _, drot, dret⟩ := obsLetBind_inv dtail
  obtain ⟨_, dargs, rfl⟩ := drot.array_inv
  obtain ⟨_, _, _, _, _, rfl, dj0, a1, -⟩ := dargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dj7, a8, -⟩ := a7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj0
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj1
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj2
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj3
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj4
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj5
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj6
  obtain ⟨rfl, rfl⟩ := obsJoin7_inv (by find_loc) (by find_loc) dj7
  obtain ⟨_, drargs, rfl⟩ := dret.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, dvres, dr1, -⟩ := drargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dvrot, dr2, -⟩ := dr1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := dr2.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dvres
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head dvrot
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := u64b_xor_ofBytes b r0 r1 r2 r3 r4 r5 r6 r7 (c + d) hw
  have hjoin : ∀ p q : UInt8,
      (.field (((p.toNat / 128 : Nat) : F) + (((q.toNat % 128) * 2 : Nat) : F)) : SourceValue F) =
        bv (join7b p q) := by
    intro p q
    simp only [bv, join7b_toNat, Nat.cast_add]
  have hrot : (.tuple [
      .field ((((u64b b 7 ^^^ r7).toNat / 128 : Nat) : F) + ((((u64b b 0 ^^^ r0).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 0 ^^^ r0).toNat / 128 : Nat) : F) + ((((u64b b 1 ^^^ r1).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 1 ^^^ r1).toNat / 128 : Nat) : F) + ((((u64b b 2 ^^^ r2).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 2 ^^^ r2).toNat / 128 : Nat) : F) + ((((u64b b 3 ^^^ r3).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 3 ^^^ r3).toNat / 128 : Nat) : F) + ((((u64b b 4 ^^^ r4).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 4 ^^^ r4).toNat / 128 : Nat) : F) + ((((u64b b 5 ^^^ r5).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 5 ^^^ r5).toNat / 128 : Nat) : F) + ((((u64b b 6 ^^^ r6).toNat % 128) * 2 : Nat) : F)),
      .field ((((u64b b 6 ^^^ r6).toNat / 128 : Nat) : F) + ((((u64b b 7 ^^^ r7).toNat % 128) * 2 : Nat) : F))] :
      SourceValue F) = u64W (rotR64 (b ^^^ (c + d)) 63) := by
    simp only [hjoin]
    rw [← u64W_ofBytes, ← u64_rotr63_bytes, e0, e1, e2, e3, e4, e5, e6, e7]
  exact ⟨congrArg (fun v => Value.tuple [u64W (c + d), v]) hrot, rfl⟩

/-! ## `Blake2b512::g_fn` and `Blake2b512::blake2b_round` -/

theorem g_fn_refines {a b c d x y : UInt64} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::g_fn" [u64W a, u64W b, u64W c, u64W d, u64W x, u64W y] h r h' cs) :
    let m := mix a b c d x y
    r = .tuple [u64W m.1, u64W m.2.1, u64W m.2.2.1, u64W m.2.2.2] ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e1, e2, e3, e4, rfl, rfl, -⟩ :=
    «Blake2b512::g_fn».obs ev
  obtain ⟨h1, rfl⟩ := add3_xor_rotr32_refines e1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h1
  rcases h1 with ⟨rfl, rfl⟩
  obtain ⟨h2, rfl⟩ := add2_xor_rotr24_refines e2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h2
  rcases h2 with ⟨rfl, rfl⟩
  obtain ⟨h3, rfl⟩ := add3_xor_rotr16_refines e3
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h3
  rcases h3 with ⟨rfl, rfl⟩
  obtain ⟨h4, rfl⟩ := add2_xor_rotr63_refines e4
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at h4
  rcases h4 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

private theorem obsLetArray4_inv {locals : Environment F Nat}
    {n0 n1 n2 n3 : String} {e body : Aiur.Generic.Expr F}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals
      (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3]) e body) h r h' cs) :
    ∃ v0 v1 v2 v3 hm c1 c2, ObsExpr W [] locals e h (.tuple [v0, v1, v2, v3]) hm c1 ∧
      ObsExpr W [] ((n0, v0) :: (n1, v1) :: (n2, v2) :: (n3, v3) :: locals) body hm r h' c2 := by
  obtain ⟨v, hm, bs, c1, c2, de, hmt, db, -⟩ := d.letValue_inv
  cases v with
  | tuple vs =>
    rw [matchPattern_array] at hmt
    rcases vs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;>
      simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at hmt
    subst hmt
    exact ⟨v0, v1, v2, v3, hm, c1, c2, de, db⟩
  | field _ | ptr _ _ | construct _ _ _ =>
    simp [World.matchPattern, matchPatternWith] at hmt

private theorem obsCall6_inv {locals : Environment F Nat} {name : String}
    {e0 e1 e2 e3 e4 e5 : Aiur.Generic.Expr F} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (d : ObsExpr W [] locals (.call name (some []) [e0, e1, e2, e3, e4, e5]) h r h' cs) :
    ∃ v0 v1 v2 v3 v4 v5 h1 h2 h3 h4 h5 hm c0 c1 c2 c3 c4 c5 cf,
      ObsExpr W [] locals e0 h v0 h1 c0 ∧
      ObsExpr W [] locals e1 h1 v1 h2 c1 ∧
      ObsExpr W [] locals e2 h2 v2 h3 c2 ∧
      ObsExpr W [] locals e3 h3 v3 h4 c3 ∧
      ObsExpr W [] locals e4 h4 v4 h5 c4 ∧
      ObsExpr W [] locals e5 h5 v5 hm c5 ∧
      ObsFn W name [v0, v1, v2, v3, v4, v5] hm r h' cf := by
  obtain ⟨vs, hm, _, cf, args, evf, -⟩ := d.call_inv
  rw [instanceName_plain_some] at evf
  obtain ⟨v0, _, h1, c0, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨v1, _, h2, c1, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨v2, _, h3, c2, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨v3, _, h4, c3, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨v4, _, h5, c4, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨v5, _, h6, c5, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a6.nil_inv
  exact ⟨v0, v1, v2, v3, v4, v5, h1, h2, h3, h4, h5, hm, c0, c1, c2, c3, c4, c5, cf,
    d0, d1, d2, d3, d4, d5, evf⟩

private theorem proj_state16V (s : State) (i : Nat) (hi : i < 16) :
    projectValue (state16V s) i =
      .ok (u64W (#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                   s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15][i]'hi)) := by
  interval_cases i <;> rfl

private theorem proj_block128V (m : Block) (i : Nat) (hi : i < 16) :
    projectValue (block128V m) i =
      .ok (u64W (#[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                   m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15][i]'hi)) := by
  interval_cases i <;> rfl

private theorem proj_digest64V (d : Digest64) (i : Nat) (hi : i < 8) :
    projectValue (digest64V d) i =
      .ok (u64W (#[d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7][i]'hi)) := by
  interval_cases i <;> rfl

theorem blake2b_round_refines {s : State} {pm : Block} {r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::blake2b_round" [state16V s, block128V pm] h r h' cs) :
    r = state16V (roundDiag (roundCol s pm) pm) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.blake2b_round.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.blake2b_round, ControlLower.hasControl]) ev
  simp only [MultiStarkSource.Aggregate.Blake2b512.blake2b_round] at d0
  -- 4 column quarter-rounds
  have colStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {i0 i1 i2 i3 j0 j1 : Nat} (hi0 : i0 < 16) (hi1 : i1 < 16) (hi2 : i2 < 16) (hi3 : i3 < 16)
      (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)},
      locals.find? (·.1 == "v") = some ("v", state16V s) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      ObsExpr W [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.index (.var "v") i0, .index (.var "v") i1, .index (.var "v") i2,
             .index (.var "v") i3, .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he c →
      let sv := #[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                  s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15]
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix sv[i0] sv[i1] sv[i2] sv[i3] mv[j0] mv[j1]
      ∃ c', ObsExpr W [] ((n0, u64W g.1) :: (n1, u64W g.2.1) ::
        (n2, u64W g.2.2.1) :: (n3, u64W g.2.2.2) :: locals) body hb res he c' := by
    intro locals n0 n1 n2 n3 i0 i1 i2 i3 j0 j1 hi0 hi1 hi2 hi3 hj0 hj1 body hb he res c hv hm de
    obtain ⟨v0, v1, v2, v3, _, _, c2, dc, db⟩ := obsLetArray4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      da0, da1, da2, da3, da4, da5, evg⟩ := obsCall6_inv dc
    obtain ⟨p0, rfl⟩ := obsIdx_inv hv da0; obtain rfl := ok_inj ((proj_state16V s i0 hi0).symm.trans p0)
    obtain ⟨p1, rfl⟩ := obsIdx_inv hv da1; obtain rfl := ok_inj ((proj_state16V s i1 hi1).symm.trans p1)
    obtain ⟨p2, rfl⟩ := obsIdx_inv hv da2; obtain rfl := ok_inj ((proj_state16V s i2 hi2).symm.trans p2)
    obtain ⟨p3, rfl⟩ := obsIdx_inv hv da3; obtain rfl := ok_inj ((proj_state16V s i3 hi3).symm.trans p3)
    obtain ⟨p4, rfl⟩ := obsIdx_inv hm da4; obtain rfl := ok_inj ((proj_block128V pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := obsIdx_inv hm da5; obtain rfl := ok_inj ((proj_block128V pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := g_fn_refines evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨c2, db⟩
  have diagStep : ∀ {locals : Environment F Nat} {n0 n1 n2 n3 : String}
      {w0 w1 w2 w3 : UInt64} {j0 j1 : Nat} (hj0 : j0 < 16) (hj1 : j1 < 16)
      {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {c : List (Call F)},
      locals.find? (·.1 == n0) = some (n0, u64W w0) →
      locals.find? (·.1 == n1) = some (n1, u64W w1) →
      locals.find? (·.1 == n2) = some (n2, u64W w2) →
      locals.find? (·.1 == n3) = some (n3, u64W w3) →
      locals.find? (·.1 == "m") = some ("m", block128V pm) →
      ObsExpr W [] locals
        (.letValue (.array [.bind n0, .bind n1, .bind n2, .bind n3])
          (.call "Blake2b512::g_fn" (some [])
            [.var n0, .var n1, .var n2, .var n3, .index (.var "m") j0, .index (.var "m") j1])
          body) hb res he c →
      let mv := #[pm.m0, pm.m1, pm.m2, pm.m3, pm.m4, pm.m5, pm.m6, pm.m7,
                  pm.m8, pm.m9, pm.m10, pm.m11, pm.m12, pm.m13, pm.m14, pm.m15]
      let g := mix w0 w1 w2 w3 mv[j0] mv[j1]
      ∃ c', ObsExpr W [] ((n0, u64W g.1) :: (n1, u64W g.2.1) ::
        (n2, u64W g.2.2.1) :: (n3, u64W g.2.2.2) :: locals) body hb res he c' := by
    intro locals n0 n1 n2 n3 w0 w1 w2 w3 j0 j1 hj0 hj1 body hb he res c h0 h1 h2 h3 hm de
    obtain ⟨v0, v1, v2, v3, _, _, c2, dc, db⟩ := obsLetArray4_inv de
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      da0, da1, da2, da3, da4, da5, evg⟩ := obsCall6_inv dc
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h0 da0
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h1 da1
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h2 da2
    obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv h3 da3
    obtain ⟨p4, rfl⟩ := obsIdx_inv hm da4; obtain rfl := ok_inj ((proj_block128V pm j0 hj0).symm.trans p4)
    obtain ⟨p5, rfl⟩ := obsIdx_inv hm da5; obtain rfl := ok_inj ((proj_block128V pm j1 hj1).symm.trans p5)
    obtain ⟨hg, rfl⟩ := g_fn_refines evg
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hg
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨c2, db⟩
  obtain ⟨_, d1⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d0
  obtain ⟨_, d2⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d1
  obtain ⟨_, d3⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d2
  obtain ⟨_, d4⟩ := colStep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by find_loc) (by find_loc) d3
  obtain ⟨_, d5⟩ := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d4
  obtain ⟨_, d6⟩ := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d5
  obtain ⟨_, d7⟩ := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d6
  obtain ⟨_, d8⟩ := diagStep (by decide) (by decide) (by find_loc) (by find_loc) (by find_loc)
    (by find_loc) (by find_loc) d7
  obtain ⟨_, args, rfl⟩ := d8.array_inv
  obtain ⟨_, _, _, _, _, rfl, dv0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv8, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv9, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv10, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv11, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv12, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv13, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv14, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, dv15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv0
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv1
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv2
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv3
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv4
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv5
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv6
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv7
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv8
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv9
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv10
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv11
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv12
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv13
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv14
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) dv15
  exact ⟨rfl, rfl⟩

/-! ## `Blake2b512::compress` and `Blake2b512::compress_pair` -/

private def isU64Const (bname : String) (e : Except EvalError (Aiur.Generic.Pattern F)) : Bool :=
  match e with
  | .ok (.repeat (.global n (some .field)) 8) => n == bname
  | _ => false

private theorem eq_of_isU64Const {bname : String} {e : Except EvalError (Aiur.Generic.Pattern F)}
    (h : isU64Const bname e = true) :
    e = .ok (.repeat (.global bname (some .field)) 8) := by
  unfold isU64Const at h
  split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h

private def isLitConst (k : F) (e : Except EvalError (Aiur.Generic.Pattern F)) : Bool :=
  match e with
  | .ok (.literal v) => decide (v = k)
  | _ => false

private theorem eq_of_isLitConst {k : F} {e : Except EvalError (Aiur.Generic.Pattern F)}
    (h : isLitConst k e = true) : e = .ok (.literal k) := by
  unfold isLitConst at h
  split at h
  · simp only [decide_eq_true_eq] at h; subst h; rfl
  · cases h

private theorem u64Zero_const :
    W.constant "UInt64::ZERO" (Aiur.Generic.Ty.subst [] (.array .field 8)) =
      .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) :=
  eq_of_isU64Const (by decide +kernel)

private theorem u64Max_const :
    W.constant "UInt64::MAX" (Aiur.Generic.Ty.subst [] (.array .field 8)) =
      .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) :=
  eq_of_isU64Const (by decide +kernel)

private theorem u8Byte0_const :
    W.constant "UInt8::BYTE_0" (Aiur.Generic.Ty.subst [] .field) = .ok (.literal 0) :=
  eq_of_isLitConst (by decide +kernel)

private theorem u8Byte255_const :
    W.constant "UInt8::BYTE_255" (Aiur.Generic.Ty.subst [] .field) = .ok (.literal 255) :=
  eq_of_isLitConst (by decide +kernel)

private theorem obsGlobal_u64Zero {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global "UInt64::ZERO" (some (.array .field 8))) h r h' cs) :
    r = u64W 0 ∧ h' = h := by
  cases d with
  | global lookup interpreted value =>
    rw [u64Zero_const] at lookup
    cases lookup
    have hto : Consts.toExpr (.repeat (.global "UInt8::BYTE_0" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_0" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interpreted
    cases interpreted
    obtain ⟨v, dv, rfl⟩ := value.repeat_inv
    cases dv with
    | global lk interp val =>
      rw [u8Byte0_const] at lk
      cases lk
      simp only [Consts.toExpr, pure, Except.pure] at interp
      cases interp
      obtain ⟨rfl, rfl, rfl⟩ := val.literal_inv
      exact ⟨u64W_const_b 0 0 0 0 0 0 0 0 0 (by decide), rfl⟩

private theorem obsGlobal_u64Max {locals : Environment F Nat}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (d : ObsExpr W [] locals (.global "UInt64::MAX" (some (.array .field 8))) h r h' cs) :
    r = u64W 0xffffffffffffffff ∧ h' = h := by
  cases d with
  | global lookup interpreted value =>
    rw [u64Max_const] at lookup
    cases lookup
    have hto : Consts.toExpr (.repeat (.global "UInt8::BYTE_255" (some .field)) 8 : Aiur.Generic.Pattern F) =
        .ok (.repeat (.global "UInt8::BYTE_255" (some .field)) 8) := by
      simp [Consts.toExpr, bind, Except.bind, pure, Except.pure]
    rw [hto] at interpreted
    cases interpreted
    obtain ⟨v, dv, rfl⟩ := value.repeat_inv
    cases dv with
    | global lk interp val =>
      rw [u8Byte255_const] at lk
      cases lk
      simp only [Consts.toExpr, pure, Except.pure] at interp
      cases interp
      obtain ⟨rfl, rfl, rfl⟩ := val.literal_inv
      exact ⟨u64W_const_b 0xffffffffffffffff 255 255 255 255 255 255 255 255 (by decide), rfl⟩

private theorem obsRoundPerm_inv {locals : Environment F Nat} {s : State} {m : Block}
    {i0 i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 : Nat}
    (h0 : i0 < 16) (h1 : i1 < 16) (h2 : i2 < 16) (h3 : i3 < 16)
    (h4 : i4 < 16) (h5 : i5 < 16) (h6 : i6 < 16) (h7 : i7 < 16)
    (h8 : i8 < 16) (h9 : i9 < 16) (h10 : i10 < 16) (h11 : i11 < 16)
    (h12 : i12 < 16) (h13 : i13 < 16) (h14 : i14 < 16) (h15 : i15 < 16)
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : ObsExpr W [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some [])
          [.var "v",
           .array [.index (.var "m") i0, .index (.var "m") i1, .index (.var "m") i2, .index (.var "m") i3,
                   .index (.var "m") i4, .index (.var "m") i5, .index (.var "m") i6, .index (.var "m") i7,
                   .index (.var "m") i8, .index (.var "m") i9, .index (.var "m") i10, .index (.var "m") i11,
                   .index (.var "m") i12, .index (.var "m") i13, .index (.var "m") i14, .index (.var "m") i15]])
        body) hb res he cs) :
    let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
                m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
    let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                       mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
    ∃ c', ObsExpr W [] (("v", state16V (roundDiag (roundCol s pm) pm)) :: locals) body hb res he c' := by
  obtain ⟨_, _, _, c2, dc, db⟩ := obsLetBind_inv d
  obtain ⟨_, _, _, _, _, _, _, dv, darr, evr⟩ := obsCall2_inv dc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hv dv
  obtain ⟨_, args, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, d0, a1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d1, a2, -⟩ := a1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d2, a3, -⟩ := a2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d3, a4, -⟩ := a3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d4, a5, -⟩ := a4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d5, a6, -⟩ := a5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d6, a7, -⟩ := a6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d7, a8, -⟩ := a7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d8, a9, -⟩ := a8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d9, a10, -⟩ := a9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d10, a11, -⟩ := a10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d11, a12, -⟩ := a11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d12, a13, -⟩ := a12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d13, a14, -⟩ := a13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d14, a15, -⟩ := a14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, d15, a16, -⟩ := a15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := a16.nil_inv
  obtain ⟨p0, rfl⟩ := obsIdx_inv hm d0; obtain rfl := ok_inj ((proj_block128V m i0 h0).symm.trans p0)
  obtain ⟨p1, rfl⟩ := obsIdx_inv hm d1; obtain rfl := ok_inj ((proj_block128V m i1 h1).symm.trans p1)
  obtain ⟨p2, rfl⟩ := obsIdx_inv hm d2; obtain rfl := ok_inj ((proj_block128V m i2 h2).symm.trans p2)
  obtain ⟨p3, rfl⟩ := obsIdx_inv hm d3; obtain rfl := ok_inj ((proj_block128V m i3 h3).symm.trans p3)
  obtain ⟨p4, rfl⟩ := obsIdx_inv hm d4; obtain rfl := ok_inj ((proj_block128V m i4 h4).symm.trans p4)
  obtain ⟨p5, rfl⟩ := obsIdx_inv hm d5; obtain rfl := ok_inj ((proj_block128V m i5 h5).symm.trans p5)
  obtain ⟨p6, rfl⟩ := obsIdx_inv hm d6; obtain rfl := ok_inj ((proj_block128V m i6 h6).symm.trans p6)
  obtain ⟨p7, rfl⟩ := obsIdx_inv hm d7; obtain rfl := ok_inj ((proj_block128V m i7 h7).symm.trans p7)
  obtain ⟨p8, rfl⟩ := obsIdx_inv hm d8; obtain rfl := ok_inj ((proj_block128V m i8 h8).symm.trans p8)
  obtain ⟨p9, rfl⟩ := obsIdx_inv hm d9; obtain rfl := ok_inj ((proj_block128V m i9 h9).symm.trans p9)
  obtain ⟨p10, rfl⟩ := obsIdx_inv hm d10; obtain rfl := ok_inj ((proj_block128V m i10 h10).symm.trans p10)
  obtain ⟨p11, rfl⟩ := obsIdx_inv hm d11; obtain rfl := ok_inj ((proj_block128V m i11 h11).symm.trans p11)
  obtain ⟨p12, rfl⟩ := obsIdx_inv hm d12; obtain rfl := ok_inj ((proj_block128V m i12 h12).symm.trans p12)
  obtain ⟨p13, rfl⟩ := obsIdx_inv hm d13; obtain rfl := ok_inj ((proj_block128V m i13 h13).symm.trans p13)
  obtain ⟨p14, rfl⟩ := obsIdx_inv hm d14; obtain rfl := ok_inj ((proj_block128V m i14 h14).symm.trans p14)
  obtain ⟨p15, rfl⟩ := obsIdx_inv hm d15; obtain rfl := ok_inj ((proj_block128V m i15 h15).symm.trans p15)
  let mv := #[m.m0, m.m1, m.m2, m.m3, m.m4, m.m5, m.m6, m.m7,
              m.m8, m.m9, m.m10, m.m11, m.m12, m.m13, m.m14, m.m15]
  let pm : Block := ⟨mv[i0], mv[i1], mv[i2], mv[i3], mv[i4], mv[i5], mv[i6], mv[i7],
                     mv[i8], mv[i9], mv[i10], mv[i11], mv[i12], mv[i13], mv[i14], mv[i15]⟩
  change ObsFn W "Blake2b512::blake2b_round" [state16V s, block128V pm] _ _ _ _ at evr
  obtain ⟨rfl, rfl⟩ := blake2b_round_refines evr
  exact ⟨c2, db⟩

private theorem obsRoundDirect_inv {locals : Environment F Nat} {s : State} {m : Block}
    {body : Aiur.Generic.Expr F} {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (hm : locals.find? (·.1 == "m") = some ("m", block128V m))
    (d : ObsExpr W [] locals
      (.letValue (.bind "v")
        (.call "Blake2b512::blake2b_round" (some []) [.var "v", .var "m"])
        body) hb res he cs) :
    ∃ c', ObsExpr W [] (("v", state16V (roundDiag (roundCol s m) m)) :: locals) body hb res he c' := by
  obtain ⟨_, _, _, c2, dc, db⟩ := obsLetBind_inv d
  obtain ⟨_, _, _, _, _, _, _, dv, dm, evr⟩ := obsCall2_inv dc
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hv dv
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv hm dm
  obtain ⟨rfl, rfl⟩ := blake2b_round_refines evr
  exact ⟨c2, db⟩

private theorem obsFinXor_inv {locals : Environment F Nat} {hd : Digest64} {s : State}
    {i : Nat} (hi : i < 8) {hb he : Heap F} {res : SourceValue F} {cs : List (Call F)}
    (hh : locals.find? (·.1 == "h") = some ("h", digest64V hd))
    (hv : locals.find? (·.1 == "v") = some ("v", state16V s))
    (d : ObsExpr W [] locals
      (.call "Blake2b512::u64_xor" (some [])
        [.index (.var "h") i,
         .call "Blake2b512::u64_xor" (some []) [.index (.var "v") i, .index (.var "v") (i + 8)]])
      hb res he cs) :
    let hv' : Vector UInt64 8 := ⟨#[hd.w0, hd.w1, hd.w2, hd.w3, hd.w4, hd.w5, hd.w6, hd.w7], rfl⟩
    let sv : Vector UInt64 16 := ⟨#[s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
                s.v8, s.v9, s.v10, s.v11, s.v12, s.v13, s.v14, s.v15], rfl⟩
    res = u64W (hv'[i] ^^^ (sv[i]'(by omega) ^^^ sv[i + 8]'(by omega))) ∧ he = hb := by
  obtain ⟨_, _, _, _, _, _, _, dhi, dinner, evouter⟩ := obsCall2_inv d
  obtain ⟨phi, rfl⟩ := obsIdx_inv hh dhi
  obtain rfl := ok_inj ((proj_digest64V hd i hi).symm.trans phi)
  obtain ⟨_, _, _, _, _, _, _, dvi, dvi8, evin⟩ := obsCall2_inv dinner
  obtain ⟨pvi, rfl⟩ := obsIdx_inv hv dvi
  obtain rfl := ok_inj ((proj_state16V s i (by omega)).symm.trans pvi)
  obtain ⟨pvi8, rfl⟩ := obsIdx_inv hv dvi8
  obtain rfl := ok_inj ((proj_state16V s (i + 8) (by omega)).symm.trans pvi8)
  obtain ⟨rfl, rfl⟩ := u64_xor_refines evin
  exact u64_xor_refines evouter

/-- **`Blake2b512::compress`** computes RFC 7693 §3.2 `Cryptix.CertiBlake2b.compress`. -/
theorem compress_refines {hd : Digest64} {m : Block} {tLo tHi : UInt64} {isLast : Bool}
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::compress"
      [digest64V hd, block128V m, u64W tLo, u64W tHi, .field (if isLast then 1 else 0)]
      h r h' cs) :
    r = digest64V (compress hd m tLo tHi isLast) ∧ h' = h := by
  have d0 := ObsFn.function_inv (s := source) MultiStarkSource.Aggregate.Blake2b512.compress.lookup
    (by simp [MultiStarkSource.Aggregate.Blake2b512.compress, ControlLower.hasControl]) ev
  simp only [MultiStarkSource.Aggregate.Blake2b512.compress] at d0
  -- iv_w
  obtain ⟨_, h1, _, _, div, d1⟩ := obsLetBind_inv d0
  obtain ⟨_, eviv⟩ := obsCall0_inv div
  obtain ⟨rfl, hh1⟩ := iv_refines eviv; subst h1
  -- v12
  obtain ⟨_, h2, _, _, dv12, d2⟩ := obsLetBind_inv d1
  obtain ⟨_, _, _, _, _, _, _, da12, db12, ev12⟩ := obsCall2_inv dv12
  obtain ⟨p12, rfl⟩ := obsIdx_inv obs_find_head da12
  obtain rfl := ok_inj ((proj_digest64V iv 4 (by decide)).symm.trans p12)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) db12
  obtain ⟨rfl, hh2⟩ := u64_xor_refines ev12; subst h2
  -- v13
  obtain ⟨_, h3, _, _, dv13, d3⟩ := obsLetBind_inv d2
  obtain ⟨_, _, _, _, _, _, _, da13, db13, ev13⟩ := obsCall2_inv dv13
  obtain ⟨p13, rfl⟩ := obsIdx_inv (by find_loc) da13
  obtain rfl := ok_inj ((proj_digest64V iv 5 (by decide)).symm.trans p13)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) db13
  obtain ⟨rfl, hh3⟩ := u64_xor_refines ev13; subst h3
  -- f0
  obtain ⟨f0V, hf0, _, _, df0, d4⟩ := obsLetBind_inv d3
  obtain ⟨sv, hsc, _, _, _, _, dsc, sel, dbr, -⟩ := df0.matchValue_inv
  obtain ⟨rfl, hhsc, rfl⟩ := obsVar_inv (by find_loc) dsc
  have hf0_eq : f0V = u64W (if isLast then 0xffffffffffffffff else 0) ∧ hf0 = hsc := by
    cases isLast
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨nm, -⟩
      · simp [matchPattern_literal] at mt; subst mt
        exact obsGlobal_u64Zero dbr
      · simp [matchPattern_literal] at nm
    · simp only [↓reduceIte]
      rcases selectArm_cons_inv sel with ⟨mt, rfl⟩ | ⟨-, sel2⟩
      · simp [matchPattern_literal] at mt
      · rcases selectArm_cons_inv sel2 with ⟨mt2, rfl⟩ | ⟨nm2, -⟩
        · simp [matchPattern_wildcard] at mt2; subst mt2
          exact obsGlobal_u64Max dbr
        · simp [matchPattern_wildcard] at nm2
  rcases hf0_eq with ⟨rfl, rfl⟩
  subst hhsc
  -- v14
  obtain ⟨_, _, _, _, dv14, d5⟩ := obsLetBind_inv d4
  obtain ⟨_, _, _, _, _, _, _, da14, db14, ev14⟩ := obsCall2_inv dv14
  obtain ⟨p14, rfl⟩ := obsIdx_inv (by find_loc) da14
  obtain rfl := ok_inj ((proj_digest64V iv 6 (by decide)).symm.trans p14)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv obs_find_head db14
  obtain ⟨rfl, rfl⟩ := u64_xor_refines ev14
  -- initial v : [U64; 16]
  obtain ⟨vInit, _, _, _, dvInit, d6⟩ := obsLetBind_inv d5
  obtain ⟨_, dbi, hap⟩ := dvInit.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, darr, daend, -⟩ := dbi.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := daend.nil_inv
  have rfl_v := Builtin.ascribe_inv hap; subst rfl_v
  obtain ⟨_, args, rfl⟩ := darr.array_inv
  obtain ⟨_, _, _, _, _, rfl, di0, b1, -⟩ := args.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di1, b2, -⟩ := b1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di2, b3, -⟩ := b2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di3, b4, -⟩ := b3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di4, b5, -⟩ := b4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di5, b6, -⟩ := b5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di6, b7, -⟩ := b6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di7, b8, -⟩ := b7.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di8, b9, -⟩ := b8.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di9, b10, -⟩ := b9.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di10, b11, -⟩ := b10.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di11, b12, -⟩ := b11.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di12, b13, -⟩ := b12.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di13, b14, -⟩ := b13.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di14, b15, -⟩ := b14.cons_inv
  obtain ⟨_, _, _, _, _, rfl, di15, b16, -⟩ := b15.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := b16.nil_inv
  obtain ⟨q0, rfl⟩ := obsIdx_inv (by find_loc) di0; obtain rfl := ok_inj ((proj_digest64V hd 0 (by decide)).symm.trans q0)
  obtain ⟨q1, rfl⟩ := obsIdx_inv (by find_loc) di1; obtain rfl := ok_inj ((proj_digest64V hd 1 (by decide)).symm.trans q1)
  obtain ⟨q2, rfl⟩ := obsIdx_inv (by find_loc) di2; obtain rfl := ok_inj ((proj_digest64V hd 2 (by decide)).symm.trans q2)
  obtain ⟨q3, rfl⟩ := obsIdx_inv (by find_loc) di3; obtain rfl := ok_inj ((proj_digest64V hd 3 (by decide)).symm.trans q3)
  obtain ⟨q4, rfl⟩ := obsIdx_inv (by find_loc) di4; obtain rfl := ok_inj ((proj_digest64V hd 4 (by decide)).symm.trans q4)
  obtain ⟨q5, rfl⟩ := obsIdx_inv (by find_loc) di5; obtain rfl := ok_inj ((proj_digest64V hd 5 (by decide)).symm.trans q5)
  obtain ⟨q6, rfl⟩ := obsIdx_inv (by find_loc) di6; obtain rfl := ok_inj ((proj_digest64V hd 6 (by decide)).symm.trans q6)
  obtain ⟨q7, rfl⟩ := obsIdx_inv (by find_loc) di7; obtain rfl := ok_inj ((proj_digest64V hd 7 (by decide)).symm.trans q7)
  obtain ⟨q8, rfl⟩ := obsIdx_inv (by find_loc) di8; obtain rfl := ok_inj ((proj_digest64V iv 0 (by decide)).symm.trans q8)
  obtain ⟨q9, rfl⟩ := obsIdx_inv (by find_loc) di9; obtain rfl := ok_inj ((proj_digest64V iv 1 (by decide)).symm.trans q9)
  obtain ⟨q10, rfl⟩ := obsIdx_inv (by find_loc) di10; obtain rfl := ok_inj ((proj_digest64V iv 2 (by decide)).symm.trans q10)
  obtain ⟨q11, rfl⟩ := obsIdx_inv (by find_loc) di11; obtain rfl := ok_inj ((proj_digest64V iv 3 (by decide)).symm.trans q11)
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) di12
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) di13
  obtain ⟨rfl, rfl, rfl⟩ := obsVar_inv (by find_loc) di14
  obtain ⟨q15, rfl⟩ := obsIdx_inv (by find_loc) di15; obtain rfl := ok_inj ((proj_digest64V iv 7 (by decide)).symm.trans q15)
  -- Keep rounds opaque via `let` bindings so kernel never unfolds 12 rounds of `mix`
  let s0 := initCompressState hd tLo tHi isLast
  let s1 := round 0 s0 m; let s2 := round 1 s1 m; let s3 := round 2 s2 m
  let s4 := round 3 s3 m; let s5 := round 4 s4 m; let s6 := round 5 s5 m
  let s7 := round 6 s6 m; let s8 := round 7 s7 m; let s9 := round 8 s8 m
  let s10 := round 9 s9 m; let s11 := round 10 s10 m; let s12 := round 11 s11 m
  change ObsExpr W [] (("v", state16V s0) :: _) _ _ _ _ _ at d6
  -- 12 rounds
  obtain ⟨_, dr0⟩ := obsRoundDirect_inv obs_find_head (by find_loc) d6
  change ObsExpr W [] (("v", state16V s1) :: _) _ _ _ _ _ at dr0
  obtain ⟨_, dr1⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr0
  change ObsExpr W [] (("v", state16V s2) :: _) _ _ _ _ _ at dr1
  obtain ⟨_, dr2⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr1
  change ObsExpr W [] (("v", state16V s3) :: _) _ _ _ _ _ at dr2
  obtain ⟨_, dr3⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr2
  change ObsExpr W [] (("v", state16V s4) :: _) _ _ _ _ _ at dr3
  obtain ⟨_, dr4⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr3
  change ObsExpr W [] (("v", state16V s5) :: _) _ _ _ _ _ at dr4
  obtain ⟨_, dr5⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr4
  change ObsExpr W [] (("v", state16V s6) :: _) _ _ _ _ _ at dr5
  obtain ⟨_, dr6⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr5
  change ObsExpr W [] (("v", state16V s7) :: _) _ _ _ _ _ at dr6
  obtain ⟨_, dr7⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr6
  change ObsExpr W [] (("v", state16V s8) :: _) _ _ _ _ _ at dr7
  obtain ⟨_, dr8⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr7
  change ObsExpr W [] (("v", state16V s9) :: _) _ _ _ _ _ at dr8
  obtain ⟨_, dr9⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr8
  change ObsExpr W [] (("v", state16V s10) :: _) _ _ _ _ _ at dr9
  obtain ⟨_, dr10⟩ := obsRoundDirect_inv obs_find_head (by find_loc) dr9
  change ObsExpr W [] (("v", state16V s11) :: _) _ _ _ _ _ at dr10
  obtain ⟨_, dr11⟩ := obsRoundPerm_inv (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) obs_find_head (by find_loc) dr10
  change ObsExpr W [] (("v", state16V s12) :: _) _ _ _ _ _ at dr11
  -- Finalize XOR array
  obtain ⟨_, fargs, rfl⟩ := dr11.array_inv
  obtain ⟨_, _, _, _, _, rfl, df0, fa1, -⟩ := fargs.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df1, fa2, -⟩ := fa1.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df2, fa3, -⟩ := fa2.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df3, fa4, -⟩ := fa3.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df4, fa5, -⟩ := fa4.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df5, fa6, -⟩ := fa5.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df6, fa7, -⟩ := fa6.cons_inv
  obtain ⟨_, _, _, _, _, rfl, df7, fa8, -⟩ := fa7.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := fa8.nil_inv
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 0) (by decide) (by find_loc) obs_find_head df0
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 1) (by decide) (by find_loc) obs_find_head df1
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 2) (by decide) (by find_loc) obs_find_head df2
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 3) (by decide) (by find_loc) obs_find_head df3
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 4) (by decide) (by find_loc) obs_find_head df4
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 5) (by decide) (by find_loc) obs_find_head df5
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 6) (by decide) (by find_loc) obs_find_head df6
  obtain ⟨rfl, rfl⟩ := obsFinXor_inv (i := 7) (by decide) (by find_loc) obs_find_head df7
  have hxor_assoc : ∀ a b c : UInt64, a ^^^ (b ^^^ c) = a ^^^ b ^^^ c := fun a b c => by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_xor]
    exact (Nat.xor_assoc a.toNat b.toNat c.toNat).symm
  have hfin : compress hd m tLo tHi isLast = finalizeCompress hd s12 := rfl
  rw [hfin]
  refine ⟨?_, rfl⟩
  simp only [finalizeCompress, digest64V, hxor_assoc]
  rfl

/-- **`Blake2b512::compress_pair`** computes single-block 128-byte parent node compression. -/
theorem compress_pair_refines {initH left right : Digest64} {r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (ev : ObsFn W "Blake2b512::compress_pair"
      [digest64V initH, digest64V left, digest64V right] h r h' cs) :
    r = digest64V (compress initH (pair64Block left right) 128 0 true) ∧ h' = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    pl0, pl1, pl2, pl3, pl4, pl5, pl6, pl7,
    pr0, pr1, pr2, pr3, pr4, pr5, pr6, pr7, evc, -⟩ := «Blake2b512::compress_pair».obs ev
  obtain rfl := ok_inj ((proj_digest64V left 0 (by decide)).symm.trans pl0)
  obtain rfl := ok_inj ((proj_digest64V left 1 (by decide)).symm.trans pl1)
  obtain rfl := ok_inj ((proj_digest64V left 2 (by decide)).symm.trans pl2)
  obtain rfl := ok_inj ((proj_digest64V left 3 (by decide)).symm.trans pl3)
  obtain rfl := ok_inj ((proj_digest64V left 4 (by decide)).symm.trans pl4)
  obtain rfl := ok_inj ((proj_digest64V left 5 (by decide)).symm.trans pl5)
  obtain rfl := ok_inj ((proj_digest64V left 6 (by decide)).symm.trans pl6)
  obtain rfl := ok_inj ((proj_digest64V left 7 (by decide)).symm.trans pl7)
  obtain rfl := ok_inj ((proj_digest64V right 0 (by decide)).symm.trans pr0)
  obtain rfl := ok_inj ((proj_digest64V right 1 (by decide)).symm.trans pr1)
  obtain rfl := ok_inj ((proj_digest64V right 2 (by decide)).symm.trans pr2)
  obtain rfl := ok_inj ((proj_digest64V right 3 (by decide)).symm.trans pr3)
  obtain rfl := ok_inj ((proj_digest64V right 4 (by decide)).symm.trans pr4)
  obtain rfl := ok_inj ((proj_digest64V right 5 (by decide)).symm.trans pr5)
  obtain rfl := ok_inj ((proj_digest64V right 6 (by decide)).symm.trans pr6)
  obtain rfl := ok_inj ((proj_digest64V right 7 (by decide)).symm.trans pr7)
  have ht128 : (.tuple [.field 128, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] : SourceValue F) = u64W 128 :=
    u64W_const_b 128 128 0 0 0 0 0 0 0 (by decide)
  have ht0 : (.tuple [.field 0, .field 0, .field 0, .field 0,
      .field 0, .field 0, .field 0, .field 0] : SourceValue F) = u64W 0 :=
    u64W_const_b 0 0 0 0 0 0 0 0 0 (by decide)
  rw [ht128, ht0] at evc
  exact compress_refines (isLast := true) evc

end Refine.Aggr.Blake2b512
