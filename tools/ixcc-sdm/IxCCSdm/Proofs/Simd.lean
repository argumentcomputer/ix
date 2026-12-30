import IxCCSdm.Proofs.Core

/-!
# Formal `ixcc_matches_sdm` Proofs — SSE2, SSSE3, `PCLMULQDQ` & FIPS-197 AES-NI

Proves machine-checked equivalence between `IxCC.X86.Spec.Deterministic` and Intel SDM XML
for the entire 128-bit vector + cryptographic ISA suite (25 instructions + S-Box/InvS-Box/GF(2^8)):
- **SSE2 / SSSE3 (17 ops):** `PXOR`, `POR`, `PAND`, `PADDB`, `PSUBB`, `PADDD`, `PSUBD`, `PADDQ`,
  `PSLLD`, `PSRLD`, `PUNPCKLDQ`, `PUNPCKHDQ`, `PSHUFD`, `PSHUFB`, `PCMPEQB`, `PCMPEQD`, `PMOVMSKB`.
- **`PCLMULQDQ` (carryless multiply in `GF(2)[t]`):** `archClmul64` ↔ `Carryless_Multiply` and
  `archPclmulqdq` ↔ `Instr_PCLMULQDQ`.
- **FIPS-197 AES-NI (6 ops + tables):** `archAesSbox` ↔ `AES.S_Box`, `archAesInvSbox` ↔ `AES.Inv_S_Box`,
  `AESENC`, `AESENCLAST`, `AESDEC`, `AESDECLAST`, `AESIMC`, `AESKEYGENASSIST`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

/-! ## Foundational 128-bit Packing & Byte/Lane Projection Lemmas -/

private theorem testBit_mul_pow2_add (a b c k : Nat) (hb : b < 2 ^ c) :
    (a * 2 ^ c + b).testBit k = if k < c then b.testBit k else a.testBit (k - c) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hlt : k < c
  · simp only [hlt, ite_true]
    have hpow : 2 ^ c = 2 ^ k * 2 ^ (c - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hmul : a * 2 ^ c = 2 ^ k * (a * 2 ^ (c - k)) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ k), Nat.mul_assoc]
    have hdiv : (a * 2 ^ c + b) / 2 ^ k = a * 2 ^ (c - k) + b / 2 ^ k := by
      rw [hmul, Nat.mul_add_div (Nat.pow_pos (by decide))]
    have heven : 2 ∣ 2 ^ (c - k) := by
      have h1 : c - k = (c - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    have h2m : a * (2 * m) = 2 * (a * m) := by rw [← Nat.mul_assoc, Nat.mul_comm a 2, Nat.mul_assoc]
    rw [hdiv, hm, h2m, Nat.mul_add_mod]
  · simp only [hlt, ite_false]
    have hpow : 2 ^ k = 2 ^ c * 2 ^ (k - c) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ c),
        Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hb, Nat.add_zero]

theorem archVecByte_toBitVec (v : Vec128) (i : Nat) :
    (archVecByte v i).toBitVec = (v >>> (8 * i)).setWidth 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [archVecByte, BitVec.toNat_setWidth]

theorem archVecLane32_toBitVec (v : Vec128) (i : Nat) :
    (archVecLane32 v i).toBitVec = (v >>> (32 * i)).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [archVecLane32, BitVec.toNat_setWidth]

private theorem archPack16Bytes_go_testBit (f : Nat → UInt8) :
    ∀ (n acc k : Nat),
      (archPack16Bytes.go f n acc).testBit k =
        if k < 8 * n then (f (k / 8)).toNat.testBit (k % 8) else acc.testBit (k - 8 * n)
  | 0, acc, k => by simp [archPack16Bytes.go]
  | n + 1, acc, k => by
    simp only [archPack16Bytes.go]
    rw [archPack16Bytes_go_testBit f n (acc * 256 + (f n).toNat) k]
    have hltFn : (f n).toNat < 2 ^ 8 := (f n).toBitVec.isLt
    by_cases h1 : k < 8 * n
    · simp [h1, show k < 8 * (n + 1) by omega]
    · by_cases h2 : k < 8 * (n + 1)
      · have hlt8 : k - 8 * n < 8 := by omega
        have hq : k / 8 = n := by omega
        have hr : k % 8 = k - 8 * n := by omega
        rw [ite_eq_right h1, ite_eq_left h2, show (256 : Nat) = 2 ^ 8 from rfl,
            testBit_mul_pow2_add acc (f n).toNat 8 (k - 8 * n) hltFn,
            ite_eq_left hlt8, hq, hr]
      · have hge8 : ¬ (k - 8 * n < 8) := by omega
        rw [ite_eq_right h1, ite_eq_right h2, show (256 : Nat) = 2 ^ 8 from rfl,
            testBit_mul_pow2_add acc (f n).toNat 8 (k - 8 * n) hltFn,
            ite_eq_right hge8, show k - 8 * n - 8 = k - 8 * (n + 1) by omega]

theorem archPack16Bytes_getLsbD (f : Nat → UInt8) (k : Nat) (hk : k < 128) :
    (archPack16Bytes f).getLsbD k = (f (k / 8)).toBitVec.getLsbD (k % 8) := by
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [archPack16Bytes, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      archPack16Bytes_go_testBit f 16 0 k, ite_eq_left hk,
      BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat]
  rfl

theorem archPack4U32_getLsbD (l0 l1 l2 l3 : UInt32) (k : Nat) (hk : k < 128) :
    (archPack4U32 l0 l1 l2 l3).getLsbD k =
      (match k / 32 with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3).toBitVec.getLsbD (k % 32) := by
  have hr : k % 32 < 32 := Nat.mod_lt k (by decide)
  have hlt0 : l0.toNat < 2 ^ 32 := l0.toBitVec.isLt
  have hlt1 : l1.toNat < 2 ^ 32 := l1.toBitVec.isLt
  have hlt2 : l2.toNat < 2 ^ 32 := l2.toBitVec.isLt
  rw [archPack4U32, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat]
  have hsum : l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96 =
      (((l3.toNat * 2 ^ 32 + l2.toNat) * 2 ^ 32 + l1.toNat) * 2 ^ 32 + l0.toNat) := by
    have h64 : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have h96 : 2 ^ 96 = 2 ^ 32 * 2 ^ 32 * 2 ^ 32 := by decide
    omega
  rw [hsum, testBit_mul_pow2_add _ _ 32 k hlt0]
  by_cases h0 : k < 32
  · rw [ite_eq_left h0, show k / 32 = 0 by omega, show k % 32 = k by omega]; rfl
  · rw [ite_eq_right h0, testBit_mul_pow2_add _ _ 32 (k - 32) hlt1]
    by_cases h1 : k - 32 < 32
    · rw [ite_eq_left h1, show k / 32 = 1 by omega, show k % 32 = k - 32 by omega]; rfl
    · rw [ite_eq_right h1, testBit_mul_pow2_add _ _ 32 (k - 32 - 32) hlt2]
      by_cases h2 : k - 32 - 32 < 32
      · rw [ite_eq_left h2, show k / 32 = 2 by omega, show k % 32 = k - 32 - 32 by omega]; rfl
      · rw [ite_eq_right h2, show k / 32 = 3 by omega, show k % 32 = k - 32 - 32 - 32 by omega]; rfl

theorem archPack4Bytes_getLsbD (b0 b1 b2 b3 : UInt8) (k : Nat) (hk : k < 32) :
    (archPack4Bytes b0 b1 b2 b3).toBitVec.getLsbD k =
      (match k / 8 with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3).toBitVec.getLsbD (k % 8) := by
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  have hlt0 : b0.toNat < 2 ^ 8 := b0.toBitVec.isLt
  have hlt1 : b1.toNat < 2 ^ 8 := b1.toBitVec.isLt
  have hlt2 : b2.toNat < 2 ^ 8 := b2.toBitVec.isLt
  have hu32 : ∀ n : Nat, (UInt32.ofNat n).toBitVec = BitVec.ofNat 32 n := fun _ => rfl
  rw [archPack4Bytes, hu32, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      BitVec.getLsbD_eq_getElem hr, BitVec.getElem_eq_testBit_toNat]
  have hsum : b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216 =
      (((b3.toNat * 2 ^ 8 + b2.toNat) * 2 ^ 8 + b1.toNat) * 2 ^ 8 + b0.toNat) := by omega
  rw [hsum, testBit_mul_pow2_add _ _ 8 k hlt0]
  by_cases h0 : k < 8
  · rw [ite_eq_left h0, show k / 8 = 0 by omega, show k % 8 = k by omega]; rfl
  · rw [ite_eq_right h0, testBit_mul_pow2_add _ _ 8 (k - 8) hlt1]
    by_cases h1 : k - 8 < 8
    · rw [ite_eq_left h1, show k / 8 = 1 by omega, show k % 8 = k - 8 by omega]; rfl
    · rw [ite_eq_right h1, testBit_mul_pow2_add _ _ 8 (k - 8 - 8) hlt2]
      by_cases h2 : k - 8 - 8 < 8
      · rw [ite_eq_left h2, show k / 8 = 2 by omega, show k % 8 = k - 8 - 8 by omega]; rfl
      · rw [ite_eq_right h2, show k / 8 = 3 by omega, show k % 8 = k - 8 - 8 - 8 by omega]; rfl

theorem archPack16Bytes_byte (f : Nat → UInt8) (i : Nat) (hi : i < 16) :
    archVecByte (archPack16Bytes f) i = f i := by
  apply UInt8.toBitVec_inj.mp
  rw [archVecByte_toBitVec]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
      archPack16Bytes_getLsbD f (8 * i + k) (by omega),
      show (8 * i + k) / 8 = i by omega, show (8 * i + k) % 8 = k by omega]

theorem forIn_intRange_M_int {β : Type} (n : Nat) (init : β) (f : Int → β → β) (σ : St) :
    (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (pure (ForInStep.yield (f i acc)) : M (ForInStep β)))).run σ =
      .ok ((List.range n).foldl (fun acc (i : Nat) => f (i : Int) acc) init, σ) := by
  rw [intRange_eq_range]
  suffices ∀ (xs : List Nat) (acc : β),
      (forIn (xs.map (fun i : Nat => (i : Int))) acc
        (fun i a => (pure (ForInStep.yield (f i a)) : M (ForInStep β)))).run σ =
        .ok (xs.foldl (fun a (i : Nat) => f (i : Int) a) acc, σ) from this (List.range n) init
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.forIn_cons, run_bind, run_pure, Outcome.bind, List.foldl_cons]
    exact ih (f (x : Int) acc)

theorem forIn_intRange_Id_int {β : Type} (n : Nat) (init : β) (f : Int → β → β) :
    Id.run (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (pure (ForInStep.yield (f i acc)) : Id (ForInStep β)))) =
      (List.range n).foldl (fun acc (i : Nat) => f (i : Int) acc) init := by
  rw [intRange_eq_range]
  suffices ∀ (xs : List Nat) (acc : β),
      Id.run (forIn (xs.map (fun i : Nat => (i : Int))) acc
        (fun i a => (pure (ForInStep.yield (f i a)) : Id (ForInStep β)))) =
        xs.foldl (fun a (i : Nat) => f (i : Int) a) acc from this (List.range n) init
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.forIn_cons, Id.run, pure, bind, List.foldl_cons]
    exact ih (f (x : Int) acc)

private theorem slice_128_self (v : Vec128) :
    Sliceable.slice (⟨128, v⟩ : Bits) ((0 : Int) * 128) 128 = ⟨128, v⟩ := by
  change (⟨128, (v >>> 0).setWidth 128⟩ : Bits) = ⟨128, v⟩
  simp

private theorem setSlice_128_self (v : Vec128) :
    Isa.setSlice (⟨128, 0#128⟩ : Bits) ((0 : Int) * 128) 128 ⟨128, v⟩ = ⟨128, v⟩ := by
  change (⟨128, (0#128 &&& ~~~((BitVec.allOnes 128).setWidth 128 <<< 0)) |||
                ((v.setWidth 128).setWidth 128 <<< 0)⟩ : Bits) = ⟨128, v⟩
  simp

private theorem vec128_lo_toBitVec (v : Vec128) : v.lo.toBitVec = (v >>> 0).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Vec128.lo, BitVec.toNat_setWidth, show (UInt64.ofNat v.toNat).toBitVec = BitVec.ofNat 64 v.toNat from rfl]

theorem foldl_fn_congr {α β : Type} (l : List β) (init : α) {f g : α → β → α}
    (h : ∀ acc i, f acc i = g acc i) : l.foldl f init = l.foldl g init := by
  have : f = g := funext fun acc => funext fun i => h acc i
  rw [this]

private theorem vec128_ofWords_getLsbD (lo hi : Word) (k : Nat) (hk : k < 128) :
    (Vec128.ofWords lo hi).getLsbD k =
      if k < 64 then lo.toBitVec.getLsbD k else hi.toBitVec.getLsbD (k - 64) := by
  rw [Vec128.ofWords, BitVec.getLsbD_ofNat, decide_eq_true hk, Bool.true_and,
      Nat.add_comm lo.toNat (hi.toNat * 2 ^ 64),
      testBit_mul_pow2_add hi.toNat lo.toNat 64 k lo.toBitVec.isLt]
  by_cases h : k < 64
  · rw [ite_eq_left h, ite_eq_left h, BitVec.getLsbD_eq_getElem h, BitVec.getElem_eq_testBit_toNat]; rfl
  · have hsub : k - 64 < 64 := by omega
    rw [ite_eq_right h, ite_eq_right h, BitVec.getLsbD_eq_getElem hsub, BitVec.getElem_eq_testBit_toNat]; rfl

private theorem vec128_hi_toBitVec (v : Vec128) : v.hi.toBitVec = (v >>> 64).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by
    have h8 : 2 ^ 8 = 256 := rfl
    have h16 : 2 ^ 16 = 65536 := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, h8]
    have h32 : 2 ^ 32 = 4294967296 := by rw [show 32 = 16 + 16 from rfl, Nat.pow_add, h16]
    rw [show 64 = 32 + 32 from rfl, Nat.pow_add, h32]
  simp only [Vec128.hi, show (UInt64.ofNat _).toBitVec = BitVec.ofNat 64 _ from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h64]

theorem slice_128_byte (v : Vec128) (i : Nat) :
    Sliceable.slice (⟨128, v⟩ : Bits) ((i : Int) * 8) 8 = ⟨8, (v >>> (i * 8)).setWidth 8⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 8).toNat = i * 8 by omega]; rfl

theorem slice_128_d32 (v : Vec128) (i : Nat) :
    Sliceable.slice (⟨128, v⟩ : Bits) ((i : Int) * 32) 32 = ⟨32, (v >>> (i * 32)).setWidth 32⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 32).toNat = i * 32 by omega]; rfl

theorem slice_128_q64 (v : Vec128) (i : Nat) :
    Sliceable.slice (⟨128, v⟩ : Bits) ((i : Int) * 64) 64 = ⟨64, (v >>> (i * 64)).setWidth 64⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 64).toNat = i * 64 by omega]; rfl

/-! ## SSE2 & SSSE3 128-bit Vector Instructions (17 Ops) -/

theorem ixcc_matches_sdm_pxor (a b : Vec128) :
    Instr_PXOR 128 ⟨128, a⟩ ⟨128, b⟩ = ⟨128, a ^^^ b⟩ := by
  simp [Instr_PXOR, Id.run, pure, Logic.xor_bits]

theorem ixcc_matches_sdm_por (a b : Vec128) :
    Instr_POR 128 ⟨128, a⟩ ⟨128, b⟩ = ⟨128, a ||| b⟩ := by
  simp [Instr_POR, Id.run, pure, Logic.or_bits]

theorem ixcc_matches_sdm_pand (a b : Vec128) :
    Instr_PAND 128 ⟨128, a⟩ ⟨128, b⟩ = ⟨128, a &&& b⟩ := by
  simp [Instr_PAND, Id.run, pure, Logic.and_bits]

theorem ixcc_matches_sdm_paddb (a b : Vec128) (σ : St) :
    (Instr_PADD 8 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecAdd8 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 128 8 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 8) 8 +
             Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 8) 8)) ⟨128, 0#128⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_byte, Bits.add_mk]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8)
    (archVecAdd8 a b)
    (fun k hk => by
      rw [archVecAdd8, archPack16Bytes_getLsbD _ k hk, UInt8.toBitVec_add,
          archVecByte_toBitVec, archVecByte_toBitVec, Nat.mul_comm 8 (k / 8)])

theorem ixcc_matches_sdm_psubb (a b : Vec128) (σ : St) :
    (Instr_PSUB 8 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecSub8 a b⟩, σ) := by
  simp only [Instr_PSUB, run_bind, Outcome.bind, show Isa.div 128 8 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 8) 8 -
             Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 8) 8)) ⟨128, 0#128⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_byte, Bits.sub_mk]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8)
    (archVecSub8 a b)
    (fun k hk => by
      rw [archVecSub8, archPack16Bytes_getLsbD _ k hk, UInt8.toBitVec_sub,
          archVecByte_toBitVec, archVecByte_toBitVec, Nat.mul_comm 8 (k / 8)])

theorem ixcc_matches_sdm_paddd (a b : Vec128) (σ : St) :
    (Instr_PADD 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecAdd32 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 128 32 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 32) 32 +
             Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 32) 32)) ⟨128, 0#128⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_d32, Bits.add_mk]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32)
    (archVecAdd32 a b)
    (fun k hk => by
      rw [archVecAdd32, archPack4U32_getLsbD _ _ _ _ k hk]
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [UInt32.toBitVec_add, archVecLane32_toBitVec]
      | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_psubd (a b : Vec128) (σ : St) :
    (Instr_PSUB 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecSub32 a b⟩, σ) := by
  simp only [Instr_PSUB, run_bind, Outcome.bind, show Isa.div 128 32 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 32) 32 -
             Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 32) 32)) ⟨128, 0#128⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_d32, Bits.sub_mk]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32)
    (archVecSub32 a b)
    (fun k hk => by
      rw [archVecSub32, archPack4U32_getLsbD _ _ _ _ k hk]
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [UInt32.toBitVec_sub, archVecLane32_toBitVec]
      | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_paddq (a b : Vec128) (σ : St) :
    (Instr_PADD 64 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecAdd64 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 128 64 = .ok 2 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((2 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 2 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 2).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 64) 64
            (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 64) 64 +
             Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 64) 64)) ⟨128, 0#128⟩ =
      (List.range 2).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
            ⟨64, (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_q64, Bits.add_mk]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 64 2 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64)
    (archVecAdd64 a b)
    (fun k hk => by
      rw [archVecAdd64, vec128_ofWords_getLsbD _ _ k hk]
      have hq : k / 64 < 2 := by omega
      match hdiv : k / 64, hq with
      | 0, _ =>
        have hk64 : k < 64 := by omega
        simp [hk64, UInt64.toBitVec_add, vec128_lo_toBitVec, show k % 64 = k by omega]
      | 1, _ =>
        have hk64 : ¬ (k < 64) := by omega
        simp [hk64, UInt64.toBitVec_add, vec128_hi_toBitVec, show k % 64 = k - 64 by omega]
      | _ + 2, h => exact absurd h (by omega))

private theorem u32_shl_eq (x : UInt32) (c : Nat) :
    (if 32 ≤ c then (0 : UInt32) else x <<< UInt32.ofNat c).toBitVec = x.toBitVec <<< c := by
  by_cases h : 32 ≤ c
  · rw [ite_eq_left h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_shiftLeft, show i < c by omega]
  · rw [ite_eq_right h, UInt32.toBitVec_shiftLeft]
    change x.toBitVec <<< ((UInt32.ofNat c).toBitVec % 32#32).toNat = x.toBitVec <<< c
    have hc : ((UInt32.ofNat c).toBitVec % 32#32).toNat = c := by
      rw [BitVec.toNat_umod, show (UInt32.ofNat c).toBitVec = BitVec.ofNat 32 c from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
      change c % 32 = c; exact Nat.mod_eq_of_lt (by omega)
    rw [hc]

private theorem u32_shr_eq (x : UInt32) (c : Nat) :
    (if 32 ≤ c then (0 : UInt32) else x >>> UInt32.ofNat c).toBitVec = x.toBitVec >>> c := by
  by_cases h : 32 ≤ c
  · rw [ite_eq_left h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x.toBitVec (c + i) (by omega)]; simp
  · rw [ite_eq_right h, UInt32.toBitVec_shiftRight]
    change x.toBitVec >>> ((UInt32.ofNat c).toBitVec % 32#32).toNat = x.toBitVec >>> c
    have hc : ((UInt32.ofNat c).toBitVec % 32#32).toNat = c := by
      rw [BitVec.toNat_umod, show (UInt32.ofNat c).toBitVec = BitVec.ofNat 32 c from rfl,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega)]
      change c % 32 = c; exact Nat.mod_eq_of_lt (by omega)
    rw [hc]

theorem ixcc_matches_sdm_pslld (a : Vec128) (imm : Word) (σ : St) :
    (Instr_PSLL 32 128 8 ⟨128, a⟩ ⟨8, archBv .w8 imm⟩).run σ = .ok (⟨128, archVecShl32 a imm⟩, σ) := by
  have himm : (archBv .w8 imm).toNat = imm.toUInt8.toNat := by
    change (imm.toBitVec.setWidth 8).toNat = imm.toUInt8.toBitVec.toNat
    rw [UInt64.toBitVec_toUInt8]
  simp only [Instr_PSLL, run_bind, Outcome.bind, show Isa.div 128 32 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Isa.Shift_Left_Logical (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 32) 32)
              (Isa.Unsigned (⟨8, archBv .w8 imm⟩ : Bits)))) ⟨128, 0#128⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 <<< imm.toUInt8.toNat⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    have himmU : (Isa.Unsigned (⟨8, archBv .w8 imm⟩ : Bits)).toNat = imm.toUInt8.toNat := by
      change (archBv .w8 imm).toNat = _; exact himm
    rw [slice_128_d32]
    simp only [Isa.Shift_Left_Logical, checked_eq, himmU]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 <<< imm.toUInt8.toNat)
    (archVecShl32 a imm)
    (fun k hk => by
      simp only [archVecShl32]
      by_cases hc : 32 ≤ imm.toUInt8.toNat
      · rw [ite_eq_left hc]
        have h0 : (0 : Vec128).getLsbD k = false := by simp
        have hlt : k % 32 < imm.toUInt8.toNat := by omega
        rw [h0, BitVec.getLsbD_shiftLeft, decide_eq_true hlt]; simp
      · rw [ite_eq_right hc, archPack4U32_getLsbD _ _ _ _ k hk]
        have hq : k / 32 < 4 := by omega
        have h := u32_shl_eq (archVecLane32 a (k / 32)) imm.toUInt8.toNat
        rw [ite_eq_right hc, archVecLane32_toBitVec, Nat.mul_comm 32 (k / 32)] at h
        match hdiv : k / 32, hq with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          rw [hdiv] at h; simp only [h]
        | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_psrld (a : Vec128) (imm : Word) (σ : St) :
    (Instr_PSRL 32 128 8 ⟨128, a⟩ ⟨8, archBv .w8 imm⟩).run σ = .ok (⟨128, archVecShr32 a imm⟩, σ) := by
  have himm : (archBv .w8 imm).toNat = imm.toUInt8.toNat := by
    change (imm.toBitVec.setWidth 8).toNat = imm.toUInt8.toBitVec.toNat
    rw [UInt64.toBitVec_toUInt8]
  simp only [Instr_PSRL, run_bind, Outcome.bind, show Isa.div 128 32 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Isa.Shift_Right_Logical (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 32) 32)
              (Isa.Unsigned (⟨8, archBv .w8 imm⟩ : Bits)))) ⟨128, 0#128⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 >>> imm.toUInt8.toNat⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    have himmU : (Isa.Unsigned (⟨8, archBv .w8 imm⟩ : Bits)).toNat = imm.toUInt8.toNat := by
      change (archBv .w8 imm).toNat = _; exact himm
    rw [slice_128_d32]
    simp only [Isa.Shift_Right_Logical, checked_eq, himmU]; rfl
  rw [hfold]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 >>> imm.toUInt8.toNat)
    (archVecShr32 a imm)
    (fun k hk => by
      simp only [archVecShr32]
      by_cases hc : 32 ≤ imm.toUInt8.toNat
      · rw [ite_eq_left hc]
        have h0 : (0 : Vec128).getLsbD k = false := by simp
        rw [h0, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge _ _ (by omega)]
      · rw [ite_eq_right hc, archPack4U32_getLsbD _ _ _ _ k hk]
        have hq : k / 32 < 4 := by omega
        have h := u32_shr_eq (archVecLane32 a (k / 32)) imm.toUInt8.toNat
        rw [ite_eq_right hc, archVecLane32_toBitVec, Nat.mul_comm 32 (k / 32)] at h
        match hdiv : k / 32, hq with
        | 0, _ | 1, _ | 2, _ | 3, _ =>
          rw [hdiv] at h; simp only [h]
        | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_punpckldq (a b : Vec128) (σ : St) :
    (Instr_UNPCKL_lanes 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecUnpackLo32 a b⟩, σ) := by
  have h1 : (Instr_UNPCKL_lanes 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ =
      .ok ((List.range 4).foldl (fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * 32) 32
          ⟨32, if i % 2 = 0 then (a >>> ((i / 2) * 32)).setWidth 32
               else (b >>> ((i / 2) * 32)).setWidth 32⟩) ⟨128, 0#128⟩, σ) := by
    simp only [Instr_UNPCKL_lanes, run_bind, Outcome.bind,
      show Isa.div 128 128 = .ok 1 from rfl, show Isa.div 128 32 = .ok 4 from rfl,
      run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 (1 - 1) = [0] from rfl,
      show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_pure, Sliceable.slice_mk,
      show Isa.div 0 2 = .ok 0 from rfl, show Isa.div 1 2 = .ok 0 from rfl,
      show Isa.div 2 2 = .ok 1 from rfl, show Isa.div 3 2 = .ok 1 from rfl]
    simp [Isa.Is_Even, Isa.setSlice_mk, List.foldl]
  rw [h1]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => if i % 2 = 0 then (a >>> ((i / 2) * 32)).setWidth 32
              else (b >>> ((i / 2) * 32)).setWidth 32)
    (archVecUnpackLo32 a b)
    (fun k hk => by
      rw [archVecUnpackLo32, archPack4U32_getLsbD _ _ _ _ k hk]
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [archVecLane32_toBitVec]
      | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_punpckhdq (a b : Vec128) (σ : St) :
    (Instr_UNPCKH_lanes 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecUnpackHi32 a b⟩, σ) := by
  have h1 : (Instr_UNPCKH_lanes 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ =
      .ok ((List.range 4).foldl (fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * 32) 32
          ⟨32, if i % 2 = 0 then (a >>> ((i / 2 + 2) * 32)).setWidth 32
               else (b >>> ((i / 2 + 2) * 32)).setWidth 32⟩) ⟨128, 0#128⟩, σ) := by
    simp only [Instr_UNPCKH_lanes, run_bind, Outcome.bind,
      show Isa.div 128 128 = .ok 1 from rfl, show Isa.div 128 32 = .ok 4 from rfl,
      run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 (1 - 1) = [0] from rfl,
      show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_pure, Sliceable.slice_mk,
      show Isa.div 0 2 = .ok 0 from rfl, show Isa.div 1 2 = .ok 0 from rfl,
      show Isa.div 2 2 = .ok 1 from rfl, show Isa.div 3 2 = .ok 1 from rfl,
      show Isa.div 4 2 = .ok 2 from rfl]
    simp [Isa.Is_Even, Isa.setSlice_mk, List.foldl]
  rw [h1]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => if i % 2 = 0 then (a >>> ((i / 2 + 2) * 32)).setWidth 32
              else (b >>> ((i / 2 + 2) * 32)).setWidth 32)
    (archVecUnpackHi32 a b)
    (fun k hk => by
      rw [archVecUnpackHi32, archPack4U32_getLsbD _ _ _ _ k hk]
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [archVecLane32_toBitVec]
      | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_pshufd (a : Vec128) (imm : Word) (σ : St) :
    (Instr_SHUF_lanes 32 128 ⟨128, a⟩ ⟨8, archBv .w8 imm⟩).run σ = .ok (⟨128, archVecShuf32 a imm⟩, σ) := by
  have himm : (archBv .w8 imm).toNat = imm.toUInt8.toNat := by
    change (imm.toBitVec.setWidth 8).toNat = imm.toUInt8.toBitVec.toNat
    rw [UInt64.toBitVec_toUInt8]
  have hsel : ∀ slot : Nat, slot < 4 →
      Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 imm⟩ : Bits) ((slot : Int) * 2) 2) =
      (((imm.toUInt8.toNat / 4 ^ slot) % 4 : Nat) : Int) := by
    intro slot _
    change (((archBv .w8 imm >>> ((slot : Int) * 2).toNat).setWidth 2).toNat : Int) = _
    rw [show ((slot : Int) * 2).toNat = slot * 2 by omega,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, himm, Nat.shiftRight_eq_div_pow]
    have : 2 ^ (slot * 2) = 4 ^ slot := by rw [Nat.mul_comm, Nat.pow_mul]
    rw [this]
  have h1 : (Instr_SHUF_lanes 32 128 ⟨128, a⟩ ⟨8, archBv .w8 imm⟩).run σ =
      .ok ((List.range 4).foldl (fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * 32) 32
          ⟨32, (a >>> (((imm.toUInt8.toNat / 4 ^ i) % 4) * 32)).setWidth 32⟩) ⟨128, 0#128⟩, σ) := by
    simp only [Instr_SHUF_lanes, run_bind, Outcome.bind,
      show Isa.div 128 128 = .ok 1 from rfl, show Isa.div 128 32 = .ok 4 from rfl,
      show Isa.Log2 4 = 2 from rfl,
      run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 (1 - 1) = [0] from rfl,
      show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_pure,
      show Isa.mod 0 4 = .ok 0 from rfl, show Isa.mod 1 4 = .ok 1 from rfl,
      show Isa.mod 2 4 = .ok 2 from rfl, show Isa.mod 3 4 = .ok 3 from rfl,
      show Isa.Align_Down 0 4 = 0 from rfl, show Isa.Align_Down 1 4 = 0 from rfl,
      show Isa.Align_Down 2 4 = 0 from rfl, show Isa.Align_Down 3 4 = 0 from rfl,
      show (0 : Int) * 2 = ((0 : Nat) : Int) * 2 from rfl,
      show (1 : Int) * 2 = ((1 : Nat) : Int) * 2 from rfl,
      show (2 : Int) * 2 = ((2 : Nat) : Int) * 2 from rfl,
      show (3 : Int) * 2 = ((3 : Nat) : Int) * 2 from rfl,
      hsel 0 (by decide), hsel 1 (by decide), hsel 2 (by decide), hsel 3 (by decide)]
    have hmulNat : ∀ n : Nat, ((0 + (n : Int)) * 32).toNat = n * 32 := fun n => by omega
    simp only [Sliceable.slice_mk, hmulNat, Isa.setSlice_mk, List.foldl]
    simp
  rw [h1]; congr 1; congr 1
  exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => (a >>> (((imm.toUInt8.toNat / 4 ^ i) % 4) * 32)).setWidth 32)
    (archVecShuf32 a imm)
    (fun k hk => by
      rw [archVecShuf32, archPack4U32_getLsbD _ _ _ _ k hk]
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp [archVecLane32_toBitVec, Nat.mul_comm 32]
      | _ + 4, h => exact absurd h (by omega))

theorem ixcc_matches_sdm_pshufb (a b : Vec128) (σ : St) :
    (Instr_SHUFB_lanes 8 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecShufB a b⟩, σ) := by
  have hbyte : ∀ i : Nat,
      (if IsaEq.eq (Sliceable.slice (⟨8, (b >>> (i * 8)).setWidth 8⟩ : Bits) 7 1) (Isa.bv 1 1)
       then (0#8 : BitVec 8)
       else (a >>> (((((b >>> (i * 8)).setWidth 8).setWidth 4).toNat) * 8)).setWidth 8) =
      (let ctrl := archVecByte b i
       if (ctrl &&& 0x80) != 0 then (0 : UInt8) else archVecByte a (ctrl &&& 0x0f).toNat).toBitVec := by
    intro i
    have hctrl : (archVecByte b i).toBitVec = (b >>> (i * 8)).setWidth 8 := by
      rw [archVecByte_toBitVec, Nat.mul_comm]
    have hbit7 : IsaEq.eq (Sliceable.slice (⟨8, (b >>> (i * 8)).setWidth 8⟩ : Bits) 7 1) (Isa.bv 1 1) =
        ((archVecByte b i &&& 0x80) != 0) := by
      rw [show (7 : Int) = ((7 : Nat) : Int) from rfl, slice_bit, ← hctrl]
      generalize archVecByte b i = c
      revert c; decide
    have hlo4 : (((b >>> (i * 8)).setWidth 8).setWidth 4).toNat = (archVecByte b i &&& 0x0f).toNat := by
      rw [← hctrl]; generalize archVecByte b i = c; revert c; decide
    rw [hbit7, hlo4]; dsimp only
    cases hb : ((archVecByte b i &&& 0x80) != 0)
    · simp only [Bool.false_eq_true, ite_false, archVecByte_toBitVec, Nat.mul_comm]
    · simp only [ite_true]; rfl
  have hbodyNorm :
      (fun (i : Int) (__s : Bits) =>
        (if IsaEq.eq (Sliceable.slice (Sliceable.slice (⟨128, b⟩ : Bits) (i * 8) 8) (8 - 1) 1) (Isa.bv 1 1) = true
         then pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8 (Isa.Zero 8)))
         else pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8
           (Sliceable.slice (⟨128, a⟩ : Bits) (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨128, b⟩ : Bits) (i * 8) 8) 0 4) * 8) 8))) :
          M (ForInStep Bits))) =
      (fun (i : Int) (__s : Bits) =>
        (pure (ForInStep.yield
          (Isa.setSlice __s (i * 8) 8
            (if IsaEq.eq (Sliceable.slice (Sliceable.slice (⟨128, b⟩ : Bits) (i * 8) 8) (8 - 1) 1) (Isa.bv 1 1)
             then Isa.Zero 8
             else Sliceable.slice (⟨128, a⟩ : Bits) (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨128, b⟩ : Bits) (i * 8) 8) 0 4) * 8) 8))) :
          M (ForInStep Bits))) := by
    funext i __s; split <;> rfl
  simp only [Instr_SHUFB_lanes, run_bind, Outcome.bind,
    show Isa.div 128 128 = .ok 1 from rfl, show Isa.div 128 8 = .ok 16 from rfl,
    show Isa.Log2 16 = 4 from rfl, run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl, List.forIn_cons, List.forIn_nil, slice_128_self]
  rw [hbodyNorm]
  change ((((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _).bind _).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfoldEq :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          let op2 := Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 8) 8
          let mask := Sliceable.slice op2 (8 - 1) 1
          let r := if IsaEq.eq mask (Isa.bv 1 1) then Isa.Zero 8
                   else Sliceable.slice (⟨128, a⟩ : Bits) (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8
          Isa.setSlice acc ((i : Int) * 8) 8 r) ⟨128, 0#128⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, if IsaEq.eq (Sliceable.slice (⟨8, (b >>> (i * 8)).setWidth 8⟩ : Bits) 7 1) (Isa.bv 1 1)
                then 0#8
                else (a >>> (((((b >>> (i * 8)).setWidth 8).setWidth 4).toNat) * 8)).setWidth 8⟩) ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_byte, show Isa.Zero 8 = ⟨8, 0#8⟩ from rfl, show (8 : Int) - 1 = 7 from rfl]
    split
    · rfl
    · have hlo4 : Sliceable.slice (⟨8, (b >>> (i * 8)).setWidth 8⟩ : Bits) 0 4 =
          ⟨4, ((b >>> (i * 8)).setWidth 8).setWidth 4⟩ := by
        simp only [Sliceable.slice_mk, show Int.toNat 0 = 0 from rfl, BitVec.ushiftRight_zero]; rfl
      rw [hlo4, Isa.Unsigned_mk]
      exact congrArg (Isa.setSlice acc ((i : Int) * 8) 8) (slice_128_byte a (((b >>> (i * 8)).setWidth 8).setWidth 4).toNat)
  rw [hfoldEq]
  have hfold := bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun i => if IsaEq.eq (Sliceable.slice (⟨8, (b >>> (i * 8)).setWidth 8⟩ : Bits) 7 1) (Isa.bv 1 1)
              then 0#8
              else (a >>> (((((b >>> (i * 8)).setWidth 8).setWidth 4).toNat) * 8)).setWidth 8)
    (archVecShufB a b)
    (fun k hk => by
      rw [archVecShufB, archPack16Bytes_getLsbD _ k hk, ← hbyte (k / 8)])
  rw [hfold, setSlice_128_self]

theorem ixcc_matches_sdm_pcmpeqb (a b : Vec128) (σ : St) :
    (Instr_PCMPEQ 8 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecEq8 a b⟩, σ) := by
  simp only [Instr_PCMPEQ, run_bind, Outcome.bind, show Isa.div 128 8 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (if IsaEq.eq (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 8) 8)
                         (Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 8) 8)
             then Isa.All_Ones 8 else Isa.Zero 8)) ⟨128, 0#128⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, if (a >>> (i * 8)).setWidth 8 == (b >>> (i * 8)).setWidth 8 then BitVec.allOnes 8 else 0#8⟩)
        ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_byte, IsaEq.eq_bits, Bits.mk_inj, Isa.All_Ones,
      show Isa.Zero 8 = ⟨8, 0#8⟩ from rfl]
    by_cases h : (a >>> (i * 8)).setWidth 8 = (b >>> (i * 8)).setWidth 8
    · simp only [decide_eq_true h, beq_iff_eq.mpr h, ↓reduceIte]; rfl
    · simp only [decide_eq_false h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hfold, bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun i => if (a >>> (i * 8)).setWidth 8 == (b >>> (i * 8)).setWidth 8 then BitVec.allOnes 8 else 0#8)
    (archVecEq8 a b)
    (fun k hk => by
      rw [archVecEq8, archPack16Bytes_getLsbD _ k hk]
      have ha : (archVecByte a (k / 8)).toBitVec = (a >>> ((k / 8) * 8)).setWidth 8 := by
        rw [archVecByte_toBitVec, Nat.mul_comm]
      have hb : (archVecByte b (k / 8)).toBitVec = (b >>> ((k / 8) * 8)).setWidth 8 := by
        rw [archVecByte_toBitVec, Nat.mul_comm]
      have heq : (archVecByte a (k / 8) == archVecByte b (k / 8)) =
          ((a >>> ((k / 8) * 8)).setWidth 8 == (b >>> ((k / 8) * 8)).setWidth 8) := by
        rw [← ha, ← hb]
        exact bool_eq_of_iff (by simp [beq_iff_eq, UInt8.toBitVec_inj])
      rw [heq]
      cases ((a >>> ((k / 8) * 8)).setWidth 8 == (b >>> ((k / 8) * 8)).setWidth 8)
      · rfl
      · simp)]

theorem ixcc_matches_sdm_pcmpeqd (a b : Vec128) (σ : St) :
    (Instr_PCMPEQ 32 128 ⟨128, a⟩ ⟨128, b⟩).run σ = .ok (⟨128, archVecEq32 a b⟩, σ) := by
  simp only [Instr_PCMPEQ, run_bind, Outcome.bind, show Isa.div 128 32 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨128, 0#128⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (if IsaEq.eq (Sliceable.slice (⟨128, a⟩ : Bits) ((i : Int) * 32) 32)
                         (Sliceable.slice (⟨128, b⟩ : Bits) ((i : Int) * 32) 32)
             then Isa.All_Ones 32 else Isa.Zero 32)) ⟨128, 0#128⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, if (a >>> (i * 32)).setWidth 32 == (b >>> (i * 32)).setWidth 32 then BitVec.allOnes 32 else 0#32⟩)
        ⟨128, 0#128⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_128_d32, IsaEq.eq_bits, Bits.mk_inj, Isa.All_Ones,
      show Isa.Zero 32 = ⟨32, 0#32⟩ from rfl]
    by_cases h : (a >>> (i * 32)).setWidth 32 = (b >>> (i * 32)).setWidth 32
    · simp only [decide_eq_true h, beq_iff_eq.mpr h, ↓reduceIte]; rfl
    · simp only [decide_eq_false h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hfold, bits_lane_fold_eq 128 32 4 (by decide) (by decide)
    (fun i => if (a >>> (i * 32)).setWidth 32 == (b >>> (i * 32)).setWidth 32 then BitVec.allOnes 32 else 0#32)
    (archVecEq32 a b)
    (fun k hk => by
      rw [archVecEq32, archPack4U32_getLsbD _ _ _ _ k hk]
      have heq : ∀ j : Nat, (archVecLane32 a j == archVecLane32 b j) =
          ((a >>> (j * 32)).setWidth 32 == (b >>> (j * 32)).setWidth 32) := fun j => by
        have ha : (archVecLane32 a j).toBitVec = (a >>> (j * 32)).setWidth 32 := by
          rw [archVecLane32_toBitVec, Nat.mul_comm]
        have hb : (archVecLane32 b j).toBitVec = (b >>> (j * 32)).setWidth 32 := by
          rw [archVecLane32_toBitVec, Nat.mul_comm]
        rw [← ha, ← hb]
        exact bool_eq_of_iff (by simp [beq_iff_eq, UInt32.toBitVec_inj])
      have hq : k / 32 < 4 := by omega
      match hdiv : k / 32, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ =>
        simp only [heq]
        split <;> simp
      | _ + 4, h => exact absurd h (by omega))]

private theorem archVecMovMask8_go_testBit (v : Vec128) :
    ∀ (n acc k : Nat),
      (archVecMovMask8.go v n acc).testBit k =
        if k < n then v.getLsbD (8 * k + 7) else acc.testBit (k - n)
  | 0, acc, k => by simp [archVecMovMask8.go]
  | n + 1, acc, k => by
    have hbit : (if (archVecByte v n &&& 0x80) != 0 then (1 : Nat) else 0) =
        (v.getLsbD (8 * n + 7)).toNat := by
      have h1 : ((archVecByte v n &&& 0x80) != 0) = (archVecByte v n).toBitVec.getLsbD 7 := by
        generalize archVecByte v n = c; revert c; decide
      rw [h1, archVecByte_toBitVec, BitVec.getLsbD_setWidth, decide_eq_true (by decide : 7 < 8),
          Bool.true_and, BitVec.getLsbD_ushiftRight]
      cases v.getLsbD (8 * n + 7) <;> rfl
    simp only [archVecMovMask8.go, hbit]
    rw [archVecMovMask8_go_testBit v n (acc * 2 + (v.getLsbD (8 * n + 7)).toNat) k]
    by_cases h1 : k < n
    · simp [h1, show k < n + 1 by omega]
    · by_cases h2 : k < n + 1
      · have hkn : k = n := by omega
        subst hkn
        rw [ite_eq_right h1, ite_eq_left (Nat.lt_succ_self k), show (2 : Nat) = 2 ^ 1 from rfl,
            testBit_mul_pow2_add acc _ 1 (k - k) (by cases v.getLsbD (8 * k + 7) <;> decide)]
        simp [show k - k = 0 by omega]
        cases v.getLsbD (8 * k + 7) <;> rfl
      · rw [ite_eq_right h1, ite_eq_right h2, show (2 : Nat) = 2 ^ 1 from rfl,
            testBit_mul_pow2_add acc _ 1 (k - n) (by cases v.getLsbD (8 * n + 7) <;> decide),
            ite_eq_right (by omega), show k - n - 1 = k - (n + 1) by omega]

theorem ixcc_matches_sdm_pmovmskb (v : Vec128) (σ : St) :
    (Instr_MOVMSK 8 128 32 ⟨128, v⟩).run σ = .ok (⟨32, archBv .w32 (archVecMovMask8 v)⟩, σ) := by
  simp only [Instr_MOVMSK, run_bind, Outcome.bind, show Isa.div 128 8 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 16 = ⟨16, 0#16⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨16, 0#16⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨16, 0#16⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfoldEq :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc (i : Int) 1 (Sliceable.slice (⟨128, v⟩ : Bits) ((i : Int) * 8 + (8 - 1)) 1))
        ⟨16, 0#16⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (1 : Nat)) (1 : Nat) ⟨1, BitVec.ofBool (v.getLsbD (i * 8 + 7))⟩)
        ⟨16, 0#16⟩ := by
    congr 1; funext acc i
    rw [show (i : Int) * ((1 : Nat) : Int) = (i : Int) by omega,
        show (i : Int) * 8 + (8 - 1) = ((i * 8 + 7 : Nat) : Int) by omega, slice_bit]
    rfl
  rw [hfoldEq]
  have hgoLt : archVecMovMask8.go v 16 0 < 2 ^ 16 := by
    have hgen : ∀ (n acc : Nat), acc < 2 ^ (16 - n) → n ≤ 16 → archVecMovMask8.go v n acc < 2 ^ 16 := by
      intro n
      induction n with
      | zero => intro acc h _; simpa [archVecMovMask8.go] using h
      | succ m ih =>
        intro acc h hle
        simp only [archVecMovMask8.go]
        apply ih _ _ (by omega)
        have hpow : 2 ^ (16 - m) = 2 * 2 ^ (16 - (m + 1)) := by
          rw [show 16 - m = (16 - (m + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        split <;> omega
    exact hgen 16 0 (by decide) (Nat.le_refl 16)
  have hmod : (UInt64.ofNat (archVecMovMask8.go v 16 0)).toNat = archVecMovMask8.go v 16 0 := by
    change (BitVec.ofNat 64 (archVecMovMask8.go v 16 0)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h16 := bits_lane_fold_eq 16 1 16 (by decide) (by decide)
    (fun i => BitVec.ofBool (v.getLsbD (i * 8 + 7)))
    ((archVecMovMask8 v).toBitVec.setWidth 16)
    (fun k hk => by
      have hk64 : k < 64 := by omega
      rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and,
          BitVec.getLsbD_eq_getElem hk64, BitVec.getElem_eq_testBit_toNat]
      change (UInt64.ofNat (archVecMovMask8.go v 16 0)).toNat.testBit k =
        (BitVec.ofBool (v.getLsbD ((k / 1) * 8 + 7))).getLsbD (k % 1)
      rw [hmod, archVecMovMask8_go_testBit v 16 0 k, ite_eq_left hk,
          Nat.div_one, Nat.mod_one, getLsbD_ofBool_0, Nat.mul_comm])
  rw [h16]
  change Outcome.ok (((⟨32, ((archVecMovMask8 v).toBitVec.setWidth 16).setWidth 32⟩ : Bits), σ)) =
         Outcome.ok (((⟨32, archBv .w32 (archVecMovMask8 v)⟩ : Bits), σ))
  congr 1; congr 1; congr 1
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and,
      archBv_eq]
  dsimp only [Width.bits]
  rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and]
  by_cases hk16 : k < 16
  · simp [hk16]
  · simp only [hk16, decide_false, Bool.false_and]
    have hk64 : k < 64 := by omega
    rw [BitVec.getLsbD_eq_getElem hk64, BitVec.getElem_eq_testBit_toNat]
    change false = (UInt64.ofNat (archVecMovMask8.go v 16 0)).toNat.testBit k
    rw [hmod, archVecMovMask8_go_testBit v 16 0 k, ite_eq_right hk16]
    simp

/-! ## `PCLMULQDQ` (`GF(2)[t]` Carryless Multiplication) -/

private theorem xor_fold_getLsbD_shift (x : BitVec 128) :
    ∀ (n s : Nat) (y : Word) (acc : Vec128) (k : Nat), n + s ≤ 64 → k < 128 →
      (archClmul64.go n (y >>> UInt64.ofNat s) (x <<< s) acc).getLsbD k =
        (List.range n).foldl
          (fun b j => b ^^ (y.toBitVec.getLsbD (j + s) && decide (j + s ≤ k) && x.getLsbD (k - (j + s))))
          (acc.getLsbD k)
  | 0, s, y, acc, k, _, _ => by simp [archClmul64.go]
  | n + 1, s, y, acc, k, hns, hk => by
    have hbit : (((y >>> UInt64.ofNat s) &&& 1) != 0) = y.toBitVec.getLsbD s := by
      have hsNat : (UInt64.ofNat s).toNat = s := by
        change (BitVec.ofNat 64 s).toNat = s
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)]
      have hbv : ((y >>> UInt64.ofNat s) &&& 1).toBitVec = (BitVec.ofBool (y.toBitVec.getLsbD s)).setWidth 64 := by
        rw [UInt64.toBitVec_and, u64_shiftRight_toBitVec y (UInt64.ofNat s) (by omega), hsNat]
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
          hi, decide_true, Bool.true_and, show (1 : UInt64).toBitVec = 1#64 from rfl]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · have h1f : (1#64).getLsbD i = false := by
            have : i < 64 ∧ i ≠ 0 := ⟨hi, hi0⟩; revert i; decide
          rw [h1f, BitVec.getLsbD_of_ge (BitVec.ofBool _) i (by omega), Bool.and_false]
      cases hb : y.toBitVec.getLsbD s
      · rw [hb] at hbv; rw [UInt64.eq_of_toBitVec_eq hbv]; decide
      · rw [hb] at hbv; rw [UInt64.eq_of_toBitVec_eq hbv]; decide
    have hshX : (x <<< s) <<< 1 = x <<< (s + 1) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h1 : i < 1
      · simp [h1, show i < s + 1 by omega]
      · by_cases h2 : i - 1 < s
        · simp [h1, h2, show i < s + 1 by omega]
        · simp [h1, h2, show ¬ (i < s + 1) by omega, show i - 1 < 128 by omega, show i - 1 - s = i - (s + 1) by omega]
    have hrange : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.foldl_cons, List.foldl_map]
    simp only [archClmul64.go, hbit, Nat.zero_add, hshX]
    have hacc : (if y.toBitVec.getLsbD s = true then acc ^^^ (x <<< s) else acc).getLsbD k =
        (acc.getLsbD k ^^ (y.toBitVec.getLsbD s && decide (s ≤ k) && x.getLsbD (k - s))) := by
      cases y.toBitVec.getLsbD s
      · simp
      · simp only [ite_true, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and]
        by_cases hsk : s ≤ k
        · simp [hsk, show ¬ (k < s) by omega]
        · simp [hsk, show k < s by omega]
    cases n with
    | zero =>
      simp only [archClmul64.go, List.range_zero, List.foldl_nil, hacc]
    | succ m =>
      have hshY : (y >>> UInt64.ofNat s) >>> 1 = y >>> UInt64.ofNat (s + 1) := by
        have hs0 : (UInt64.ofNat s).toNat = s := by
          change (BitVec.ofNat 64 s).toNat = s
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega)]
        have hs1 : (UInt64.ofNat (s + 1)).toNat = s + 1 := by
          change (BitVec.ofNat 64 (s + 1)).toNat = s + 1
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s + 1 < 2 ^ 64 by omega)]
        apply UInt64.eq_of_toBitVec_eq
        rw [u64_shiftRight_toBitVec _ 1 (by decide), u64_shiftRight_toBitVec y (UInt64.ofNat s) (by omega),
            u64_shiftRight_toBitVec y (UInt64.ofNat (s + 1)) (by omega), hs0, hs1]
        apply BitVec.eq_of_getLsbD_eq; intro i _
        simp only [BitVec.getLsbD_ushiftRight, show (1 : UInt64).toNat = 1 from rfl,
          show s + (1 + i) = s + 1 + i by omega]
      rw [hshY, xor_fold_getLsbD_shift x (m + 1) (s + 1) y _ k (by omega) hk, hacc]
      congr 1; funext b j; simp [show j + 1 + s = j + (s + 1) by omega]

private theorem range_reverse_eq_map : ∀ n : Nat,
    (List.range n).reverse = (List.range n).map (fun i => n - 1 - i)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, range_reverse_eq_map n,
        ← List.range_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, List.cons.injEq, true_and]
    congr 1; funext i; dsimp only [Function.comp]; omega

private theorem countP_range_extend (f : Nat → Bool) :
    ∀ (m n : Nat), m ≤ n → (∀ i, m ≤ i → i < n → f i = false) →
      (List.range m).countP f = (List.range n).countP f := by
  intro m n hle hzero
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hle; rfl
  | succ k ih =>
    by_cases hmk : m = k + 1
    · subst hmk; rfl
    · have hle' : m ≤ k := by omega
      rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil,
          hzero k hle' (Nat.lt_succ_self k)]
      simp [ih hle' (fun i hi1 hi2 => hzero i hi1 (by omega))]

private theorem xor_fold_bool_comm (p q : Nat → Bool) (hp : ∀ i, 64 ≤ i → p i = false)
    (hq : ∀ j, 64 ≤ j → q j = false) (k : Nat) :
    (List.range 64).foldl (fun acc i => acc ^^ (p i && decide (i ≤ k) && q (k - i))) false =
    (List.range 64).foldl (fun acc j => acc ^^ (q j && decide (j ≤ k) && p (k - j))) false := by
  have hcount : ∀ (l : List Nat) (f : Nat → Bool) (init : Bool),
      l.foldl (fun acc x => acc ^^ f x) init = (init ^^ (l.countP f % 2 == 1)) := by
    intro l f
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      rw [List.foldl_cons, ih, List.countP_cons]
      have hpar : xs.countP f % 2 = 0 ∨ xs.countP f % 2 = 1 := by omega
      cases init <;> cases f x <;> rcases hpar with h | h <;> simp [Nat.add_mod, h]
  rw [hcount, hcount]
  congr 1; congr 1
  have hnorm : ∀ (a b : Nat → Bool), (∀ i, 64 ≤ i → a i = false) →
      (List.range 64).countP (fun i => a i && decide (i ≤ k) && b (k - i)) =
      (List.range (k + 1)).countP (fun i => a i && b (k - i)) := by
    intro a b ha
    have heq1 : (List.range (k + 1)).countP (fun i => a i && decide (i ≤ k) && b (k - i)) =
        (List.range (k + 1)).countP (fun i => a i && b (k - i)) := by
      have hgen : ∀ (l : List Nat), (∀ i ∈ l, i ≤ k) →
          l.countP (fun i => a i && decide (i ≤ k) && b (k - i)) = l.countP (fun i => a i && b (k - i)) := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.countP_cons, decide_eq_true (hl x (by simp)), Bool.and_true,
            ih (fun i hi => hl i (by simp [hi]))]
      exact hgen (List.range (k + 1)) (fun i hi => by have := List.mem_range.mp hi; omega)
    rw [← heq1]
    by_cases h64 : 64 ≤ k + 1
    · exact countP_range_extend _ 64 (k + 1) h64 (fun i hi _ => by simp [ha i hi])
    · exact (countP_range_extend _ (k + 1) 64 (by omega) (fun i hi _ => by
        simp [show ¬ (i ≤ k) by omega])).symm
  rw [hnorm p q hp, hnorm q p hq, ← List.countP_reverse, range_reverse_eq_map (k + 1), List.countP_map]
  have hgen : ∀ (l : List Nat), (∀ i ∈ l, i ≤ k) →
      l.countP ((fun i => p i && q (k - i)) ∘ fun i => k + 1 - 1 - i) =
      l.countP (fun j => q j && p (k - j)) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons x xs ih =>
      have hx : x ≤ k := hl x (by simp)
      simp only [List.countP_cons, Function.comp, show k + 1 - 1 - x = k - x by omega,
        show k - (k - x) = x by omega, Bool.and_comm (p (k - x)) (q x),
        ih (fun i hi => hl i (by simp [hi]))]
  congr 1
  exact hgen (List.range (k + 1)) (fun i hi => by have := List.mem_range.mp hi; omega)

/-- `IxCC` 64×64 carryless multiply (`archClmul64`) exactly matches Intel SDM XML
`Carryless_Multiply` over `GF(2)[t]`! -/
theorem ixcc_matches_sdm_clmul64 (x y : Word) :
    Carryless_Multiply ⟨64, x.toBitVec⟩ ⟨64, y.toBitVec⟩ = ⟨128, archClmul64 x y⟩ := by
  have hcmLoop :
      Carryless_Multiply ⟨64, x.toBitVec⟩ ⟨64, y.toBitVec⟩ =
      ⟨128, (List.range 64).foldl
        (fun (acc : BitVec 128) (i : Nat) =>
          if x.toBitVec.getLsbD i then acc ^^^ (y.toBitVec.setWidth 128 <<< i) else acc)
        0#128⟩ := by
    unfold Carryless_Multiply
    have hstep := forIn_intRange_Id_int 64 (⟨128, 0#128⟩ : Bits) (fun i r =>
      if IsaEq.eq (Sliceable.slice (⟨64, x.toBitVec⟩ : Bits) i 1) (Isa.bv 1 0x1)
      then Logic.xor r (Isa.Shift_Left_Logical (Isa.Zero_Extend ⟨64, y.toBitVec⟩ 128) i)
      else r)
    have hcm : Carryless_Multiply ⟨64, x.toBitVec⟩ ⟨64, y.toBitVec⟩ =
        Id.run (forIn (Isa.intRange 0 (((64 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits)
          (fun i r => (pure (ForInStep.yield
            (if IsaEq.eq (Sliceable.slice (⟨64, x.toBitVec⟩ : Bits) i 1) (Isa.bv 1 0x1)
             then Logic.xor r (Isa.Shift_Left_Logical (Isa.Zero_Extend ⟨64, y.toBitVec⟩ 128) i)
             else r)) : Id (ForInStep Bits)))) := by
      simp only [Carryless_Multiply, Id.run, pure, bind]
      congr 1; funext i r; split <;> rfl
    change _ = _
    rw [show Id.run _ = _ from hcm.trans hstep]
    suffices ∀ (xs : List Nat) (acc : BitVec 128),
        xs.foldl (fun (r : Bits) (i : Nat) =>
          if IsaEq.eq (Sliceable.slice (⟨64, x.toBitVec⟩ : Bits) (i : Int) 1) (Isa.bv 1 0x1)
          then Logic.xor r (Isa.Shift_Left_Logical (Isa.Zero_Extend ⟨64, y.toBitVec⟩ 128) (i : Int))
          else r) ⟨128, acc⟩ =
        ⟨128, xs.foldl (fun acc i =>
          if x.toBitVec.getLsbD i then acc ^^^ (y.toBitVec.setWidth 128 <<< i) else acc) acc⟩ from
      this (List.range 64) 0#128
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons i is ih =>
      intro acc
      rw [List.foldl_cons, List.foldl_cons]
      have hbody : (if IsaEq.eq (Sliceable.slice (⟨64, x.toBitVec⟩ : Bits) (i : Int) 1) (Isa.bv 1 0x1)
          then Logic.xor (⟨128, acc⟩ : Bits) (Isa.Shift_Left_Logical (Isa.Zero_Extend ⟨64, y.toBitVec⟩ 128) (i : Int))
          else ⟨128, acc⟩) =
          ⟨128, if x.toBitVec.getLsbD i then acc ^^^ (y.toBitVec.setWidth 128 <<< i) else acc⟩ := by
        have hze : Isa.Zero_Extend ⟨64, y.toBitVec⟩ (128 : Int) = ⟨128, y.toBitVec.setWidth 128⟩ := rfl
        rw [slice_bit, hze, Isa.Shift_Left_Logical, checked_eq, Int.toNat_natCast]
        have hcond : IsaEq.eq (⟨1, BitVec.ofBool (x.toBitVec.getLsbD i)⟩ : Bits) (Isa.bv 1 0x1) =
            x.toBitVec.getLsbD i := by
          cases x.toBitVec.getLsbD i <;> decide
        rw [hcond]
        cases x.toBitVec.getLsbD i
        · simp
        · simp [Logic.xor_bits]
      rw [hbody]
      exact ih _
  rw [hcmLoop, Bits.mk_inj]
  have hlhsBit : ∀ (xs : List Nat) (acc : BitVec 128) (k : Nat), k < 128 →
      (xs.foldl (fun a i => if x.toBitVec.getLsbD i then a ^^^ (y.toBitVec.setWidth 128 <<< i) else a) acc).getLsbD k =
      xs.foldl (fun b i => b ^^ (x.toBitVec.getLsbD i && decide (i ≤ k) && y.toBitVec.getLsbD (k - i))) (acc.getLsbD k) := by
    intro xs
    induction xs with
    | nil => intro acc k _; rfl
    | cons i is ih =>
      intro acc k hk
      simp only [List.foldl_cons]
      rw [ih _ k hk]
      congr 1
      cases x.toBitVec.getLsbD i
      · simp
      · simp only [ite_true, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
          hk, decide_true, Bool.true_and]
        by_cases hik : i ≤ k
        · simp [hik, show ¬ (k < i) by omega, show k - i < 128 by omega]
        · simp [hik, show k < i by omega]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [hlhsBit (List.range 64) 0#128 k hk]
  have hrhs := xor_fold_getLsbD_shift (BitVec.ofNat 128 x.toNat) 64 0 y 0 k (by decide) hk
  have hshift0 : y >>> UInt64.ofNat 0 = y := by
    apply UInt64.eq_of_toBitVec_eq; rw [u64_shiftRight_toBitVec y (UInt64.ofNat 0) (by decide)]; simp
  have hx128 : ∀ i : Nat, (BitVec.ofNat 128 x.toNat).getLsbD i = x.toBitVec.getLsbD i := by
    intro i
    by_cases h64 : i < 64
    · rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega : i < 128), Bool.true_and,
          BitVec.getLsbD_eq_getElem h64, BitVec.getElem_eq_testBit_toNat]; rfl
    · rw [BitVec.getLsbD_of_ge x.toBitVec i (by omega), BitVec.getLsbD_ofNat]
      have hlt : x.toNat < 2 ^ i :=
        Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_lt_two_pow hlt]
  rw [hshift0, BitVec.shiftLeft_zero] at hrhs
  change _ = (archClmul64.go 64 y (BitVec.ofNat 128 x.toNat) 0).getLsbD k
  rw [hrhs]
  simp only [Nat.add_zero, hx128, show (0#128 : BitVec 128).getLsbD k = false from by simp,
    show (0 : Vec128).getLsbD k = false from by simp]
  exact xor_fold_bool_comm
    (fun i => x.toBitVec.getLsbD i) (fun j => y.toBitVec.getLsbD j)
    (fun i hi => BitVec.getLsbD_of_ge _ _ hi) (fun j hj => BitVec.getLsbD_of_ge _ _ hj) k

/-- `IxCC` `PCLMULQDQ` (`archPclmulqdq`) exactly matches Intel SDM XML `Instr_PCLMULQDQ 64 128`
for all `imm8` lane selectors (`0x00`, `0x01`, `0x10`, `0x11` and arbitrary `imm8`)! -/
theorem ixcc_matches_sdm_pclmulqdq (a b : Vec128) (imm : Word) (σ : St) :
    (Instr_PCLMULQDQ 64 128 ⟨128, a⟩ ⟨128, b⟩ ⟨8, archBv .w8 imm⟩).run σ =
      .ok (⟨128, archPclmulqdq a b imm⟩, σ) := by
  have hb0 : Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 imm⟩ : Bits) 0 1) =
      if (imm.toUInt8 &&& 0x01) == 0 then 0 else 1 := by
    have h8 : archBv .w8 imm = imm.toUInt8.toBitVec := by
      change imm.toBitVec.setWidth 8 = imm.toUInt8.toBitVec; rw [UInt64.toBitVec_toUInt8]
    rw [h8]; generalize imm.toUInt8 = c; revert c; decide
  have hb4 : Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 imm⟩ : Bits) 4 1) =
      if (imm.toUInt8 &&& 0x10) == 0 then 0 else 1 := by
    have h8 : archBv .w8 imm = imm.toUInt8.toBitVec := by
      change imm.toBitVec.setWidth 8 = imm.toUInt8.toBitVec; rw [UInt64.toBitVec_toUInt8]
    rw [h8]; generalize imm.toUInt8 = c; revert c; decide
  have hlo : ∀ v : Vec128, Sliceable.slice (⟨128, v⟩ : Bits) 0 64 = ⟨64, v.lo.toBitVec⟩ := fun v => by
    change (⟨64, (v >>> 0).setWidth 64⟩ : Bits) = ⟨64, v.lo.toBitVec⟩
    rw [vec128_lo_toBitVec]
  have hhi : ∀ v : Vec128, Sliceable.slice (⟨128, v⟩ : Bits) 64 64 = ⟨64, v.hi.toBitVec⟩ := fun v => by
    change (⟨64, (v >>> 64).setWidth 64⟩ : Bits) = ⟨64, v.hi.toBitVec⟩
    rw [vec128_hi_toBitVec]
  simp only [Instr_PCLMULQDQ, run_bind, Outcome.bind,
    show Isa.div 128 ((2 : Int) * 64) = .ok 1 from rfl, run_lift_ok,
    show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl, List.forIn_cons, List.forIn_nil, run_pure,
    hb0, hb4, archPclmulqdq]
  cases ((imm.toUInt8 &&& 0x01) == 0) <;> cases ((imm.toUInt8 &&& 0x10) == 0) <;>
    simp only [Bool.false_eq_true, ite_true, ite_false,
      show ((2 : Int) * 0 + 0) * 64 = 0 from rfl,
      show ((2 : Int) * 0 + 1) * 64 = 64 from rfl,
      show (2 : Int) * 64 = 128 from rfl,
      hlo, hhi, ixcc_matches_sdm_clmul64, setSlice_128_self]

/-! ## FIPS-197 AES-NI Tables & All 6 Instructions (`AESENC`/`ENCLAST`/`DEC`/`DECLAST`/`IMC`/`KEYGENASSIST`) -/

private theorem u8_eq_chunk (b : UInt8) :
    b = UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) := by
  apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
  change b.toNat = (16 * (b.toNat / 16) + b.toNat % 16) % 256
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  rw [Nat.div_add_mod, Nat.mod_eq_of_lt hlt]

private theorem check_u8_16 (P : UInt8 → Prop)
    (h0 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 0 + lo.val)))
    (h1 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 1 + lo.val)))
    (h2 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 2 + lo.val)))
    (h3 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 3 + lo.val)))
    (h4 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 4 + lo.val)))
    (h5 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 5 + lo.val)))
    (h6 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 6 + lo.val)))
    (h7 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 7 + lo.val)))
    (h8 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 8 + lo.val)))
    (h9 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 9 + lo.val)))
    (h10 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 10 + lo.val)))
    (h11 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 11 + lo.val)))
    (h12 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 12 + lo.val)))
    (h13 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 13 + lo.val)))
    (h14 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 14 + lo.val)))
    (h15 : ∀ lo : Fin 16, P (UInt8.ofNat (16 * 15 + lo.val)))
    (b : UInt8) : P b := by
  have h256 : b.toNat < 256 := b.toBitVec.isLt
  have hlt : b.toNat / 16 < 16 := by omega
  have hr : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [u8_eq_chunk b]
  match hq : b.toNat / 16, hlt with
  | 0, _ => exact h0 ⟨b.toNat % 16, hr⟩
  | 1, _ => exact h1 ⟨b.toNat % 16, hr⟩
  | 2, _ => exact h2 ⟨b.toNat % 16, hr⟩
  | 3, _ => exact h3 ⟨b.toNat % 16, hr⟩
  | 4, _ => exact h4 ⟨b.toNat % 16, hr⟩
  | 5, _ => exact h5 ⟨b.toNat % 16, hr⟩
  | 6, _ => exact h6 ⟨b.toNat % 16, hr⟩
  | 7, _ => exact h7 ⟨b.toNat % 16, hr⟩
  | 8, _ => exact h8 ⟨b.toNat % 16, hr⟩
  | 9, _ => exact h9 ⟨b.toNat % 16, hr⟩
  | 10, _ => exact h10 ⟨b.toNat % 16, hr⟩
  | 11, _ => exact h11 ⟨b.toNat % 16, hr⟩
  | 12, _ => exact h12 ⟨b.toNat % 16, hr⟩
  | 13, _ => exact h13 ⟨b.toNat % 16, hr⟩
  | 14, _ => exact h14 ⟨b.toNat % 16, hr⟩
  | 15, _ => exact h15 ⟨b.toNat % 16, hr⟩
  | _ + 16, h => exact absurd h (by omega)

set_option maxRecDepth 4096 in
/-- All 256 entries of `IxCC.X86.Spec.archAesSbox` (algebraic `GF(2^8)` inversion + affine map)
are bit-for-bit identical to Intel SDM XML's `AES.S_Box` lookup table! -/
theorem ixcc_matches_sdm_aes_sbox (b : UInt8) :
    AES.S_Box[b.toNat]! = ⟨8, (archAesSbox b).toBitVec⟩ :=
  check_u8_16 (fun x => AES.S_Box[x.toNat]! = ⟨8, (archAesSbox x).toBitVec⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b

set_option maxRecDepth 4096 in
/-- All 256 entries of `IxCC.X86.Spec.archAesInvSbox` are bit-for-bit identical to Intel SDM XML's
`AES.Inv_S_Box` lookup table! -/
theorem ixcc_matches_sdm_aes_inv_sbox (b : UInt8) :
    AES.Inv_S_Box[b.toNat]! = ⟨8, (archAesInvSbox b).toBitVec⟩ :=
  check_u8_16 (fun x => AES.Inv_S_Box[x.toNat]! = ⟨8, (archAesInvSbox x).toBitVec⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) b

/-- `GF(2^8)` byte multiplication in `AES.FF_MUL` agrees with `IxCC`'s `archXtime` formulas
for ALL 256 byte values and ALL 6 FIPS-197 MixColumns/InvMixColumns constants (`0x02`, `0x03`,
`0x09`, `0x0b`, `0x0d`, `0x0e`)! -/
theorem ixcc_matches_sdm_aes_ffmul_2 (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0x2) ⟨8, b.toBitVec⟩ = ⟨8, (archXtime b).toBitVec⟩ := by
  revert b; decide

theorem ixcc_matches_sdm_aes_ffmul_3 (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0x3) ⟨8, b.toBitVec⟩ = ⟨8, (archXtime b ^^^ b).toBitVec⟩ := by
  revert b; decide

theorem ixcc_matches_sdm_aes_ffmul_9 (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0x9) ⟨8, b.toBitVec⟩ =
      ⟨8, (archXtime (archXtime (archXtime b)) ^^^ b).toBitVec⟩ := by
  revert b; decide

theorem ixcc_matches_sdm_aes_ffmul_b (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0xb) ⟨8, b.toBitVec⟩ =
      ⟨8, (archXtime (archXtime (archXtime b)) ^^^ archXtime b ^^^ b).toBitVec⟩ := by
  revert b; decide

theorem ixcc_matches_sdm_aes_ffmul_d (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0xd) ⟨8, b.toBitVec⟩ =
      ⟨8, (archXtime (archXtime (archXtime b)) ^^^ archXtime (archXtime b) ^^^ b).toBitVec⟩ := by
  revert b; decide

theorem ixcc_matches_sdm_aes_ffmul_e (b : UInt8) :
    AES.FF_MUL (Isa.bv 8 0xe) ⟨8, b.toBitVec⟩ =
      ⟨8, (archXtime (archXtime (archXtime b)) ^^^ archXtime (archXtime b) ^^^ archXtime b).toBitVec⟩ := by
  revert b; decide

/-- Row-major ↔ column-major 4×4 byte matrix transpose (used by `AES.Convert_State_Matrix`). -/
private def aesTranspose (v : Vec128) : Vec128 :=
  archPack16Bytes fun idx => archVecByte v (4 * (idx % 4) + (idx / 4))

private theorem aesTranspose_byte (v : Vec128) (idx : Nat) (h : idx < 16) :
    archVecByte (aesTranspose v) idx = archVecByte v (4 * (idx % 4) + (idx / 4)) :=
  archPack16Bytes_byte _ idx h

private theorem aesTranspose_involutive (v : Vec128) :
    aesTranspose (aesTranspose v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hq : k / 8 < 16 := by omega
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  rw [aesTranspose, archPack16Bytes_getLsbD _ k hk,
      aesTranspose_byte v (4 * ((k / 8) % 4) + (k / 8) / 4) (by omega),
      show 4 * ((4 * ((k / 8) % 4) + (k / 8) / 4) % 4) + (4 * ((k / 8) % 4) + (k / 8) / 4) / 4 = k / 8 by omega,
      archVecByte_toBitVec, BitVec.getLsbD_setWidth, decide_eq_true hr, Bool.true_and,
      BitVec.getLsbD_ushiftRight, show 8 * (k / 8) + k % 8 = k by omega]

private theorem slice_byte128_eq (v : Vec128) (i : Nat) :
    Sliceable.slice (⟨128, v⟩ : Bits) ((i : Int) * 8) 8 = ⟨8, (archVecByte v i).toBitVec⟩ := by
  change (⟨8, (v >>> ((i : Int) * 8).toNat).setWidth 8⟩ : Bits) = ⟨8, (archVecByte v i).toBitVec⟩
  rw [show ((i : Int) * 8).toNat = i * 8 by omega, archVecByte_toBitVec, Nat.mul_comm]

private def setByte128 (acc : BitVec 128) (idx : Nat) (b : BitVec 8) : BitVec 128 :=
  (acc &&& ~~~((BitVec.allOnes 8).setWidth 128 <<< (idx * 8))) ||| (b.setWidth 128 <<< (idx * 8))

private def setByte32 (acc : BitVec 32) (idx : Nat) (b : BitVec 8) : BitVec 32 :=
  (acc &&& ~~~((BitVec.allOnes 8).setWidth 32 <<< (idx * 8))) ||| (b.setWidth 32 <<< (idx * 8))

private def setWord32 (acc : BitVec 128) (idx : Nat) (w : BitVec 32) : BitVec 128 :=
  (acc &&& ~~~((BitVec.allOnes 32).setWidth 128 <<< (idx * 32))) ||| (w.setWidth 128 <<< (idx * 32))

private theorem setSlice_byte128_val (acc : BitVec 128) (idx : Nat) (b : BitVec 8) :
    Isa.setSlice (⟨128, acc⟩ : Bits) ((idx : Int) * 8) 8 ⟨8, b⟩ = ⟨128, setByte128 acc idx b⟩ := by
  simp [setByte128, Isa.setSlice_mk, show ((idx : Int) * 8).toNat = idx * 8 by omega]

private theorem setSlice_byte128_getLsbD (acc : BitVec 128) (idx : Nat) (b : BitVec 8)
    (k : Nat) (hk : k < 128) :
    (setByte128 acc idx b).getLsbD k =
      if k / 8 = idx then b.getLsbD (k % 8) else acc.getLsbD k := by
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  simp only [setByte128, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hk, decide_true, Bool.true_and]
  by_cases heq : k / 8 = idx
  · have hge : ¬ (k < idx * 8) := by omega
    have hsub : k - idx * 8 = k % 8 := by omega
    simp [heq, hge, hsub, hr, show k % 8 < 128 by omega]
  · by_cases hlt : k < idx * 8
    · simp [heq, hlt]
    · have hsub8 : ¬ (k - idx * 8 < 8) := by omega
      have hge8 : 8 ≤ k - idx * 8 := by omega
      rw [BitVec.getLsbD_of_ge b (k - idx * 8) hge8]
      simp [heq, hlt, hsub8]

private theorem setSlice_byte32_val (acc : BitVec 32) (idx : Nat) (b : BitVec 8) :
    Isa.setSlice (⟨32, acc⟩ : Bits) ((idx : Int) * 8) 8 ⟨8, b⟩ = ⟨32, setByte32 acc idx b⟩ := by
  simp [setByte32, Isa.setSlice_mk, show ((idx : Int) * 8).toNat = idx * 8 by omega]

private theorem setSlice_byte32_getLsbD (acc : BitVec 32) (idx : Nat) (b : BitVec 8)
    (k : Nat) (hk : k < 32) :
    (setByte32 acc idx b).getLsbD k =
      if k / 8 = idx then b.getLsbD (k % 8) else acc.getLsbD k := by
  have hr : k % 8 < 8 := Nat.mod_lt k (by decide)
  simp only [setByte32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hk, decide_true, Bool.true_and]
  by_cases heq : k / 8 = idx
  · have hge : ¬ (k < idx * 8) := by omega
    have hsub : k - idx * 8 = k % 8 := by omega
    simp [heq, hge, hsub, hr, show k % 8 < 32 by omega]
  · by_cases hlt : k < idx * 8
    · simp [heq, hlt]
    · have hsub8 : ¬ (k - idx * 8 < 8) := by omega
      have hge8 : 8 ≤ k - idx * 8 := by omega
      rw [BitVec.getLsbD_of_ge b (k - idx * 8) hge8]
      simp [heq, hlt, hsub8]

private theorem setSlice_word32_val (acc : BitVec 128) (idx : Nat) (w : BitVec 32) :
    Isa.setSlice (⟨128, acc⟩ : Bits) ((idx : Int) * 32) 32 ⟨32, w⟩ = ⟨128, setWord32 acc idx w⟩ := by
  simp [setWord32, Isa.setSlice_mk, show ((idx : Int) * 32).toNat = idx * 32 by omega]

private theorem setSlice_word32_getLsbD (acc : BitVec 128) (idx : Nat) (w : BitVec 32)
    (k : Nat) (hk : k < 128) :
    (setWord32 acc idx w).getLsbD k =
      if k / 32 = idx then w.getLsbD (k % 32) else acc.getLsbD k := by
  have hr : k % 32 < 32 := Nat.mod_lt k (by decide)
  simp only [setWord32, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
    hk, decide_true, Bool.true_and]
  by_cases heq : k / 32 = idx
  · have hge : ¬ (k < idx * 32) := by omega
    have hsub : k - idx * 32 = k % 32 := by omega
    simp [heq, hge, hsub, hr, show k % 32 < 128 by omega]
  · by_cases hlt : k < idx * 32
    · simp [heq, hlt]
    · have hsub32 : ¬ (k - idx * 32 < 32) := by omega
      have hge32 : 32 ≤ k - idx * 32 := by omega
      rw [BitVec.getLsbD_of_ge w (k - idx * 32) hge32]
      simp [heq, hlt, hsub32]

private theorem aes_convert_state_matrix_eq (v : Vec128) :
    AES.Convert_State_Matrix ⟨128, v⟩ = ⟨128, aesTranspose v⟩ := by
  have h1 : AES.Convert_State_Matrix ⟨128, v⟩ =
      (List.range 16).foldl
        (fun acc (idx : Nat) =>
          Isa.setSlice acc ((idx : Int) * 8) 8 ⟨8, (archVecByte v (4 * (idx % 4) + (idx / 4))).toBitVec⟩)
        ⟨128, 0#128⟩ := by
    simp only [AES.Convert_State_Matrix, Id.run, pure, bind,
      show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl,
      show List.range 16 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] from rfl,
      List.forIn_cons, List.forIn_nil, List.foldl]
    have hs : ∀ (a : Nat), Sliceable.slice (⟨128, v⟩ : Bits) ((a : Int) * 8) 8 = ⟨8, (archVecByte v a).toBitVec⟩ :=
      slice_byte128_eq v
    simp only [
      show (((0 : Int) * 4 + 0) * 8) = ((0 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) * 4 + 1) * 8) = ((1 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) * 4 + 2) * 8) = ((2 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) * 4 + 3) * 8) = ((3 : Nat) : Int) * 8 from rfl,
      show (((1 : Int) * 4 + 0) * 8) = ((4 : Nat) : Int) * 8 from rfl,
      show (((1 : Int) * 4 + 1) * 8) = ((5 : Nat) : Int) * 8 from rfl,
      show (((1 : Int) * 4 + 2) * 8) = ((6 : Nat) : Int) * 8 from rfl,
      show (((1 : Int) * 4 + 3) * 8) = ((7 : Nat) : Int) * 8 from rfl,
      show (((2 : Int) * 4 + 0) * 8) = ((8 : Nat) : Int) * 8 from rfl,
      show (((2 : Int) * 4 + 1) * 8) = ((9 : Nat) : Int) * 8 from rfl,
      show (((2 : Int) * 4 + 2) * 8) = ((10 : Nat) : Int) * 8 from rfl,
      show (((2 : Int) * 4 + 3) * 8) = ((11 : Nat) : Int) * 8 from rfl,
      show (((3 : Int) * 4 + 0) * 8) = ((12 : Nat) : Int) * 8 from rfl,
      show (((3 : Int) * 4 + 1) * 8) = ((13 : Nat) : Int) * 8 from rfl,
      show (((3 : Int) * 4 + 2) * 8) = ((14 : Nat) : Int) * 8 from rfl,
      show (((3 : Int) * 4 + 3) * 8) = ((15 : Nat) : Int) * 8 from rfl,
      hs]
  rw [h1]
  exact bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun idx => (archVecByte v (4 * (idx % 4) + (idx / 4))).toBitVec)
    (aesTranspose v)
    (fun k hk => by rw [aesTranspose, archPack16Bytes_getLsbD _ k hk])

private theorem aes_shift_rows_eq (v : Vec128) (inv : Bool) (σ : St) :
    (AES.Shift_Rows ⟨128, aesTranspose v⟩ inv).run σ =
      .ok (⟨128, aesTranspose (if inv then archAesInvShiftRows v else archAesShiftRows v)⟩, σ) := by
  have hrowSlice : ∀ (i : Nat), Sliceable.slice (⟨128, aesTranspose v⟩ : Bits) ((i : Int) * 32) 32 =
      ⟨32, (aesTranspose v >>> (i * 32)).setWidth 32⟩ := fun i => by
    change (⟨32, (aesTranspose v >>> ((i : Int) * 32).toNat).setWidth 32⟩ : Bits) = _
    rw [show ((i : Int) * 32).toNat = i * 32 by omega]
  have hbyteInRow : ∀ (i j : Nat), i < 4 → j < 4 →
      Sliceable.slice (⟨32, (aesTranspose v >>> (i * 32)).setWidth 32⟩ : Bits) ((j : Int) * 8) 8 =
      ⟨8, (archVecByte v (4 * j + i)).toBitVec⟩ := fun i j hi hj => by
    change (⟨8, ((aesTranspose v >>> (i * 32)).setWidth 32 >>> ((j : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
    rw [show ((j : Int) * 8).toNat = j * 8 by omega, Bits.mk_inj, archVecByte_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        decide_eq_true (by omega : j * 8 + b < 32), Bool.true_and,
        BitVec.getLsbD_ushiftRight, aesTranspose,
        archPack16Bytes_getLsbD _ (i * 32 + (j * 8 + b)) (by omega),
        show (i * 32 + (j * 8 + b)) / 8 = 4 * i + j by omega,
        show (i * 32 + (j * 8 + b)) % 8 = b by omega,
        show 4 * ((4 * i + j) % 4) + (4 * i + j) / 4 = 4 * j + i by omega,
        archVecByte_toBitVec, BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and,
        BitVec.getLsbD_ushiftRight]
  cases inv
  · -- forward ShiftRows
    simp only [AES.Shift_Rows, Bool.false_eq_true, ite_false,
      show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl, show Isa.Zero 32 = ⟨32, 0#32⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_bind, run_pure, Outcome.bind,
      show Isa.mod ((0 : Int) + 4 - 0) 4 = .ok 0 from rfl,
      show Isa.mod ((1 : Int) + 4 - 0) 4 = .ok 1 from rfl,
      show Isa.mod ((2 : Int) + 4 - 0) 4 = .ok 2 from rfl,
      show Isa.mod ((3 : Int) + 4 - 0) 4 = .ok 3 from rfl,
      show Isa.mod ((0 : Int) + 4 - 1) 4 = .ok 3 from rfl,
      show Isa.mod ((1 : Int) + 4 - 1) 4 = .ok 0 from rfl,
      show Isa.mod ((2 : Int) + 4 - 1) 4 = .ok 1 from rfl,
      show Isa.mod ((3 : Int) + 4 - 1) 4 = .ok 2 from rfl,
      show Isa.mod ((0 : Int) + 4 - 2) 4 = .ok 2 from rfl,
      show Isa.mod ((1 : Int) + 4 - 2) 4 = .ok 3 from rfl,
      show Isa.mod ((2 : Int) + 4 - 2) 4 = .ok 0 from rfl,
      show Isa.mod ((3 : Int) + 4 - 2) 4 = .ok 1 from rfl,
      show Isa.mod ((0 : Int) + 4 - 3) 4 = .ok 1 from rfl,
      show Isa.mod ((1 : Int) + 4 - 3) 4 = .ok 2 from rfl,
      show Isa.mod ((2 : Int) + 4 - 3) 4 = .ok 3 from rfl,
      show Isa.mod ((3 : Int) + 4 - 3) 4 = .ok 0 from rfl,
      run_lift_ok]
    simp only [
      show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
      show ((3 : Int)) = ((3 : Nat) : Int) from rfl,
      hrowSlice, hbyteInRow 0 0 (by decide) (by decide), hbyteInRow 0 1 (by decide) (by decide),
      hbyteInRow 0 2 (by decide) (by decide), hbyteInRow 0 3 (by decide) (by decide),
      hbyteInRow 1 0 (by decide) (by decide), hbyteInRow 1 1 (by decide) (by decide),
      hbyteInRow 1 2 (by decide) (by decide), hbyteInRow 1 3 (by decide) (by decide),
      hbyteInRow 2 0 (by decide) (by decide), hbyteInRow 2 1 (by decide) (by decide),
      hbyteInRow 2 2 (by decide) (by decide), hbyteInRow 2 3 (by decide) (by decide),
      hbyteInRow 3 0 (by decide) (by decide), hbyteInRow 3 1 (by decide) (by decide),
      hbyteInRow 3 2 (by decide) (by decide), hbyteInRow 3 3 (by decide) (by decide),
      setSlice_byte32_val, setSlice_word32_val, Outcome.ok.injEq, Prod.mk.injEq, Bits.mk_inj, and_true]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq : k / 8 < 16 := by omega
    have h32 : k % 32 < 32 := Nat.mod_lt k (by decide)
    rw [aesTranspose, archPack16Bytes_getLsbD _ k hk, archAesShiftRows,
        archPack16Bytes_byte _ (4 * ((k / 8) % 4) + (k / 8) / 4) (by omega)]
    match hdiv : k / 8, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      have hk32 : k / 32 = (k / 8) / 4 := by omega
      have hkm8 : (k % 32) / 8 = (k / 8) % 4 := by omega
      have hkr : (k % 32) % 8 = k % 8 := by omega
      simp only [setSlice_word32_getLsbD _ _ _ k hk, hk32, hdiv]
      simp [setSlice_byte32_getLsbD _ _ _ (k % 32) h32, hkm8, hkr, hdiv]
    | _ + 16, h => exact absurd h (by omega)
  · -- inverse InvShiftRows
    simp only [AES.Shift_Rows, ite_true,
      show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl, show Isa.Zero 32 = ⟨32, 0#32⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_bind, run_pure, Outcome.bind,
      show Isa.mod ((0 : Int) + 0) 4 = .ok 0 from rfl,
      show Isa.mod ((1 : Int) + 0) 4 = .ok 1 from rfl,
      show Isa.mod ((2 : Int) + 0) 4 = .ok 2 from rfl,
      show Isa.mod ((3 : Int) + 0) 4 = .ok 3 from rfl,
      show Isa.mod ((0 : Int) + 1) 4 = .ok 1 from rfl,
      show Isa.mod ((1 : Int) + 1) 4 = .ok 2 from rfl,
      show Isa.mod ((2 : Int) + 1) 4 = .ok 3 from rfl,
      show Isa.mod ((3 : Int) + 1) 4 = .ok 0 from rfl,
      show Isa.mod ((0 : Int) + 2) 4 = .ok 2 from rfl,
      show Isa.mod ((1 : Int) + 2) 4 = .ok 3 from rfl,
      show Isa.mod ((2 : Int) + 2) 4 = .ok 0 from rfl,
      show Isa.mod ((3 : Int) + 2) 4 = .ok 1 from rfl,
      show Isa.mod ((0 : Int) + 3) 4 = .ok 3 from rfl,
      show Isa.mod ((1 : Int) + 3) 4 = .ok 0 from rfl,
      show Isa.mod ((2 : Int) + 3) 4 = .ok 1 from rfl,
      show Isa.mod ((3 : Int) + 3) 4 = .ok 2 from rfl,
      run_lift_ok]
    simp only [
      show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
      show ((3 : Int)) = ((3 : Nat) : Int) from rfl,
      hrowSlice, hbyteInRow 0 0 (by decide) (by decide), hbyteInRow 0 1 (by decide) (by decide),
      hbyteInRow 0 2 (by decide) (by decide), hbyteInRow 0 3 (by decide) (by decide),
      hbyteInRow 1 0 (by decide) (by decide), hbyteInRow 1 1 (by decide) (by decide),
      hbyteInRow 1 2 (by decide) (by decide), hbyteInRow 1 3 (by decide) (by decide),
      hbyteInRow 2 0 (by decide) (by decide), hbyteInRow 2 1 (by decide) (by decide),
      hbyteInRow 2 2 (by decide) (by decide), hbyteInRow 2 3 (by decide) (by decide),
      hbyteInRow 3 0 (by decide) (by decide), hbyteInRow 3 1 (by decide) (by decide),
      hbyteInRow 3 2 (by decide) (by decide), hbyteInRow 3 3 (by decide) (by decide),
      setSlice_byte32_val, setSlice_word32_val, Outcome.ok.injEq, Prod.mk.injEq, Bits.mk_inj, and_true]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq : k / 8 < 16 := by omega
    have h32 : k % 32 < 32 := Nat.mod_lt k (by decide)
    rw [aesTranspose, archPack16Bytes_getLsbD _ k hk, archAesInvShiftRows,
        archPack16Bytes_byte _ (4 * ((k / 8) % 4) + (k / 8) / 4) (by omega)]
    match hdiv : k / 8, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      have hk32 : k / 32 = (k / 8) / 4 := by omega
      have hkm8 : (k % 32) / 8 = (k / 8) % 4 := by omega
      have hkr : (k % 32) % 8 = k % 8 := by omega
      simp only [setSlice_word32_getLsbD _ _ _ k hk, hk32, hdiv]
      simp [setSlice_byte32_getLsbD _ _ _ (k % 32) h32, hkm8, hkr, hdiv]
    | _ + 16, h => exact absurd h (by omega)

private theorem aes_substitute_bytes_eq (v : Vec128) (inv : Bool) :
    AES.Substitute_Bytes ⟨128, aesTranspose v⟩ inv =
      ⟨128, aesTranspose (if inv then archAesInvSubBytes v else archAesSubBytes v)⟩ := by
  have h1 : AES.Substitute_Bytes ⟨128, aesTranspose v⟩ inv =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            ⟨8, ((if inv then archAesInvSbox else archAesSbox) (archVecByte (aesTranspose v) i)).toBitVec⟩)
        ⟨128, 0#128⟩ := by
    unfold AES.Substitute_Bytes
    have hstep := forIn_intRange_Id_int 16 (⟨128, 0#128⟩ : Bits) (fun i acc =>
      let idx := Isa.Unsigned (Sliceable.slice (⟨128, aesTranspose v⟩ : Bits) (i * 8) 8)
      Isa.setSlice acc (i * 8) 8 (if inv then AES.Inv_S_Box[idx.toNat]! else AES.S_Box[idx.toNat]!))
    change Id.run (forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits) _) = _
    rw [hstep]
    congr 1; funext acc i
    rw [slice_byte128_eq (aesTranspose v) i]
    simp only [Isa.Unsigned_mk, Int.toNat_natCast]
    change Isa.setSlice acc ((i : Int) * 8) 8
      (if inv then AES.Inv_S_Box[(archVecByte (aesTranspose v) i).toNat]!
       else AES.S_Box[(archVecByte (aesTranspose v) i).toNat]!) = _
    cases inv
    · simp [ixcc_matches_sdm_aes_sbox]
    · simp [ixcc_matches_sdm_aes_inv_sbox]
  rw [h1]
  exact bits_lane_fold_eq 128 8 16 (by decide) (by decide)
    (fun i => ((if inv then archAesInvSbox else archAesSbox) (archVecByte (aesTranspose v) i)).toBitVec)
    (aesTranspose (if inv then archAesInvSubBytes v else archAesSubBytes v))
    (fun k hk => by
      have hq : k / 8 < 16 := by omega
      rw [aesTranspose, archPack16Bytes_getLsbD _ k hk, aesTranspose_byte v (k / 8) hq]
      cases inv
      · simp [archAesSubBytes, archPack16Bytes_byte _ (4 * ((k / 8) % 4) + (k / 8) / 4) (by omega)]
      · simp [archAesInvSubBytes, archPack16Bytes_byte _ (4 * ((k / 8) % 4) + (k / 8) / 4) (by omega)])

private theorem aes_mix_columns_eq (v : Vec128) (inv : Bool) :
    AES.Mix_Columns ⟨128, aesTranspose v⟩ inv =
      ⟨128, aesTranspose (if inv then archAesInvMixColumns v else archAesMixColumns v)⟩ := by
  have hbyte : ∀ (r j : Nat), r < 4 → j < 4 →
      Sliceable.slice (⟨128, aesTranspose v⟩ : Bits) ((((4 * r : Nat) : Int) + (j : Int)) * 8) 8 =
      ⟨8, (archVecByte v (4 * j + r)).toBitVec⟩ := fun r j hr hj => by
    rw [show (((4 * r : Nat) : Int) + (j : Int)) * 8 = (((4 * r + j : Nat) : Int) * 8) by omega,
        slice_byte128_eq, aesTranspose_byte v (4 * r + j) (by omega),
        show 4 * ((4 * r + j) % 4) + (4 * r + j) / 4 = 4 * j + r by omega]
  have hmixColByte : ∀ (c r : Nat), c < 4 → r < 4 →
      archVecByte (archAesMixColumns v) (4 * c + r) =
      let a0 := archVecByte v (4 * c + 0)
      let a1 := archVecByte v (4 * c + 1)
      let a2 := archVecByte v (4 * c + 2)
      let a3 := archVecByte v (4 * c + 3)
      match r with
      | 0 => archXtime a0 ^^^ (archXtime a1 ^^^ a1) ^^^ a2 ^^^ a3
      | 1 => a0 ^^^ archXtime a1 ^^^ (archXtime a2 ^^^ a2) ^^^ a3
      | 2 => a0 ^^^ a1 ^^^ archXtime a2 ^^^ (archXtime a3 ^^^ a3)
      | _ => (archXtime a0 ^^^ a0) ^^^ a1 ^^^ a2 ^^^ archXtime a3 := fun c r hc hr => by
    apply UInt8.toBitVec_inj.mp
    rw [archVecByte_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight,
        archAesMixColumns, archPack4U32_getLsbD _ _ _ _ (8 * (4 * c + r) + b) (by omega),
        show (8 * (4 * c + r) + b) / 32 = c by omega,
        show (8 * (4 * c + r) + b) % 32 = 8 * r + b by omega]
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [archAesMixCol]
      rw [archPack4Bytes_getLsbD _ _ _ _ (8 * r + b) (by omega),
          show (8 * r + b) / 8 = r by omega, show (8 * r + b) % 8 = b by omega]
    | _ + 4, h => exact absurd h (by omega)
  have hinvMixColByte : ∀ (c r : Nat), c < 4 → r < 4 →
      archVecByte (archAesInvMixColumns v) (4 * c + r) =
      let a0 := archVecByte v (4 * c + 0)
      let a1 := archVecByte v (4 * c + 1)
      let a2 := archVecByte v (4 * c + 2)
      let a3 := archVecByte v (4 * c + 3)
      let m9 (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ x
      let mB (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime x ^^^ x
      let mD (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime (archXtime x) ^^^ x
      let mE (x : UInt8) := archXtime (archXtime (archXtime x)) ^^^ archXtime (archXtime x) ^^^ archXtime x
      match r with
      | 0 => mE a0 ^^^ mB a1 ^^^ mD a2 ^^^ m9 a3
      | 1 => m9 a0 ^^^ mE a1 ^^^ mB a2 ^^^ mD a3
      | 2 => mD a0 ^^^ m9 a1 ^^^ mE a2 ^^^ mB a3
      | _ => mB a0 ^^^ mD a1 ^^^ m9 a2 ^^^ mE a3 := fun c r hc hr => by
    apply UInt8.toBitVec_inj.mp
    rw [archVecByte_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_setWidth, decide_eq_true hb, Bool.true_and, BitVec.getLsbD_ushiftRight,
        archAesInvMixColumns, archPack4U32_getLsbD _ _ _ _ (8 * (4 * c + r) + b) (by omega),
        show (8 * (4 * c + r) + b) / 32 = c by omega,
        show (8 * (4 * c + r) + b) % 32 = 8 * r + b by omega]
    match c, hc with
    | 0, _ | 1, _ | 2, _ | 3, _ =>
      simp only [archAesInvMixCol]
      rw [archPack4Bytes_getLsbD _ _ _ _ (8 * r + b) (by omega),
          show (8 * r + b) / 8 = r by omega, show (8 * r + b) % 8 = b by omega]
    | _ + 4, h => exact absurd h (by omega)
  have hbyteIdx : ∀ (idx : Nat), idx < 16 →
      Sliceable.slice (⟨128, aesTranspose v⟩ : Bits) ((idx : Int) * 8) 8 =
      ⟨8, (archVecByte v (4 * (idx % 4) + idx / 4)).toBitVec⟩ := fun idx hidx => by
    rw [slice_byte128_eq, aesTranspose_byte v idx hidx]
  cases inv
  · -- forward MixColumns
    simp only [AES.Mix_Columns, Bool.false_eq_true, ite_false, Id.run, pure, bind,
      show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil]
    simp only [
      show (((0 : Int) + 0) * 8) = ((0 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 1) * 8) = ((1 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 2) * 8) = ((2 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 3) * 8) = ((3 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 0) * 8) = ((4 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 1) * 8) = ((5 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 2) * 8) = ((6 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 3) * 8) = ((7 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 0) * 8) = ((8 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 1) * 8) = ((9 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 2) * 8) = ((10 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 3) * 8) = ((11 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 0) * 8) = ((12 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 1) * 8) = ((13 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 2) * 8) = ((14 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 3) * 8) = ((15 : Nat) : Int) * 8 from rfl,
      hbyteIdx 0 (by decide), hbyteIdx 1 (by decide), hbyteIdx 2 (by decide), hbyteIdx 3 (by decide),
      hbyteIdx 4 (by decide), hbyteIdx 5 (by decide), hbyteIdx 6 (by decide), hbyteIdx 7 (by decide),
      hbyteIdx 8 (by decide), hbyteIdx 9 (by decide), hbyteIdx 10 (by decide), hbyteIdx 11 (by decide),
      hbyteIdx 12 (by decide), hbyteIdx 13 (by decide), hbyteIdx 14 (by decide), hbyteIdx 15 (by decide),
      ixcc_matches_sdm_aes_ffmul_2, ixcc_matches_sdm_aes_ffmul_3, Logic.xor_bits,
      setSlice_byte128_val, Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq : k / 8 < 16 := by omega
    rw [aesTranspose, archPack16Bytes_getLsbD _ k hk,
        hmixColByte ((k / 8) % 4) ((k / 8) / 4) (by omega) (by omega)]
    match hdiv : k / 8, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp [setSlice_byte128_getLsbD _ _ _ k hk, hdiv, UInt8.toBitVec_xor]
    | _ + 16, h => exact absurd h (by omega)
  · -- inverse InvMixColumns
    simp only [AES.Mix_Columns, ite_true, Id.run, pure, bind,
      show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil]
    simp only [
      show (((0 : Int) + 0) * 8) = ((0 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 1) * 8) = ((1 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 2) * 8) = ((2 : Nat) : Int) * 8 from rfl,
      show (((0 : Int) + 3) * 8) = ((3 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 0) * 8) = ((4 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 1) * 8) = ((5 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 2) * 8) = ((6 : Nat) : Int) * 8 from rfl,
      show (((4 : Int) + 3) * 8) = ((7 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 0) * 8) = ((8 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 1) * 8) = ((9 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 2) * 8) = ((10 : Nat) : Int) * 8 from rfl,
      show (((8 : Int) + 3) * 8) = ((11 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 0) * 8) = ((12 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 1) * 8) = ((13 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 2) * 8) = ((14 : Nat) : Int) * 8 from rfl,
      show (((12 : Int) + 3) * 8) = ((15 : Nat) : Int) * 8 from rfl,
      hbyteIdx 0 (by decide), hbyteIdx 1 (by decide), hbyteIdx 2 (by decide), hbyteIdx 3 (by decide),
      hbyteIdx 4 (by decide), hbyteIdx 5 (by decide), hbyteIdx 6 (by decide), hbyteIdx 7 (by decide),
      hbyteIdx 8 (by decide), hbyteIdx 9 (by decide), hbyteIdx 10 (by decide), hbyteIdx 11 (by decide),
      hbyteIdx 12 (by decide), hbyteIdx 13 (by decide), hbyteIdx 14 (by decide), hbyteIdx 15 (by decide),
      ixcc_matches_sdm_aes_ffmul_9, ixcc_matches_sdm_aes_ffmul_b,
      ixcc_matches_sdm_aes_ffmul_d, ixcc_matches_sdm_aes_ffmul_e, Logic.xor_bits,
      setSlice_byte128_val, Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hq : k / 8 < 16 := by omega
    rw [aesTranspose, archPack16Bytes_getLsbD _ k hk,
        hinvMixColByte ((k / 8) % 4) ((k / 8) / 4) (by omega) (by omega)]
    match hdiv : k / 8, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      simp [setSlice_byte128_getLsbD _ _ _ k hk, hdiv, UInt8.toBitVec_xor]
    | _ + 16, h => exact absurd h (by omega)

/-- `AESENC_128` (128-bit AES encrypt round) exactly matches `IxCC.X86.Spec.archAesEnc`! -/
theorem ixcc_matches_sdm_aesenc_128 (state rk : Vec128) (σ : St) :
    (AESENC_128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesEnc state rk⟩, σ) := by
  simp only [AESENC_128, run_bind, Outcome.bind, aes_convert_state_matrix_eq,
    aes_shift_rows_eq, Bool.false_eq_true, ite_false, aes_substitute_bytes_eq,
    aes_mix_columns_eq, aesTranspose_involutive, Logic.xor_bits, run_pure, archAesEnc]

/-- `IxCC` `AESENC` (`archAesEnc`) exactly matches Intel SDM XML `Instr_AESENC 128`! -/
theorem ixcc_matches_sdm_aesenc (state rk : Vec128) (σ : St) :
    (Instr_AESENC 128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesEnc state rk⟩, σ) := by
  simp only [Instr_AESENC, run_bind, Outcome.bind, show Isa.div 128 128 = .ok 1 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl,
    List.forIn_cons, List.forIn_nil, slice_128_self,
    ixcc_matches_sdm_aesenc_128, setSlice_128_self, run_pure]

/-- `IxCC` `AESENCLAST` (`archAesEncLast`) exactly matches Intel SDM XML `Instr_AESENCLAST 128`! -/
theorem ixcc_matches_sdm_aesenclast (state rk : Vec128) (σ : St) :
    (Instr_AESENCLAST 128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesEncLast state rk⟩, σ) := by
  have h128 : (AESENCLAST_128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesEncLast state rk⟩, σ) := by
    simp only [AESENCLAST_128, run_bind, Outcome.bind, aes_convert_state_matrix_eq,
      aes_shift_rows_eq, Bool.false_eq_true, ite_false, aes_substitute_bytes_eq,
      aesTranspose_involutive, Logic.xor_bits, run_pure, archAesEncLast]
  simp only [Instr_AESENCLAST, run_bind, Outcome.bind, show Isa.div 128 128 = .ok 1 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl,
    List.forIn_cons, List.forIn_nil, slice_128_self, h128, setSlice_128_self, run_pure]

/-- `IxCC` `AESDEC` (`archAesDec`) exactly matches Intel SDM XML `Instr_AESDEC 128`! -/
theorem ixcc_matches_sdm_aesdec (state rk : Vec128) (σ : St) :
    (Instr_AESDEC 128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesDec state rk⟩, σ) := by
  have h128 : (AESDEC_128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesDec state rk⟩, σ) := by
    simp only [AESDEC_128, run_bind, Outcome.bind, aes_convert_state_matrix_eq,
      aes_shift_rows_eq, ite_true, aes_substitute_bytes_eq,
      aes_mix_columns_eq, aesTranspose_involutive, Logic.xor_bits, run_pure, archAesDec]
  simp only [Instr_AESDEC, run_bind, Outcome.bind, show Isa.div 128 128 = .ok 1 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl,
    List.forIn_cons, List.forIn_nil, slice_128_self, h128, setSlice_128_self, run_pure]

/-- `IxCC` `AESDECLAST` (`archAesDecLast`) exactly matches Intel SDM XML `Instr_AESDECLAST 128`! -/
theorem ixcc_matches_sdm_aesdeclast (state rk : Vec128) (σ : St) :
    (Instr_AESDECLAST 128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesDecLast state rk⟩, σ) := by
  have h128 : (AESDECLAST_128 ⟨128, state⟩ ⟨128, rk⟩).run σ = .ok (⟨128, archAesDecLast state rk⟩, σ) := by
    simp only [AESDECLAST_128, run_bind, Outcome.bind, aes_convert_state_matrix_eq,
      aes_shift_rows_eq, ite_true, aes_substitute_bytes_eq,
      aesTranspose_involutive, Logic.xor_bits, run_pure, archAesDecLast]
  simp only [Instr_AESDECLAST, run_bind, Outcome.bind, show Isa.div 128 128 = .ok 1 from rfl,
    run_lift_ok, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (1 - 1) = [0] from rfl,
    List.forIn_cons, List.forIn_nil, slice_128_self, h128, setSlice_128_self, run_pure]

/-- `IxCC` `AESIMC` (`archAesInvMixColumns`) exactly matches Intel SDM XML `Instr_AESIMC`! -/
theorem ixcc_matches_sdm_aesimc (key : Vec128) :
    Instr_AESIMC ⟨128, key⟩ = ⟨128, archAesInvMixColumns key⟩ := by
  simp only [Instr_AESIMC, AESIMC_128, Id.run, pure, aes_convert_state_matrix_eq,
    aes_mix_columns_eq, ite_true, aesTranspose_involutive]

private theorem aes_substitute_word_eq (w : UInt32) :
    AES.Substitute_Word ⟨32, w.toBitVec⟩ = ⟨32, (archAesSubWord w).toBitVec⟩ := by
  have hb : ∀ (i : Nat), i < 4 →
      Sliceable.slice (⟨32, w.toBitVec⟩ : Bits) ((i : Int) * 8) 8 =
      ⟨8, (UInt8.ofNat (w >>> UInt32.ofNat (8 * i)).toNat).toBitVec⟩ := fun i hi => by
    change (⟨8, (w.toBitVec >>> ((i : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
    rw [show ((i : Int) * 8).toNat = i * 8 by omega, Bits.mk_inj]
    have hsh : (w >>> UInt32.ofNat (8 * i)).toBitVec = w.toBitVec >>> (8 * i) := by
      rw [UInt32.toBitVec_shiftRight]
      change w.toBitVec >>> ((UInt32.ofNat (8 * i)).toBitVec % 32#32).toNat = _
      have hmod : ((UInt32.ofNat (8 * i)).toBitVec % 32#32).toNat = 8 * i := by
        rw [BitVec.toNat_umod, show (UInt32.ofNat (8 * i)).toBitVec = BitVec.ofNat 32 (8 * i) from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i < 2 ^ 32)]
        change (8 * i) % 32 = 8 * i; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
    apply BitVec.eq_of_toNat_eq
    rw [show (UInt8.ofNat _).toBitVec = BitVec.ofNat 8 _ from rfl,
        BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        show (w >>> UInt32.ofNat (8 * i)).toNat = (w >>> UInt32.ofNat (8 * i)).toBitVec.toNat from rfl,
        hsh, Nat.mul_comm]
  have h1 : AES.Substitute_Word ⟨32, w.toBitVec⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            ⟨8, (archAesSbox (UInt8.ofNat (w >>> UInt32.ofNat (8 * i)).toNat)).toBitVec⟩)
        ⟨32, 0#32⟩ := by
    simp only [AES.Substitute_Word, Id.run, pure, bind, show Isa.Zero 32 = ⟨32, 0#32⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, List.foldl]
    simp only [
      show ((0 : Int)) = ((0 : Nat) : Int) from rfl, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((3 : Int)) = ((3 : Nat) : Int) from rfl,
      hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
      Isa.Unsigned_mk, Int.toNat_natCast]
    simp only [show ∀ u : UInt8, AES.S_Box[u.toBitVec.toNat]! = ⟨8, (archAesSbox u).toBitVec⟩ from
      fun u => ixcc_matches_sdm_aes_sbox u]
  rw [h1]
  exact bits_lane_fold_eq 32 8 4 (by decide) (by decide)
    (fun i => (archAesSbox (UInt8.ofNat (w >>> UInt32.ofNat (8 * i)).toNat)).toBitVec)
    (archAesSubWord w).toBitVec
    (fun k hk => by
      rw [archAesSubWord, archPack4Bytes_getLsbD _ _ _ _ k hk]
      have hq : k / 8 < 4 := by omega
      match hdiv : k / 8, hq with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp)

private theorem aes_rot_word_eq (w : UInt32) (σ : St) :
    (AES.Rot_Word ⟨32, w.toBitVec⟩).run σ = .ok (⟨32, (archAesRotWord w).toBitVec⟩, σ) := by
  have h1 : (AES.Rot_Word ⟨32, w.toBitVec⟩).run σ =
      .ok ((List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            ⟨8, (w.toBitVec >>> (((i + 1) % 4) * 8)).setWidth 8⟩)
        ⟨32, 0#32⟩, σ) := by
    simp only [AES.Rot_Word, show Isa.Zero 32 = ⟨32, 0#32⟩ from rfl,
      show Isa.intRange 0 3 = [0, 1, 2, 3] from rfl,
      show List.range 4 = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil,
      run_bind, run_pure, Outcome.bind,
      show Isa.mod ((0 : Int) + 1) 4 = .ok 1 from rfl,
      show Isa.mod ((1 : Int) + 1) 4 = .ok 2 from rfl,
      show Isa.mod ((2 : Int) + 1) 4 = .ok 3 from rfl,
      show Isa.mod ((3 : Int) + 1) 4 = .ok 0 from rfl,
      run_lift_ok, Sliceable.slice_mk, List.foldl]
    rfl
  rw [h1]; congr 1; congr 1
  exact bits_lane_fold_eq 32 8 4 (by decide) (by decide)
    (fun i => (w.toBitVec >>> (((i + 1) % 4) * 8)).setWidth 8)
    (archAesRotWord w).toBitVec
    (fun k hk => by
      have hshr8 : (w >>> 8).toBitVec = w.toBitVec >>> 8 := by
        rw [UInt32.toBitVec_shiftRight]; rfl
      have hshl24 : (w <<< 24).toBitVec = w.toBitVec <<< 24 := by
        rw [UInt32.toBitVec_shiftLeft]; rfl
      rw [archAesRotWord, UInt32.toBitVec_or, hshr8, hshl24,
          BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and,
          decide_eq_true (Nat.mod_lt k (by decide)), Bool.true_and, BitVec.getLsbD_ushiftRight]
      have hq : k / 8 < 4 := by omega
      match hdiv : k / 8, hq with
      | 0, _ | 1, _ | 2, _ =>
        have hlt24 : k < 24 := by omega
        simp [hlt24, hdiv, show 8 + k = (k / 8 + 1) % 4 * 8 + k % 8 by omega]
      | 3, _ =>
        have hge24 : ¬ (k < 24) := by omega
        have hge32 : 32 ≤ 8 + k := by omega
        rw [BitVec.getLsbD_of_ge w.toBitVec (8 + k) hge32]
        simp [hge24, show k - 24 = k % 8 by omega]
      | _ + 4, h => exact absurd h (by omega))

/-- `IxCC` `AESKEYGENASSIST` (`archAesKeygenAssist`) exactly matches Intel SDM XML
`Instr_AESKEYGENASSIST`! -/
theorem ixcc_matches_sdm_aeskeygenassist (src : Vec128) (imm : Word) (σ : St) :
    (Instr_AESKEYGENASSIST ⟨128, src⟩ ⟨8, archBv .w8 imm⟩).run σ =
      .ok (⟨128, archAesKeygenAssist src imm⟩, σ) := by
  have hl1 : Sliceable.slice (⟨128, src⟩ : Bits) 32 32 = ⟨32, (archVecLane32 src 1).toBitVec⟩ := by
    simp [Sliceable.slice_mk, archVecLane32_toBitVec]
  have hl3 : Sliceable.slice (⟨128, src⟩ : Bits) 96 32 = ⟨32, (archVecLane32 src 3).toBitVec⟩ := by
    simp [Sliceable.slice_mk, archVecLane32_toBitVec]
  have hrcon : Isa.Zero_Extend ⟨8, archBv .w8 imm⟩ 32 = ⟨32, (UInt32.ofNat imm.toUInt8.toNat).toBitVec⟩ := by
    change (⟨32, (archBv .w8 imm).setWidth 32⟩ : Bits) = _
    rw [Bits.mk_inj]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, show (UInt32.ofNat _).toBitVec = BitVec.ofNat 32 _ from rfl, BitVec.toNat_ofNat]
    have h8 : (archBv .w8 imm).toNat = imm.toUInt8.toNat := by
      change (imm.toBitVec.setWidth 8).toNat = imm.toUInt8.toBitVec.toNat
      rw [UInt64.toBitVec_toUInt8]
    rw [h8]
  have hset0 : ∀ (a : BitVec 128) (w : BitVec 32), Isa.setSlice (⟨128, a⟩ : Bits) 0 32 ⟨32, w⟩ =
      ⟨128, setWord32 a 0 w⟩ :=
    fun a w => setSlice_word32_val a 0 w
  have hset1 : ∀ (a : BitVec 128) (w : BitVec 32), Isa.setSlice (⟨128, a⟩ : Bits) 32 32 ⟨32, w⟩ =
      ⟨128, setWord32 a 1 w⟩ :=
    fun a w => setSlice_word32_val a 1 w
  have hset2 : ∀ (a : BitVec 128) (w : BitVec 32), Isa.setSlice (⟨128, a⟩ : Bits) 64 32 ⟨32, w⟩ =
      ⟨128, setWord32 a 2 w⟩ :=
    fun a w => setSlice_word32_val a 2 w
  have hset3 : ∀ (a : BitVec 128) (w : BitVec 32), Isa.setSlice (⟨128, a⟩ : Bits) 96 32 ⟨32, w⟩ =
      ⟨128, setWord32 a 3 w⟩ :=
    fun a w => setSlice_word32_val a 3 w
  simp only [Instr_AESKEYGENASSIST, AESKEYGENASSIST_128, run_bind, Outcome.bind,
    show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    hl1, hl3, hrcon, aes_substitute_word_eq, aes_rot_word_eq, Logic.xor_bits, run_pure,
    hset0, hset1, hset2, hset3, Outcome.ok.injEq, Prod.mk.injEq, Bits.mk_inj, and_true]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [archAesKeygenAssist, archPack4U32_getLsbD _ _ _ _ k hk]
  have hq : k / 32 < 4 := by omega
  match hdiv : k / 32, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp [setSlice_word32_getLsbD _ _ _ k hk, hdiv, UInt32.toBitVec_xor]
  | _ + 4, h => exact absurd h (by omega)

end IxCCSdm.Proofs
