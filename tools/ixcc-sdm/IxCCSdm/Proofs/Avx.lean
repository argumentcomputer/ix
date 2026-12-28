import IxCCSdm.Proofs.Simd
import IxCC.X86.Fp.Semantics

/-!
# Formal `ixcc_matches_sdm` Proofs — AVX2, AVX-512, `Avx512.Ext` NTT Ops & Bug Witnesses

Proves machine-checked equivalence between `IxCC.X86.Avx2`, `IxCC.X86.Avx2.Avx512`, and
`IxCC.X86.Avx2.Avx512.Ext` against Intel SDM XML semantics (`IxCCSdm.Spec`):

1. **AVX2 (23 theorems):** `vpxor`, `vpand`, `vpor`, `vpaddb`, `vpsubb`, `vpaddw`, `vpmullw`,
   `vpaddd`, `vpsubd`, `vpaddq`, `vpslld`, `vpsrld`, `vpsllq`, `vpsrlq`, `vpcmpeqb`,
   `vpcmpgtb`, `vpbroadcastb`, `vpbroadcastd`, `vpshufd`, `vpshufb`, `vperm2i128`,
   `vpbroadcastb_byte`, and `vzeroupper` (`Avx2State.execInstr .vzeroupper` ↔ `Instr_VZEROUPPER`).
2. **AVX-512 Core (22 theorems, unmasked `k = Isa.All_Ones 64`):** `vpxorq`, `vpandq`, `vporq`,
   `vpaddb`, `vpsubb`, `vpaddd`, `vpsubd`, `vpaddq`, `vpsubq`, `vpmullq`, `vpslld`, `vpsrld`,
   `vpsllq`, `vpsrlq`, `vprorq`, `vpbroadcastb`, `vpbroadcastd`, `vpbroadcastq`, `vpshufb`,
   `vpermb`, `vaesenc`, and `vpclmulqdq`.
3. **ALL 8 `Avx512.Ext` NTT Ops (unmasked `k = Isa.All_Ones 64`):** `vpmuludq`, `vpminuq`,
   `vpermt2q`, `vpbroadcastqGPR`, `vpunpcklqdq`, `vpunpckhqdq`, `vshufi64x2`, and `vinserti64x2`.
4. **2 Formal Spec & Closure Equivalence Theorems:**
   - `ixcc_sdm_vzeroupper_avx512_spec`: proves Intel SDM `Instr_VZEROUPPER` zeroes
     `zmm0..15[511:128]` and preserves `zmm16..31` untouched.
   - `ixcc_sdm_ldmxcsr_reserved_bits_matches_sdm`: proves for EVERY 32-bit `val : UInt32` that
     `IxCC`'s fixed `Fp.execFpInstr .ldmxcsr` (`.reservedMxcsr` `#GP(0)` on
     `(val &&& 0xFFFF0000) ≠ 0`, valid load when zero) matches Intel SDM XML `Instr_LDMXCSR`!

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

/-! ## Shared Lane Projection, Masked-Fold & Shift/Rotate Lemmas -/

private theorem div_lt_of_lt_mul' {a b c : Nat} (_hb : 0 < b) (h : a < c * b) : a / b < c := by
  by_cases hge : c ≤ a / b
  · have h1 := Nat.mul_le_mul_right b hge
    have h2 := Nat.div_add_mod a b
    rw [Nat.mul_comm] at h2
    omega
  · omega

theorem concatLanes_getLsbD (w n : Nat) (hw : 0 < w) (f : Fin n → BitVec w) (k : Nat) (hk : k < n * w) :
    (concatLanes w n f).getLsbD k =
      (f ⟨k / w, div_lt_of_lt_mul' hw hk⟩).getLsbD (k % w) := by
  have h1 := extractLsb'_concatLanes w n f ⟨k / w, div_lt_of_lt_mul' hw hk⟩
  have hbit := congrArg (fun bv => bv.getLsbD (k % w)) h1
  have hr : k % w < w := Nat.mod_lt k hw
  have hmul : w * (k / w) + k % w = k := Nat.div_add_mod k w
  simpa only [BitVec.getLsbD_extractLsb', decide_eq_true hr, Bool.true_and, hmul] using hbit

private theorem ofLanes8_getLsbD (f : Fin 32 → UInt8) (k : Nat) (hk : k < 256) :
    (ofLanes8 f).getLsbD k = (f ⟨k / 8, by omega⟩).toBitVec.getLsbD (k % 8) :=
  concatLanes_getLsbD 8 32 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes16_getLsbD (f : Fin 16 → UInt16) (k : Nat) (hk : k < 256) :
    (ofLanes16 f).getLsbD k = (f ⟨k / 16, by omega⟩).toBitVec.getLsbD (k % 16) :=
  concatLanes_getLsbD 16 16 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes32_getLsbD (f : Fin 8 → UInt32) (k : Nat) (hk : k < 256) :
    (ofLanes32 f).getLsbD k = (f ⟨k / 32, by omega⟩).toBitVec.getLsbD (k % 32) :=
  concatLanes_getLsbD 32 8 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes64_getLsbD (f : Fin 4 → UInt64) (k : Nat) (hk : k < 256) :
    (ofLanes64 f).getLsbD k = (f ⟨k / 64, by omega⟩).toBitVec.getLsbD (k % 64) :=
  concatLanes_getLsbD 64 4 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes8_512_getLsbD (f : Fin 64 → UInt8) (k : Nat) (hk : k < 512) :
    (ofLanes8_512 f).getLsbD k = (f ⟨k / 8, by omega⟩).toBitVec.getLsbD (k % 8) :=
  concatLanes_getLsbD 8 64 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes32_512_getLsbD (f : Fin 16 → UInt32) (k : Nat) (hk : k < 512) :
    (ofLanes32_512 f).getLsbD k = (f ⟨k / 32, by omega⟩).toBitVec.getLsbD (k % 32) :=
  concatLanes_getLsbD 32 16 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes64_512_getLsbD (f : Fin 8 → UInt64) (k : Nat) (hk : k < 512) :
    (ofLanes64_512 f).getLsbD k = (f ⟨k / 64, by omega⟩).toBitVec.getLsbD (k % 64) :=
  concatLanes_getLsbD 64 8 (by decide) (fun i => (f i).toBitVec) k hk

private theorem ofLanes128_512_getLsbD (f : Fin 4 → Vec128) (k : Nat) (hk : k < 512) :
    (ofLanes128_512 f).getLsbD k = (f ⟨k / 128, by omega⟩).getLsbD (k % 128) :=
  concatLanes_getLsbD 128 4 (by decide) f k hk

private theorem extractLsb'_eq_slice {n : Nat} (v : BitVec n) (w i : Nat) :
    v.extractLsb' (w * i) w = (v >>> (i * w)).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [BitVec.getLsbD_ushiftRight, hb, Nat.mul_comm]

private theorem lane8_toBitVec (v : Vec256) (i : Fin 32) :
    (lane8 v i).toBitVec = (v >>> (i.val * 8)).setWidth 8 := extractLsb'_eq_slice v 8 i.val
private theorem lane16_toBitVec (v : Vec256) (i : Fin 16) :
    (lane16 v i).toBitVec = (v >>> (i.val * 16)).setWidth 16 := extractLsb'_eq_slice v 16 i.val
private theorem lane32_toBitVec (v : Vec256) (i : Fin 8) :
    (lane32 v i).toBitVec = (v >>> (i.val * 32)).setWidth 32 := extractLsb'_eq_slice v 32 i.val
private theorem lane64_toBitVec (v : Vec256) (i : Fin 4) :
    (lane64 v i).toBitVec = (v >>> (i.val * 64)).setWidth 64 := extractLsb'_eq_slice v 64 i.val

private theorem lane8_512_toBitVec (v : Vec512) (i : Fin 64) :
    (lane8_512 v i).toBitVec = (v >>> (i.val * 8)).setWidth 8 := extractLsb'_eq_slice v 8 i.val
private theorem lane32_512_toBitVec (v : Vec512) (i : Fin 16) :
    (lane32_512 v i).toBitVec = (v >>> (i.val * 32)).setWidth 32 := extractLsb'_eq_slice v 32 i.val
private theorem lane64_512_toBitVec (v : Vec512) (i : Fin 8) :
    (lane64_512 v i).toBitVec = (v >>> (i.val * 64)).setWidth 64 := extractLsb'_eq_slice v 64 i.val
private theorem lane128_512_eq (v : Vec512) (i : Fin 4) :
    lane128_512 v i = (v >>> (i.val * 128)).setWidth 128 := extractLsb'_eq_slice v 128 i.val

private theorem foldl_range_congr {α : Type} (n : Nat) (init : α) (f g : α → Nat → α)
    (hfg : ∀ acc i, i < n → f acc i = g acc i) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  suffices ∀ (xs : List Nat) (acc : α), (∀ i ∈ xs, i < n) → xs.foldl f acc = xs.foldl g acc from
    this (List.range n) init (fun i hi => List.mem_range.mp hi)
  intro xs; induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih =>
    intro acc hxs
    simp only [List.foldl_cons, hfg acc x (hxs x (by simp))]
    exact ih _ (fun i hi => hxs i (by simp [hi]))

/-- Every bit `i < 64` of the unmasked all-ones opmask (`Isa.All_Ones 64`) equals `1#1`. -/
theorem slice_allOnes64_bit (i : Nat) (hi : i < 64) :
    IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (i : Int) 1) (Isa.bv 1 0x1) = true := by
  change decide (Sliceable.slice (⟨64, BitVec.allOnes 64⟩ : Bits) (i : Int) 1 = Isa.bv 1 0x1) = true
  rw [slice_bit, BitVec.getLsbD_allOnes, decide_eq_true hi]; rfl

private theorem shl32Lane_toBitVec (x : UInt32) (imm : UInt8) :
    (shl32Lane x imm).toBitVec = x.toBitVec <<< imm.toNat := by
  unfold shl32Lane
  by_cases h : imm.toNat < 32
  · rw [ite_eq_left h, UInt32.toBitVec_shiftLeft]
    change x.toBitVec <<< (imm.toUInt32.toBitVec % 32#32).toNat = x.toBitVec <<< imm.toNat
    have hm : (imm.toUInt32.toBitVec % 32#32).toNat = imm.toNat := by
      rw [BitVec.toNat_umod, UInt8.toBitVec_toUInt32, BitVec.toNat_setWidth,
          show imm.toBitVec.toNat = imm.toNat from rfl,
          Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 32 by omega)]
      change imm.toNat % 32 = imm.toNat; exact Nat.mod_eq_of_lt h
    rw [hm]
  · rw [ite_eq_right h]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_shiftLeft, show b < imm.toNat by omega]

private theorem shr32Lane_toBitVec (x : UInt32) (imm : UInt8) :
    (shr32Lane x imm).toBitVec = x.toBitVec >>> imm.toNat := by
  unfold shr32Lane
  by_cases h : imm.toNat < 32
  · rw [ite_eq_left h, UInt32.toBitVec_shiftRight]
    change x.toBitVec >>> (imm.toUInt32.toBitVec % 32#32).toNat = x.toBitVec >>> imm.toNat
    have hm : (imm.toUInt32.toBitVec % 32#32).toNat = imm.toNat := by
      rw [BitVec.toNat_umod, UInt8.toBitVec_toUInt32, BitVec.toNat_setWidth,
          show imm.toBitVec.toNat = imm.toNat from rfl,
          Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 32 by omega)]
      change imm.toNat % 32 = imm.toNat; exact Nat.mod_eq_of_lt h
    rw [hm]
  · rw [ite_eq_right h]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x.toBitVec (imm.toNat + b) (by omega)]; simp

private theorem shl64Lane_toBitVec (x : UInt64) (imm : UInt8) :
    (shl64Lane x imm).toBitVec = x.toBitVec <<< imm.toNat := by
  unfold shl64Lane
  by_cases h : imm.toNat < 64
  · have hm : imm.toUInt64.toNat = imm.toNat := by
      change (imm.toBitVec.setWidth 64).toNat = imm.toNat
      rw [BitVec.toNat_setWidth, show imm.toBitVec.toNat = imm.toNat from rfl,
          Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]
    rw [ite_eq_left h, u64_shiftLeft_toBitVec x imm.toUInt64 (by rw [hm]; exact h), hm]
  · rw [ite_eq_right h]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [BitVec.getLsbD_shiftLeft, show b < imm.toNat by omega]

private theorem shr64Lane_toBitVec (x : UInt64) (imm : UInt8) :
    (shr64Lane x imm).toBitVec = x.toBitVec >>> imm.toNat := by
  unfold shr64Lane
  by_cases h : imm.toNat < 64
  · have hm : imm.toUInt64.toNat = imm.toNat := by
      change (imm.toBitVec.setWidth 64).toNat = imm.toNat
      rw [BitVec.toNat_setWidth, show imm.toBitVec.toNat = imm.toNat from rfl,
          Nat.mod_eq_of_lt (show imm.toNat < 2 ^ 64 by omega)]
    rw [ite_eq_left h, u64_shiftRight_toBitVec x imm.toUInt64 (by rw [hm]; exact h), hm]
  · rw [ite_eq_right h]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_of_ge x.toBitVec (imm.toNat + b) (by omega)]; simp

private theorem ror64Lane_toBitVec (x : UInt64) (imm : UInt8) :
    (ror64Lane x imm).toBitVec =
      (x.toBitVec >>> (imm.toNat % 64)) ||| (x.toBitVec <<< (64 - imm.toNat % 64)) := by
  unfold ror64Lane
  dsimp only
  have hslt : imm.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
  generalize imm.toNat % 64 = s at hslt ⊢
  by_cases hs0 : s = 0
  · subst hs0
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb]
  · simp only [show (s == 0) = false from beq_false_of_ne hs0, Bool.false_eq_true, ↓reduceIte,
        UInt64.toBitVec_or]
    have hs1 : (UInt64.ofNat s).toNat = s := by
      change (BitVec.ofNat 64 s).toNat = s
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hs2 : (UInt64.ofNat (64 - s)).toNat = 64 - s := by
      change (BitVec.ofNat 64 (64 - s)).toNat = 64 - s
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [u64_shiftRight_toBitVec x (UInt64.ofNat s) (by omega),
        u64_shiftLeft_toBitVec x (UInt64.ofNat (64 - s)) (by omega), hs1, hs2]

/-- Public bridge connecting `IxCC.X86.Table.aesEnc` to `IxCC.X86.Spec.archAesEnc`. -/
theorem table_aesEnc_eq_archAesEnc (a b : Vec128) : Table.aesEnc a b = archAesEnc a b := by
  have hgf : ∀ x y : UInt8, archGfMul x y = Table.gfMul x y := fun x y => by
    unfold archGfMul Table.gfMul
    have h : ∀ n u v acc, archGfMul.go n u v acc = Table.gfMul.go n u v acc := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ m ih => intro u v acc; unfold archGfMul.go Table.gfMul.go; exact ih _ _ _
    exact h 8 x y 0
  have hinv : ∀ c : UInt8, archGfInv c = Table.gfInv c := fun c => by
    simp only [archGfInv, Table.gfInv, hgf]
  have hrotl : ∀ (x : UInt8) (n : UInt8), archRotl8 x n = Table.rotl8 x n := fun _ _ => rfl
  have hsbox : ∀ c : UInt8, archAesSbox c = Table.aesSbox c := fun c => by
    simp only [archAesSbox, Table.aesSbox, hinv, hrotl]
  have hpack : ∀ (f g : Nat → UInt8), (∀ i, f i = g i) → archPack16Bytes f = Table.pack16Bytes g := by
    intro f g hfg
    unfold archPack16Bytes Table.pack16Bytes
    apply congrArg (BitVec.ofNat 128)
    have h : ∀ k acc, archPack16Bytes.go f k acc = Table.pack16Bytes.go g k acc := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ n ih =>
        intro acc
        change archPack16Bytes.go f n (acc * 256 + (f n).toNat) =
          Table.pack16Bytes.go g n (acc * 256 + (g n).toNat)
        rw [hfg n]; exact ih _
    exact h 16 0
  have hsubShift : Table.aesSubBytes (Table.aesShiftRows a) = archAesSubBytes (archAesShiftRows a) := by
    have hsh : Table.aesShiftRows a = archAesShiftRows a := by
      unfold archAesShiftRows Table.aesShiftRows; exact (hpack _ _ (fun _ => rfl)).symm
    unfold archAesSubBytes Table.aesSubBytes
    rw [hsh]; exact (hpack _ _ (fun i => by rw [hsbox]; rfl)).symm
  unfold Table.aesEnc archAesEnc
  rw [hsubShift]; rfl

/-- Public bridge connecting `IxCC.X86.Table.pclmulqdqOp` to `IxCC.X86.Spec.archPclmulqdq`. -/
theorem table_pclmulqdqOp_eq_archPclmulqdq (a b : Vec128) (imm : Word) :
    Table.pclmulqdqOp a b imm = archPclmulqdq a b imm := by
  have hcl : ∀ x y : Word, Table.clmul64 x y = archClmul64 x y := fun x y => by
    unfold archClmul64 Table.clmul64
    have h : ∀ n cy sx acc, Table.clmul64.go n cy sx acc = archClmul64.go n cy sx acc := by
      intro n; induction n with
      | zero => intro _ _ _; rfl
      | succ m ih => intro cy sx acc; unfold archClmul64.go Table.clmul64.go; exact ih _ _ _
    exact h 64 y (BitVec.ofNat 128 x.toNat) 0
  simp only [Table.pclmulqdqOp, archPclmulqdq, hcl]

private theorem slice_256_byte (v : Vec256) (i : Nat) :
    Sliceable.slice (⟨256, v⟩ : Bits) ((i : Int) * 8) 8 = ⟨8, (v >>> (i * 8)).setWidth 8⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 8).toNat = i * 8 by omega]; rfl

private theorem slice_256_w16 (v : Vec256) (i : Nat) :
    Sliceable.slice (⟨256, v⟩ : Bits) ((i : Int) * 16) 16 = ⟨16, (v >>> (i * 16)).setWidth 16⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 16).toNat = i * 16 by omega]; rfl

private theorem slice_256_d32 (v : Vec256) (i : Nat) :
    Sliceable.slice (⟨256, v⟩ : Bits) ((i : Int) * 32) 32 = ⟨32, (v >>> (i * 32)).setWidth 32⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 32).toNat = i * 32 by omega]; rfl

private theorem slice_256_q64 (v : Vec256) (i : Nat) :
    Sliceable.slice (⟨256, v⟩ : Bits) ((i : Int) * 64) 64 = ⟨64, (v >>> (i * 64)).setWidth 64⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 64).toNat = i * 64 by omega]; rfl

private theorem slice_512_byte (v : Vec512) (i : Nat) :
    Sliceable.slice (⟨512, v⟩ : Bits) ((i : Int) * 8) 8 = ⟨8, (v >>> (i * 8)).setWidth 8⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 8).toNat = i * 8 by omega]; rfl

private theorem slice_512_d32 (v : Vec512) (i : Nat) :
    Sliceable.slice (⟨512, v⟩ : Bits) ((i : Int) * 32) 32 = ⟨32, (v >>> (i * 32)).setWidth 32⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 32).toNat = i * 32 by omega]; rfl

private theorem slice_512_q64 (v : Vec512) (i : Nat) :
    Sliceable.slice (⟨512, v⟩ : Bits) ((i : Int) * 64) 64 = ⟨64, (v >>> (i * 64)).setWidth 64⟩ := by
  simp only [Sliceable.slice_mk, show ((i : Int) * 64).toNat = i * 64 by omega]; rfl

private theorem forIn_intRange_M_if_int {β : Type} (n : Nat) (init : β)
    (cond : Int → Bool) (f g : Int → β → β) (σ : St) :
    (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (if cond i = true then pure (ForInStep.yield (f i acc))
                     else pure (ForInStep.yield (g i acc)) : M (ForInStep β)))).run σ =
      .ok ((List.range n).foldl (fun acc (i : Nat) => if cond (i : Int) then f (i : Int) acc else g (i : Int) acc) init, σ) := by
  have hfn : (fun i acc => (if cond i = true then pure (ForInStep.yield (f i acc))
                            else pure (ForInStep.yield (g i acc)) : M (ForInStep β))) =
             (fun i acc => (pure (ForInStep.yield (if cond i = true then f i acc else g i acc)) : M (ForInStep β))) := by
    funext i acc; split <;> rfl
  rw [hfn]
  exact forIn_intRange_M_int n init (fun i acc => if cond i = true then f i acc else g i acc) σ

private theorem forIn_intRange_M_mask {β : Type} (n : Nat) (hn : n ≤ 64) (init : β)
    (f g : Int → β → β) (σ : St) :
    (forIn (Isa.intRange 0 ((n : Int) - 1)) init
      (fun i acc => (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1) = true
                     then pure (ForInStep.yield (f i acc))
                     else pure (ForInStep.yield (g i acc)) : M (ForInStep β)))).run σ =
      .ok ((List.range n).foldl (fun acc (i : Nat) => f (i : Int) acc) init, σ) := by
  rw [forIn_intRange_M_if_int]
  rw [foldl_range_congr n init _ (fun acc (i : Nat) => f (i : Int) acc) (fun acc i hi => by
    simp only [slice_allOnes64_bit i (by omega), ↓reduceIte])]

private theorem bits_lane_fold_eq_int (W E N : Nat) (hE : 0 < E) (hN : N * E = W)
    (Ei : Int) (hEi : Ei = (E : Int))
    (f : Nat → BitVec E) (res : BitVec W)
    (hbit : ∀ k, k < W → res.getLsbD k = (f (k / E)).getLsbD (k % E)) :
    (List.range N).foldl (fun acc (i : Nat) => Isa.setSlice acc ((i : Int) * Ei) Ei ⟨E, f i⟩)
      ⟨W, 0#W⟩ = ⟨W, res⟩ := by
  subst hEi
  exact bits_lane_fold_eq W E N hE hN f res hbit

/-! ## Section 1: AVX2 (256-bit VEX) Formal Equivalence Proofs (23 Theorems) -/

theorem ixcc_matches_sdm_avx2_vpxor (a b : Vec256) :
    Instr_PXOR 256 ⟨256, a⟩ ⟨256, b⟩ = ⟨256, vec256Xor a b⟩ := by
  simp [Instr_PXOR, Id.run, pure, Logic.xor_bits, vec256Xor]

theorem ixcc_matches_sdm_avx2_vpand (a b : Vec256) :
    Instr_PAND 256 ⟨256, a⟩ ⟨256, b⟩ = ⟨256, vec256And a b⟩ := by
  simp [Instr_PAND, Id.run, pure, Logic.and_bits, vec256And]

theorem ixcc_matches_sdm_avx2_vpor (a b : Vec256) :
    Instr_POR 256 ⟨256, a⟩ ⟨256, b⟩ = ⟨256, vec256Or a b⟩ := by
  simp [Instr_POR, Id.run, pure, Logic.or_bits, vec256Or]

theorem ixcc_matches_sdm_avx2_vpaddb (a b : Vec256) (σ : St) :
    (Instr_PADD 8 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Add8 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 8) 8 +
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 8) 8)) ⟨256, 0#256⟩ =
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_byte, Bits.add_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 8 32 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8)
    (vec256Add8 a b)
    (fun k hk => by
      rw [vec256Add8, ofLanes8_getLsbD _ k hk, UInt8.toBitVec_add, lane8_toBitVec, lane8_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpsubb (a b : Vec256) (σ : St) :
    (Instr_PSUB 8 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Sub8 a b⟩, σ) := by
  simp only [Instr_PSUB, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 8) 8 -
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 8) 8)) ⟨256, 0#256⟩ =
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_byte, Bits.sub_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 8 32 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8)
    (vec256Sub8 a b)
    (fun k hk => by
      rw [vec256Sub8, ofLanes8_getLsbD _ k hk, UInt8.toBitVec_sub, lane8_toBitVec, lane8_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpaddw (a b : Vec256) (σ : St) :
    (Instr_PADD 16 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Add16 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 256 16 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 16) 16
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 16) 16 +
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 16) 16)) ⟨256, 0#256⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (16 : Nat)) (16 : Nat)
            ⟨16, (a >>> (i * 16)).setWidth 16 + (b >>> (i * 16)).setWidth 16⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_w16, Bits.add_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 16 16 (by decide) (by decide)
    (fun i => (a >>> (i * 16)).setWidth 16 + (b >>> (i * 16)).setWidth 16)
    (vec256Add16 a b)
    (fun k hk => by
      rw [vec256Add16, ofLanes16_getLsbD _ k hk, UInt16.toBitVec_add, lane16_toBitVec, lane16_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpmullw (a b : Vec256) (σ : St) :
    (Instr_PMULL 16 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256MulLo16 a b⟩, σ) := by
  simp only [Instr_PMULL, run_bind, Outcome.bind, show Isa.div 256 16 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 16 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 16) 16
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 16) 16 *
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 16) 16)) ⟨256, 0#256⟩ =
      (List.range 16).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (16 : Nat)) (16 : Nat)
            ⟨16, (a >>> (i * 16)).setWidth 16 * (b >>> (i * 16)).setWidth 16⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_w16, Bits.mul_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 16 16 (by decide) (by decide)
    (fun i => (a >>> (i * 16)).setWidth 16 * (b >>> (i * 16)).setWidth 16)
    (vec256MulLo16 a b)
    (fun k hk => by
      rw [vec256MulLo16, ofLanes16_getLsbD _ k hk, UInt16.toBitVec_mul, lane16_toBitVec, lane16_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpaddd (a b : Vec256) (σ : St) :
    (Instr_PADD 32 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Add32 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 256 32 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 8 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 32) 32 +
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 32) 32)) ⟨256, 0#256⟩ =
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_d32, Bits.add_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 32 8 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32)
    (vec256Add32 a b)
    (fun k hk => by
      rw [vec256Add32, ofLanes32_getLsbD _ k hk, UInt32.toBitVec_add, lane32_toBitVec, lane32_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpsubd (a b : Vec256) (σ : St) :
    (Instr_PSUB 32 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Sub32 a b⟩, σ) := by
  simp only [Instr_PSUB, run_bind, Outcome.bind, show Isa.div 256 32 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 8 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 32) 32 -
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 32) 32)) ⟨256, 0#256⟩ =
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_d32, Bits.sub_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 32 8 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32)
    (vec256Sub32 a b)
    (fun k hk => by
      rw [vec256Sub32, ofLanes32_getLsbD _ k hk, UInt32.toBitVec_sub, lane32_toBitVec, lane32_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpaddq (a b : Vec256) (σ : St) :
    (Instr_PADD 64 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256Add64 a b⟩, σ) := by
  simp only [Instr_PADD, run_bind, Outcome.bind, show Isa.div 256 64 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 64) 64
            (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 64) 64 +
             Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 64) 64)) ⟨256, 0#256⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
            ⟨64, (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_q64, Bits.add_mk]; rfl
  rw [hfold, bits_lane_fold_eq 256 64 4 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64)
    (vec256Add64 a b)
    (fun k hk => by
      rw [vec256Add64, ofLanes64_getLsbD _ k hk, UInt64.toBitVec_add, lane64_toBitVec, lane64_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpslld (a : Vec256) (imm : UInt8) (σ : St) :
    (Instr_PSLL 32 256 8 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ = .ok (⟨256, vec256Shl32 a imm⟩, σ) := by
  simp only [Instr_PSLL, run_bind, Outcome.bind, show Isa.div 256 32 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 8 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Isa.Shift_Left_Logical (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 32) 32)
              (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)))) ⟨256, 0#256⟩ =
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 <<< imm.toNat⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    rw [slice_256_d32]
    simp only [Isa.Unsigned_mk, Isa.Shift_Left_Logical, checked_eq, Int.toNat_natCast]; rfl
  rw [hfold, bits_lane_fold_eq 256 32 8 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 <<< imm.toNat)
    (vec256Shl32 a imm)
    (fun k hk => by
      rw [vec256Shl32, ofLanes32_getLsbD _ k hk, shl32Lane_toBitVec, lane32_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpsrld (a : Vec256) (imm : UInt8) (σ : St) :
    (Instr_PSRL 32 256 8 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ = .ok (⟨256, vec256Shr32 a imm⟩, σ) := by
  simp only [Instr_PSRL, run_bind, Outcome.bind, show Isa.div 256 32 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 8 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Isa.Shift_Right_Logical (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 32) 32)
              (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)))) ⟨256, 0#256⟩ =
      (List.range 8).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> (i * 32)).setWidth 32 >>> imm.toNat⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    rw [slice_256_d32]
    simp only [Isa.Unsigned_mk, Isa.Shift_Right_Logical, checked_eq, Int.toNat_natCast]; rfl
  rw [hfold, bits_lane_fold_eq 256 32 8 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 >>> imm.toNat)
    (vec256Shr32 a imm)
    (fun k hk => by
      rw [vec256Shr32, ofLanes32_getLsbD _ k hk, shr32Lane_toBitVec, lane32_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpsllq (a : Vec256) (imm : UInt8) (σ : St) :
    (Instr_PSLL 64 256 8 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ = .ok (⟨256, vec256Shl64 a imm⟩, σ) := by
  simp only [Instr_PSLL, run_bind, Outcome.bind, show Isa.div 256 64 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 64) 64
            (Isa.Shift_Left_Logical (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 64) 64)
              (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)))) ⟨256, 0#256⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
            ⟨64, (a >>> (i * 64)).setWidth 64 <<< imm.toNat⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    rw [slice_256_q64]
    simp only [Isa.Unsigned_mk, Isa.Shift_Left_Logical, checked_eq, Int.toNat_natCast]; rfl
  rw [hfold, bits_lane_fold_eq 256 64 4 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 <<< imm.toNat)
    (vec256Shl64 a imm)
    (fun k hk => by
      rw [vec256Shl64, ofLanes64_getLsbD _ k hk, shl64Lane_toBitVec, lane64_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpsrlq (a : Vec256) (imm : UInt8) (σ : St) :
    (Instr_PSRL 64 256 8 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ = .ok (⟨256, vec256Shr64 a imm⟩, σ) := by
  simp only [Instr_PSRL, run_bind, Outcome.bind, show Isa.div 256 64 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 64) 64
            (Isa.Shift_Right_Logical (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 64) 64)
              (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)))) ⟨256, 0#256⟩ =
      (List.range 4).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
            ⟨64, (a >>> (i * 64)).setWidth 64 >>> imm.toNat⟩) ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    rw [slice_256_q64]
    simp only [Isa.Unsigned_mk, Isa.Shift_Right_Logical, checked_eq, Int.toNat_natCast]; rfl
  rw [hfold, bits_lane_fold_eq 256 64 4 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 >>> imm.toNat)
    (vec256Shr64 a imm)
    (fun k hk => by
      rw [vec256Shr64, ofLanes64_getLsbD _ k hk, shr64Lane_toBitVec, lane64_toBitVec])]

theorem ixcc_matches_sdm_avx2_vpcmpeqb (a b : Vec256) (σ : St) :
    (Instr_PCMPEQ 8 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256CmpEq8 a b⟩, σ) := by
  simp only [Instr_PCMPEQ, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (if IsaEq.eq (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 8) 8)
                         (Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 8) 8)
             then Isa.All_Ones 8 else Isa.Zero 8)) ⟨256, 0#256⟩ =
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, if (a >>> (i * 8)).setWidth 8 == (b >>> (i * 8)).setWidth 8 then BitVec.allOnes 8 else 0#8⟩)
        ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_byte, IsaEq.eq_bits, Bits.mk_inj, Isa.All_Ones,
      show Isa.Zero 8 = ⟨8, 0#8⟩ from rfl]
    by_cases h : (a >>> (i * 8)).setWidth 8 = (b >>> (i * 8)).setWidth 8
    · simp only [decide_eq_true h, beq_iff_eq.mpr h, ↓reduceIte]; rfl
    · simp only [decide_eq_false h, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hfold, bits_lane_fold_eq 256 8 32 (by decide) (by decide)
    (fun i => if (a >>> (i * 8)).setWidth 8 == (b >>> (i * 8)).setWidth 8 then BitVec.allOnes 8 else 0#8)
    (vec256CmpEq8 a b)
    (fun k hk => by
      rw [vec256CmpEq8, ofLanes8_getLsbD _ k hk]
      have heq : (lane8 a ⟨k / 8, by omega⟩ == lane8 b ⟨k / 8, by omega⟩) =
          ((a >>> ((k / 8) * 8)).setWidth 8 == (b >>> ((k / 8) * 8)).setWidth 8) := by
        rw [← lane8_toBitVec a ⟨k / 8, by omega⟩, ← lane8_toBitVec b ⟨k / 8, by omega⟩]
        exact bool_eq_of_iff (by simp [beq_iff_eq, UInt8.toBitVec_inj])
      rw [heq]; split <;> simp)]

theorem ixcc_matches_sdm_avx2_vpcmpgtb (a b : Vec256) (σ : St) :
    (Instr_PCMPGT 8 256 ⟨256, a⟩ ⟨256, b⟩).run σ = .ok (⟨256, vec256CmpGtS8 a b⟩, σ) := by
  simp only [Instr_PCMPGT, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hfold :
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 8) 8
            (if decide (Isa.Signed (Sliceable.slice (⟨256, a⟩ : Bits) ((i : Int) * 8) 8) >
                        Isa.Signed (Sliceable.slice (⟨256, b⟩ : Bits) ((i : Int) * 8) 8))
             then Isa.All_Ones 8 else Isa.Zero 8)) ⟨256, 0#256⟩ =
      (List.range 32).foldl
        (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
            ⟨8, if ((b >>> (i * 8)).setWidth 8).slt ((a >>> (i * 8)).setWidth 8) then BitVec.allOnes 8 else 0#8⟩)
        ⟨256, 0#256⟩ := by
    apply foldl_fn_congr; intro acc i
    simp only [slice_256_byte, Isa.Signed_mk, Isa.All_Ones, show Isa.Zero 8 = ⟨8, 0#8⟩ from rfl]
    have hslt : decide (((a >>> (i * 8)).setWidth 8).toInt > ((b >>> (i * 8)).setWidth 8).toInt) =
        ((b >>> (i * 8)).setWidth 8).slt ((a >>> (i * 8)).setWidth 8) := by
      rw [BitVec.slt_eq_decide]
    rw [hslt]
    split <;> rfl
  rw [hfold, bits_lane_fold_eq 256 8 32 (by decide) (by decide)
    (fun i => if ((b >>> (i * 8)).setWidth 8).slt ((a >>> (i * 8)).setWidth 8) then BitVec.allOnes 8 else 0#8)
    (vec256CmpGtS8 a b)
    (fun k hk => by
      rw [vec256CmpGtS8, ofLanes8_getLsbD _ k hk, lane8_toBitVec, lane8_toBitVec]
      split <;> simp)]

theorem ixcc_matches_sdm_avx2_vpbroadcastb_byte (b : UInt8) (σ : St) :
    (Instr_BROADCASTS 8 256 8 ⟨8, b.toBitVec⟩).run σ = .ok (⟨256, vec256Broadcast8Byte b⟩, σ) := by
  simp only [Instr_BROADCASTS, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨8, b.toBitVec⟩ : Bits) ((0 : Int) * 8) 8 = ⟨8, b.toBitVec⟩ := by
    change (⟨8, (b.toBitVec >>> 0).setWidth 8⟩ : Bits) = _; simp
  simp only [hslice]
  rw [bits_lane_fold_eq_int 256 8 32 (by decide) (by decide) 8 rfl (fun _ => b.toBitVec)
    (vec256Broadcast8Byte b) (fun k hk => by rw [vec256Broadcast8Byte, ofLanes8_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx2_vpbroadcastb (a : Vec256) (σ : St) :
    (Instr_BROADCASTS 8 256 128 ⟨128, lo128 a⟩).run σ = .ok (⟨256, vec256Broadcast8 a⟩, σ) := by
  simp only [Instr_BROADCASTS, run_bind, Outcome.bind, show Isa.div 256 8 = .ok 32 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((32 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 32 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨128, lo128 a⟩ : Bits) ((0 : Int) * 8) 8 = ⟨8, (lane8 a 0).toBitVec⟩ := by
    change (⟨8, ((a.extractLsb' 0 128) >>> 0).setWidth 8⟩ : Bits) = _
    rw [Bits.mk_inj, lane8_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show b < 128 by omega]
  simp only [hslice]
  rw [bits_lane_fold_eq_int 256 8 32 (by decide) (by decide) 8 rfl (fun _ => (lane8 a 0).toBitVec)
    (vec256Broadcast8 a) (fun k hk => by rw [vec256Broadcast8, vec256Broadcast8Byte, ofLanes8_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx2_vpbroadcastd (a : Vec256) (σ : St) :
    (Instr_BROADCASTS 32 256 128 ⟨128, lo128 a⟩).run σ = .ok (⟨256, vec256Broadcast32 a⟩, σ) := by
  simp only [Instr_BROADCASTS, run_bind, Outcome.bind, show Isa.div 256 32 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 8 (⟨256, 0#256⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨128, lo128 a⟩ : Bits) ((0 : Int) * 32) 32 = ⟨32, (lane32 a 0).toBitVec⟩ := by
    change (⟨32, ((a.extractLsb' 0 128) >>> 0).setWidth 32⟩ : Bits) = _
    rw [Bits.mk_inj, lane32_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show b < 128 by omega]
  simp only [hslice]
  rw [bits_lane_fold_eq_int 256 32 8 (by decide) (by decide) 32 rfl (fun _ => (lane32 a 0).toBitVec)
    (vec256Broadcast32 a) (fun k hk => by rw [vec256Broadcast32, vec256Broadcast32Word, ofLanes32_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx2_vpshufd (a : Vec256) (imm : UInt8) (σ : St) :
    (Instr_SHUF_lanes 32 256 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ = .ok (⟨256, vec256Shuf32 a imm⟩, σ) := by
  have hsel : ∀ slot : Nat, slot < 4 →
      Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((slot : Int) * 2) 2) =
      ((shuf32Sel imm slot : Nat) : Int) := fun slot _ => by
    change (((imm.toBitVec >>> ((slot : Int) * 2).toNat).setWidth 2).toNat : Int) = _
    rw [show ((slot : Int) * 2).toNat = slot * 2 by omega, shuf32Sel,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show 2 ^ (slot * 2) = 4 ^ slot by rw [Nat.mul_comm, Nat.pow_mul]]
    rfl
  have hhalf : ∀ lane : Nat, lane < 2 →
      Sliceable.slice (⟨256, a⟩ : Bits) ((lane : Int) * 128) 128 = ⟨128, (a >>> (lane * 128)).setWidth 128⟩ :=
    fun lane _ => by
      change (⟨128, (a >>> ((lane : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
      rw [show ((lane : Int) * 128).toNat = lane * 128 by omega]
  have hinner : ∀ (lane : Nat), lane < 2 →
      (List.range 4).foldl (fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * 32) 32
          (Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
            ((shuf32Sel imm i : Int) * 32) 32)) ⟨128, 0#128⟩ =
      ⟨128, ((vec256Shuf32 a imm) >>> (lane * 128)).setWidth 128⟩ := fun lane hlane => by
    have hfold :
        (List.range 4).foldl (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * 32) 32
            (Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
              ((shuf32Sel imm i : Int) * 32) 32)) ⟨128, 0#128⟩ =
        (List.range 4).foldl (fun acc (i : Nat) =>
          Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
            ⟨32, (a >>> ((lane * 4 + shuf32Sel imm i) * 32)).setWidth 32⟩) ⟨128, 0#128⟩ := by
      apply foldl_fn_congr; intro acc i
      rw [slice_128_d32]
      congr 1; rw [Bits.mk_inj]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      have hlt : shuf32Sel imm i < 4 := Nat.mod_lt _ (by decide)
      simp [BitVec.getLsbD_ushiftRight, hb,
        show shuf32Sel imm i * 32 + b < 128 by omega,
        show lane * 128 + (shuf32Sel imm i * 32 + b) = (lane * 4 + shuf32Sel imm i) * 32 + b by omega]
    rw [hfold]
    exact bits_lane_fold_eq 128 32 4 (by decide) (by decide)
      (fun i => (a >>> ((lane * 4 + shuf32Sel imm i) * 32)).setWidth 32)
      (((vec256Shuf32 a imm) >>> (lane * 128)).setWidth 128)
      (fun k hk => by
        rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
            vec256Shuf32, ofLanes32_getLsbD _ (lane * 128 + k) (by omega), lane32_toBitVec]
        have hidx : (lane * 128 + k) / 32 = lane * 4 + k / 32 := by omega
        have hrem : (lane * 128 + k) % 32 = k % 32 := by omega
        have hbase : (if lane * 4 + k / 32 < 4 then 0 else 4) = lane * 4 := by
          cases lane with
          | zero => simp [show k / 32 < 4 by omega]
          | succ l =>
            have hl0 : l = 0 := by omega
            subst hl0; simp
        have hslot : (lane * 4 + k / 32) % 4 = k / 32 := by omega
        simp [hidx, hrem, hbase, hslot])
  have h1 : (Instr_SHUF_lanes 32 256 ⟨256, a⟩ ⟨8, imm.toBitVec⟩).run σ =
      .ok ((List.range 2).foldl (fun acc (lane : Nat) =>
        Isa.setSlice acc ((lane : Int) * 128) 128
          ⟨128, ((vec256Shuf32 a imm) >>> (lane * 128)).setWidth 128⟩) ⟨256, 0#256⟩, σ) := by
    simp only [Instr_SHUF_lanes, run_bind, Outcome.bind,
      show Isa.div 256 128 = .ok 2 from rfl, show Isa.div 128 32 = .ok 4 from rfl,
      show Isa.Log2 4 = 2 from rfl, run_lift_ok,
      show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
      show Isa.intRange 0 (2 - 1) = [0, 1] from rfl, show List.range 2 = [0, 1] from rfl,
      show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl,
      List.forIn_cons, List.forIn_nil, run_pure,
      show Isa.mod 0 4 = .ok 0 from rfl, show Isa.mod 1 4 = .ok 1 from rfl,
      show Isa.mod 2 4 = .ok 2 from rfl, show Isa.mod 3 4 = .ok 3 from rfl,
      show Isa.Align_Down 0 4 = 0 from rfl, show Isa.Align_Down 1 4 = 0 from rfl,
      show Isa.Align_Down 2 4 = 0 from rfl, show Isa.Align_Down 3 4 = 0 from rfl,
      show (0 : Int) * 2 = ((0 : Nat) : Int) * 2 from rfl,
      show (1 : Int) * 2 = ((1 : Nat) : Int) * 2 from rfl,
      show (2 : Int) * 2 = ((2 : Nat) : Int) * 2 from rfl,
      show (3 : Int) * 2 = ((3 : Nat) : Int) * 2 from rfl,
      hsel 0 (by decide), hsel 1 (by decide), hsel 2 (by decide), hsel 3 (by decide),
      show (0 : Int) * 128 = ((0 : Nat) : Int) * 128 from rfl,
      show (1 : Int) * 128 = ((1 : Nat) : Int) * 128 from rfl,
      hhalf 0 (by decide), hhalf 1 (by decide), Int.zero_add]
    have hL0 := hinner 0 (by decide)
    have hL1 := hinner 1 (by decide)
    simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl,
      show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl,
      show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl] at hL0 hL1
    simp only [List.foldl, show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl,
      show (0 : Int) * 128 = ((0 : Nat) : Int) * 128 from rfl,
      show (1 : Int) * 128 = ((1 : Nat) : Int) * 128 from rfl] at hL0 hL1 ⊢
    rw [hL0, hL1]
  rw [h1, bits_lane_fold_eq_int 256 128 2 (by decide) (by decide) 128 rfl
    (fun lane => ((vec256Shuf32 a imm) >>> (lane * 128)).setWidth 128)
    (vec256Shuf32 a imm)
    (fun k hk => by
      have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 128) * 128 + k % 128 = k by omega])]

theorem ixcc_matches_sdm_avx2_vpshufb (a ctrl : Vec256) (σ : St) :
    (Instr_SHUFB_lanes 8 256 ⟨256, a⟩ ⟨256, ctrl⟩).run σ = .ok (⟨256, vec256ShufB a ctrl⟩, σ) := by
  have hbyte : ∀ (lane i : Nat) (hlane : lane < 2) (hi : i < 16),
      (let s1 := (a >>> (lane * 128)).setWidth 128
       let s2 := (ctrl >>> (lane * 128)).setWidth 128
       let op2 := Sliceable.slice (⟨128, s2⟩ : Bits) ((i : Int) * 8) 8
       let mask := Sliceable.slice op2 (8 - 1) 1
       if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
       else Sliceable.slice (⟨128, s1⟩ : Bits) (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8) =
      ⟨8, ((let c := lane8 ctrl ⟨lane * 16 + i, by omega⟩
            if c.toNat ≥ 128 then (0 : UInt8)
            else lane8 a ⟨lane * 16 + c.toNat % 16, by have := Nat.mod_lt c.toNat (by decide : 0 < 16); omega⟩)).toBitVec⟩ := by
    intro lane i hlane hi
    have hc : Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) ((i : Int) * 8) 8 =
        ⟨8, (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ := by
      change (⟨8, (((ctrl >>> (lane * 128)).setWidth 128) >>> ((i : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
      rw [show ((i : Int) * 8).toNat = i * 8 by omega, Bits.mk_inj, lane8_toBitVec]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_ushiftRight, hb,
        show i * 8 + b < 128 by omega, show lane * 128 + (i * 8 + b) = (lane * 16 + i) * 8 + b by omega]
    dsimp only; rw [hc]
    have hbit7 : IsaEq.eq (Sliceable.slice (⟨8, (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) (8 - 1) 1) (Isa.bv 1 0x1) =
        decide ((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat ≥ 128) := by
      rw [show (8 : Int) - 1 = ((7 : Nat) : Int) from rfl, slice_bit]
      generalize lane8 ctrl ⟨lane * 16 + i, by omega⟩ = c; revert c; decide
    rw [hbit7]
    by_cases h128 : (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat ≥ 128
    · simp only [h128, ↓reduceIte]; rfl
    · simp only [h128, ↓reduceIte]
      have hlo4 : (Isa.Unsigned (Sliceable.slice (⟨8, (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) 0 4)).toNat =
          (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 := by
        change (((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec >>> 0).setWidth 4).toNat = _
        simp [BitVec.toNat_setWidth]
      have hlo4' : Isa.Unsigned (Sliceable.slice (⟨8, (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) 0 4) =
          (((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Nat) : Int) := by
        rw [← hlo4]; rfl
      rw [hlo4']
      change (⟨8, (((a >>> (lane * 128)).setWidth 128) >>> (((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
      rw [Bits.mk_inj, lane8_toBitVec]
      have hidx : (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      have htonat : (((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Int) * 8).toNat =
          ((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16) * 8 := by omega
      rw [htonat]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_ushiftRight, hb,
        show (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 * 8 + b < 128 by omega,
        show lane * 128 + ((lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 * 8 + b) =
             (lane * 16 + (lane8 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16) * 8 + b by omega]
  have hhalf : ∀ (lane : Nat), lane < 2 →
      (forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits)
        (fun i acc => (pure (ForInStep.yield
          (let op2 := Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) (i * 8) 8
           let mask := Sliceable.slice op2 (8 - 1) 1
           let r := if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
                    else Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
                           (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8
           Isa.setSlice acc (i * 8) 8 r)) : M (ForInStep Bits)))).run σ =
      .ok (⟨128, ((vec256ShufB a ctrl) >>> (lane * 128)).setWidth 128⟩, σ) := fun lane hlane => by
    rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
    rw [foldl_range_congr 16 (⟨128, 0#128⟩ : Bits) _
      (fun acc i => Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
        ⟨8, (if h : i < 16 then
              let c := lane8 ctrl ⟨lane * 16 + i, by omega⟩
              if c.toNat ≥ 128 then (0 : UInt8)
              else lane8 a ⟨lane * 16 + c.toNat % 16, by have := Nat.mod_lt c.toNat (by decide : 0 < 16); omega⟩
             else 0).toBitVec⟩)
      (fun acc i hi => by
        simp only [hi, dite_true]
        exact congrArg (Isa.setSlice acc ((i : Int) * 8) 8) (hbyte lane i hlane hi))]
    rw [bits_lane_fold_eq 128 8 16 (by decide) (by decide) _
      (((vec256ShufB a ctrl) >>> (lane * 128)).setWidth 128)
      (fun k hk => by
        have hi : k / 8 < 16 := by omega
        rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
            vec256ShufB, ofLanes8_getLsbD _ (lane * 128 + k) (by omega)]
        have hidx : (lane * 128 + k) / 8 = lane * 16 + k / 8 := by omega
        have hrem : (lane * 128 + k) % 8 = k % 8 := by omega
        have hbase : (if lane * 16 + k / 8 < 16 then 0 else 16) = lane * 16 := by
          cases lane with
          | zero => simp [hi]
          | succ l =>
            have hl0 : l = 0 := by omega
            subst hl0; simp
        simp [hi, hidx, hrem, hbase])]
  have hsl0 : Sliceable.slice (⟨256, a⟩ : Bits) ((0 : Int) * 128) 128 = ⟨128, (a >>> (0 * 128)).setWidth 128⟩ := rfl
  have hsl1 : Sliceable.slice (⟨256, a⟩ : Bits) ((1 : Int) * 128) 128 = ⟨128, (a >>> (1 * 128)).setWidth 128⟩ := rfl
  have hsc0 : Sliceable.slice (⟨256, ctrl⟩ : Bits) ((0 : Int) * 128) 128 = ⟨128, (ctrl >>> (0 * 128)).setWidth 128⟩ := rfl
  have hsc1 : Sliceable.slice (⟨256, ctrl⟩ : Bits) ((1 : Int) * 128) 128 = ⟨128, (ctrl >>> (1 * 128)).setWidth 128⟩ := rfl
  have hbodyEq : ∀ (s1 s2 : BitVec 128),
      (fun (i : Int) (__s : Bits) =>
        if IsaEq.eq (Sliceable.slice (Sliceable.slice (⟨128, s2⟩ : Bits) (i * 8) 8) (8 - 1) 1) (Isa.bv 1 0x1) = true
        then (pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8 (Isa.Zero 8))) : M (ForInStep Bits))
        else pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8
          (Sliceable.slice (⟨128, s1⟩ : Bits) (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨128, s2⟩ : Bits) (i * 8) 8) 0 4) * 8) 8)))) =
      (fun (i : Int) (acc : Bits) => (pure (ForInStep.yield
        (let op2 := Sliceable.slice (⟨128, s2⟩ : Bits) (i * 8) 8
         let mask := Sliceable.slice op2 (8 - 1) 1
         let r := if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
                  else Sliceable.slice (⟨128, s1⟩ : Bits) (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8
         Isa.setSlice acc (i * 8) 8 r)) : M (ForInStep Bits))) := by
    intro s1 s2; funext i acc; dsimp only; split <;> rfl
  simp only [Instr_SHUFB_lanes, run_bind, Outcome.bind,
    show Isa.div 256 128 = .ok 2 from rfl, show Isa.div 128 8 = .ok 16 from rfl,
    show Isa.Log2 16 = 4 from rfl, run_lift_ok,
    show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (2 - 1) = [0, 1] from rfl, List.forIn_cons, List.forIn_nil,
    hsl0, hsl1, hsc0, hsc1, hbodyEq,
    show ((16 : Int) - 1) = (((16 : Nat) : Int) - 1) from rfl,
    hhalf 0 (by decide), hhalf 1 (by decide), run_pure]
  have h2 := bits_lane_fold_eq_int 256 128 2 (by decide) (by decide) 128 rfl
    (fun lane => ((vec256ShufB a ctrl) >>> (lane * 128)).setWidth 128)
    (vec256ShufB a ctrl)
    (fun k hk => by
      have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 128) * 128 + k % 128 = k by omega])
  simp only [show List.range 2 = [0, 1] from rfl, List.foldl,
    show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl] at h2
  rw [h2]

theorem ixcc_matches_sdm_avx2_vperm2i128 (a b : Vec256) (imm : UInt8) (σ : St) :
    (Instr_PERM2x128 128 256 ⟨256, a⟩ ⟨256, b⟩ ⟨8, imm.toBitVec⟩).run σ =
      .ok (⟨256, vec256Perm2i128 a b imm⟩, σ) := by
  have hsel : ∀ (lane : Nat), lane < 2 →
      (let table : Bits := (⟨256, b⟩ : Bits) ++ ⟨256, a⟩
       let mask := Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((lane : Int) * 4 + 3) 1
       if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 128
       else Sliceable.slice table (Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((lane : Int) * 4) 2) * 128) 128) =
      ⟨128, perm2i128Select a b (if lane = 0 then imm.toNat % 16 else imm.toNat / 16)⟩ := by
    intro lane hlane
    have hnib : (if lane = 0 then imm.toNat % 16 else imm.toNat / 16) = (imm.toNat / (16 ^ lane)) % 16 := by
      have himm : imm.toNat < 256 := imm.toBitVec.isLt
      cases lane with
      | zero => simp
      | succ l =>
        have hl0 : l = 0 := by omega
        subst hl0
        simp [Nat.mod_eq_of_lt (show imm.toNat / 16 < 16 by omega)]
    rw [hnib]
    have hmask : IsaEq.eq (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((lane : Int) * 4 + 3) 1) (Isa.bv 1 0x1) =
        (((imm.toNat / 16 ^ lane) % 16 / 8) % 2 == 1) := by
      rw [show (lane : Int) * 4 + 3 = ((lane * 4 + 3 : Nat) : Int) by omega, slice_bit]
      cases lane with
      | zero => revert imm; decide
      | succ l =>
        have hl0 : l = 0 := by omega
        subst hl0; revert imm; decide
    have hidx : Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((lane : Int) * 4) 2) =
        ((((imm.toNat / 16 ^ lane) % 16) % 4 : Nat) : Int) := by
      cases lane with
      | zero =>
        change (((imm.toBitVec >>> 0).setWidth 2).toNat : Int) = _
        have : (imm.toNat % 16) % 4 = imm.toNat % 4 := by omega
        simp [BitVec.toNat_setWidth, this]
      | succ l =>
        have hl0 : l = 0 := by omega
        subst hl0
        change (((imm.toBitVec >>> 4).setWidth 2).toNat : Int) = _
        simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    dsimp only [perm2i128Select]
    rw [hmask]
    cases (((imm.toNat / 16 ^ lane) % 16 / 8) % 2 == 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, hidx]
      have htab : ∀ q : Nat, q < 4 →
          Sliceable.slice ((⟨256, b⟩ : Bits) ++ ⟨256, a⟩) ((q : Int) * 128) 128 =
          ⟨128, match q with | 0 => lo128 a | 1 => hi128 a | 2 => lo128 b | _ => hi128 b⟩ := by
        intro q hq
        change (⟨128, ((b ++ a) >>> ((q : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
        rw [show ((q : Int) * 128).toNat = q * 128 by omega, Bits.mk_inj]
        apply BitVec.eq_of_getLsbD_eq; intro k hk
        simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
          hk, decide_true, Bool.true_and]
        match q, hq with
        | 0, _ => simp [lo128, hk, show k < 256 by omega]
        | 1, _ => simp [hi128, hk, show 128 + k < 256 by omega]
        | 2, _ => simp [lo128, hk, show ¬ (256 + k < 256) by omega]
        | 3, _ =>
          simp [hi128, hk, show ¬ (384 + k < 256) by omega,
            show 384 + k - 256 = 128 + k by omega]
        | _ + 4, h => exact absurd h (by omega)
      exact htab _ (Nat.mod_lt _ (by decide))
    · simp only [↓reduceIte]; rfl
  simp only [Instr_PERM2x128, run_bind, Outcome.bind, show Isa.div 256 128 = .ok 2 from rfl,
    run_lift_ok, show Isa.Zero 256 = ⟨256, 0#256⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((2 : Nat) : Int) - 1)) (⟨256, 0#256⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_if_int 2 (⟨256, 0#256⟩ : Bits) _ _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_range_congr 2 (⟨256, 0#256⟩ : Bits) _
    (fun acc (lane : Nat) =>
      Isa.setSlice acc ((lane : Int) * (128 : Nat)) (128 : Nat)
        ⟨128, perm2i128Select a b (if lane = 0 then imm.toNat % 16 else imm.toNat / 16)⟩)
    (fun acc lane hlane => by
      have h := hsel lane hlane
      dsimp only at h
      rw [← h]; split <;> rfl)]
  rw [bits_lane_fold_eq 256 128 2 (by decide) (by decide)
    (fun lane => perm2i128Select a b (if lane = 0 then imm.toNat % 16 else imm.toNat / 16))
    (vec256Perm2i128 a b imm)
    (fun k hk => by
      simp only [vec256Perm2i128, ofHalves128, BitVec.getLsbD_append]
      by_cases h128 : k < 128
      · simp [h128, show k / 128 = 0 by omega, show k % 128 = k by omega]
      · simp [h128, show k / 128 = 1 by omega, show k % 128 = k - 128 by omega])]

private theorem setSlice_zeroUpper128 (v : BitVec 512) :
    Isa.setSlice (⟨512, v⟩ : Bits) 128 384 (Isa.Zero 384) = ⟨512, zeroUpper128 v⟩ := by
  simp only [Isa.setSlice_mk, show Isa.Zero 384 = ⟨384, 0#384⟩ from rfl,
    show Int.toNat 128 = 128 from rfl, Bits.mk_inj]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [zeroUpper128, ofHalves256, zeroUpper, ofHalves128, lo256, lo128,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    hk, decide_true, Bool.true_and]
  by_cases h128 : k < 128
  · simp [h128, show k < 256 by omega]
  · by_cases h256 : k < 256
    · simp [h128, h256, show k - 128 < 384 by omega, show k - 128 < 512 by omega]
    · simp [h128, h256, show k - 128 < 384 by omega, show k - 128 < 512 by omega]

/-- Helper: exact effect of `Instr_VZEROUPPER` on every ZMM register in 64-bit mode:
zeroes `[511:128]` of `zmm0..15` and leaves `zmm16..31` completely untouched! -/
theorem sdm_vzeroupper_run (σ : St) (hinv : Inv σ) :
    Instr_VZEROUPPER.run σ =
      .ok ((), { σ with zmm := fun i => if i.val < 16 then zeroUpper128 (σ.zmm i) else σ.zmm i }) := by
  have h64 := In_64Bit_Mode_run σ hinv
  have hforIn_zmm : ∀ (xs ys : List Int) (st : St),
      (forIn (xs ++ ys) PUnit.unit (fun i _ => (do
        ZMM_write i (Isa.setSlice (← ZMM i) 128 384 (Isa.Zero 384))
        pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit)))).run st =
        ((forIn xs PUnit.unit (fun i _ => (do
          ZMM_write i (Isa.setSlice (← ZMM i) 128 384 (Isa.Zero 384))
          pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit)))).run st).bind
          (fun p => (forIn ys PUnit.unit (fun i _ => (do
            ZMM_write i (Isa.setSlice (← ZMM i) 128 384 (Isa.Zero 384))
            pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit)))).run p.2) := by
    intro xs ys
    induction xs with
    | nil => intro st; rfl
    | cons x xs ihx =>
      intro st
      simp only [List.cons_append, List.forIn_cons, run_bind, Outcome.bind_assoc, run_pure, Outcome.bind]
      congr 1; funext p1; congr 1; funext p2
      exact ihx p2.2
  have hstep : ∀ (n : Nat) (hn : n ≤ 16) (s : St),
      (forIn ((List.range n).map (fun i : Nat => (i : Int))) PUnit.unit
        (fun i _ => (do
          ZMM_write i (Isa.setSlice (← ZMM i) 128 384 (Isa.Zero 384))
          pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit)))).run s =
      .ok (PUnit.unit, { s with zmm := fun j => if j.val < n then zeroUpper128 (s.zmm j) else s.zmm j }) := by
    intro n
    induction n with
    | zero =>
      intro _ s; simp only [List.range_zero, List.map_nil, List.forIn_nil, run_pure,
        Nat.not_lt_zero, ite_false]
    | succ m ih =>
      intro hm s
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
      rw [hforIn_zmm, ih (by omega) s]
      simp only [Outcome.bind, List.forIn_cons, List.forIn_nil, run_bind, ZMM, ZMM_write,
        regIndex, show (0 : Int) ≤ (m : Int) ∧ (m : Int) < 32 by omega, and_self, dite_true,
        Int.toNat_natCast, run_lift_ok, run_get, run_pure, show ¬ (m < m) by omega, ite_false,
        setSlice_zeroUpper128, Bits.as_mk, run_modify]
      congr 1; congr 1; congr 1
      funext j
      simp only [update]
      by_cases hj : j.val = m
      · have hfin : j = ⟨m, by omega⟩ := Fin.ext hj
        simp [hfin]
      · have hne : j ≠ ⟨m, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp only [hne, ite_false]
        by_cases hlt : j.val < m
        · simp [hlt, show j.val < m + 1 by omega]
        · simp [hlt, show ¬ (j.val < m + 1) by omega]
  unfold Instr_VZEROUPPER
  simp only [run_bind, h64, Outcome.bind, ↓reduceIte, show (15 : Int) = ((16 : Nat) : Int) - 1 from rfl,
    intRange_eq_range]
  rw [hstep 16 (Nat.le_refl 16) σ]
  rfl

/-- `IxCC` AVX2 `VZEROUPPER` (`Avx2State.execInstr .vzeroupper`) exactly matches Intel SDM XML
`Instr_VZEROUPPER` across ALL 16 `Ymm` registers (`ymm0..ymm15`)! -/
theorem ixcc_matches_sdm_avx2_vzeroupper (st : Avx2State) (σ : St) (hinv : Inv σ)
    (hrel : RelAvx2 st σ) :
    ∃ st' σ', Avx2State.execInstr .vzeroupper st = .ok st' ∧
      Instr_VZEROUPPER.run σ = .ok ((), σ') ∧ RelAvx2 st' σ' := by
  refine ⟨{ st with ymms := st.ymms.zeroAllUpper },
    { σ with zmm := fun i => if i.val < 16 then zeroUpper128 (σ.zmm i) else σ.zmm i },
    rfl, sdm_vzeroupper_run σ hinv, ?_⟩
  refine { gpr := hrel.gpr, flags := hrel.flags, rip := hrel.rip, mem := hrel.mem, ymm := fun y => ?_ }
  have hlt : (ymmIndex y).val < 16 := y.code_lt
  simp only [hlt, ite_true, YmmRegisters.zeroAllUpper, ← hrel.ymm y]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [zeroUpper128, ofHalves256, zeroUpper, ofHalves128, lo256, lo128,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  by_cases h128 : k < 128
  · simp [h128]
  · simp [h128]

/-! ## Section 2: AVX-512 Core (512-bit EVEX, Unmasked `k = All_Ones 64`) Proofs (22 Theorems) -/

theorem ixcc_matches_sdm_avx512_vpxorq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_VPXOR_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Xor a b⟩, σ) := by
  simp only [Instr_VPXOR_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 ^^^ (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Logic.xor_bits]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 ^^^ (b >>> (i * 64)).setWidth 64)
    (vec512Xor a b)
    (fun k hk => by
      have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
      simp [vec512Xor, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
        hr, show (k / 64) * 64 + k % 64 = k by omega])]

theorem ixcc_matches_sdm_avx512_vpandq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_VPAND_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512And a b⟩, σ) := by
  simp only [Instr_VPAND_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 &&& (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Logic.and_bits]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 &&& (b >>> (i * 64)).setWidth 64)
    (vec512And a b)
    (fun k hk => by
      have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
      simp [vec512And, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        hr, show (k / 64) * 64 + k % 64 = k by omega])]

theorem ixcc_matches_sdm_avx512_vporq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_VPOR_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Or a b⟩, σ) := by
  simp only [Instr_VPOR_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 ||| (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Logic.or_bits]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 ||| (b >>> (i * 64)).setWidth 64)
    (vec512Or a b)
    (fun k hk => by
      have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
      simp [vec512Or, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        hr, show (k / 64) * 64 + k % 64 = k by omega])]

theorem ixcc_matches_sdm_avx512_vpaddb (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PADD_m 8 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Add8 a b⟩, σ) := by
  simp only [Instr_PADD_m, run_bind, Outcome.bind, show Isa.div 512 8 = .ok 64 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((64 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 64 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 64) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
          ⟨8, (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8⟩)
      (fun acc i => by simp only [slice_512_byte, Bits.add_mk]; rfl)]
  rw [bits_lane_fold_eq 512 8 64 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 + (b >>> (i * 8)).setWidth 8)
    (vec512Add8 a b)
    (fun k hk => by
      rw [vec512Add8, ofLanes8_512_getLsbD _ k hk, UInt8.toBitVec_add, lane8_512_toBitVec, lane8_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsubb (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSUB_m 8 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Sub8 a b⟩, σ) := by
  simp only [Instr_PSUB_m, run_bind, Outcome.bind, show Isa.div 512 8 = .ok 64 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((64 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 64 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 64) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
          ⟨8, (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8⟩)
      (fun acc i => by simp only [slice_512_byte, Bits.sub_mk]; rfl)]
  rw [bits_lane_fold_eq 512 8 64 (by decide) (by decide)
    (fun i => (a >>> (i * 8)).setWidth 8 - (b >>> (i * 8)).setWidth 8)
    (vec512Sub8 a b)
    (fun k hk => by
      rw [vec512Sub8, ofLanes8_512_getLsbD _ k hk, UInt8.toBitVec_sub, lane8_512_toBitVec, lane8_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpaddd (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PADD_m 32 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Add32 a b⟩, σ) := by
  simp only [Instr_PADD_m, run_bind, Outcome.bind, show Isa.div 512 32 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 16 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 16) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
          ⟨32, (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32⟩)
      (fun acc i => by simp only [slice_512_d32, Bits.add_mk]; rfl)]
  rw [bits_lane_fold_eq 512 32 16 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 + (b >>> (i * 32)).setWidth 32)
    (vec512Add32 a b)
    (fun k hk => by
      rw [vec512Add32, ofLanes32_512_getLsbD _ k hk, UInt32.toBitVec_add, lane32_512_toBitVec, lane32_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsubd (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSUB_m 32 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Sub32 a b⟩, σ) := by
  simp only [Instr_PSUB_m, run_bind, Outcome.bind, show Isa.div 512 32 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 16 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 16) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
          ⟨32, (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32⟩)
      (fun acc i => by simp only [slice_512_d32, Bits.sub_mk]; rfl)]
  rw [bits_lane_fold_eq 512 32 16 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 - (b >>> (i * 32)).setWidth 32)
    (vec512Sub32 a b)
    (fun k hk => by
      rw [vec512Sub32, ofLanes32_512_getLsbD _ k hk, UInt32.toBitVec_sub, lane32_512_toBitVec, lane32_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpaddq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PADD_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Add64 a b⟩, σ) := by
  simp only [Instr_PADD_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Bits.add_mk]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 + (b >>> (i * 64)).setWidth 64)
    (vec512Add64 a b)
    (fun k hk => by
      rw [vec512Add64, ofLanes64_512_getLsbD _ k hk, UInt64.toBitVec_add, lane64_512_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsubq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSUB_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Sub64 a b⟩, σ) := by
  simp only [Instr_PSUB_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 - (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Bits.sub_mk]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 - (b >>> (i * 64)).setWidth 64)
    (vec512Sub64 a b)
    (fun k hk => by
      rw [vec512Sub64, ofLanes64_512_getLsbD _ k hk, UInt64.toBitVec_sub, lane64_512_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpmullq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PMULL_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512Mul64 a b⟩, σ) := by
  simp only [Instr_PMULL_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 * (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by simp only [slice_512_q64, Bits.mul_mk]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 * (b >>> (i * 64)).setWidth 64)
    (vec512Mul64 a b)
    (fun k hk => by
      rw [vec512Mul64, ofLanes64_512_getLsbD _ k hk, UInt64.toBitVec_mul, lane64_512_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpslld (old a : Vec512) (imm : UInt8) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSLL_m 32 512 8 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Shl32 a imm⟩, σ) := by
  simp only [Instr_PSLL_m, run_bind, Outcome.bind, show Isa.div 512 32 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 16 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 16) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
          ⟨32, (a >>> (i * 32)).setWidth 32 <<< imm.toNat⟩)
      (fun acc i => by
        rw [slice_512_d32]
        simp only [Isa.Unsigned_mk, Isa.Shift_Left_Logical, checked_eq, Int.toNat_natCast]; rfl)]
  rw [bits_lane_fold_eq 512 32 16 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 <<< imm.toNat)
    (vec512Shl32 a imm)
    (fun k hk => by
      rw [vec512Shl32, ofLanes32_512_getLsbD _ k hk, shl32Lane_toBitVec, lane32_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsrld (old a : Vec512) (imm : UInt8) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSRL_m 32 512 8 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Shr32 a imm⟩, σ) := by
  simp only [Instr_PSRL_m, run_bind, Outcome.bind, show Isa.div 512 32 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 16 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 16) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (32 : Nat)) (32 : Nat)
          ⟨32, (a >>> (i * 32)).setWidth 32 >>> imm.toNat⟩)
      (fun acc i => by
        rw [slice_512_d32]
        simp only [Isa.Unsigned_mk, Isa.Shift_Right_Logical, checked_eq, Int.toNat_natCast]; rfl)]
  rw [bits_lane_fold_eq 512 32 16 (by decide) (by decide)
    (fun i => (a >>> (i * 32)).setWidth 32 >>> imm.toNat)
    (vec512Shr32 a imm)
    (fun k hk => by
      rw [vec512Shr32, ofLanes32_512_getLsbD _ k hk, shr32Lane_toBitVec, lane32_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsllq (old a : Vec512) (imm : UInt8) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSLL_m 64 512 8 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Shl64 a imm⟩, σ) := by
  simp only [Instr_PSLL_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 <<< imm.toNat⟩)
      (fun acc i => by
        rw [slice_512_q64]
        simp only [Isa.Unsigned_mk, Isa.Shift_Left_Logical, checked_eq, Int.toNat_natCast]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 <<< imm.toNat)
    (vec512Shl64 a imm)
    (fun k hk => by
      rw [vec512Shl64, ofLanes64_512_getLsbD _ k hk, shl64Lane_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpsrlq (old a : Vec512) (imm : UInt8) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PSRL_m 64 512 8 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Shr64 a imm⟩, σ) := by
  simp only [Instr_PSRL_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show decide ((8 : Int) > 64) = false from rfl, Bool.false_eq_true, ite_false]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, (a >>> (i * 64)).setWidth 64 >>> imm.toNat⟩)
      (fun acc i => by
        rw [slice_512_q64]
        simp only [Isa.Unsigned_mk, Isa.Shift_Right_Logical, checked_eq, Int.toNat_natCast]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide)
    (fun i => (a >>> (i * 64)).setWidth 64 >>> imm.toNat)
    (vec512Shr64 a imm)
    (fun k hk => by
      rw [vec512Shr64, ofLanes64_512_getLsbD _ k hk, shr64Lane_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vprorq (old a : Vec512) (imm : UInt8) (σ : St) :
    (Instr_PRORQ_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨8, imm.toBitVec⟩).run σ =
      .ok (⟨512, vec512Ror64 a imm⟩, σ) := by
  have hmod : Isa.mod (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)) (64 : Int) = .ok ((imm.toNat % 64 : Nat) : Int) := by
    change Isa.mod (imm.toNat : Int) (64 : Int) = _
    have h1 : (0 : Int) ≤ (imm.toNat : Int) ∧ (0 : Int) < (64 : Int) := ⟨Int.natCast_nonneg _, by decide⟩
    simp only [Isa.mod, h1.1, h1.2, and_self, ite_true, Int.natCast_emod, show ((64 : Nat) : Int) = 64 from rfl]
  have hsub : ((64 : Int) - ((imm.toNat % 64 : Nat) : Int)).toNat = 64 - imm.toNat % 64 := by
    have := Nat.mod_lt imm.toNat (by decide : 0 < 64); omega
  have hbody : ∀ (i : Int) (acc : Bits),
      ((if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1) = true then do
          let count ← liftM (Isa.mod (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)) 64)
          pure (ForInStep.yield (Isa.setSlice acc (i * 64) 64
            (Logic.or (Isa.Shift_Right_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (i * 64) 64) count)
                      (Isa.Shift_Left_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (i * 64) 64) (64 - count)))))
        else pure (ForInStep.yield (Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (i * 64) 64)))) : M (ForInStep Bits)) =
      (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1) = true then
        pure (ForInStep.yield (Isa.setSlice acc (i * 64) 64
          (Logic.or (Isa.Shift_Right_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (i * 64) 64) ((imm.toNat % 64 : Nat) : Int))
                    (Isa.Shift_Left_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (i * 64) 64) (64 - ((imm.toNat % 64 : Nat) : Int))))))
      else pure (ForInStep.yield (Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (i * 64) 64)))) := by
    intro i acc; split
    · funext s
      change ((liftM (Isa.mod (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)) 64) >>= _ : M (ForInStep Bits)).run s) = _
      rw [run_bind, hmod, run_lift_ok]; rfl
    · rfl
  simp only [Instr_PRORQ_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  have hfun : (fun (j : Int) (__s : Bits) =>
      ((if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) j 1) (Isa.bv 1 0x1) = true then do
          let count ← liftM (Isa.mod (Isa.Unsigned (⟨8, imm.toBitVec⟩ : Bits)) 64)
          pure (ForInStep.yield (Isa.setSlice __s (j * 64) 64
            (Logic.or (Isa.Shift_Right_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (j * 64) 64) count)
                      (Isa.Shift_Left_Logical (Sliceable.slice (⟨512, a⟩ : Bits) (j * 64) 64) (64 - count)))))
        else pure (ForInStep.yield (Isa.setSlice __s (j * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (j * 64) 64)))) : M (ForInStep Bits))) = _ :=
    funext fun j => funext fun acc => hbody j acc
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [hfun, forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, ((a >>> (i * 64)).setWidth 64 >>> (imm.toNat % 64)) |||
               ((a >>> (i * 64)).setWidth 64 <<< (64 - imm.toNat % 64))⟩)
      (fun acc i => by
        rw [slice_512_q64]
        simp only [Isa.Shift_Right_Logical, Isa.Shift_Left_Logical, checked_eq,
          Logic.or_bits, Int.toNat_natCast, hsub]; rfl)]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512Ror64 a imm)
    (fun k hk => by
      rw [vec512Ror64, ofLanes64_512_getLsbD _ k hk, ror64Lane_toBitVec, lane64_512_toBitVec])]

theorem ixcc_matches_sdm_avx512_vpbroadcastb (old a : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_BROADCASTS_m 8 512 128 ⟨512, old⟩ (Isa.All_Ones 64) ⟨128, lo128Of512 a⟩ ctx mod).run σ =
      .ok (⟨512, vec512Broadcast8 a⟩, σ) := by
  simp only [Instr_BROADCASTS_m, run_bind, Outcome.bind, show Isa.div 512 8 = .ok 64 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((64 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 64 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨128, lo128Of512 a⟩ : Bits) ((0 : Int) * 8) 8 = ⟨8, (lane8_512 a 0).toBitVec⟩ := by
    change (⟨8, ((a.extractLsb' 0 128) >>> 0).setWidth 8⟩ : Bits) = _
    rw [Bits.mk_inj, lane8_512_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show b < 128 by omega]
  simp only [hslice]
  rw [bits_lane_fold_eq_int 512 8 64 (by decide) (by decide) 8 rfl (fun _ => (lane8_512 a 0).toBitVec)
    (vec512Broadcast8 a) (fun k hk => by rw [vec512Broadcast8, vec512Broadcast8Byte, ofLanes8_512_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx512_vpbroadcastd (old a : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_BROADCASTS_m 32 512 128 ⟨512, old⟩ (Isa.All_Ones 64) ⟨128, lo128Of512 a⟩ ctx mod).run σ =
      .ok (⟨512, vec512Broadcast32 a⟩, σ) := by
  simp only [Instr_BROADCASTS_m, run_bind, Outcome.bind, show Isa.div 512 32 = .ok 16 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 16 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨128, lo128Of512 a⟩ : Bits) ((0 : Int) * 32) 32 = ⟨32, (lane32_512 a 0).toBitVec⟩ := by
    change (⟨32, ((a.extractLsb' 0 128) >>> 0).setWidth 32⟩ : Bits) = _
    rw [Bits.mk_inj, lane32_512_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show b < 128 by omega]
  simp only [hslice]
  rw [bits_lane_fold_eq_int 512 32 16 (by decide) (by decide) 32 rfl (fun _ => (lane32_512 a 0).toBitVec)
    (vec512Broadcast32 a) (fun k hk => by rw [vec512Broadcast32, vec512Broadcast32Word, ofLanes32_512_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx512_vpbroadcastq (old a : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_BROADCASTS_m 64 512 128 ⟨512, old⟩ (Isa.All_Ones 64) ⟨128, lo128Of512 a⟩ ctx mod).run σ =
      .ok (⟨512, vec512Broadcast64 a⟩, σ) := by
  simp only [Instr_BROADCASTS_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨128, lo128Of512 a⟩ : Bits) ((0 : Int) * 64) 64 = ⟨64, (lane64_512 a 0).toBitVec⟩ := by
    change (⟨64, ((a.extractLsb' 0 128) >>> 0).setWidth 64⟩ : Bits) = _
    rw [Bits.mk_inj, lane64_512_toBitVec]
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [hb, show b < 128 by omega]
  simp only [hslice]
  rw [bits_lane_fold_eq_int 512 64 8 (by decide) (by decide) 64 rfl (fun _ => (lane64_512 a 0).toBitVec)
    (vec512Broadcast64 a) (fun k hk => by rw [vec512Broadcast64, vec512Broadcast64Word, ofLanes64_512_getLsbD _ k hk])]

theorem ixcc_matches_sdm_avx512_vpshufb (old a ctrl : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_SHUFB_lanes_m 8 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, ctrl⟩ ctx mod).run σ =
      .ok (⟨512, vec512ShufB a ctrl⟩, σ) := by
  have hbyte : ∀ (lane i : Nat) (hlane : lane < 4) (hi : i < 16),
      (let s1 := (a >>> (lane * 128)).setWidth 128
       let s2 := (ctrl >>> (lane * 128)).setWidth 128
       let op2 := Sliceable.slice (⟨128, s2⟩ : Bits) ((i : Int) * 8) 8
       let mask := Sliceable.slice op2 (8 - 1) 1
       if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
       else Sliceable.slice (⟨128, s1⟩ : Bits) (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8) =
      ⟨8, ((let c := lane8_512 ctrl ⟨lane * 16 + i, by omega⟩
            if c.toNat ≥ 128 then (0 : UInt8)
            else lane8_512 a ⟨lane * 16 + c.toNat % 16, by have := Nat.mod_lt c.toNat (by decide : 0 < 16); omega⟩)).toBitVec⟩ := by
    intro lane i hlane hi
    have hc : Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) ((i : Int) * 8) 8 =
        ⟨8, (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ := by
      change (⟨8, (((ctrl >>> (lane * 128)).setWidth 128) >>> ((i : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
      rw [show ((i : Int) * 8).toNat = i * 8 by omega, Bits.mk_inj, lane8_512_toBitVec]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_ushiftRight, hb,
        show i * 8 + b < 128 by omega, show lane * 128 + (i * 8 + b) = (lane * 16 + i) * 8 + b by omega]
    dsimp only; rw [hc]
    have hbit7 : IsaEq.eq (Sliceable.slice (⟨8, (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) (8 - 1) 1) (Isa.bv 1 0x1) =
        decide ((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat ≥ 128) := by
      rw [show (8 : Int) - 1 = ((7 : Nat) : Int) from rfl, slice_bit]
      generalize lane8_512 ctrl ⟨lane * 16 + i, by omega⟩ = c; revert c; decide
    rw [hbit7]
    by_cases h128 : (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat ≥ 128
    · simp only [h128, ↓reduceIte]; rfl
    · simp only [h128, ↓reduceIte]
      have hlo4 : (Isa.Unsigned (Sliceable.slice (⟨8, (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) 0 4)).toNat =
          (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 := by
        change (((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec >>> 0).setWidth 4).toNat = _
        simp [BitVec.toNat_setWidth]
      have hlo4' : Isa.Unsigned (Sliceable.slice (⟨8, (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toBitVec⟩ : Bits) 0 4) =
          (((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Nat) : Int) := by
        rw [← hlo4]; rfl
      rw [hlo4']
      change (⟨8, (((a >>> (lane * 128)).setWidth 128) >>> (((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Int) * 8).toNat).setWidth 8⟩ : Bits) = _
      rw [Bits.mk_inj, lane8_512_toBitVec]
      have hidx : (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      have htonat : (((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 : Int) * 8).toNat =
          ((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16) * 8 := by omega
      rw [htonat]
      apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [BitVec.getLsbD_ushiftRight, hb,
        show (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 * 8 + b < 128 by omega,
        show lane * 128 + ((lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16 * 8 + b) =
             (lane * 16 + (lane8_512 ctrl ⟨lane * 16 + i, by omega⟩).toNat % 16) * 8 + b by omega]
  have hlaneEq : ∀ (lane : Nat), lane < 4 →
      (forIn (Isa.intRange 0 (((16 : Nat) : Int) - 1)) (⟨128, 0#128⟩ : Bits)
        (fun i acc => (pure (ForInStep.yield
          (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (((lane : Int) * 16) + i) 1) (Isa.bv 1 0x1) then
             let op2 := Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) (i * 8) 8
             let mask := Sliceable.slice op2 (8 - 1) 1
             let r := if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
                      else Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
                             (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8
             Isa.setSlice acc (i * 8) 8 r
           else Isa.setSlice acc (i * 8) 8 (Sliceable.slice (Sliceable.slice (⟨512, old⟩ : Bits) ((lane : Int) * 128) 128) (i * 8) 8))) :
          M (ForInStep Bits)))).run σ =
      .ok (⟨128, ((vec512ShufB a ctrl) >>> (lane * 128)).setWidth 128⟩, σ) := fun lane hlane => by
    rw [forIn_intRange_M_int 16 (⟨128, 0#128⟩ : Bits) _ σ]
    rw [foldl_range_congr 16 (⟨128, 0#128⟩ : Bits) _
      (fun acc i => Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
        ⟨8, (if h : i < 16 then
              let c := lane8_512 ctrl ⟨lane * 16 + i, by omega⟩
              if c.toNat ≥ 128 then (0 : UInt8)
              else lane8_512 a ⟨lane * 16 + c.toNat % 16, by have := Nat.mod_lt c.toNat (by decide : 0 < 16); omega⟩
             else 0).toBitVec⟩)
      (fun acc i hi => by
        simp only [show ((lane : Int) * 16 + (i : Int)) = ((lane * 16 + i : Nat) : Int) by omega,
            slice_allOnes64_bit (lane * 16 + i) (by omega), ↓reduceIte, hi, dite_true]
        exact congrArg (Isa.setSlice acc ((i : Int) * 8) 8) (hbyte lane i hlane hi))]
    rw [bits_lane_fold_eq 128 8 16 (by decide) (by decide) _
      (((vec512ShufB a ctrl) >>> (lane * 128)).setWidth 128)
      (fun k hk => by
        have hi : k / 8 < 16 := by omega
        rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
            vec512ShufB, ofLanes8_512_getLsbD _ (lane * 128 + k) (by omega)]
        have hidx : (lane * 128 + k) / 8 = lane * 16 + k / 8 := by omega
        have hrem : (lane * 128 + k) % 8 = k % 8 := by omega
        have hbase : ((lane * 16 + k / 8) / 16) * 16 = lane * 16 := by omega
        simp [hi, hidx, hrem, hbase])]
  have hbodyNorm : ∀ (lane : Nat),
      (fun (i : Int) (__s : Bits) =>
        if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (((lane : Int) * 16) + i) 1) (Isa.bv 1 0x1) = true then
          if IsaEq.eq (Sliceable.slice (Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) (i * 8) 8) (8 - 1) 1) (Isa.bv 1 0x1) = true then
            (pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8 (Isa.Zero 8))) : M (ForInStep Bits))
          else
            pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8
              (Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
                (Isa.Unsigned (Sliceable.slice (Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) (i * 8) 8) 0 4) * 8) 8)))
        else
          pure (ForInStep.yield (Isa.setSlice __s (i * 8) 8
            (Sliceable.slice (Sliceable.slice (⟨512, old⟩ : Bits) ((lane : Int) * 128) 128) (i * 8) 8)))) =
      (fun i acc => (pure (ForInStep.yield
        (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) (((lane : Int) * 16) + i) 1) (Isa.bv 1 0x1) then
           let op2 := Sliceable.slice (⟨128, (ctrl >>> (lane * 128)).setWidth 128⟩ : Bits) (i * 8) 8
           let mask := Sliceable.slice op2 (8 - 1) 1
           let r := if IsaEq.eq mask (Isa.bv 1 0x1) then Isa.Zero 8
                    else Sliceable.slice (⟨128, (a >>> (lane * 128)).setWidth 128⟩ : Bits)
                           (Isa.Unsigned (Sliceable.slice op2 0 4) * 8) 8
           Isa.setSlice acc (i * 8) 8 r
         else Isa.setSlice acc (i * 8) 8 (Sliceable.slice (Sliceable.slice (⟨512, old⟩ : Bits) ((lane : Int) * 128) 128) (i * 8) 8))) :
        M (ForInStep Bits))) := by
    intro lane; funext i acc; dsimp only; split
    · split <;> rfl
    · rfl
  have hsl : ∀ (v : Vec512) (l : Nat),
      Sliceable.slice (⟨512, v⟩ : Bits) ((l : Int) * 128) 128 = ⟨128, (v >>> (l * 128)).setWidth 128⟩ :=
    fun v l => by
      change (⟨128, (v >>> ((l : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
      rw [show ((l : Int) * 128).toNat = l * 128 by omega]
  simp only [Instr_SHUFB_lanes_m, run_bind, Outcome.bind,
    show Isa.div 512 128 = .ok 4 from rfl, show Isa.div 128 8 = .ok 16 from rfl,
    show Isa.Log2 16 = 4 from rfl, run_lift_ok,
    show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil,
    show ((0 : Int) * 128) = ((0 : Nat) : Int) * 128 from rfl,
    show ((1 : Int) * 128) = ((1 : Nat) : Int) * 128 from rfl,
    show ((2 : Int) * 128) = ((2 : Nat) : Int) * 128 from rfl,
    show ((3 : Int) * 128) = ((3 : Nat) : Int) * 128 from rfl,
    show ((0 : Int) * 16) = ((0 : Nat) : Int) * 16 from rfl,
    show ((1 : Int) * 16) = ((1 : Nat) : Int) * 16 from rfl,
    show ((2 : Int) * 16) = ((2 : Nat) : Int) * 16 from rfl,
    show ((3 : Int) * 16) = ((3 : Nat) : Int) * 16 from rfl,
    hsl a 0, hsl a 1, hsl a 2, hsl a 3, hsl ctrl 0, hsl ctrl 1, hsl ctrl 2, hsl ctrl 3,
    hbodyNorm 0, hbodyNorm 1, hbodyNorm 2, hbodyNorm 3,
    show ((16 : Int) - 1) = (((16 : Nat) : Int) - 1) from rfl,
    hlaneEq 0 (by decide), hlaneEq 1 (by decide), hlaneEq 2 (by decide), hlaneEq 3 (by decide),
    run_pure]
  have h4 := bits_lane_fold_eq_int 512 128 4 (by decide) (by decide) 128 rfl
    (fun lane => ((vec512ShufB a ctrl) >>> (lane * 128)).setWidth 128)
    (vec512ShufB a ctrl)
    (fun k hk => by
      have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 128) * 128 + k % 128 = k by omega])
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl] at h4
  rw [h4]

theorem ixcc_matches_sdm_avx512_vpermb (old idx src : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PERM_reg_m 8 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, idx⟩ ⟨512, src⟩ ctx mod).run σ =
      .ok (⟨512, vec512PermB idx src⟩, σ) := by
  simp only [Instr_PERM_reg_m, run_bind, Outcome.bind, show Isa.div 512 8 = .ok 64 from rfl,
    show Isa.Log2 64 = 6 from rfl, run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((64 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 64 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 64) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (8 : Nat)) (8 : Nat)
          ⟨8, (src >>> ((((idx >>> (i * 8)).setWidth 8).toNat % 64) * 8)).setWidth 8⟩)
      (fun acc i => by
        rw [slice_512_byte]
        have hlo6 : Sliceable.slice (⟨8, (idx >>> (i * 8)).setWidth 8⟩ : Bits) ((0 : Int) * 6) 6 =
            ⟨6, ((idx >>> (i * 8)).setWidth 8).setWidth 6⟩ := by
          simp only [Sliceable.slice_mk, show ((0 : Int) * 6).toNat = 0 from rfl, BitVec.ushiftRight_zero]; rfl
        rw [hlo6, Isa.Unsigned_mk]
        have h6 : (((idx >>> (i * 8)).setWidth 8).setWidth 6).toNat = ((idx >>> (i * 8)).setWidth 8).toNat % 64 := by
          rw [BitVec.toNat_setWidth]
        rw [h6]
        exact congrArg (Isa.setSlice acc ((i : Int) * 8) 8) (slice_512_byte src (((idx >>> (i * 8)).setWidth 8).toNat % 64)))]
  rw [bits_lane_fold_eq 512 8 64 (by decide) (by decide) _ (vec512PermB idx src)
    (fun k hk => by
      rw [vec512PermB, ofLanes8_512_getLsbD _ k hk, lane8_512_toBitVec]
      have hidx : (lane8_512 idx ⟨k / 8, by omega⟩).toNat = ((idx >>> ((k / 8) * 8)).setWidth 8).toNat := by
        rw [← lane8_512_toBitVec idx ⟨k / 8, by omega⟩]; rfl
      simp [hidx])]

theorem ixcc_matches_sdm_avx512_vaesenc (state rk : Vec512) (σ : St) :
    (Instr_AESENC 512 ⟨512, state⟩ ⟨512, rk⟩).run σ = .ok (⟨512, vec512AesEnc state rk⟩, σ) := by
  have hsl : ∀ (v : Vec512) (i : Nat),
      Sliceable.slice (⟨512, v⟩ : Bits) ((i : Int) * 128) 128 = ⟨128, (v >>> (i * 128)).setWidth 128⟩ :=
    fun v i => by
      change (⟨128, (v >>> ((i : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
      rw [show ((i : Int) * 128).toNat = i * 128 by omega]
  simp only [Instr_AESENC, run_bind, Outcome.bind, show Isa.div 512 128 = .ok 4 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil,
    show ((0 : Int) * 128) = ((0 : Nat) : Int) * 128 from rfl,
    show ((1 : Int) * 128) = ((1 : Nat) : Int) * 128 from rfl,
    show ((2 : Int) * 128) = ((2 : Nat) : Int) * 128 from rfl,
    show ((3 : Int) * 128) = ((3 : Nat) : Int) * 128 from rfl,
    hsl state 0, hsl state 1, hsl state 2, hsl state 3,
    hsl rk 0, hsl rk 1, hsl rk 2, hsl rk 3,
    ixcc_matches_sdm_aesenc_128, run_pure]
  have h4 := bits_lane_fold_eq_int 512 128 4 (by decide) (by decide) 128 rfl
    (fun i => archAesEnc ((state >>> (i * 128)).setWidth 128) ((rk >>> (i * 128)).setWidth 128))
    (vec512AesEnc state rk)
    (fun k hk => by
      rw [vec512AesEnc, ofLanes128_512_getLsbD _ k hk, table_aesEnc_eq_archAesEnc,
          lane128_512_eq, lane128_512_eq])
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl] at h4
  rw [h4]

theorem ixcc_matches_sdm_avx512_vpclmulqdq (a b : Vec512) (imm : UInt8) (σ : St) :
    (Instr_PCLMULQDQ 64 512 ⟨512, a⟩ ⟨512, b⟩ ⟨8, imm.toBitVec⟩).run σ =
      .ok (⟨512, vec512Pclmulqdq a b imm⟩, σ) := by
  have hb0 : Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) 0 1) =
      if (imm &&& 0x01) == 0 then 0 else 1 := by revert imm; decide
  have hb4 : Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) 4 1) =
      if (imm &&& 0x10) == 0 then 0 else 1 := by revert imm; decide
  have hu64 : imm.toUInt64.toUInt8 = imm := by
    apply UInt8.toBitVec_inj.mp
    rw [UInt64.toBitVec_toUInt8, UInt8.toBitVec_toUInt64]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi]
  have hword : ∀ (v : Vec512) (i : Nat) (hi : i < 4) (sel : Nat) (hsel : sel < 2),
      Sliceable.slice (⟨512, v⟩ : Bits) ((((2 : Int) * (i : Int)) + (sel : Int)) * 64) 64 =
      ⟨64, (if sel = 0 then (lane128_512 v ⟨i, hi⟩).lo else (lane128_512 v ⟨i, hi⟩).hi).toBitVec⟩ := by
    intro v i hi sel hsel
    change (⟨64, (v >>> ((((2 : Int) * (i : Int)) + (sel : Int)) * 64).toNat).setWidth 64⟩ : Bits) = _
    rw [show ((((2 : Int) * (i : Int)) + (sel : Int)) * 64).toNat = (2 * i + sel) * 64 by omega, Bits.mk_inj]
    cases sel with
    | zero =>
      simp only [ite_true]
      have hlo : (lane128_512 v ⟨i, hi⟩).lo.toBitVec = (lane128_512 v ⟨i, hi⟩).setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        simp [Vec128.lo, BitVec.toNat_setWidth, show (UInt64.ofNat _).toBitVec = BitVec.ofNat 64 _ from rfl]
      rw [hlo, lane128_512_eq]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_ushiftRight, hk, show 2 * i * 64 + k = i * 128 + k by omega]
    | succ s =>
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [show ¬ (1 = 0) by decide, ite_false]
      have hhi : (lane128_512 v ⟨i, hi⟩).hi.toBitVec = ((lane128_512 v ⟨i, hi⟩) >>> 64).setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        have h64 : (2 ^ 64 : Nat) = 18446744073709551616 := by
          have h8 : 2 ^ 8 = 256 := rfl
          have h16 : 2 ^ 16 = 65536 := by rw [show 16 = 8 + 8 from rfl, Nat.pow_add, h8]
          have h32 : 2 ^ 32 = 4294967296 := by rw [show 32 = 16 + 16 from rfl, Nat.pow_add, h16]
          rw [show 64 = 32 + 32 from rfl, Nat.pow_add, h32]
        simp only [Vec128.hi, show (UInt64.ofNat _).toBitVec = BitVec.ofNat 64 _ from rfl,
          BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h64]
      rw [hhi, lane128_512_eq]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_ushiftRight, hk, show 64 + k < 128 by omega,
        show (2 * i + 1) * 64 + k = i * 128 + (64 + k) by omega]
  simp only [Instr_PCLMULQDQ, run_bind, Outcome.bind,
    show Isa.div 512 ((2 : Int) * 64) = .ok 4 from rfl, run_lift_ok,
    show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((4 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_int 4 (⟨512, 0#512⟩ : Bits) _ σ]
  simp only [Outcome.bind, run_pure, hb0, hb4, show (2 : Int) * 64 = (128 : Nat) from rfl]
  rw [foldl_range_congr 4 ⟨512, 0#512⟩ _
    (fun acc (i : Nat) => Isa.setSlice acc ((i : Int) * (128 : Nat)) (128 : Nat)
      ⟨128, if h : i < 4 then Table.pclmulqdqOp (lane128_512 a ⟨i, h⟩) (lane128_512 b ⟨i, h⟩) imm.toUInt64 else 0#128⟩)
    (fun acc i hi => by
      simp only [hi, dite_true, table_pclmulqdqOp_eq_archPclmulqdq, archPclmulqdq, hu64]
      cases ((imm &&& 0x01) == 0) <;> cases ((imm &&& 0x10) == 0) <;>
        simp only [Bool.false_eq_true, ite_true, ite_false,
          show (0 : Int) = ((0 : Nat) : Int) from rfl, show (1 : Int) = ((1 : Nat) : Int) from rfl,
          hword a i hi 0 (by decide), hword a i hi 1 (by decide),
          hword b i hi 0 (by decide), hword b i hi 1 (by decide),
          show ¬ (1 = 0) by decide, ixcc_matches_sdm_clmul64])]
  rw [bits_lane_fold_eq 512 128 4 (by decide) (by decide) _ (vec512Pclmulqdq a b imm)
    (fun k hk => by
      have hi : k / 128 < 4 := by omega
      rw [vec512Pclmulqdq, ofLanes128_512_getLsbD _ k hk, dite_eq_left hi])]

/-! ## Section 3: ALL 8 `Avx512.Ext` NTT Ops Formal Equivalence Proofs (Unmasked `k = All_Ones 64`) -/

/-- 1/8 `Avx512.Ext`: `VPMULUDQ` (`vec512MulUDQ` ↔ `Instr_PMULUw_m 32 512`). -/
theorem ixcc_matches_sdm_ext_vpmuludq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PMULUw_m 32 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512MulUDQ a b⟩, σ) := by
  simp only [Instr_PMULUw_m, run_bind, Outcome.bind,
    show Isa.div 512 ((2 : Int) * 32) = .ok 8 from rfl, run_lift_ok,
    show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure, show (2 : Int) * 32 = (64 : Nat) from rfl]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, ((a >>> (i * 64)).setWidth 32).setWidth 64 * ((b >>> (i * 64)).setWidth 32).setWidth 64⟩)
      (fun acc i => by
        have hmul : ∀ v : Vec512, Sliceable.slice (⟨512, v⟩ : Bits) (((2 : Int) * (i : Int)) * 32) 32 =
            ⟨32, (v >>> (i * 64)).setWidth 32⟩ := fun v => by
          simp only [Sliceable.slice_mk, show (((2 : Int) * (i : Int)) * 32).toNat = i * 64 by omega]; rfl
        rw [hmul a, hmul b]
        simp only [Isa.Unsigned_mk, Sliceable.slice_int, show Int.toNat 0 = 0 from rfl,
          Int.shiftRight_zero]
        apply congrArg (Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat))
        change (⟨64, BitVec.ofInt 64 _⟩ : Bits) = _
        rw [Bits.mk_inj, ← Int.natCast_mul, BitVec.ofInt_natCast]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth])]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512MulUDQ a b)
    (fun k hk => by
      have hmask : ∀ x : UInt64, (x &&& 0xFFFFFFFF).toBitVec = (x.toBitVec.setWidth 32).setWidth 64 := fun x => by
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and]
        by_cases h32 : j < 32
        · have hm : (0xFFFFFFFF#64).getLsbD j = true := by revert j; decide
          simp [h32, hm]
        · have hm : (0xFFFFFFFF#64).getLsbD j = false := by
            have : j < 64 ∧ ¬ j < 32 := ⟨hj, h32⟩; revert j; decide
          simp [h32, hm]
      have htrunc : ∀ (v : Vec512) (i : Fin 8), ((lane64_512 v i).toBitVec.setWidth 32) = (v >>> (i.val * 64)).setWidth 32 := by
        intro v i; rw [lane64_512_toBitVec]
        apply BitVec.eq_of_getLsbD_eq; intro j hj
        simp [hj]
      rw [vec512MulUDQ, ofLanes64_512_getLsbD _ k hk, UInt64.toBitVec_mul, hmask, hmask, htrunc, htrunc])]

/-- 2/8 `Avx512.Ext`: `VPMINUQ` (`vec512MinU64` ↔ `Instr_PMINU_m 64 512`). -/
theorem ixcc_matches_sdm_ext_vpminuq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PMINU_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512MinU64 a b⟩, σ) := by
  simp only [Instr_PMINU_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, if ((a >>> (i * 64)).setWidth 64).toNat ≤ ((b >>> (i * 64)).setWidth 64).toNat
               then (a >>> (i * 64)).setWidth 64 else (b >>> (i * 64)).setWidth 64⟩)
      (fun acc i => by
        rw [slice_512_q64, slice_512_q64]
        simp only [Isa.Unsigned_mk, Isa.Min, Sliceable.slice_int, show Int.toNat 0 = 0 from rfl,
          Int.shiftRight_zero]
        apply congrArg (Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat))
        change (⟨64, BitVec.ofInt 64 _⟩ : Bits) = _
        rw [Bits.mk_inj]
        by_cases hle : ((a >>> (i * 64)).setWidth 64).toNat ≤ ((b >>> (i * 64)).setWidth 64).toNat
        · have hle' : (((a >>> (i * 64)).setWidth 64).toNat : Int) ≤ (((b >>> (i * 64)).setWidth 64).toNat : Int) := by omega
          rw [Int.min_eq_left hle', ite_eq_left hle, BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((a >>> (i * 64)).setWidth 64).isLt]
        · have hle' : (((b >>> (i * 64)).setWidth 64).toNat : Int) ≤ (((a >>> (i * 64)).setWidth 64).toNat : Int) := by omega
          rw [Int.min_eq_right hle', ite_eq_right hle, BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((b >>> (i * 64)).setWidth 64).isLt])]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512MinU64 a b)
    (fun k hk => by
      rw [vec512MinU64, ofLanes64_512_getLsbD _ k hk]
      have hleIff : (lane64_512 a ⟨k / 64, by omega⟩ ≤ lane64_512 b ⟨k / 64, by omega⟩) ↔
          ((a >>> ((k / 64) * 64)).setWidth 64).toNat ≤ ((b >>> ((k / 64) * 64)).setWidth 64).toNat := by
        rw [← lane64_512_toBitVec a ⟨k / 64, by omega⟩, ← lane64_512_toBitVec b ⟨k / 64, by omega⟩]; rfl
      by_cases h : ((a >>> ((k / 64) * 64)).setWidth 64).toNat ≤ ((b >>> ((k / 64) * 64)).setWidth 64).toNat
      · simp only [hleIff.mpr h, h, ↓reduceIte, lane64_512_toBitVec]
      · simp only [show ¬ (lane64_512 a ⟨k / 64, by omega⟩ ≤ lane64_512 b ⟨k / 64, by omega⟩) from fun hc => h (hleIff.mp hc),
          h, ↓reduceIte, lane64_512_toBitVec])]

/-- 3/8 `Avx512.Ext`: `VPERMT2Q` (`vec512PermT2Q` ↔ `Instr_PERMT2_m 64 512`). -/
theorem ixcc_matches_sdm_ext_vpermt2q (t1 idx t2 : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_PERMT2_m 64 512 ⟨512, t1⟩ (Isa.All_Ones 64) ⟨512, idx⟩ ⟨512, t2⟩ ctx mod).run σ =
      .ok (⟨512, vec512PermT2Q t1 idx t2⟩, σ) := by
  simp only [Instr_PERMT2_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    show Isa.Log2 8 = 3 from rfl, show (3 : Int) + 1 = 4 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  rw [foldl_fn_congr (List.range 8) ⟨512, 0#512⟩ (g := fun acc (i : Nat) =>
        Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, let sel := ((idx >>> (i * 64)).setWidth 64).toNat % 16
               if sel < 8 then (t1 >>> (sel * 64)).setWidth 64 else (t2 >>> ((sel - 8) * 64)).setWidth 64⟩)
      (fun acc i => by
        rw [slice_512_q64]
        have hlo4 : Sliceable.slice (⟨64, (idx >>> (i * 64)).setWidth 64⟩ : Bits) 0 4 =
            ⟨4, ((idx >>> (i * 64)).setWidth 64).setWidth 4⟩ := by
          simp only [Sliceable.slice_mk, show Int.toNat 0 = 0 from rfl, BitVec.ushiftRight_zero]; rfl
        rw [hlo4, Isa.Unsigned_mk]
        apply congrArg (Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat))
        have hsel : (((idx >>> (i * 64)).setWidth 64).setWidth 4).toNat =
            ((idx >>> (i * 64)).setWidth 64).toNat % 16 := by rw [BitVec.toNat_setWidth]
        change (⟨64, ((t2 ++ t1) >>> ((((idx >>> (i * 64)).setWidth 64).setWidth 4).toNat * (64 : Int)).toNat).setWidth 64⟩ : Bits) = _
        have htonat : ((((idx >>> (i * 64)).setWidth 64).setWidth 4).toNat * (64 : Int)).toNat =
            (((idx >>> (i * 64)).setWidth 64).toNat % 16) * 64 := by rw [hsel]; omega
        rw [htonat, Bits.mk_inj]
        dsimp only
        have hselLt : ((idx >>> (i * 64)).setWidth 64).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        generalize ((idx >>> (i * 64)).setWidth 64).toNat % 16 = sel at hselLt ⊢
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
        by_cases h8 : sel < 8
        · simp [h8, hb, show sel * 64 + b < 512 by omega]
        · simp [h8, hb, show ¬ (sel * 64 + b < 512) by omega, show sel * 64 + b - 512 = (sel - 8) * 64 + b by omega])]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512PermT2Q t1 idx t2)
    (fun k hk => by
      rw [vec512PermT2Q, ofLanes64_512_getLsbD _ k hk]
      dsimp only
      have hidx : (lane64_512 idx ⟨k / 64, by omega⟩).toNat = ((idx >>> ((k / 64) * 64)).setWidth 64).toNat := by
        rw [← lane64_512_toBitVec idx ⟨k / 64, by omega⟩]; rfl
      by_cases h8 : (lane64_512 idx ⟨k / 64, by omega⟩).toNat % 16 < 8
      · have h8' : ((idx >>> ((k / 64) * 64)).setWidth 64).toNat % 16 < 8 := by rw [← hidx]; exact h8
        rw [dite_eq_left h8, lane64_512_toBitVec]; dsimp only
        rw [hidx, ite_eq_left h8']
      · have h8' : ¬ (((idx >>> ((k / 64) * 64)).setWidth 64).toNat % 16 < 8) := by rw [← hidx]; exact h8
        rw [dite_eq_right h8, lane64_512_toBitVec]; dsimp only
        rw [hidx, ite_eq_right h8'])]

/-- 4/8 `Avx512.Ext`: `VPBROADCASTQ zmm, r64` (`vec512Broadcast64Word` ↔ `Instr_BROADCASTS_m 64 512 64`). -/
theorem ixcc_matches_sdm_ext_vpbroadcastqGPR (old : Vec512) (w : Word) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_BROADCASTS_m 64 512 64 ⟨512, old⟩ (Isa.All_Ones 64) ⟨64, w.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Broadcast64Word w⟩, σ) := by
  simp only [Instr_BROADCASTS_m, run_bind, Outcome.bind, show Isa.div 512 64 = .ok 8 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl]
  change ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [forIn_intRange_M_mask 8 (by decide) (⟨512, 0#512⟩ : Bits) _ _ σ]
  simp only [Outcome.bind, run_pure]
  have hslice : Sliceable.slice (⟨64, w.toBitVec⟩ : Bits) ((0 : Int) * 64) 64 = ⟨64, w.toBitVec⟩ := by
    change (⟨64, (w.toBitVec >>> 0).setWidth 64⟩ : Bits) = _; simp
  simp only [hslice]
  rw [bits_lane_fold_eq_int 512 64 8 (by decide) (by decide) 64 rfl (fun _ => w.toBitVec)
    (vec512Broadcast64Word w) (fun k hk => by rw [vec512Broadcast64Word, ofLanes64_512_getLsbD _ k hk])]

/-- 5/8 `Avx512.Ext`: `VPUNPCKLQDQ` (`vec512UnpckLo64` ↔ `Instr_UNPCKL_lanes_m 64 512`). -/
theorem ixcc_matches_sdm_ext_vpunpcklqdq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_UNPCKL_lanes_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512UnpckLo64 a b⟩, σ) := by
  have hsl : ∀ (v : Vec512) (l : Nat),
      Sliceable.slice (⟨512, v⟩ : Bits) ((l : Int) * 128) 128 = ⟨128, (v >>> (l * 128)).setWidth 128⟩ :=
    fun v l => by
      change (⟨128, (v >>> ((l : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
      rw [show ((l : Int) * 128).toNat = l * 128 by omega]
  have hlane : ∀ (l : Nat), l < 4 →
      Isa.setSlice (Isa.setSlice (⟨128, 0#128⟩ : Bits) 0 64 (Sliceable.slice (⟨128, (a >>> (l * 128)).setWidth 128⟩ : Bits) 0 64))
        64 64 (Sliceable.slice (⟨128, (b >>> (l * 128)).setWidth 128⟩ : Bits) 0 64) =
      ⟨128, ((vec512UnpckLo64 a b) >>> (l * 128)).setWidth 128⟩ := fun l hl => by
    have h2 := bits_lane_fold_eq_int 128 64 2 (by decide) (by decide) 64 rfl
      (fun i => if i = 0 then (a >>> (l * 128)).setWidth 64 else (b >>> (l * 128)).setWidth 64)
      (((vec512UnpckLo64 a b) >>> (l * 128)).setWidth 128)
      (fun k hk => by
        rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
            vec512UnpckLo64, ofLanes64_512_getLsbD _ (l * 128 + k) (by omega)]
        by_cases h64 : k < 64
        · simp [show k / 64 = 0 by omega, show (l * 128 + k) / 64 = 2 * l by omega,
            show (l * 128 + k) % 64 = k by omega, show k % 64 = k by omega, lane64_512_toBitVec,
            show (2 * l) * 64 = l * 128 by omega]
        · simp [show k / 64 = 1 by omega, show (l * 128 + k) / 64 = 2 * l + 1 by omega,
            show (l * 128 + k) % 64 = k - 64 by omega, show k % 64 = k - 64 by omega,
            show (2 * l + 1) % 2 = 1 by omega, lane64_512_toBitVec, show (2 * l) * 64 = l * 128 by omega])
    simp only [show List.range 2 = [0, 1] from rfl, List.foldl, ite_true, show ¬ (1 = 0) by decide, ite_false] at h2
    have ha0 : Sliceable.slice (⟨128, (a >>> (l * 128)).setWidth 128⟩ : Bits) 0 64 = ⟨64, (a >>> (l * 128)).setWidth 64⟩ := by
      change (⟨64, (((a >>> (l * 128)).setWidth 128) >>> 0).setWidth 64⟩ : Bits) = _
      rw [Bits.mk_inj]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk]
    have hb0 : Sliceable.slice (⟨128, (b >>> (l * 128)).setWidth 128⟩ : Bits) 0 64 = ⟨64, (b >>> (l * 128)).setWidth 64⟩ := by
      change (⟨64, (((b >>> (l * 128)).setWidth 128) >>> 0).setWidth 64⟩ : Bits) = _
      rw [Bits.mk_inj]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [hk]
    rw [ha0, hb0]; exact h2
  simp only [Instr_UNPCKL_lanes_m, run_bind, Outcome.bind,
    show Isa.div 512 128 = .ok 4 from rfl, show Isa.div 128 64 = .ok 2 from rfl,
    show Isa.div 0 2 = .ok 0 from rfl, show Isa.div 1 2 = .ok 0 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl, show Isa.intRange 0 (2 - 1) = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, run_pure,
    show Isa.Is_Even 0 = true from rfl, show Isa.Is_Even 1 = false from rfl,
    show ((0 : Int) * 2 + 0) = ((0 : Nat) : Int) from rfl,
    show ((0 : Int) * 2 + 1) = ((1 : Nat) : Int) from rfl,
    show ((1 : Int) * 2 + 0) = ((2 : Nat) : Int) from rfl,
    show ((1 : Int) * 2 + 1) = ((3 : Nat) : Int) from rfl,
    show ((2 : Int) * 2 + 0) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int) * 2 + 1) = ((5 : Nat) : Int) from rfl,
    show ((3 : Int) * 2 + 0) = ((6 : Nat) : Int) from rfl,
    show ((3 : Int) * 2 + 1) = ((7 : Nat) : Int) from rfl,
    slice_allOnes64_bit 0 (by decide), slice_allOnes64_bit 1 (by decide),
    slice_allOnes64_bit 2 (by decide), slice_allOnes64_bit 3 (by decide),
    slice_allOnes64_bit 4 (by decide), slice_allOnes64_bit 5 (by decide),
    slice_allOnes64_bit 6 (by decide), slice_allOnes64_bit 7 (by decide),
    Bool.false_eq_true, ↓reduceIte,
    show ((0 : Int) * 128) = ((0 : Nat) : Int) * 128 from rfl,
    show ((1 : Int) * 128) = ((1 : Nat) : Int) * 128 from rfl,
    show ((2 : Int) * 128) = ((2 : Nat) : Int) * 128 from rfl,
    show ((3 : Int) * 128) = ((3 : Nat) : Int) * 128 from rfl,
    hsl a 0, hsl a 1, hsl a 2, hsl a 3, hsl b 0, hsl b 1, hsl b 2, hsl b 3,
    show ((0 : Int) * 64) = 0 from rfl, show ((1 : Int) * 64) = 64 from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide)]
  have h4 := bits_lane_fold_eq_int 512 128 4 (by decide) (by decide) 128 rfl
    (fun l => ((vec512UnpckLo64 a b) >>> (l * 128)).setWidth 128) (vec512UnpckLo64 a b)
    (fun k hk => by
      have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 128) * 128 + k % 128 = k by omega])
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl] at h4
  rw [h4]

/-- 6/8 `Avx512.Ext`: `VPUNPCKHQDQ` (`vec512UnpckHi64` ↔ `Instr_UNPCKH_lanes_m 64 512`). -/
theorem ixcc_matches_sdm_ext_vpunpckhqdq (old a b : Vec512) (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_UNPCKH_lanes_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ctx mod).run σ =
      .ok (⟨512, vec512UnpckHi64 a b⟩, σ) := by
  have hsl : ∀ (v : Vec512) (l : Nat),
      Sliceable.slice (⟨512, v⟩ : Bits) ((l : Int) * 128) 128 = ⟨128, (v >>> (l * 128)).setWidth 128⟩ :=
    fun v l => by
      change (⟨128, (v >>> ((l : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
      rw [show ((l : Int) * 128).toNat = l * 128 by omega]
  have hlane : ∀ (l : Nat), l < 4 →
      Isa.setSlice (Isa.setSlice (⟨128, 0#128⟩ : Bits) 0 64 (Sliceable.slice (⟨128, (a >>> (l * 128)).setWidth 128⟩ : Bits) 64 64))
        64 64 (Sliceable.slice (⟨128, (b >>> (l * 128)).setWidth 128⟩ : Bits) 64 64) =
      ⟨128, ((vec512UnpckHi64 a b) >>> (l * 128)).setWidth 128⟩ := fun l hl => by
    have h2 := bits_lane_fold_eq_int 128 64 2 (by decide) (by decide) 64 rfl
      (fun i => if i = 0 then (a >>> (l * 128 + 64)).setWidth 64 else (b >>> (l * 128 + 64)).setWidth 64)
      (((vec512UnpckHi64 a b) >>> (l * 128)).setWidth 128)
      (fun k hk => by
        rw [BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_ushiftRight,
            vec512UnpckHi64, ofLanes64_512_getLsbD _ (l * 128 + k) (by omega)]
        by_cases h64 : k < 64
        · simp [show k / 64 = 0 by omega, show (l * 128 + k) / 64 = 2 * l by omega,
            show (l * 128 + k) % 64 = k by omega, show k % 64 = k by omega, lane64_512_toBitVec,
            show (2 * l + 1) * 64 = l * 128 + 64 by omega]
        · simp [show k / 64 = 1 by omega, show (l * 128 + k) / 64 = 2 * l + 1 by omega,
            show (l * 128 + k) % 64 = k - 64 by omega, show k % 64 = k - 64 by omega,
            show (2 * l + 1) % 2 = 1 by omega, lane64_512_toBitVec, show (2 * l + 1) * 64 = l * 128 + 64 by omega])
    simp only [show List.range 2 = [0, 1] from rfl, List.foldl, ite_true, show ¬ (1 = 0) by decide, ite_false] at h2
    have ha1 : Sliceable.slice (⟨128, (a >>> (l * 128)).setWidth 128⟩ : Bits) 64 64 = ⟨64, (a >>> (l * 128 + 64)).setWidth 64⟩ := by
      change (⟨64, (((a >>> (l * 128)).setWidth 128) >>> 64).setWidth 64⟩ : Bits) = _
      rw [Bits.mk_inj]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_ushiftRight, hk, show 64 + k < 128 by omega,
        show l * 128 + (64 + k) = l * 128 + 64 + k by omega]
    have hb1 : Sliceable.slice (⟨128, (b >>> (l * 128)).setWidth 128⟩ : Bits) 64 64 = ⟨64, (b >>> (l * 128 + 64)).setWidth 64⟩ := by
      change (⟨64, (((b >>> (l * 128)).setWidth 128) >>> 64).setWidth 64⟩ : Bits) = _
      rw [Bits.mk_inj]; apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [BitVec.getLsbD_ushiftRight, hk, show 64 + k < 128 by omega,
        show l * 128 + (64 + k) = l * 128 + 64 + k by omega]
    rw [ha1, hb1]; exact h2
  simp only [Instr_UNPCKH_lanes_m, run_bind, Outcome.bind,
    show Isa.div 512 128 = .ok 4 from rfl, show Isa.div 128 64 = .ok 2 from rfl,
    show Isa.div 0 2 = .ok 0 from rfl, show Isa.div 1 2 = .ok 0 from rfl, show Isa.div 2 2 = .ok 1 from rfl,
    run_lift_ok, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl, show Isa.Zero 128 = ⟨128, 0#128⟩ from rfl,
    show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl, show Isa.intRange 0 (2 - 1) = [0, 1] from rfl,
    List.forIn_cons, List.forIn_nil, run_pure,
    show Isa.Is_Even 0 = true from rfl, show Isa.Is_Even 1 = false from rfl,
    show ((0 : Int) * 2 + 0) = ((0 : Nat) : Int) from rfl,
    show ((0 : Int) * 2 + 1) = ((1 : Nat) : Int) from rfl,
    show ((1 : Int) * 2 + 0) = ((2 : Nat) : Int) from rfl,
    show ((1 : Int) * 2 + 1) = ((3 : Nat) : Int) from rfl,
    show ((2 : Int) * 2 + 0) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int) * 2 + 1) = ((5 : Nat) : Int) from rfl,
    show ((3 : Int) * 2 + 0) = ((6 : Nat) : Int) from rfl,
    show ((3 : Int) * 2 + 1) = ((7 : Nat) : Int) from rfl,
    slice_allOnes64_bit 0 (by decide), slice_allOnes64_bit 1 (by decide),
    slice_allOnes64_bit 2 (by decide), slice_allOnes64_bit 3 (by decide),
    slice_allOnes64_bit 4 (by decide), slice_allOnes64_bit 5 (by decide),
    slice_allOnes64_bit 6 (by decide), slice_allOnes64_bit 7 (by decide),
    Bool.false_eq_true, ↓reduceIte,
    show ((0 : Int) * 128) = ((0 : Nat) : Int) * 128 from rfl,
    show ((1 : Int) * 128) = ((1 : Nat) : Int) * 128 from rfl,
    show ((2 : Int) * 128) = ((2 : Nat) : Int) * 128 from rfl,
    show ((3 : Int) * 128) = ((3 : Nat) : Int) * 128 from rfl,
    hsl a 0, hsl a 1, hsl a 2, hsl a 3, hsl b 0, hsl b 1, hsl b 2, hsl b 3,
    show ((0 : Int) + 1) * 64 = 64 from rfl,
    show ((0 : Int) * 64) = 0 from rfl, show ((1 : Int) * 64) = 64 from rfl,
    hlane 0 (by decide), hlane 1 (by decide), hlane 2 (by decide), hlane 3 (by decide)]
  have h4 := bits_lane_fold_eq_int 512 128 4 (by decide) (by decide) 128 rfl
    (fun l => ((vec512UnpckHi64 a b) >>> (l * 128)).setWidth 128) (vec512UnpckHi64 a b)
    (fun k hk => by
      have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 128) * 128 + k % 128 = k by omega])
  simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl] at h4
  rw [h4]

/-- 7/8 `Avx512.Ext`: `VSHUFI64X2` (`vec512Shuf64x2` ↔ `Instr_SHUF128_m 64 512`). -/
theorem ixcc_matches_sdm_ext_vshufi64x2 (old a b : Vec512) (imm : UInt8)
    (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_SHUF128_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Shuf64x2 a b imm⟩, σ) := by
  have hsel : ∀ l : Nat, l < 4 →
      Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) ((l : Int) * 2) 2) =
      (((imm.toNat / (4 ^ l)) % 4 : Nat) : Int) := fun l _ => by
    change (((imm.toBitVec >>> ((l : Int) * 2).toNat).setWidth 2).toNat : Int) = _
    rw [show ((l : Int) * 2).toNat = l * 2 by omega, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, show 2 ^ (l * 2) = 4 ^ l by rw [Nat.mul_comm, Nat.pow_mul]]
    rfl
  have hsrc : ∀ (s : Nat) (hs : s < 8),
      Sliceable.slice ((⟨512, b⟩ : Bits) ++ ⟨512, a⟩) ((s : Int) * 128) 128 =
      ⟨128, if s < 4 then (a >>> (s * 128)).setWidth 128 else (b >>> ((s - 4) * 128)).setWidth 128⟩ := by
    intro s hs
    change (⟨128, ((b ++ a) >>> ((s : Int) * 128).toNat).setWidth 128⟩ : Bits) = _
    rw [show ((s : Int) * 128).toNat = s * 128 by omega, Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    by_cases h4 : s < 4
    · simp [h4, hk, show s * 128 + k < 512 by omega]
    · simp [h4, hk, show ¬ (s * 128 + k < 512) by omega, show s * 128 + k - 512 = (s - 4) * 128 + k by omega]
  let laneVal (l : Nat) : BitVec 128 :=
    if l < 2 then (a >>> (((imm.toNat / 4 ^ l) % 4) * 128)).setWidth 128
    else (b >>> (((imm.toNat / 4 ^ l) % 4) * 128)).setWidth 128
  let tmpBv : BitVec 1024 := (vec512Shuf64x2 a b imm).setWidth 1024
  have htmpEq :
      (List.range 4).foldl (fun acc (l : Nat) => Isa.setSlice acc ((l : Int) * 128) 128 ⟨128, laneVal l⟩) ⟨1024, 0#1024⟩ =
      ⟨1024, tmpBv⟩ := by
    have h4fold : ∀ (n : Nat) (hn : n ≤ 4),
        ∃ v : BitVec 1024,
          (List.range n).foldl (fun acc (l : Nat) => Isa.setSlice acc ((l : Int) * 128) 128 ⟨128, laneVal l⟩) ⟨1024, 0#1024⟩ = ⟨1024, v⟩ ∧
          ∀ k, k < 1024 → v.getLsbD k = if k / 128 < n then (laneVal (k / 128)).getLsbD (k % 128) else false := by
      intro n; induction n with
      | zero => intro _; exact ⟨0#1024, rfl, fun k _ => by simp⟩
      | succ m ih =>
        intro hm
        obtain ⟨v, hv, hbits⟩ := ih (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hv, Isa.setSlice_mk]
        refine ⟨_, rfl, fun k hk => ?_⟩
        have hr : k % 128 < 128 := Nat.mod_lt k (by decide)
        simp only [show Int.toNat 128 = 128 from rfl, show ((m : Int) * 128).toNat = m * 128 by omega,
          BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk, decide_true, Bool.true_and]
        by_cases heq : k / 128 = m
        · have hge : ¬ (k < m * 128) := by omega
          have hsub : k - m * 128 = k % 128 := by omega
          simp [heq, hge, hsub, hr, show k % 128 < 1024 by omega]
        · by_cases hlt : k < m * 128
          · simp [hbits k hk, hlt, show k / 128 < m by omega, show k / 128 < m + 1 by omega]
          · have hge128 : 128 ≤ k - m * 128 := by omega
            have hnot128 : ¬ (k - m * 128 < 128) := by omega
            rw [BitVec.getLsbD_of_ge (laneVal m) (k - m * 128) hge128]
            simp [hbits k hk, hlt, hnot128, show ¬ (k / 128 < m) by omega, show ¬ (k / 128 < m + 1) by omega]
    obtain ⟨v, hv, hbits⟩ := h4fold 4 (Nat.le_refl 4)
    rw [hv, Bits.mk_inj]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [hbits k hk]
    simp only [tmpBv, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    by_cases h512 : k < 512
    · have hl4 : k / 128 < 4 := by omega
      simp only [hl4, ite_true, vec512Shuf64x2, ofLanes64_512_getLsbD _ k h512, laneVal]
      have hq : k / 64 / 2 = k / 128 := by omega
      have hr128 : k % 128 < 128 := Nat.mod_lt k (by decide)
      have hr64 : k % 64 < 64 := Nat.mod_lt k (by decide)
      rw [hq]
      match hdiv : k / 128, hl4 with
      | 0, _ =>
        simp [lane64_512_toBitVec, BitVec.getLsbD_ushiftRight, hr128, hr64,
          show (2 * (imm.toNat % 4) + k / 64 % 2) * 64 + k % 64 = imm.toNat % 4 * 128 + k % 128 by omega]
      | 1, _ =>
        simp [lane64_512_toBitVec, BitVec.getLsbD_ushiftRight, hr128, hr64,
          show (2 * (imm.toNat / 4 % 4) + k / 64 % 2) * 64 + k % 64 = imm.toNat / 4 % 4 * 128 + k % 128 by omega]
      | 2, _ =>
        simp [lane64_512_toBitVec, BitVec.getLsbD_ushiftRight, hr128, hr64,
          show (2 * (imm.toNat / 16 % 4) + k / 64 % 2) * 64 + k % 64 = imm.toNat / 16 % 4 * 128 + k % 128 by omega]
      | 3, _ =>
        simp [lane64_512_toBitVec, BitVec.getLsbD_ushiftRight, hr128, hr64,
          show (2 * (imm.toNat / 64 % 4) + k / 64 % 2) * 64 + k % 64 = imm.toNat / 64 % 4 * 128 + k % 128 by omega]
      | _ + 4, h => exact absurd h (by omega)
    · have hlge : ¬ (k / 128 < 4) := by omega
      rw [BitVec.getLsbD_of_ge (vec512Shuf64x2 a b imm) k (by omega)]
      simp [hlge]
  have h1 : (Instr_SHUF128_m 64 512 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, a⟩ ⟨512, b⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      ((forIn (Isa.intRange 0 (((8 : Nat) : Int) - 1)) (⟨512, 0#512⟩ : Bits)
        (fun i acc => (pure (ForInStep.yield
          (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1)
           then Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨1024, tmpBv⟩ : Bits) (i * 64) 64)
           else Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (i * 64) 64))) :
          M (ForInStep Bits)))).run σ).bind (fun p => .ok (p.1, p.2)) := by
    have hlt0 : imm.toNat % 4 < 4 := Nat.mod_lt _ (by decide)
    have hlt1 : (imm.toNat / 4) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hlt2 : (imm.toNat / 16) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hlt3 : (imm.toNat / 64) % 4 < 4 := Nat.mod_lt _ (by decide)
    have hbodyNorm :
        (fun (i : Int) (__s : Bits) =>
          if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1) = true then
            (pure (ForInStep.yield (Isa.setSlice __s (i * 64) 64 (Sliceable.slice (⟨1024, tmpBv⟩ : Bits) (i * 64) 64))) : M (ForInStep Bits))
          else
            pure (ForInStep.yield (Isa.setSlice __s (i * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (i * 64) 64)))) =
        (fun i acc => (pure (ForInStep.yield
          (if IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 0x1)
           then Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨1024, tmpBv⟩ : Bits) (i * 64) 64)
           else Isa.setSlice acc (i * 64) 64 (Sliceable.slice (⟨512, old⟩ : Bits) (i * 64) 64))) : M (ForInStep Bits))) := by
      funext i acc; split <;> rfl
    simp only [Instr_SHUF128_m, run_bind, Outcome.bind,
      show Isa.div 512 64 = .ok 8 from rfl, show Isa.div 512 128 = .ok 4 from rfl,
      show Isa.Log2 4 = 2 from rfl, show (512 : Int) * 2 = 1024 from rfl,
      show Isa.Zero 1024 = ⟨1024, 0#1024⟩ from rfl, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
      show Isa.intRange 0 (4 - 1) = [0, 1, 2, 3] from rfl, List.forIn_cons, List.forIn_nil,
      show Isa.div 0 2 = .ok 0 from rfl, show Isa.div 1 2 = .ok 0 from rfl,
      show Isa.div 2 2 = .ok 1 from rfl, show Isa.div 3 2 = .ok 1 from rfl,
      run_lift_ok, run_pure,
      show ((0 : Int) * 2) = ((0 : Nat) : Int) * 2 from rfl,
      show ((1 : Int) * 2) = ((1 : Nat) : Int) * 2 from rfl,
      show ((2 : Int) * 2) = ((2 : Nat) : Int) * 2 from rfl,
      show ((3 : Int) * 2) = ((3 : Nat) : Int) * 2 from rfl,
      hsel 0 (by decide), hsel 1 (by decide), hsel 2 (by decide), hsel 3 (by decide),
      Nat.pow_zero, Nat.div_one,
      show 4 ^ 1 = 4 from rfl, show 4 ^ 2 = 16 from rfl, show 4 ^ 3 = 64 from rfl,
      show (0 : Int) * 4 = 0 from rfl, show (1 : Int) * 4 = 4 from rfl,
      Int.add_zero, show ∀ n : Nat, (n : Int) + 4 = ((n + 4 : Nat) : Int) by intro n; omega,
      hsrc _ (show imm.toNat % 4 < 8 by omega),
      hsrc _ (show (imm.toNat / 4) % 4 < 8 by omega),
      hsrc _ (show (imm.toNat / 16) % 4 + 4 < 8 by omega),
      hsrc _ (show (imm.toNat / 64) % 4 + 4 < 8 by omega),
      hlt0, hlt1, show ¬ ((imm.toNat / 16) % 4 + 4 < 4) by omega,
      show ¬ ((imm.toNat / 64) % 4 + 4 < 4) by omega, ite_true, ite_false,
      Nat.add_sub_cancel]
    have htmp4 :
        Isa.setSlice (Isa.setSlice (Isa.setSlice (Isa.setSlice (⟨1024, 0#1024⟩ : Bits)
          (0 * 128) 128 ⟨128, (a >>> ((imm.toNat % 4) * 128)).setWidth 128⟩)
          (1 * 128) 128 ⟨128, (a >>> (((imm.toNat / 4) % 4) * 128)).setWidth 128⟩)
          (2 * 128) 128 ⟨128, (b >>> (((imm.toNat / 16) % 4) * 128)).setWidth 128⟩)
          (3 * 128) 128 ⟨128, (b >>> (((imm.toNat / 64) % 4) * 128)).setWidth 128⟩ = ⟨1024, tmpBv⟩ := by
      have h' := htmpEq
      simp only [show List.range 4 = [0, 1, 2, 3] from rfl, List.foldl,
        show ((0 : Nat) : Int) = 0 from rfl, show ((1 : Nat) : Int) = 1 from rfl,
        show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl,
        laneVal,
        show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
        show ¬ ((2 : Nat) < 2) by decide, show ¬ ((3 : Nat) < 2) by decide,
        ite_true, ite_false, Nat.pow_zero, Nat.div_one,
        show 4 ^ 1 = 4 from rfl, show 4 ^ 2 = 16 from rfl, show 4 ^ 3 = 64 from rfl] at h'
      exact h'
    rw [htmp4, hbodyNorm]; rfl
  rw [h1, forIn_intRange_M_int 8 (⟨512, 0#512⟩ : Bits) _ σ]
  simp only [Outcome.bind]
  rw [foldl_range_congr 8 ⟨512, 0#512⟩ _
    (fun acc (i : Nat) => Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat)
      ⟨64, ((vec512Shuf64x2 a b imm) >>> (i * 64)).setWidth 64⟩)
    (fun acc i hi => by
      simp only [slice_allOnes64_bit i (by omega), ↓reduceIte]
      apply congrArg (Isa.setSlice acc ((i : Int) * (64 : Nat)) (64 : Nat))
      change (⟨64, (tmpBv >>> ((i : Int) * 64).toNat).setWidth 64⟩ : Bits) = _
      rw [show ((i : Int) * 64).toNat = i * 64 by omega, Bits.mk_inj]
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp [tmpBv, BitVec.getLsbD_ushiftRight, hk, show i * 64 + k < 1024 by omega])]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512Shuf64x2 a b imm)
    (fun k hk => by
      have hr : k % 64 < 64 := Nat.mod_lt k (by decide)
      simp [BitVec.getLsbD_ushiftRight, hr,
        show (k / 64) * 64 + k % 64 = k by omega])]

/-- 8/8 `Avx512.Ext`: `VINSERTI64X2` (`vec512Insert128` ↔ `Instr_INSERTP_m 64 512 128`). -/
theorem ixcc_matches_sdm_ext_vinserti64x2 (old src1 : Vec512) (v128 : Vec128) (imm : UInt8)
    (ctx : Instruction_Context) (mod : Bits) (σ : St) :
    (Instr_INSERTP_m 64 512 128 ⟨512, old⟩ (Isa.All_Ones 64) ⟨512, src1⟩ ⟨128, v128⟩ ⟨8, imm.toBitVec⟩ ctx mod).run σ =
      .ok (⟨512, vec512Insert128 src1 v128 imm⟩, σ) := by
  have hsel : Isa.Unsigned (Sliceable.slice (⟨8, imm.toBitVec⟩ : Bits) 0 2) = ((imm.toNat % 4 : Nat) : Int) := by
    change (((imm.toBitVec >>> 0).setWidth 2).toNat : Int) = _
    simp [BitVec.toNat_setWidth]
  have hloop : ∀ (xs : List Nat) (acc : Bits), (∀ i ∈ xs, i < 8) →
      (forIn (xs.map (fun i : Nat => (i : Int))) acc (fun i __s => (do
        if (IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i (1 : Int)) (Isa.bv 1 0x1)) then
          let op1 := (Sliceable.slice (⟨512, src1⟩ : Bits) (i * (64 : Int)) (64 : Int))
          let r := (← if (IsaEq.eq (← Isa.div i (2 : Int)) ((imm.toNat % 4 : Nat) : Int))
                      then (do pure (Sliceable.slice (⟨128, v128⟩ : Bits) ((← Isa.mod i (2 : Int)) * (64 : Int)) (64 : Int)))
                      else (do pure op1))
          pure (ForInStep.yield (Isa.setSlice __s (i * (64 : Int)) (64 : Int) r))
        else
          pure (ForInStep.yield (Isa.setSlice __s (i * (64 : Int)) (64 : Int) (Sliceable.slice (⟨512, old⟩ : Bits) (i * (64 : Int)) (64 : Int)))) :
        M (ForInStep Bits)))).run σ =
      .ok (xs.foldl (fun a (i : Nat) =>
        Isa.setSlice a ((i : Int) * (64 : Nat)) (64 : Nat)
          ⟨64, if i / 2 = imm.toNat % 4 then (v128 >>> ((i % 2) * 64)).setWidth 64
               else (src1 >>> (i * 64)).setWidth 64⟩) acc, σ) := by
    intro xs; induction xs with
    | nil => intro acc _; rfl
    | cons i is ih =>
      intro acc hxs
      have hi : i < 8 := hxs i (by simp)
      have hdiv : Isa.div (i : Int) 2 = .ok ((i / 2 : Nat) : Int) := by
        have h1 : (0 : Int) ≤ (i : Int) ∧ (0 : Int) < (2 : Int) := ⟨Int.natCast_nonneg _, by decide⟩
        simp only [Isa.div, h1.1, h1.2, and_self, ite_true, Int.natCast_ediv, show ((2 : Nat) : Int) = 2 from rfl]
      have hmod : Isa.mod (i : Int) 2 = .ok ((i % 2 : Nat) : Int) := by
        have h1 : (0 : Int) ≤ (i : Int) ∧ (0 : Int) < (2 : Int) := ⟨Int.natCast_nonneg _, by decide⟩
        simp only [Isa.mod, h1.1, h1.2, and_self, ite_true, Int.natCast_emod, show ((2 : Nat) : Int) = 2 from rfl]
      simp only [List.map_cons, List.forIn_cons, List.foldl_cons, run_bind, Outcome.bind,
        slice_allOnes64_bit i (by omega), ↓reduceIte, hdiv, run_lift_ok, IsaEq.eq_decide]
      by_cases heq : i / 2 = imm.toNat % 4
      · simp only [heq, ↓reduceIte, hmod]
        exact ih _ (fun j hj => hxs j (by simp [hj]))
      · have hne' : decide (((i / 2 : Nat) : Int) = ((imm.toNat % 4 : Nat) : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        simp only [hne', heq, Bool.false_eq_true, ↓reduceIte, run_bind, Outcome.bind, run_pure,
          slice_512_q64]
        exact ih _ (fun j hj => hxs j (by simp [hj]))
  simp only [Instr_INSERTP_m, run_bind, Outcome.bind,
    show Isa.div 512 64 = .ok 8 from rfl, show Isa.div 512 128 = .ok 4 from rfl,
    show Isa.Log2 4 = 2 from rfl, show Isa.div 128 64 = .ok 2 from rfl,
    run_lift_ok, hsel, show Isa.Zero 512 = ⟨512, 0#512⟩ from rfl,
    show ((8 : Int) - 1) = (((8 : Nat) : Int) - 1) from rfl, intRange_eq_range]
  change ((forIn ((List.range 8).map (fun i : Nat => (i : Int))) (⟨512, 0#512⟩ : Bits) _ : M Bits).run σ).bind _ = _
  rw [hloop (List.range 8) ⟨512, 0#512⟩ (fun i hi => List.mem_range.mp hi)]
  simp only [Outcome.bind, run_pure]
  rw [bits_lane_fold_eq 512 64 8 (by decide) (by decide) _ (vec512Insert128 src1 v128 imm)
    (fun k hk => by
      rw [vec512Insert128, ofLanes128_512_getLsbD _ k hk]
      have hq : k / 64 / 2 = k / 128 := by omega
      have hr64 : k % 64 < 64 := Nat.mod_lt k (by decide)
      by_cases heq : k / 128 = imm.toNat % 4
      · simp [hq, heq, BitVec.getLsbD_ushiftRight, hr64,
          show ((k / 64) % 2) * 64 + k % 64 = k % 128 by omega]
      · simp [hq, heq, lane128_512_eq, BitVec.getLsbD_ushiftRight,
          hr64, show k % 128 < 128 by omega,
          show (k / 128) * 128 + k % 128 = k by omega, show (k / 64) * 64 + k % 64 = k by omega])]

/-! ## Section 4: Intel SDM `VZEROUPPER` AVX-512 Spec & `GAP-12` `LDMXCSR` Equivalence -/

/-- **Intel SDM Vol. 2C `VZEROUPPER` Exact Specification (AVX-512 `zmm0..31`):**
Formally proves from Intel SDM XML `Instr_VZEROUPPER` that for EVERY architectural state `σ`
satisfying `Inv σ`, `Instr_VZEROUPPER` succeeds with `.ok ((), σ')` where:
- `zmm0..zmm15` have bits `[511:128]` zeroed and bits `[127:0]` preserved (`zeroUpper128`);
- `zmm16..zmm31` are 100% preserved untouched (`σ'.zmm i = σ.zmm i`).
(Catching any implementation that erroneously zeroes `zmm16..31`, as on pre-fix `cc3dbdea95`
`Avx512/Semantics.lean:38-40`, while remaining 100% compatible after the `r.code < 16` fix!) -/
theorem ixcc_sdm_vzeroupper_avx512_spec (σ : St) (hinv : Inv σ) :
    ∃ σ' : St,
      Instr_VZEROUPPER.run σ = .ok ((), σ') ∧
      (∀ r : Zmm, σ'.zmm (zmmIndex r) =
        if r.code < 16 then zeroUpper128 (σ.zmm (zmmIndex r)) else σ.zmm (zmmIndex r)) := by
  let σ' : St := { σ with zmm := fun i => if i.val < 16 then zeroUpper128 (σ.zmm i) else σ.zmm i }
  refine ⟨σ', sdm_vzeroupper_run σ hinv, fun r => ?_⟩
  have hcode : (zmmIndex r).val = r.code := by cases r <;> rfl
  simp only [σ', hcode]

private theorem bitvec32_hi16_zero_iff (x : BitVec 32) :
    (x &&& (0xFFFF0000#32) = 0#32) ↔ ((x >>> 16).setWidth 16 = 0#16) := by
  have hmask_lo : ∀ i : Nat, i < 16 → (0xFFFF0000#32).getLsbD i = false := by
    intro i hi
    have : ∀ k : Fin 16, (0xFFFF0000#32).getLsbD k.val = false := by decide
    exact this ⟨i, hi⟩
  have hmask_hi : ∀ i : Nat, i < 16 → (0xFFFF0000#32).getLsbD (16 + i) = true := by
    intro i hi
    have : ∀ k : Fin 16, (0xFFFF0000#32).getLsbD (16 + k.val) = true := by decide
    exact this ⟨i, hi⟩
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hb := congrArg (fun bv => bv.getLsbD (16 + i)) h
    simp only [BitVec.getLsbD_and, hmask_hi i hi, Bool.and_true, BitVec.getLsbD_zero] at hb
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, decide_true,
      Bool.true_and, BitVec.getLsbD_zero, hb]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases hlt : i < 16
    · simp only [hmask_lo i hlt, Bool.and_false]
    · have hj : i - 16 < 16 := by omega
      have hb := congrArg (fun bv => bv.getLsbD (i - 16)) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hj, decide_true,
        Bool.true_and, BitVec.getLsbD_zero] at hb
      have hidx : 16 + (i - 16) = i := by omega
      rw [hidx] at hb
      simp only [hb, Bool.false_and]

private theorem hasReservedMxcsrBits_eq_not_sdm_isZero (val : UInt32) :
    Fp.hasReservedMxcsrBits val =
      Logic.not (Isa.Is_Zero (MXCSR_Type.RESERVED ⟨32, val.toBitVec⟩)) := by
  have hzero :
      ((val &&& Fp.mxcsrReservedMask) == (0 : UInt32)) =
        ((val.toBitVec >>> 16).setWidth 16 == 0#16) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    have hbv : (val &&& Fp.mxcsrReservedMask = (0 : UInt32)) ↔
        (val.toBitVec &&& (0xFFFF0000#32) = 0#32) := by
      constructor
      · intro h
        have := congrArg UInt32.toBitVec h
        simpa [UInt32.toBitVec_and, Fp.mxcsrReservedMask] using this
      · intro h
        apply UInt32.eq_of_toBitVec_eq
        simpa [UInt32.toBitVec_and, Fp.mxcsrReservedMask] using h
    rw [hbv, bitvec32_hi16_zero_iff]
  change (!(val &&& Fp.mxcsrReservedMask == (0 : UInt32))) =
    !((val.toBitVec >>> 16).setWidth 16 == 0#16)
  rw [hzero]

/-- **Intel SDM `LDMXCSR` Reserved-Bits Equivalence (`GAP-12` CLOSED):**
Formally proves for EVERY 32-bit MXCSR word `val : UInt32`, EVERY `FpSemantics` `sem`,
EVERY readable memory state `(s, addr, v)` loading `val`, and EVERY Intel SDM state `σ : St`:
- When any reserved bit `[31:16]` is nonzero (`Fp.hasReservedMxcsrBits val = true`, i.e.,
  `(val &&& 0xFFFF0000) ≠ 0`):
  - `IxCC` (`Fp.execFpInstr sem (.ldmxcsr addr) s`) raises `.error (.reservedMxcsr val)` (`#GP(0)`);
  - Intel SDM XML (`Instr_LDMXCSR ⟨32, val.toBitVec⟩`) raises `.exc 13` (`#GP(0)`).
- When all reserved bits `[31:16]` are zero (`Fp.hasReservedMxcsrBits val = false`):
  - `IxCC` succeeds with `.ok { s with mxcsr := val }`;
  - Intel SDM XML succeeds with `.ok ((), { σ with mxcsr := val.toBitVec })`. -/
theorem ixcc_sdm_ldmxcsr_reserved_bits_matches_sdm
    (sem : Fp.FpSemantics) (addr : MemAddr) (s : Fp.FpState) (v : Vec512)
    (val : UInt32) (σ : St)
    (hload : s.loadVec (s.evalAddr addr) 4 = .ok v)
    (hval : UInt32.ofNat (v.toNat % 2 ^ 32) = val) :
    (Fp.hasReservedMxcsrBits val = true →
      Fp.execFpInstr sem (.ldmxcsr addr) s = .error (.reservedMxcsr val) ∧
      (Instr_LDMXCSR ⟨32, val.toBitVec⟩).run σ = .exc 13) ∧
    (Fp.hasReservedMxcsrBits val = false →
      Fp.execFpInstr sem (.ldmxcsr addr) s = .ok { s with mxcsr := val } ∧
      (Instr_LDMXCSR ⟨32, val.toBitVec⟩).run σ = .ok ((), { σ with mxcsr := val.toBitVec })) := by
  constructor
  · intro hres
    refine ⟨?_, ?_⟩
    · have hix := Fp.execFpInstr_ldmxcsr_reserved_fault sem addr s hload (hval.symm ▸ hres)
      simpa only [hval] using hix
    · have hsdmRes : Logic.not (Isa.Is_Zero (MXCSR_Type.RESERVED ⟨32, val.toBitVec⟩)) = true := by
        rw [← hasReservedMxcsrBits_eq_not_sdm_isZero]
        exact hres
      change (Instr_LDMXCSR ⟨32, val.toBitVec⟩).run σ = .exc 13
      simp only [Instr_LDMXCSR, Check_MXCSR_Reserved_Bits, Report_General_Protection_Exception,
        GP_Exception, run_bind, hsdmRes, ↓reduceIte, run_liftM_raise, Outcome.bind]
  · intro hvalid
    refine ⟨?_, ?_⟩
    · have hix := Fp.execFpInstr_ldmxcsr_valid sem addr s hload (hval.symm ▸ hvalid)
      simpa only [hval] using hix
    · have hsdmRes : Logic.not (Isa.Is_Zero (MXCSR_Type.RESERVED ⟨32, val.toBitVec⟩)) = false := by
        rw [← hasReservedMxcsrBits_eq_not_sdm_isZero]
        exact hvalid
      have hhi0 : (val.toBitVec >>> 16).setWidth 16 = 0#16 := by
        have hzero : val &&& Fp.mxcsrReservedMask = (0 : UInt32) := by
          have : (!(val &&& Fp.mxcsrReservedMask == (0 : UInt32))) = false := hvalid
          simpa [Bool.not_eq_false, beq_iff_eq] using this
        have hbv : val.toBitVec &&& (0xFFFF0000#32) = 0#32 := by
          have := congrArg UInt32.toBitVec hzero
          simpa [UInt32.toBitVec_and, Fp.mxcsrReservedMask] using this
        exact (bitvec32_hi16_zero_iff val.toBitVec).mp hbv
      have hbit16 : val.toBitVec.getLsbD 16 = false := by
        have hb := congrArg (fun bv => bv.getLsbD 0) hhi0
        simpa [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] using hb
      have hbit17 : val.toBitVec.getLsbD 17 = false := by
        have hb := congrArg (fun bv => bv.getLsbD 1) hhi0
        simpa [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] using hb
      have hdaz : (val.toBitVec >>> 16).setWidth 1 = 0#1 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] using hbit16
      have hftz : (val.toBitVec >>> 17).setWidth 1 = 0#1 := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] using hbit17
      have hdazNe : IsaEq.eq (MXCSR_Type.DAZ16 ⟨32, val.toBitVec⟩) (Isa.bv 1 0x1) = false := by
        change decide (⟨1, (val.toBitVec >>> 16).setWidth 1⟩ = (⟨1, 1#1⟩ : Bits)) = false
        rw [hdaz]
        decide
      have hftzNe : IsaEq.eq (MXCSR_Type.FTZ16 ⟨32, val.toBitVec⟩) (Isa.bv 1 0x1) = false := by
        change decide (⟨1, (val.toBitVec >>> 17).setWidth 1⟩ = (⟨1, 1#1⟩ : Bits)) = false
        rw [hftz]
        decide
      change (Instr_LDMXCSR ⟨32, val.toBitVec⟩).run σ = .ok ((), { σ with mxcsr := val.toBitVec })
      simp only [Instr_LDMXCSR, Check_MXCSR_Reserved_Bits, CPUID_AVX512_FP16, MXCSR_write,
        Bits.as, run_bind, run_modify, hsdmRes, hdazNe, hftzNe, Logic.or, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, ite_self]
      rfl

end IxCCSdm.Proofs
