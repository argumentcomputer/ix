import IxCCSdm.Proofs.Core

/-!
# Formal `ixcc_matches_sdm` Proofs — Shifts, Rotates, Multiply, Divide & Conditionals

Proves machine-checked equivalence between `IxCC.X86.Spec.Deterministic` and Intel SDM XML for:
1. **Shifts (`SHL`/`SHR`/`SAR`):** all 4 widths (`w8`/`w16`/`w32`/`w64`), all masked counts
   `0..63`, proving exact result AND `FlagsRefine` (including `count = 0`, `count = 1` `OF`,
   `1 < count < width` `CF`, and the `kraken#302` `count ≥ width` refinement!).
2. **Rotates (`ROL`/`ROR`):** all 4 widths, all masked counts, exact result + `FlagsRefine`
   preserving `ZF`/`SF`.
3. **Multiply (`IMUL` single-width, `MUL` widening):** `w16`/`w32`/`w64` result + `CF = OF`.
4. **Divide (`DIV`, `IDIV`):** `w32`/`w64` quotient/remainder AND exact `#DE` (`Outcome.exc 0`)
   fault equivalence (divisor zero & quotient overflow).
5. **Conditionals (`Condition_Holds`, `SETcc`, `CMOVcc`, `Jcc`):** all 10 `IxCC.X86.Condition`
   codes (`eq`/`ne`/`unsignedLt`/`unsignedLe`/`unsignedGt`/`unsignedGe`/`signedLt`/`signedLe`/
   `signedGt`/`signedGe`).

Zero `sorry`, zero `native_decide`, zero `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCCSdm.Proofs

open IxCC.X86
open IxCC.X86.Spec
open IxCCSdm
open IxCCSdm.Spec

/-! ## Shift Count & Loop Induction Lemmas (`SHL`, `SHR`, `SAR`) -/

theorem archShiftCount_eq_sdm (w : Width) (cnt : Word) :
    (archShiftCount w cnt : Int) =
      Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 cnt⟩ : Bits) (0 : Int)
        (if IsaEq.eq (w.bits : Int) 64 then (6 : Int) else (5 : Int))) := by
  cases w
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide, Bool.false_eq_true, ite_false,
      Sliceable.slice_mk, Isa.Unsigned_mk, show Int.toNat 0 = 0 from rfl,
      BitVec.ushiftRight_zero, show (Width.w8 == .w64) = false from rfl]
    congr 1
    change (cnt &&& 31).toBitVec.toNat = ((cnt.toBitVec.setWidth 8).setWidth 5).toNat
    have h5 : (cnt &&& 31).toBitVec = ((cnt.toBitVec.setWidth 8).setWidth 5).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 5
      · have h31 : (31#64).getLsbD i = true := by revert i; decide
        simp [hlt, h31, show i < 8 by omega]
      · have h31 : (31#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 5 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h31]
    rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((cnt.toBitVec.setWidth 8).setWidth 5).isLt; omega)]
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide, Bool.false_eq_true, ite_false,
      Sliceable.slice_mk, Isa.Unsigned_mk, show Int.toNat 0 = 0 from rfl,
      BitVec.ushiftRight_zero, show (Width.w16 == .w64) = false from rfl]
    congr 1
    change (cnt &&& 31).toBitVec.toNat = ((cnt.toBitVec.setWidth 8).setWidth 5).toNat
    have h5 : (cnt &&& 31).toBitVec = ((cnt.toBitVec.setWidth 8).setWidth 5).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 5
      · have h31 : (31#64).getLsbD i = true := by revert i; decide
        simp [hlt, h31, show i < 8 by omega]
      · have h31 : (31#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 5 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h31]
    rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((cnt.toBitVec.setWidth 8).setWidth 5).isLt; omega)]
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide, Bool.false_eq_true, ite_false,
      Sliceable.slice_mk, Isa.Unsigned_mk, show Int.toNat 0 = 0 from rfl,
      BitVec.ushiftRight_zero, show (Width.w32 == .w64) = false from rfl]
    congr 1
    change (cnt &&& 31).toBitVec.toNat = ((cnt.toBitVec.setWidth 8).setWidth 5).toNat
    have h5 : (cnt &&& 31).toBitVec = ((cnt.toBitVec.setWidth 8).setWidth 5).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 5
      · have h31 : (31#64).getLsbD i = true := by revert i; decide
        simp [hlt, h31, show i < 8 by omega]
      · have h31 : (31#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 5 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h31]
    rw [h5, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((cnt.toBitVec.setWidth 8).setWidth 5).isLt; omega)]
  · simp only [archShiftCount, archBv, Width.bits, IsaEq.eq_decide, ite_true,
      Sliceable.slice_mk, Isa.Unsigned_mk, show Int.toNat 0 = 0 from rfl,
      BitVec.ushiftRight_zero, show (Width.w64 == .w64) = true from rfl]
    congr 1
    change (cnt &&& 63).toBitVec.toNat = ((cnt.toBitVec.setWidth 8).setWidth 6).toNat
    have h6 : (cnt &&& 63).toBitVec = ((cnt.toBitVec.setWidth 8).setWidth 6).setWidth 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi,
        decide_true, Bool.true_and]
      by_cases hlt : i < 6
      · have h63 : (63#64).getLsbD i = true := by revert i; decide
        simp [hlt, h63, show i < 8 by omega]
      · have h63 : (63#64).getLsbD i = false := by
          have : i < 64 ∧ ¬ i < 6 := ⟨hi, hlt⟩; revert i; decide
        simp [hlt, h63]
    rw [h6, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := ((cnt.toBitVec.setWidth 8).setWidth 6).isLt; omega)]

private theorem width_bits_pos' (w : Width) : 0 < w.bits := by cases w <;> decide

private theorem shl_fold_eq (n : Nat) (hn : 0 < n) (x : BitVec n) :
    ∀ (k : Nat) (cf0 : Bool),
      (List.range k).foldl
        (fun (p : Bits × Bits) (_ : Nat) =>
          (Isa.Shift_Left_Logical p.1 1, Sliceable.slice p.1 ((n : Int) - 1) 1))
        (⟨n, x⟩, ⟨1, BitVec.ofBool cf0⟩) =
        (⟨n, x <<< k⟩,
         ⟨1, BitVec.ofBool (if k = 0 then cf0 else if k ≤ n then x.getLsbD (n - k) else false)⟩)
  | 0, cf0 => by simp
  | k + 1, cf0 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, shl_fold_eq n hn x k cf0]
    simp only [slice_msb hn, Isa.Shift_Left_Logical, checked_eq, show Int.toNat 1 = 1 from rfl,
      ite_eq_right (Nat.succ_ne_zero k), Prod.mk.injEq, Bits.mk_inj]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h0 : i < 1
      · simp [h0, show i < k + 1 by omega]
      · by_cases hk : i - 1 < k
        · simp [h0, hk, show i < k + 1 by omega]
        · simp [h0, hk, show ¬ (i < k + 1) by omega, show i - 1 < n by omega, show i - 1 - k = i - (k + 1) by omega]
    · congr 1
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
      have hlt : n - 1 < n := by omega
      by_cases hle : k + 1 ≤ n
      · simp [hle, hlt, show ¬ (n - 1 < k) by omega, show n - 1 - k = n - (k + 1) by omega]
      · simp [hle, hlt, show n - 1 < k by omega]

private theorem shr_fold_eq (n : Nat) (hn : 0 < n) (x : BitVec n) :
    ∀ (k : Nat) (cf0 : Bool),
      (List.range k).foldl
        (fun (p : Bits × Bits) (_ : Nat) =>
          (Isa.Shift_Right_Logical p.1 1, Sliceable.slice p.1 0 1))
        (⟨n, x⟩, ⟨1, BitVec.ofBool cf0⟩) =
        (⟨n, x >>> k⟩,
         ⟨1, BitVec.ofBool (if k = 0 then cf0 else x.getLsbD (k - 1))⟩)
  | 0, cf0 => by simp
  | k + 1, cf0 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, shr_fold_eq n hn x k cf0]
    simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, slice_bit, Isa.Shift_Right_Logical,
      checked_eq, show Int.toNat 1 = 1 from rfl, ite_eq_right (Nat.succ_ne_zero k),
      Prod.mk.injEq, Bits.mk_inj]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i _
      simp only [BitVec.getLsbD_ushiftRight, show k + (1 + i) = k + 1 + i by omega]
    · simp [BitVec.getLsbD_ushiftRight]

private theorem sar_fold_eq (n : Nat) (hn : 0 < n) (x : BitVec n) :
    ∀ (k : Nat) (cf0 : Bool),
      (List.range k).foldl
        (fun (p : Bits × Bits) (_ : Nat) =>
          (Isa.Shift_Right_Arithmetic p.1 1, Sliceable.slice p.1 0 1))
        (⟨n, x⟩, ⟨1, BitVec.ofBool cf0⟩) =
        (⟨n, x.sshiftRight k⟩,
         ⟨1, BitVec.ofBool (if k = 0 then cf0 else if k ≤ n then x.getLsbD (k - 1) else x.msb)⟩)
  | 0, cf0 => by simp
  | k + 1, cf0 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, sar_fold_eq n hn x k cf0]
    simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, slice_bit, Isa.Shift_Right_Arithmetic,
      checked_eq, show Int.toNat 1 = 1 from rfl, ite_eq_right (Nat.succ_ne_zero k),
      Prod.mk.injEq, Bits.mk_inj]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_sshiftRight]
      simp only [show ¬ (n ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
      have hrhs : (x.sshiftRight (k + 1)).getLsbD i =
          if k + 1 + i < n then x.getLsbD (k + 1 + i) else x.msb := by
        rw [BitVec.getLsbD_sshiftRight]
        simp only [show ¬ (n ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
      rw [hrhs]
      by_cases h1 : 1 + i < n
      · rw [ite_eq_left h1, BitVec.getLsbD_sshiftRight]
        simp only [show ¬ (n ≤ 1 + i) by omega, decide_false, Bool.not_false, Bool.true_and]
        by_cases h2 : k + (1 + i) < n
        · rw [ite_eq_left h2, ite_eq_left (show k + 1 + i < n by omega), show k + (1 + i) = k + 1 + i by omega]
        · rw [ite_eq_right h2, ite_eq_right (show ¬ (k + 1 + i < n) by omega)]
      · rw [ite_eq_right h1, ite_eq_right (show ¬ (k + 1 + i < n) by omega),
            BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_sshiftRight]
        simp only [show ¬ (n ≤ n - 1) by omega, decide_false, Bool.not_false, Bool.true_and]
        by_cases hk0 : k = 0
        · subst hk0; simp [show n - 1 < n by omega, BitVec.msb_eq_getLsbD_last]
        · rw [ite_eq_right (show ¬ (k + (n - 1) < n) by omega)]
    · congr 1
      rw [BitVec.getLsbD_sshiftRight]
      simp only [show ¬ (n ≤ 0) by omega, decide_false, Bool.not_false, Bool.true_and, Nat.add_zero]
      by_cases hle : k + 1 ≤ n
      · rw [ite_eq_left hle, ite_eq_left (show k < n by omega)]; rfl
      · rw [ite_eq_right hle, ite_eq_right (show ¬ (k < n) by omega)]

/-- `IxCC` `SHL` (`archShiftVal .shl` + `archShiftFlags .shl`) matches Intel SDM XML `Instr_SHL`
for ALL 4 widths and ALL masked counts `0..63` (including `count = 0`, `count = 1`, and `kraken#302`
`count ≥ width` where `IxCC` conservatively leaves `CF = none`)! -/
theorem ixcc_matches_sdm_shl (w : Width) (v cnt : Word) (σ : St) :
    let c := archShiftCount w cnt
    ((Instr_SHL (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 cnt⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archShiftVal .shl w v c⟩ ∧
        FlagsRefine (archShiftFlags .shl w v c) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  dsimp only
  have hcnt := archShiftCount_eq_sdm w cnt
  generalize archShiftCount w cnt = c at hcnt ⊢
  have hpos := width_bits_pos' w
  unfold Instr_SHL; dsimp only; rw [← hcnt]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [IsaEq.eq_decide, ↓reduceIte,
      archShiftVal, archShiftFlags, beq_self_eq_true, BitVec.shiftLeft_zero]
    exact ⟨rfl, flagsRefine_empty σ.rflags, rfl, rfl, rfl, rfl, rfl⟩
  · have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩ := by
      simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]
    have hloop :
        (forIn (Isa.intRange 0 ((c : Int) - 1)) (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
          (fun _ (p : Bits × Bits) =>
            (pure (ForInStep.yield (Isa.Shift_Left_Logical p.1 1, Sliceable.slice p.1 ((w.bits : Int) - 1) 1)) :
              M (ForInStep (Bits × Bits))))).run σ =
        .ok ((⟨w.bits, archBv w v <<< c⟩,
              ⟨1, BitVec.ofBool (if c ≤ w.bits then (archBv w v).getLsbD (w.bits - c) else false)⟩), σ) := by
      have h1 := forIn_intRange_M c (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
        (fun _ (p : Bits × Bits) => (Isa.Shift_Left_Logical p.1 1, Sliceable.slice p.1 ((w.bits : Int) - 1) 1)) σ
      rw [h1, shl_fold_eq w.bits hpos (archBv w v) c (σ.rflags.getLsbD 0), ite_eq_right hc0]
    have hne0 : decide ((c : Int) = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    simp only [IsaEq.eq_decide, hne0, Bool.not_false,
      ite_true, run_bind, Outcome.bind, run_RFLAGS, hcfSlice]
    change Outcome.All _ (((forIn (Isa.intRange 0 ((c : Int) - 1)) _ _ : M (Bits × Bits)).run σ).bind _)
    rw [hloop]
    by_cases hc1 : c = 1
    · have hc1_int : decide ((c : Int) = 1) = true := by rw [decide_eq_true_eq]; omega
      have hle1 : c ≤ w.bits := by omega
      have hlt1 : (1 : Nat) < w.bits := by cases w <;> decide
      have hxor : Logic.xor (⟨1, BitVec.ofBool (archBv w v <<< c).msb⟩ : Bits)
          ⟨1, BitVec.ofBool ((archBv w v).getLsbD (w.bits - c))⟩ =
          ⟨1, BitVec.ofBool ((archBv w v <<< c).msb ^^ (archBv w v).getLsbD (w.bits - c))⟩ := by
        cases (archBv w v <<< c).msb <;> cases (archBv w v).getLsbD (w.bits - c) <;> rfl
      simp only [Outcome.bind, run_bind, hle1, hc1_int, ↓reduceIte,
        slice_msb hpos, hxor, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      rw [hc1]
      simp only [archShiftFlags, archShiftVal, show (1 == 0) = false from rfl,
        show (1 == 1) = true from rfl, hlt1, ↓reduceIte, Option.map_some]
      exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _
    · have hne1 : decide ((c : Int) = 1) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp only [Outcome.bind, run_bind, hne1, Bool.false_eq_true, ite_false,
        slice_msb hpos, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro of_ af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      simp only [archShiftFlags, archShiftVal, beq_false_of_ne hc0, beq_false_of_ne hc1,
        Bool.false_eq_true, ite_false]
      refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
      · by_cases hlt : c < w.bits
        · simp only [hlt, ite_true] at hb; cases hb
          rw [setStatus_getLsbD_0, ite_eq_left (by omega)]
        · simp [hlt] at hb
      · cases hb; exact setStatus_getLsbD_6 σ.rflags _ _ _ _ _ _
      · cases hb; exact setStatus_getLsbD_7 σ.rflags _ _ _ _ _ _

/-- `IxCC` `SHR` (`archShiftVal .shr` + `archShiftFlags .shr`) matches Intel SDM XML `Instr_SHR`
for ALL 4 widths and ALL masked counts `0..63` (including `kraken#302` `count ≥ width`)! -/
theorem ixcc_matches_sdm_shr (w : Width) (v cnt : Word) (σ : St) :
    let c := archShiftCount w cnt
    ((Instr_SHR (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 cnt⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archShiftVal .shr w v c⟩ ∧
        FlagsRefine (archShiftFlags .shr w v c) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  dsimp only
  have hcnt := archShiftCount_eq_sdm w cnt
  generalize archShiftCount w cnt = c at hcnt ⊢
  have hpos := width_bits_pos' w
  unfold Instr_SHR; dsimp only; rw [← hcnt]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [IsaEq.eq_decide, ↓reduceIte,
      archShiftVal, archShiftFlags, beq_self_eq_true, BitVec.ushiftRight_zero]
    exact ⟨rfl, flagsRefine_empty σ.rflags, rfl, rfl, rfl, rfl, rfl⟩
  · have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩ := by
      simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]
    have hloop :
        (forIn (Isa.intRange 0 ((c : Int) - 1)) (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
          (fun _ (p : Bits × Bits) =>
            (pure (ForInStep.yield (Isa.Shift_Right_Logical p.1 1, Sliceable.slice p.1 0 1)) :
              M (ForInStep (Bits × Bits))))).run σ =
        .ok ((⟨w.bits, archBv w v >>> c⟩, ⟨1, BitVec.ofBool ((archBv w v).getLsbD (c - 1))⟩), σ) := by
      have h1 := forIn_intRange_M c (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
        (fun _ (p : Bits × Bits) => (Isa.Shift_Right_Logical p.1 1, Sliceable.slice p.1 0 1)) σ
      rw [h1, shr_fold_eq w.bits hpos (archBv w v) c (σ.rflags.getLsbD 0), ite_eq_right hc0]
    have hne0 : decide ((c : Int) = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    simp only [IsaEq.eq_decide, hne0, Bool.not_false,
      ite_true, run_bind, Outcome.bind, run_RFLAGS, hcfSlice]
    change Outcome.All _ (((forIn (Isa.intRange 0 ((c : Int) - 1)) _ _ : M (Bits × Bits)).run σ).bind _)
    rw [hloop]
    by_cases hc1 : c = 1
    · have hc1_int : decide ((c : Int) = 1) = true := by rw [decide_eq_true_eq]; omega
      have hlt1 : (1 : Nat) < w.bits := by cases w <;> decide
      simp only [Outcome.bind, run_bind, hc1_int, ↓reduceIte,
        slice_msb hpos, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      rw [hc1]
      simp only [archShiftFlags, archShiftVal, show (1 == 0) = false from rfl,
        show (1 == 1) = true from rfl, hlt1, ↓reduceIte]
      exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _
    · have hne1 : decide ((c : Int) = 1) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp only [Outcome.bind, run_bind, hne1, Bool.false_eq_true, ite_false,
        slice_msb hpos, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro of_ af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      simp only [archShiftFlags, archShiftVal, beq_false_of_ne hc0, beq_false_of_ne hc1,
        Bool.false_eq_true, ite_false]
      refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
      · by_cases hlt : c < w.bits
        · simp only [hlt, ite_true] at hb; cases hb
          exact setStatus_getLsbD_0 σ.rflags _ _ _ _ _ _
        · simp [hlt] at hb
      · cases hb; exact setStatus_getLsbD_6 σ.rflags _ _ _ _ _ _
      · cases hb; exact setStatus_getLsbD_7 σ.rflags _ _ _ _ _ _

/-- `IxCC` `SAR` (`archShiftVal .sar` + `archShiftFlags .sar`) matches Intel SDM XML `Instr_SAR`
for ALL 4 widths and ALL masked counts `0..63` (including `kraken#302` `count ≥ width`)! -/
theorem ixcc_matches_sdm_sar (w : Width) (v cnt : Word) (σ : St) :
    let c := archShiftCount w cnt
    ((Instr_SAR (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 cnt⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archShiftVal .sar w v c⟩ ∧
        FlagsRefine (archShiftFlags .sar w v c) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18 ∧
        σ'.gpr = σ.gpr ∧ σ'.zmm = σ.zmm ∧ σ'.mem = σ.mem ∧ σ'.rip = σ.rip) := by
  dsimp only
  have hcnt := archShiftCount_eq_sdm w cnt
  generalize archShiftCount w cnt = c at hcnt ⊢
  have hpos := width_bits_pos' w
  unfold Instr_SAR; dsimp only; rw [← hcnt]
  by_cases hc0 : c = 0
  · subst hc0
    simp only [IsaEq.eq_decide, ↓reduceIte,
      archShiftVal, archShiftFlags, beq_self_eq_true, BitVec.sshiftRight_zero]
    exact ⟨rfl, flagsRefine_empty σ.rflags, rfl, rfl, rfl, rfl, rfl⟩
  · have hcfSlice : RFLAGS_Type.CF ⟨64, σ.rflags⟩ = ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩ := by
      simp only [RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, slice_bit]
    have hloop :
        (forIn (Isa.intRange 0 ((c : Int) - 1)) (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
          (fun _ (p : Bits × Bits) =>
            (pure (ForInStep.yield (Isa.Shift_Right_Arithmetic p.1 1, Sliceable.slice p.1 0 1)) :
              M (ForInStep (Bits × Bits))))).run σ =
        .ok ((⟨w.bits, (archBv w v).sshiftRight c⟩,
              ⟨1, BitVec.ofBool (if c ≤ w.bits then (archBv w v).getLsbD (c - 1) else (archBv w v).msb)⟩), σ) := by
      have h1 := forIn_intRange_M c (⟨w.bits, archBv w v⟩, ⟨1, BitVec.ofBool (σ.rflags.getLsbD 0)⟩)
        (fun _ (p : Bits × Bits) => (Isa.Shift_Right_Arithmetic p.1 1, Sliceable.slice p.1 0 1)) σ
      rw [h1, sar_fold_eq w.bits hpos (archBv w v) c (σ.rflags.getLsbD 0), ite_eq_right hc0]
    have hne0 : decide ((c : Int) = 0) = false := by
      rw [decide_eq_false_iff_not]; omega
    simp only [IsaEq.eq_decide, hne0, Bool.not_false,
      ite_true, run_bind, Outcome.bind, run_RFLAGS, hcfSlice]
    change Outcome.All _ (((forIn (Isa.intRange 0 ((c : Int) - 1)) _ _ : M (Bits × Bits)).run σ).bind _)
    rw [hloop]
    by_cases hc1 : c = 1
    · have hc1_int : decide ((c : Int) = 1) = true := by rw [decide_eq_true_eq]; omega
      have hle1 : c ≤ w.bits := by omega
      have hlt1 : (1 : Nat) < w.bits := by cases w <;> decide
      have h0 : (Isa.bv 1 0x0 : Bits) = ⟨1, BitVec.ofBool false⟩ := rfl
      simp only [Outcome.bind, run_bind, hle1, hc1_int, ↓reduceIte, h0,
        slice_msb hpos, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      rw [hc1]
      simp only [archShiftFlags, archShiftVal, show (1 == 0) = false from rfl,
        show (1 == 1) = true from rfl, hlt1, ↓reduceIte]
      exact flagsRefine_setStatus σ.rflags _ _ _ _ _ _
    · have hne1 : decide ((c : Int) = 1) = false := by
        rw [decide_eq_false_iff_not]; omega
      simp only [Outcome.bind, run_bind, hne1, Bool.false_eq_true, ite_false,
        slice_msb hpos, RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
        RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
        run_RFLAGS, run_liftM_unspec_1, Isa.Is_Zero_mk, Isa.Bit_eq,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
        show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
        show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
        show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
      intro of_ af
      refine ⟨rfl, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _, trivial, trivial, trivial, trivial⟩
      simp only [archShiftFlags, archShiftVal, beq_false_of_ne hc0, beq_false_of_ne hc1,
        Bool.false_eq_true, ite_false]
      refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
      · by_cases hlt : c < w.bits
        · simp only [hlt, ite_true] at hb; cases hb
          rw [setStatus_getLsbD_0, ite_eq_left (by omega)]
        · simp [hlt] at hb
      · cases hb; exact setStatus_getLsbD_6 σ.rflags _ _ _ _ _ _
      · cases hb; exact setStatus_getLsbD_7 σ.rflags _ _ _ _ _ _

/-! ## Rotates (`ROL`, `ROR`) -/

private theorem rotateLeft_eq_archRotateVal (w : Width) (v : Word) (c : Nat) :
    (archBv w v).rotateLeft (c % w.bits) = archRotateVal .rol w v c := by
  have hpos := width_bits_pos' w
  let r := c % w.bits
  have hrlt : r < w.bits := Nat.mod_lt c hpos
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [archRotateVal]
  change ((archBv w v).rotateLeft r).getLsbD i =
    (if (r == 0) = true then archBv w v else archBv w v <<< r ||| archBv w v >>> (w.bits - r)).getLsbD i
  by_cases hr0 : r = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hr0), BitVec.getLsbD_rotateLeft, hr0]
    simp [hi]
  · rw [ite_eq_right (by simp [hr0]), BitVec.getLsbD_rotateLeft, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, decide_eq_true hi, Bool.true_and,
        Nat.mod_eq_of_lt hrlt]
    by_cases hlt : i < r
    · simp [hlt]
    · have hge : (archBv w v).getLsbD (w.bits - r + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hlt, hge]

private theorem rotateRight_eq_archRotateVal (w : Width) (v : Word) (c : Nat) :
    (archBv w v).rotateRight (c % w.bits) = archRotateVal .ror w v c := by
  have hpos := width_bits_pos' w
  let r := c % w.bits
  have hrlt : r < w.bits := Nat.mod_lt c hpos
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [archRotateVal]
  change ((archBv w v).rotateRight r).getLsbD i =
    (if (r == 0) = true then archBv w v else archBv w v >>> r ||| archBv w v <<< (w.bits - r)).getLsbD i
  by_cases hr0 : r = 0
  · rw [ite_eq_left (beq_iff_eq.mpr hr0), BitVec.getLsbD_rotateRight, hr0]
    simp [hi]
  · rw [ite_eq_right (by simp [hr0]), BitVec.getLsbD_rotateRight, BitVec.getLsbD_or,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and,
        Nat.mod_eq_of_lt hrlt]
    by_cases hlt : i < w.bits - r
    · simp [hlt, Nat.add_comm]
    · have hge : (archBv w v).getLsbD (r + i) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [hlt, hge]

private theorem archShiftCount_eq_rol_cond (w : Width) (cnt : Word) :
    (archShiftCount w cnt : Int) =
      if IsaEq.eq (w.bits : Int) 64 then
        Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 cnt⟩ : Bits) 0 6)
      else
        Isa.Unsigned (Sliceable.slice (⟨8, archBv .w8 cnt⟩ : Bits) 0 5) := by
  rw [archShiftCount_eq_sdm w cnt]
  cases w <;> rfl

/-- `IxCC` `ROL` (`archRotateVal .rol` + `archRotateFlags .rol`) matches Intel SDM XML `Instr_ROL`
for all 4 widths and all masked counts (preserving `ZF` and `SF`). -/
theorem ixcc_matches_sdm_rol (w : Width) (v cnt : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) :
    let c := archShiftCount w cnt
    ((Instr_ROL (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 cnt⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archRotateVal .rol w v c⟩ ∧
        FlagsRefine (archRotateFlags .rol w v c fl) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  dsimp only
  have hcnt := archShiftCount_eq_rol_cond w cnt
  generalize archShiftCount w cnt = c at hcnt ⊢
  have hpos := width_bits_pos' w
  have hmod : Isa.mod (c : Int) (w.bits : Int) = .ok ((c % w.bits : Nat) : Int) := by
    have hcond : (0 : Int) ≤ (c : Int) ∧ (0 : Int) < (w.bits : Int) :=
      ⟨Int.natCast_nonneg c, by omega⟩
    simp only [Isa.mod, hcond.1, hcond.2, and_self, ite_true, Int.natCast_emod]
  have hrot := rotateLeft_eq_archRotateVal w v c
  unfold Instr_ROL; dsimp only; rw [← hcnt]
  by_cases hc1 : c = 1
  · subst hc1
    have hxor : Logic.xor (⟨1, BitVec.ofBool (archRotateVal .rol w v 1).msb⟩ : Bits)
        ⟨1, BitVec.ofBool ((archRotateVal .rol w v 1).getLsbD 0)⟩ =
        ⟨1, BitVec.ofBool ((archRotateVal .rol w v 1).msb ^^ (archRotateVal .rol w v 1).getLsbD 0)⟩ := by
      cases (archRotateVal .rol w v 1).msb <;> cases (archRotateVal .rol w v 1).getLsbD 0 <;> rfl
    simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
      Isa.Rotate_Left, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide,
      show decide (((1 : Nat) : Int) = 1) = true from rfl, ↓reduceIte]
    simp only [Outcome.bind, slice_msb hpos, show (0 : Int) = ((0 : Nat) : Int) from rfl,
      slice_bit, hxor, run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
      show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
      setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All]
    refine ⟨trivial, ?_, ?_⟩
    · simp only [archRotateFlags, show (1 % w.bits == 0) = false by cases w <;> decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := fun b hb => ?_ }
      · cases hb; rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl
      · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
        exact hfl.zf b hb
      · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
        exact hfl.sf b hb
      · cases hb
        rw [setFlag_getLsbD 0 11 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 11 _ _ (by decide), ite_eq_left rfl]
    · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]
  · have hne1 : decide ((c : Int) = 1) = false := by rw [decide_eq_false_iff_not]; omega
    by_cases hc0 : c = 0
    · subst hc0
      simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
        Isa.Rotate_Left, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide, hne1,
        Bool.false_eq_true, ite_false]
      refine ⟨rfl, ?_, rfl⟩
      simp only [archRotateFlags, Nat.zero_mod, beq_self_eq_true, ite_true]
      exact { cf := nofun, zf := hfl.zf, sf := hfl.sf, of_ := nofun }
    · have hne0 : decide ((c : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
      simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
        Isa.Rotate_Left, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide, hne1, hne0,
        Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      simp only [show (0 : Int) = ((0 : Nat) : Int) from rfl, slice_bit,
        run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.bind, Outcome.All]
      intro of_
      refine ⟨trivial, ?_, ?_⟩
      · simp only [archRotateFlags, beq_false_of_ne hc1]
        by_cases hm0 : c % w.bits = 0
        · simp only [hm0, beq_self_eq_true, ite_true]
          refine { cf := nofun, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
          · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.zf b hb
          · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.sf b hb
        · simp only [beq_false_of_ne hm0]
          refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
          · cases hb; rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl
          · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.zf b hb
          · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.sf b hb
      · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]

/-- `IxCC` `ROR` (`archRotateVal .ror` + `archRotateFlags .ror`) matches Intel SDM XML `Instr_ROR`
for all 4 widths and all masked counts (preserving `ZF` and `SF`). -/
theorem ixcc_matches_sdm_ror (w : Width) (v cnt : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) :
    let c := archShiftCount w cnt
    ((Instr_ROR (w.bits : Int) ⟨w.bits, archBv w v⟩ ⟨8, archBv .w8 cnt⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archRotateVal .ror w v c⟩ ∧
        FlagsRefine (archRotateFlags .ror w v c fl) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  dsimp only
  have hcnt := archShiftCount_eq_rol_cond w cnt
  generalize archShiftCount w cnt = c at hcnt ⊢
  have hpos := width_bits_pos' w
  have hmod : Isa.mod (c : Int) (w.bits : Int) = .ok ((c % w.bits : Nat) : Int) := by
    have hcond : (0 : Int) ≤ (c : Int) ∧ (0 : Int) < (w.bits : Int) :=
      ⟨Int.natCast_nonneg c, by omega⟩
    simp only [Isa.mod, hcond.1, hcond.2, and_self, ite_true, Int.natCast_emod]
  have hrot := rotateRight_eq_archRotateVal w v c
  unfold Instr_ROR; dsimp only; rw [← hcnt]
  by_cases hc1 : c = 1
  · subst hc1
    have hsub2 : ((w.bits : Int) - (2 : Int)) = ((w.bits - 2 : Nat) : Int) := by cases w <;> decide
    have hxor : Logic.xor (⟨1, BitVec.ofBool (archRotateVal .ror w v 1).msb⟩ : Bits)
        ⟨1, BitVec.ofBool ((archRotateVal .ror w v 1).getLsbD (w.bits - 2))⟩ =
        ⟨1, BitVec.ofBool ((archRotateVal .ror w v 1).msb ^^ (archRotateVal .ror w v 1).getLsbD (w.bits - 2))⟩ := by
      cases (archRotateVal .ror w v 1).msb <;> cases (archRotateVal .ror w v 1).getLsbD (w.bits - 2) <;> rfl
    simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
      Isa.Rotate_Right, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide,
      show decide (((1 : Nat) : Int) = 1) = true from rfl, ↓reduceIte]
    simp only [Outcome.bind, slice_msb hpos, hsub2, slice_bit, hxor,
      run_RFLAGS, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
      show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
      show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All]
    refine ⟨trivial, ?_, ?_⟩
    · simp only [archRotateFlags, show (1 % w.bits == 0) = false by cases w <;> decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := fun b hb => ?_ }
      · cases hb; rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl
      · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
        exact hfl.zf b hb
      · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
        exact hfl.sf b hb
      · cases hb
        rw [setFlag_getLsbD 0 11 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 11 _ _ (by decide), ite_eq_left rfl]
    · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
          setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]
  · have hne1 : decide ((c : Int) = 1) = false := by rw [decide_eq_false_iff_not]; omega
    by_cases hc0 : c = 0
    · subst hc0
      simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
        Isa.Rotate_Right, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide, hne1,
        Bool.false_eq_true, ite_false]
      refine ⟨rfl, ?_, rfl⟩
      simp only [archRotateFlags, Nat.zero_mod, beq_self_eq_true, ite_true]
      exact { cf := nofun, zf := hfl.zf, sf := hfl.sf, of_ := nofun }
    · have hne0 : decide ((c : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
      simp only [run_bind, Outcome.bind, hmod, run_lift_ok,
        Isa.Rotate_Right, checked_eq, Int.toNat_natCast, hrot, IsaEq.eq_decide, hne1, hne0,
        Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
      simp only [slice_msb hpos, run_RFLAGS, run_liftM_unspec_1, RFLAGS_Type.set_OF, RFLAGS_Type.set_CF,
        show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
        show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
        setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.bind, Outcome.All]
      intro of_
      refine ⟨trivial, ?_, ?_⟩
      · simp only [archRotateFlags, beq_false_of_ne hc1]
        by_cases hm0 : c % w.bits = 0
        · simp only [hm0, beq_self_eq_true, ite_true]
          refine { cf := nofun, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
          · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.zf b hb
          · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.sf b hb
        · simp only [beq_false_of_ne hm0]
          refine { cf := fun b hb => ?_, zf := fun b hb => ?_, sf := fun b hb => ?_, of_ := nofun }
          · cases hb; rw [setFlag_getLsbD 0 0 _ _ (by decide)]; rfl
          · rw [setFlag_getLsbD 0 6 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 6 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.zf b hb
          · rw [setFlag_getLsbD 0 7 _ _ (by decide), ite_eq_right (by decide),
                setFlag_getLsbD 11 7 _ _ (by decide), ite_eq_right (by decide)]
            exact hfl.sf b hb
      · rw [setFlag_getLsbD 0 18 _ _ (by decide), ite_eq_right (by decide),
            setFlag_getLsbD 11 18 _ _ (by decide), ite_eq_right (by decide)]

/-! ## Multiply (`IMUL`, `MUL`) -/

private theorem bv_ofInt_mul (n : Nat) (a b : BitVec n) :
    BitVec.ofInt n (a.toInt * b.toInt) = a * b := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_mul]

/-- `IxCC` 2/3-operand `IMUL` (`archBv w (l * r)` + `archMulFlags`) exactly matches
Intel SDM XML `Instr_IMUL_SINGLE` at all widths (`w16`/`w32`/`w64`). -/
theorem ixcc_matches_sdm_imul_single (w : Width) (l r : Word) (σ : St) :
    ((Instr_IMUL_SINGLE (w.bits : Int) ⟨w.bits, archBv w l⟩ ⟨w.bits, archBv w r⟩).run σ).All
      (fun (res, σ') =>
        res = ⟨w.bits, archBv w (l * r)⟩ ∧
        FlagsRefine (archMulFlags w l r) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  have hmul : archBv w (l * r) = archBv w l * archBv w r := by
    apply BitVec.eq_of_toNat_eq
    simp only [archBv, UInt64.toBitVec_mul, BitVec.toNat_setWidth, BitVec.toNat_mul]
    have hdiv : 2 ^ w.bits ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by cases w <;> decide)
    rw [Nat.mod_mod_of_dvd _ hdiv, Nat.mul_mod]
  have hov : (if decide ((archBv w l * archBv w r).toInt = (archBv w l).toInt * (archBv w r).toInt)
      then Isa.bv 1 0x0 else Isa.bv 1 0x1) =
      ⟨1, BitVec.ofBool (decide ((archBv w l * archBv w r).toInt ≠ (archBv w l).toInt * (archBv w r).toInt))⟩ := by
    by_cases h : (archBv w l * archBv w r).toInt = (archBv w l).toInt * (archBv w r).toInt
    · rw [decide_eq_true h, decide_eq_false (not_not_intro h)]; rfl
    · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, decide_eq_true h]; rfl
  simp only [Instr_IMUL_SINGLE, Isa.Signed_mk, Sliceable.slice_int,
    Int.toNat_natCast, Int.shiftRight_zero,
    bv_ofInt_mul, IsaEq.eq_decide, hov,
    run_bind, Outcome.bind, run_RFLAGS, run_liftM_unspec_1,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, run_pure, Outcome.All, setStatus_eq]
  intro sf zf af pf
  refine ⟨by rw [hmul], ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
  refine { cf := fun b hb => ?_, zf := nofun, sf := nofun, of_ := fun b hb => ?_ }
  · simp only [archMulFlags] at hb; cases hb; exact setStatus_getLsbD_0 σ.rflags _ _ _ _ _ _
  · simp only [archMulFlags] at hb; cases hb; exact setStatus_getLsbD_11 σ.rflags _ _ _ _ _ _

/-- `IxCC` 1-operand unsigned `MUL` (`archUmul` + `archUmulFlags`) exactly matches Intel SDM XML
`Instr_MUL` at `w32` and `w64` (updating `RAX := lo`, `RDX := hi`, `CF = OF = (hi ≠ 0)`). -/
theorem ixcc_matches_sdm_mul (w : Width) (hw : w = .w32 ∨ w = .w64) (factor : Word)
    (st : SpecState) (σ : St) (hrel : RelSpec st σ) :
    let (lo, hi) := archUmul w factor (st.gprs .rax)
    ((Instr_MUL (w.bits : Int) ⟨w.bits, archBv w factor⟩).run σ).All
      (fun (_, σ') =>
        σ'.gpr (gprIndex .rax) = ((archWriteReg st w .rax lo).gprs .rax).toBitVec ∧
        σ'.gpr (gprIndex .rdx) = ((archWriteReg st w .rdx hi).gprs .rdx).toBitVec ∧
        FlagsRefine (archUmulFlags hi.toNat) σ'.rflags ∧
        σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18) := by
  have htr : ∀ x : Word, (archTrunc w x).toNat = (archBv w x).toNat := by
    intro x
    change (archTrunc w x).toBitVec.toNat = (archBv w x).toNat
    rw [archTrunc_toBitVec, BitVec.toNat_setWidth]
    have hlt : (archBv w x).toNat < 2 ^ 64 := by
      have := (archBv w x).isLt
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at this ⊢ <;> omega
    exact Nat.mod_eq_of_lt hlt
  have hrax : σ.gpr 0 = (st.gprs .rax).toBitVec := hrel.gpr .rax
  let prod := (archBv w (st.gprs .rax)).toNat * (archBv w factor).toNat
  have hprodComm : (archTrunc w factor).toNat * (archTrunc w (st.gprs .rax)).toNat = prod := by
    rw [htr, htr, Nat.mul_comm]
  have hhiLt : prod / 2 ^ w.bits < 2 ^ w.bits := by
    have ha := (archBv w (st.gprs .rax)).isLt
    have hb := (archBv w factor).isLt
    exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' ha hb)
  have hhiLt64 : prod / 2 ^ w.bits < 2 ^ 64 := by
    rcases hw with rfl | rfl <;> dsimp [Width.bits] at hhiLt ⊢ <;> omega
  have hloLt64 : prod % 2 ^ w.bits < 2 ^ 64 := by
    have h1 := Nat.mod_lt prod (show 0 < 2 ^ w.bits by rcases hw with rfl | rfl <;> decide)
    rcases hw with rfl | rfl <;> dsimp [Width.bits] at h1 ⊢ <;> omega
  have hloEq : BitVec.ofInt w.bits (((archBv w (st.gprs .rax)).toNat : Int) * (archBv w factor).toNat) =
      archBv w (UInt64.ofNat (prod % 2 ^ w.bits)) := by
    rw [← Int.natCast_mul, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [archBv_eq w (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
    rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hloLt64, Nat.mod_mod]
  have hhiEq : BitVec.ofInt w.bits ((((archBv w (st.gprs .rax)).toNat : Int) * (archBv w factor).toNat) >>> w.bits) =
      archBv w (UInt64.ofNat (prod / 2 ^ w.bits)) := by
    rw [← Int.natCast_mul]
    have hsr : ((prod : Int) >>> w.bits) = ((prod / 2 ^ w.bits : Nat) : Int) := by
      change Int.shiftRight (Int.ofNat prod) w.bits = _
      simp only [Int.shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    rw [hsr, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [archBv_eq w (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
    rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hhiLt64]
  have hhiZero : (archBv w (UInt64.ofNat (prod / 2 ^ w.bits)) == 0) =
      !(decide ((UInt64.ofNat (prod / 2 ^ w.bits)).toNat != 0)) := by
    apply bool_eq_of_iff
    have hnat : (archBv w (UInt64.ofNat (prod / 2 ^ w.bits))).toNat = prod / 2 ^ w.bits := by
      rw [archBv_eq w (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hhiLt64, Nat.mod_eq_of_lt hhiLt]
    have hunat : (UInt64.ofNat (prod / 2 ^ w.bits)).toNat = prod / 2 ^ w.bits := by
      change (UInt64.ofNat (prod / 2 ^ w.bits)).toBitVec.toNat = _
      rw [u64_ofNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhiLt64]
    rw [hunat]
    constructor
    · intro h
      have hz := congrArg BitVec.toNat (beq_iff_eq.mp h)
      rw [hnat, show (0 : BitVec w.bits).toNat = 0 from rfl] at hz
      simp [hz]
    · intro h
      have h0 : prod / 2 ^ w.bits = 0 := by
        cases hq : prod / 2 ^ w.bits with
        | zero => rfl
        | succ m =>
          have : decide ((Nat.succ m != 0) = true) = true := rfl
          rw [hq, this] at h; cases h
      exact beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hnat, h0]; rfl))
  have hov : (if (archBv w (UInt64.ofNat (prod / 2 ^ w.bits)) == 0) = true then Isa.bv 1 0x0 else Isa.bv 1 0x1) =
      ⟨1, BitVec.ofBool (decide ((UInt64.ofNat (prod / 2 ^ w.bits)).toNat != 0))⟩ := by
    rw [hhiZero]
    cases decide ((UInt64.ofNat (prod / 2 ^ w.bits)).toNat != 0) <;> rfl
  have hbranch : (IsaEq.eq (w.bits : Int) 8 = false) ∧
      ((IsaEq.eq (w.bits : Int) 16 || IsaEq.eq (w.bits : Int) 32 || IsaEq.eq (w.bits : Int) 64) = true) := by
    rcases hw with rfl | rfl <;> decide
  have h0m' : ((0 : Nat) : Int) * (w.bits : Int) = 0 := Int.zero_mul _
  have h1m : (1 : Int) * (w.bits : Int) = (w.bits : Int) := Int.one_mul _
  simp only [Instr_MUL, RAX, RDX, RAX_write, RDX_write, gprRead, gprWrite,
    run_bind, run_get, run_pure, Outcome.bind, hrax,
    Sliceable.slice_mk, Isa.Unsigned_mk, Sliceable.slice_int,
    Int.toNat_natCast, BitVec.ushiftRight_zero,
    Int.shiftRight_zero, hbranch.1, hbranch.2, Bool.false_eq_true, ite_false, ite_true,
    h0m', h1m, show ((st.gprs .rax).toBitVec.setWidth w.bits) = archBv w (st.gprs .rax) from rfl,
    hloEq, hhiEq, Merge_GPR_eq w, Bits.as_mk, run_lift_ok, run_modify,
    Isa.Is_Zero_mk, hov, run_RFLAGS, run_liftM_unspec_1,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
    RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl,
    show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl,
    show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl,
    show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
    setSlice_bit, getLsbD_ofBool_0, run_RFLAGS_write, Outcome.All, setStatus_eq,
    archUmul, hprodComm]
  intro sf zf af pf
  refine ⟨?_, ?_, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
  · simp only [gprIndex, update]
    rw [archWriteReg_toBitVec]; rcases hw with rfl | rfl <;> rfl
  · simp only [gprIndex, update]
    rw [archWriteReg_toBitVec]; rcases hw with rfl | rfl <;> rfl
  · refine { cf := fun b hb => ?_, zf := nofun, sf := nofun, of_ := fun b hb => ?_ }
    · simp only [archUmulFlags] at hb; cases hb; exact setStatus_getLsbD_0 σ.rflags _ _ _ _ _ _
    · simp only [archUmulFlags] at hb; cases hb; exact setStatus_getLsbD_11 σ.rflags _ _ _ _ _ _

/-! ## Divide (`DIV`, `IDIV`) — Normal Execution & Exact `#DE` Fault Equivalence -/

private theorem nat_testBit_mul_pow2_add (a b c k : Nat) (hb : b < 2 ^ c) :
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

private theorem bv_append_toNat (n : Nat) (hi lo : BitVec n) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ n + lo.toNat := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [BitVec.toNat_append, Nat.testBit_or, Nat.testBit_shiftLeft,
      nat_testBit_mul_pow2_add hi.toNat lo.toNat n k lo.isLt]
  by_cases hlt : k < n
  · simp [hlt, show ¬ (n ≤ k) by omega]
  · have hlo0 : lo.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lo.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hlt, show n ≤ k by omega, hlo0]

private theorem bv_append_toInt (n : Nat) (hn : 0 < n) (hi lo : BitVec n) :
    (hi ++ lo).toInt = hi.toInt * ((2 ^ n : Nat) : Int) + (lo.toNat : Int) := by
  have h1 := bv_append_toNat n hi lo
  have hmsb : (hi ++ lo).msb = hi.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    have : ¬ (n + n - 1 < n) := by omega
    simp [this, show n + n - 1 - n = n - 1 by omega]
  rw [BitVec.toInt_eq_msb_cond, BitVec.toInt_eq_msb_cond, hmsb, h1]
  have hpow : ((2 ^ (n + n) : Nat) : Int) = ((2 ^ n : Nat) : Int) * ((2 ^ n : Nat) : Int) := by
    rw [Nat.pow_add]; push_cast; rfl
  cases hi.msb
  · simp [Int.natCast_add, Int.natCast_mul]
  · simp only [ite_true, Int.natCast_add, Int.natCast_mul, hpow]
    rw [Int.sub_mul]
    omega

private theorem slice_64_0_32 (x : BitVec 64) :
    Sliceable.slice (⟨64, x⟩ : Bits) (0 : Int) (32 : Int) = ⟨32, x.setWidth 32⟩ := by
  simp only [Sliceable.slice_mk, show Int.toNat 0 = 0 from rfl, BitVec.ushiftRight_zero]; rfl

private theorem slice_int_32 (x s : Int) :
    Sliceable.slice x s (32 : Int) = ⟨32, BitVec.ofInt 32 (x >>> s.toNat)⟩ := rfl

private theorem slice_int_64 (x s : Int) :
    Sliceable.slice x s (64 : Int) = ⟨64, BitVec.ofInt 64 (x >>> s.toNat)⟩ := rfl

private theorem zero_extend_64 (b : Bits) :
    Isa.Zero_Extend b (64 : Int) = ⟨64, b.v.setWidth 64⟩ := rfl

private theorem mergeRegVal_w64 (old : BitVec 64) (v : Word) :
    mergeRegVal .w64 old (archBv .w64 v) = v.toBitVec := by
  simp [mergeRegVal, archBv, Width.bits]

/-- `IxCC` unsigned `DIV` (`archDiv`) matches Intel SDM XML `Instr_DIV` at `w32` and `w64`
on BOTH `#DE` faults (divisor zero or `hi ≥ divisor`) AND normal quotient/remainder results! -/
theorem ixcc_matches_sdm_div (w : Width) (hw : w = .w32 ∨ w = .w64) (divisor : Word)
    (st : SpecState) (σ : St) (hrel : RelSpec st σ) :
    match archDiv w divisor (st.gprs .rax) (st.gprs .rdx) with
    | .error .divideError =>
        (Instr_DIV (w.bits : Int) ⟨w.bits, archBv w divisor⟩).run σ = .exc 0
    | .ok (q, r) =>
        ((Instr_DIV (w.bits : Int) ⟨w.bits, archBv w divisor⟩).run σ).All
          (fun (_, σ') =>
            σ'.gpr (gprIndex .rax) = ((archWriteReg st w .rax q).gprs .rax).toBitVec ∧
            σ'.gpr (gprIndex .rdx) = ((archWriteReg st w .rdx r).gprs .rdx).toBitVec ∧
            σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18)
    | .error _ => True := by
  have htr : ∀ x : Word, (archTrunc w x).toNat = (archBv w x).toNat := by
    intro x
    change (archTrunc w x).toBitVec.toNat = (archBv w x).toNat
    rw [archTrunc_toBitVec, BitVec.toNat_setWidth]
    have hlt : (archBv w x).toNat < 2 ^ 64 := by
      have := (archBv w x).isLt
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at this ⊢ <;> omega
    exact Nat.mod_eq_of_lt hlt
  have hrax : σ.gpr 0 = (st.gprs .rax).toBitVec := hrel.gpr .rax
  have hrdx : σ.gpr 2 = (st.gprs .rdx).toBitVec := hrel.gpr .rdx
  let d := (archBv w divisor).toNat
  let hi := (archBv w (st.gprs .rdx)).toNat
  let lo := (archBv w (st.gprs .rax)).toNat
  let dvd := hi * 2 ^ w.bits + lo
  have hdvdHi : BitVec.ofInt w.bits ((dvd : Int) >>> w.bits) = archBv w (st.gprs .rdx) := by
    have hsr : ((dvd : Int) >>> w.bits) = ((dvd / 2 ^ w.bits : Nat) : Int) := by
      change Int.shiftRight (Int.ofNat dvd) w.bits = _
      simp only [Int.shiftRight, Nat.shiftRight_eq_div_pow]; rfl
    have hdiv : dvd / 2 ^ w.bits = hi := by
      have hpos : 0 < 2 ^ w.bits := by rcases hw with rfl | rfl <;> decide
      have hloLt := (archBv w (st.gprs .rax)).isLt
      simp only [dvd]
      rw [Nat.mul_comm hi, Nat.mul_add_div hpos, Nat.div_eq_of_lt hloLt, Nat.add_zero]
    rw [hsr, hdiv, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (archBv w (st.gprs .rdx)).isLt]
  have hdivEq : ∀ (a b : Nat), Isa.Truncated_Divide (a : Int) (b : Int) = ((a / b : Nat) : Int) := by
    intro a b; rfl
  have hremEq : ∀ (a b : Nat), Isa.Truncated_Remainder (a : Int) (b : Int) = ((a % b : Nat) : Int) := by
    intro a b; rfl
  rcases hw with rfl | rfl
  · -- w32
    have hdivU : Isa.Unsigned (⟨Width.w32.bits, archBv .w32 divisor⟩ : Bits) = (d : Int) := rfl
    have hcat : (((⟨32, (σ.gpr 2).setWidth 32⟩ : Bits) ++ ⟨32, (σ.gpr 0).setWidth 32⟩)) =
        ⟨Width.w32.bits + Width.w32.bits, (archBv .w32 (st.gprs .rdx)) ++ (archBv .w32 (st.gprs .rax))⟩ := by
      simp only [hrax, hrdx, archBv, Width.bits]; rfl
    have hdvdEq : Isa.Unsigned ((⟨32, (σ.gpr 2).setWidth 32⟩ : Bits) ++ ⟨32, (σ.gpr 0).setWidth 32⟩) = (dvd : Int) := by
      rw [hcat, Isa.Unsigned_mk, bv_append_toNat]
    have hdvdHiU : Isa.Unsigned ⟨32, BitVec.ofInt 32 ((dvd : Int) >>> Int.toNat 32)⟩ = (hi : Int) := by
      have h1 : BitVec.ofInt 32 ((dvd : Int) >>> Int.toNat 32) = (archBv .w32 (st.gprs .rdx) : BitVec 32) := hdvdHi
      rw [Isa.Unsigned_mk, h1]; rfl
    simp only [archDiv, htr]
    by_cases hd0 : d = 0
    · have hd0' : decide ((d : Int) = 0) = true := by rw [decide_eq_true_eq]; omega
      simp only [show (archBv .w32 divisor).toNat = 0 from hd0, beq_self_eq_true, Bool.true_or, ite_true]
      simp only [Instr_DIV, show (Width.w32.bits : Int) = 32 from rfl,
        EDX, EAX, RDX, RAX, gprRead, run_bind, run_get, run_pure,
        Outcome.bind, slice_64_0_32, IsaEq.eq_decide,
        show decide ((32 : Int) = 8) = false from rfl,
        show decide ((32 : Int) = 16) = false from rfl,
        decide_true, Bool.false_eq_true, ↓reduceIte,
        hdivU, hd0', Report_Divide_Error, run_liftM_raise, DE_Exception]
    · by_cases hov : d ≤ hi
      · have hne0 : decide ((d : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
        have hge : decide ((hi : Int) ≥ (d : Int)) = true := by
          rw [decide_eq_true_eq]; omega
        have hhov : decide ((archBv .w32 divisor).toNat ≤ (archBv .w32 (st.gprs .rdx)).toNat) = true :=
          decide_eq_true hov
        simp only [show ((archBv .w32 divisor).toNat == 0) = false from beq_false_of_ne hd0,
          Bool.false_or, hhov, ite_true]
        simp only [Instr_DIV, show (Width.w32.bits : Int) = 32 from rfl,
          EDX, EAX, RDX, RAX, gprRead, run_bind, run_get, run_pure,
          Outcome.bind, slice_64_0_32, IsaEq.eq_decide,
          show decide ((32 : Int) = 8) = false from rfl,
          show decide ((32 : Int) = 16) = false from rfl,
          decide_true, Bool.false_eq_true, ↓reduceIte,
          hdivU, hdvdEq, hne0, slice_int_32, hdvdHiU, hge,
          Report_Divide_Error, run_liftM_raise, DE_Exception]
      · have hne0 : decide ((d : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
        have hlt : decide ((hi : Int) ≥ (d : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        have hhov : decide ((archBv .w32 divisor).toNat ≤ (archBv .w32 (st.gprs .rdx)).toNat) = false :=
          decide_eq_false hov
        have hqLt : dvd / d < 2 ^ 32 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]
          have hloLt : lo < 2 ^ 32 := (archBv .w32 (st.gprs .rax)).isLt
          have h1 : hi + 1 ≤ d := by omega
          have h2 := Nat.mul_le_mul_right (2 ^ 32) h1
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at h2
          simp only [dvd, Width.bits]; omega
        have hrLt : dvd % d < 2 ^ 32 := by
          have h1 := Nat.mod_lt dvd (show 0 < d by omega)
          have hdLt : d < 2 ^ 32 := (archBv .w32 divisor).isLt
          omega
        have hqBv : BitVec.ofInt 32 ((dvd / d : Nat) : Int) = archBv .w32 (UInt64.ofNat (dvd / d)) := by
          rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
          rw [archBv_eq .w32 (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
          dsimp only [Width.bits]
          rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show dvd / d < 2 ^ 64 by omega), Nat.mod_eq_of_lt hqLt]
        have hrBv : BitVec.ofInt 32 ((dvd % d : Nat) : Int) = archBv .w32 (UInt64.ofNat (dvd % d)) := by
          rw [BitVec.ofInt_natCast]; apply BitVec.eq_of_toNat_eq
          rw [archBv_eq .w32 (UInt64.ofNat _), u64_ofNat_toBitVec, BitVec.toNat_ofNat]
          dsimp only [Width.bits]
          rw [BitVec.toNat_setWidth (x := BitVec.ofNat 64 _), BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (show dvd % d < 2 ^ 64 by omega), Nat.mod_eq_of_lt hrLt]
        simp only [show ((archBv .w32 divisor).toNat == 0) = false from beq_false_of_ne hd0,
          Bool.false_or, hhov, Bool.false_eq_true, ↓reduceIte]
        simp only [Instr_DIV, show (Width.w32.bits : Int) = 32 from rfl,
          EDX, EAX, EDX_write, EAX_write, RDX, RAX, RDX_write, RAX_write,
          gprRead, gprWrite, run_bind, run_get, run_pure, Outcome.bind,
          slice_64_0_32, IsaEq.eq_decide,
          show decide ((32 : Int) = 8) = false from rfl, show decide ((32 : Int) = 16) = false from rfl,
          decide_true, Bool.false_eq_true, ↓reduceIte,
          hdivU, hdvdEq, hne0, slice_int_32, hdvdHiU, hlt, hdivEq, hremEq,
          show Int.toNat 0 = 0 from rfl, Int.shiftRight_zero, hqBv, hrBv, zero_extend_64,
          Bits.as_mk, run_lift_ok, run_modify]
        simp only [run_RFLAGS, run_liftM_unspec_1,
          RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
          RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
          show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
          show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
          show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
          setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, setStatus_eq]
        intro of_ sf zf af pf cf
        refine ⟨?_, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
  · -- w64
    have hdivU : Isa.Unsigned (⟨Width.w64.bits, archBv .w64 divisor⟩ : Bits) = (d : Int) := rfl
    have hcat : (((⟨64, σ.gpr 2⟩ : Bits) ++ ⟨64, σ.gpr 0⟩)) =
        ⟨Width.w64.bits + Width.w64.bits, (archBv .w64 (st.gprs .rdx)) ++ (archBv .w64 (st.gprs .rax))⟩ := by
      simp only [hrax, hrdx, archBv, Width.bits]; rfl
    have hdvdEq : Isa.Unsigned ((⟨64, σ.gpr 2⟩ : Bits) ++ ⟨64, σ.gpr 0⟩) = (dvd : Int) := by
      rw [hcat, Isa.Unsigned_mk, bv_append_toNat]
    have hdvdHiU : Isa.Unsigned ⟨64, BitVec.ofInt 64 ((dvd : Int) >>> Int.toNat 64)⟩ = (hi : Int) := by
      have h1 : BitVec.ofInt 64 ((dvd : Int) >>> Int.toNat 64) = (archBv .w64 (st.gprs .rdx) : BitVec 64) := hdvdHi
      rw [Isa.Unsigned_mk, h1]; rfl
    simp only [archDiv, htr]
    by_cases hd0 : d = 0
    · have hd0' : decide ((d : Int) = 0) = true := by rw [decide_eq_true_eq]; omega
      simp only [show (archBv .w64 divisor).toNat = 0 from hd0, beq_self_eq_true, Bool.true_or, ite_true]
      simp only [Instr_DIV, show (Width.w64.bits : Int) = 64 from rfl,
        RDX, RAX, gprRead, run_bind, run_get, run_pure,
        Outcome.bind, IsaEq.eq_decide,
        show decide ((64 : Int) = 8) = false from rfl,
        show decide ((64 : Int) = 16) = false from rfl,
        show decide ((64 : Int) = 32) = false from rfl,
        decide_true, Bool.false_eq_true, ↓reduceIte,
        hdivU, hd0', Report_Divide_Error, run_liftM_raise, DE_Exception]
    · by_cases hov : d ≤ hi
      · have hne0 : decide ((d : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
        have hge : decide ((hi : Int) ≥ (d : Int)) = true := by
          rw [decide_eq_true_eq]; omega
        have hhov : decide ((archBv .w64 divisor).toNat ≤ (archBv .w64 (st.gprs .rdx)).toNat) = true :=
          decide_eq_true hov
        simp only [show ((archBv .w64 divisor).toNat == 0) = false from beq_false_of_ne hd0,
          Bool.false_or, hhov, ite_true]
        simp only [Instr_DIV, show (Width.w64.bits : Int) = 64 from rfl,
          RDX, RAX, gprRead, run_bind, run_get, run_pure,
          Outcome.bind, IsaEq.eq_decide,
          show decide ((64 : Int) = 8) = false from rfl,
          show decide ((64 : Int) = 16) = false from rfl,
          show decide ((64 : Int) = 32) = false from rfl,
          decide_true, Bool.false_eq_true, ↓reduceIte,
          hdivU, hdvdEq, hne0, slice_int_64, hdvdHiU, hge,
          Report_Divide_Error, run_liftM_raise, DE_Exception]
      · have hne0 : decide ((d : Int) = 0) = false := by rw [decide_eq_false_iff_not]; omega
        have hlt : decide ((hi : Int) ≥ (d : Int)) = false := by
          rw [decide_eq_false_iff_not]; omega
        have hhov : decide ((archBv .w64 divisor).toNat ≤ (archBv .w64 (st.gprs .rdx)).toNat) = false :=
          decide_eq_false hov
        have hqBv : BitVec.ofInt 64 ((dvd / d : Nat) : Int) = (UInt64.ofNat (dvd / d)).toBitVec := by
          rw [BitVec.ofInt_natCast]; rfl
        have hrBv : BitVec.ofInt 64 ((dvd % d : Nat) : Int) = (UInt64.ofNat (dvd % d)).toBitVec := by
          rw [BitVec.ofInt_natCast]; rfl
        simp only [show ((archBv .w64 divisor).toNat == 0) = false from beq_false_of_ne hd0,
          Bool.false_or, hhov, Bool.false_eq_true, ↓reduceIte]
        simp only [Instr_DIV, show (Width.w64.bits : Int) = 64 from rfl,
          RDX, RAX, RDX_write, RAX_write,
          gprRead, gprWrite, run_bind, run_get, run_pure, Outcome.bind,
          IsaEq.eq_decide,
          show decide ((64 : Int) = 8) = false from rfl, show decide ((64 : Int) = 16) = false from rfl,
          show decide ((64 : Int) = 32) = false from rfl, decide_true,
          Bool.false_eq_true, ↓reduceIte,
          hdivU, hdvdEq, hne0, slice_int_64, hdvdHiU, hlt, hdivEq, hremEq,
          show Int.toNat 0 = 0 from rfl, Int.shiftRight_zero, hqBv, hrBv, Bits.as_mk,
          run_lift_ok, run_modify]
        simp only [run_RFLAGS, run_liftM_unspec_1,
          RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
          RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
          show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
          show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
          show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
          setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, setStatus_eq]
        intro of_ sf zf af pf cf
        refine ⟨?_, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
        · rw [archWriteReg_toBitVec, mergeRegVal_w64, show gprIndex .rax = 0 from rfl]; rfl
        · rw [archWriteReg_toBitVec, mergeRegVal_w64, show gprIndex .rdx = 2 from rfl]; rfl

/-- `IxCC` signed `IDIV` (`archIdiv`) matches Intel SDM XML `Instr_IDIV` at `w32` and `w64`
on BOTH `#DE` faults (divisor zero or quotient out of signed range) AND normal results! -/
theorem ixcc_matches_sdm_idiv (w : Width) (hw : w = .w32 ∨ w = .w64) (divisor : Word)
    (st : SpecState) (σ : St) (hrel : RelSpec st σ) :
    match archIdiv w divisor (st.gprs .rax) (st.gprs .rdx) with
    | .error .divideError =>
        (Instr_IDIV (w.bits : Int) ⟨w.bits, archBv w divisor⟩).run σ = .exc 0
    | .ok (q, r) =>
        ((Instr_IDIV (w.bits : Int) ⟨w.bits, archBv w divisor⟩).run σ).All
          (fun (_, σ') =>
            σ'.gpr (gprIndex .rax) = ((archWriteReg st w .rax q).gprs .rax).toBitVec ∧
            σ'.gpr (gprIndex .rdx) = ((archWriteReg st w .rdx r).gprs .rdx).toBitVec ∧
            σ'.rflags.getLsbD 18 = σ.rflags.getLsbD 18)
    | .error _ => True := by
  have htr : ∀ x : Word, (archTrunc w x).toNat = (archBv w x).toNat := by
    intro x
    change (archTrunc w x).toBitVec.toNat = (archBv w x).toNat
    rw [archTrunc_toBitVec, BitVec.toNat_setWidth]
    have hlt : (archBv w x).toNat < 2 ^ 64 := by
      have := (archBv w x).isLt
      rcases hw with rfl | rfl <;> dsimp [Width.bits] at this ⊢ <;> omega
    exact Nat.mod_eq_of_lt hlt
  have hrax : σ.gpr 0 = (st.gprs .rax).toBitVec := hrel.gpr .rax
  have hrdx : σ.gpr 2 = (st.gprs .rdx).toBitVec := hrel.gpr .rdx
  let d := (archBv w divisor).toInt
  let dvd : Int := (archBv w (st.gprs .rdx)).toInt * ((2 ^ w.bits : Nat) : Int) + ((archBv w (st.gprs .rax)).toNat : Int)
  let q := Int.tdiv dvd d
  let r := Int.tmod dvd d
  rcases hw with rfl | rfl
  · -- w32
    have hdivS : Isa.Signed (⟨Width.w32.bits, archBv .w32 divisor⟩ : Bits) = d := rfl
    have hcat : (((⟨32, (σ.gpr 2).setWidth 32⟩ : Bits) ++ ⟨32, (σ.gpr 0).setWidth 32⟩)) =
        ⟨Width.w32.bits + Width.w32.bits, (archBv .w32 (st.gprs .rdx)) ++ (archBv .w32 (st.gprs .rax))⟩ := by
      simp only [hrax, hrdx, archBv, Width.bits]; rfl
    have hdvdEq : Isa.Signed ((⟨32, (σ.gpr 2).setWidth 32⟩ : Bits) ++ ⟨32, (σ.gpr 0).setWidth 32⟩) = dvd := by
      rw [hcat, Isa.Signed_mk, bv_append_toInt Width.w32.bits (by decide)]
    have hpow32 : Isa.pow (2 : Int) ((32 : Int) - 1) = 2147483648 := by decide
    by_cases hd0 : d = 0
    · have hidiv : archIdiv .w32 divisor (st.gprs .rax) (st.gprs .rdx) = .error .divideError := by
        simp only [archIdiv, show (archBv .w32 divisor).toInt = 0 from hd0, beq_self_eq_true, ite_true]
      rw [hidiv]
      simp only [Instr_IDIV, show (Width.w32.bits : Int) = 32 from rfl,
        EDX, EAX, RDX, RAX, gprRead, run_bind, run_get, run_pure,
        Outcome.bind, slice_64_0_32, IsaEq.eq_decide,
        show decide ((32 : Int) = 8) = false from rfl,
        show decide ((32 : Int) = 16) = false from rfl,
        decide_true, Bool.false_eq_true, ↓reduceIte,
        hdivS, hd0, Report_Divide_Error, run_liftM_raise, DE_Exception]
    · have hne0 : decide (d = 0) = false := by rw [decide_eq_false_iff_not]; exact hd0
      by_cases hrange : (-2147483648 : Int) ≤ q ∧ q < 2147483648
      · have hidiv : archIdiv .w32 divisor (st.gprs .rax) (st.gprs .rdx) =
            .ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r)) := by
          simp only [archIdiv, htr]
          have hhalf : ((2 ^ (Width.w32.bits - 1) : Nat) : Int) = 2147483648 := by decide
          have hcond : (decide (-((2 ^ (Width.w32.bits - 1) : Nat) : Int) ≤ q) &&
              decide (q < ((2 ^ (Width.w32.bits - 1) : Nat) : Int))) = true := by
            rw [hhalf]; simp [hrange.1, hrange.2]
          simp only [show ((archBv .w32 divisor).toInt == 0) = false from beq_false_of_ne hd0,
            Bool.false_eq_true, ite_false]
          change (if (decide (-((2 ^ (Width.w32.bits - 1) : Nat) : Int) ≤ q) &&
                      decide (q < ((2 ^ (Width.w32.bits - 1) : Nat) : Int))) = true
                  then Except.ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
                  else Except.error SpecFault.divideError) = _
          rw [hcond]; rfl
        have hnoov : (decide (dvd.tdiv d < -2147483648) || decide (dvd.tdiv d > 2147483648 - 1)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; change ¬(q < -2147483648) ∧ ¬(q > 2147483648 - 1); omega
        have hq32 : BitVec.ofInt 32 (dvd.tdiv d) = archBv .w32 (UInt64.ofBitVec (BitVec.ofInt 64 q)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [archBv, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
          change ((q % (2 ^ 32 : Int)).toNat) = ((q % (2 ^ 64 : Int)).toNat % 2 ^ 32)
          have hdiv : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := by decide
          have := Int.emod_emod_of_dvd q hdiv
          have hnn : 0 ≤ q % (2 ^ 64 : Int) := Int.emod_nonneg q (by decide)
          have hnn32 : 0 ≤ q % (2 ^ 32 : Int) := Int.emod_nonneg q (by decide)
          omega
        have hr32 : BitVec.ofInt 32 (dvd.tmod d) = archBv .w32 (UInt64.ofBitVec (BitVec.ofInt 64 r)) := by
          apply BitVec.eq_of_toNat_eq
          simp only [archBv, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
          change ((r % (2 ^ 32 : Int)).toNat) = ((r % (2 ^ 64 : Int)).toNat % 2 ^ 32)
          have hdiv : (2 ^ 32 : Int) ∣ (2 ^ 64 : Int) := by decide
          have := Int.emod_emod_of_dvd r hdiv
          have hnn : 0 ≤ r % (2 ^ 64 : Int) := Int.emod_nonneg r (by decide)
          have hnn32 : 0 ≤ r % (2 ^ 32 : Int) := Int.emod_nonneg r (by decide)
          omega
        rw [hidiv]
        simp only [Instr_IDIV, show (Width.w32.bits : Int) = 32 from rfl,
          EDX, EAX, EDX_write, EAX_write, RDX, RAX, RDX_write, RAX_write,
          gprRead, gprWrite, run_bind, run_get, run_pure, Outcome.bind,
          slice_64_0_32, IsaEq.eq_decide,
          show decide ((32 : Int) = 8) = false from rfl, show decide ((32 : Int) = 16) = false from rfl,
          decide_true, Bool.false_eq_true, ↓reduceIte,
          hdivS, hdvdEq, hne0, Isa.Truncated_Divide, Isa.Truncated_Remainder, checked_eq, hpow32,
          Logic.or_bool, hnoov, slice_int_32, show Int.toNat 0 = 0 from rfl, Int.shiftRight_zero,
          hq32, hr32, zero_extend_64, Bits.as_mk, run_lift_ok, run_modify]
        simp only [run_RFLAGS, run_liftM_unspec_1,
          RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
          RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
          show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
          show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
          show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
          setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, setStatus_eq]
        intro of_ sf zf af pf cf
        refine ⟨?_, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
      · have hidiv : archIdiv .w32 divisor (st.gprs .rax) (st.gprs .rdx) = .error .divideError := by
          simp only [archIdiv, htr]
          have hhalf : ((2 ^ (Width.w32.bits - 1) : Nat) : Int) = 2147483648 := by decide
          have hfail : (decide (-((2 ^ (Width.w32.bits - 1) : Nat) : Int) ≤ q) &&
              decide (q < ((2 ^ (Width.w32.bits - 1) : Nat) : Int))) = false := by
            rw [hhalf]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [show ((archBv .w32 divisor).toInt == 0) = false from beq_false_of_ne hd0,
            Bool.false_eq_true, ite_false]
          change (if (decide (-((2 ^ (Width.w32.bits - 1) : Nat) : Int) ≤ q) &&
                      decide (q < ((2 ^ (Width.w32.bits - 1) : Nat) : Int))) = true
                  then Except.ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
                  else Except.error SpecFault.divideError) = _
          rw [hfail]; rfl
        have hov : (decide (dvd.tdiv d < -2147483648) || decide (dvd.tdiv d > 2147483648 - 1)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; change q < -2147483648 ∨ q > 2147483648 - 1; omega
        rw [hidiv]
        simp only [Instr_IDIV, show (Width.w32.bits : Int) = 32 from rfl,
          EDX, EAX, RDX, RAX, gprRead, run_bind, run_get, run_pure,
          Outcome.bind, slice_64_0_32, IsaEq.eq_decide,
          show decide ((32 : Int) = 8) = false from rfl,
          show decide ((32 : Int) = 16) = false from rfl,
          decide_true, Bool.false_eq_true, ↓reduceIte,
          hdivS, hdvdEq, hne0, Isa.Truncated_Divide, checked_eq, hpow32,
          Logic.or_bool, hov, Report_Divide_Error, run_liftM_raise, DE_Exception]
  · -- w64
    have hdivS : Isa.Signed (⟨Width.w64.bits, archBv .w64 divisor⟩ : Bits) = d := rfl
    have hcat : (((⟨64, σ.gpr 2⟩ : Bits) ++ ⟨64, σ.gpr 0⟩)) =
        ⟨Width.w64.bits + Width.w64.bits, (archBv .w64 (st.gprs .rdx)) ++ (archBv .w64 (st.gprs .rax))⟩ := by
      simp only [hrax, hrdx, archBv, Width.bits]; rfl
    have hdvdEq : Isa.Signed ((⟨64, σ.gpr 2⟩ : Bits) ++ ⟨64, σ.gpr 0⟩) = dvd := by
      rw [hcat, Isa.Signed_mk, bv_append_toInt Width.w64.bits (by decide)]
    have hpow64 : Isa.pow (2 : Int) ((64 : Int) - 1) = 9223372036854775808 := by decide
    by_cases hd0 : d = 0
    · have hidiv : archIdiv .w64 divisor (st.gprs .rax) (st.gprs .rdx) = .error .divideError := by
        simp only [archIdiv, show (archBv .w64 divisor).toInt = 0 from hd0, beq_self_eq_true, ite_true]
      rw [hidiv]
      simp only [Instr_IDIV, show (Width.w64.bits : Int) = 64 from rfl,
        RDX, RAX, gprRead, run_bind, run_get, run_pure,
        Outcome.bind, IsaEq.eq_decide,
        show decide ((64 : Int) = 8) = false from rfl, show decide ((64 : Int) = 16) = false from rfl,
        show decide ((64 : Int) = 32) = false from rfl, decide_true,
        Bool.false_eq_true, ↓reduceIte,
        hdivS, hd0, Report_Divide_Error, run_liftM_raise, DE_Exception]
    · have hne0 : decide (d = 0) = false := by rw [decide_eq_false_iff_not]; exact hd0
      by_cases hrange : (-9223372036854775808 : Int) ≤ q ∧ q < 9223372036854775808
      · have hidiv : archIdiv .w64 divisor (st.gprs .rax) (st.gprs .rdx) =
            .ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r)) := by
          simp only [archIdiv, htr]
          have hhalf : ((2 ^ (Width.w64.bits - 1) : Nat) : Int) = 9223372036854775808 := by decide
          have hcond : (decide (-((2 ^ (Width.w64.bits - 1) : Nat) : Int) ≤ q) &&
              decide (q < ((2 ^ (Width.w64.bits - 1) : Nat) : Int))) = true := by
            rw [hhalf]; simp [hrange.1, hrange.2]
          simp only [show ((archBv .w64 divisor).toInt == 0) = false from beq_false_of_ne hd0,
            Bool.false_eq_true, ite_false]
          change (if (decide (-((2 ^ (Width.w64.bits - 1) : Nat) : Int) ≤ q) &&
                      decide (q < ((2 ^ (Width.w64.bits - 1) : Nat) : Int))) = true
                  then Except.ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
                  else Except.error SpecFault.divideError) = _
          rw [hcond]; rfl
        have hnoov : (decide (dvd.tdiv d < -9223372036854775808) || decide (dvd.tdiv d > 9223372036854775808 - 1)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; change ¬(q < -9223372036854775808) ∧ ¬(q > 9223372036854775808 - 1); omega
        rw [hidiv]
        simp only [Instr_IDIV, show (Width.w64.bits : Int) = 64 from rfl,
          RDX, RAX, RDX_write, RAX_write,
          gprRead, gprWrite, run_bind, run_get, run_pure, Outcome.bind,
          IsaEq.eq_decide,
          show decide ((64 : Int) = 8) = false from rfl, show decide ((64 : Int) = 16) = false from rfl,
          show decide ((64 : Int) = 32) = false from rfl, decide_true,
          Bool.false_eq_true, ↓reduceIte,
          hdivS, hdvdEq, hne0, Isa.Truncated_Divide, Isa.Truncated_Remainder, checked_eq, hpow64,
          Logic.or_bool, hnoov, slice_int_64, show Int.toNat 0 = 0 from rfl, Int.shiftRight_zero,
          Bits.as_mk, run_lift_ok, run_modify]
        simp only [run_RFLAGS, run_liftM_unspec_1,
          RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF,
          RFLAGS_Type.set_AF, RFLAGS_Type.set_PF, RFLAGS_Type.set_CF,
          show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
          show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
          show ((2 : Int)) = ((2 : Nat) : Int) from rfl, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
          setSlice_bit, run_RFLAGS_write, Outcome.bind, Outcome.All, setStatus_eq]
        intro of_ sf zf af pf cf
        refine ⟨?_, ?_, setStatus_getLsbD_18 σ.rflags _ _ _ _ _ _⟩
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
        · simp only [gprIndex, update]
          rw [archWriteReg_toBitVec]; rfl
      · have hidiv : archIdiv .w64 divisor (st.gprs .rax) (st.gprs .rdx) = .error .divideError := by
          simp only [archIdiv, htr]
          have hhalf : ((2 ^ (Width.w64.bits - 1) : Nat) : Int) = 9223372036854775808 := by decide
          have hfail : (decide (-((2 ^ (Width.w64.bits - 1) : Nat) : Int) ≤ q) &&
              decide (q < ((2 ^ (Width.w64.bits - 1) : Nat) : Int))) = false := by
            rw [hhalf]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [show ((archBv .w64 divisor).toInt == 0) = false from beq_false_of_ne hd0,
            Bool.false_eq_true, ite_false]
          change (if (decide (-((2 ^ (Width.w64.bits - 1) : Nat) : Int) ≤ q) &&
                      decide (q < ((2 ^ (Width.w64.bits - 1) : Nat) : Int))) = true
                  then Except.ok (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
                  else Except.error SpecFault.divideError) = _
          rw [hfail]; rfl
        have hov : (decide (dvd.tdiv d < -9223372036854775808) || decide (dvd.tdiv d > 9223372036854775808 - 1)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; change q < -9223372036854775808 ∨ q > 9223372036854775808 - 1; omega
        rw [hidiv]
        simp only [Instr_IDIV, show (Width.w64.bits : Int) = 64 from rfl,
          RDX, RAX, gprRead, run_bind, run_get, run_pure,
          Outcome.bind, IsaEq.eq_decide,
          show decide ((64 : Int) = 8) = false from rfl, show decide ((64 : Int) = 16) = false from rfl,
          show decide ((64 : Int) = 32) = false from rfl, decide_true,
          Bool.false_eq_true, ↓reduceIte,
          hdivS, hdvdEq, hne0, Isa.Truncated_Divide, checked_eq, hpow64,
          Logic.or_bool, hov, Report_Divide_Error, run_liftM_raise, DE_Exception]

/-! ## Conditionals (`Condition_Holds`, `SETcc`, `CMOVcc`, `Jcc`) -/

/-- Intel x86 4-bit condition code (`tttn`) corresponding to each `IxCC.X86.Condition`. -/
def sdmCondCode : Condition → Bits
  | .eq         => Isa.bv 4 0x4
  | .ne         => Isa.bv 4 0x5
  | .unsignedLt => Isa.bv 4 0x2
  | .unsignedLe => Isa.bv 4 0x6
  | .unsignedGt => Isa.bv 4 0x7
  | .unsignedGe => Isa.bv 4 0x3
  | .signedLt   => Isa.bv 4 0xC
  | .signedLe   => Isa.bv 4 0xE
  | .signedGt   => Isa.bv 4 0xF
  | .signedGe   => Isa.bv 4 0xD

private theorem rflags_flag_eq_1 (r : BitVec 64) (i : Nat) :
    decide (Sliceable.slice (⟨64, r⟩ : Bits) (i : Int) 1 = Isa.bv 1 0x1) = r.getLsbD i := by
  rw [slice_bit]
  cases r.getLsbD i <;> decide

private theorem rflags_sf_ne_of (r : BitVec 64) (sf of_ : Bool)
    (hsf : r.getLsbD 7 = sf) (hof : r.getLsbD 11 = of_) :
    (!decide (RFLAGS_Type.SF ⟨64, r⟩ = RFLAGS_Type.OF ⟨64, r⟩)) = (sf ^^ of_) := by
  simp only [RFLAGS_Type.SF, RFLAGS_Type.OF, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((11 : Int)) = ((11 : Nat) : Int) from rfl, slice_bit, hsf, hof]
  cases sf <;> cases of_ <;> decide

/-- `IxCC` `archCondEval` matches Intel SDM XML `Condition_Holds` across ALL 10 condition codes! -/
theorem ixcc_matches_sdm_cond (c : Condition) (fl : ByteEval.Flags) (b : Bool) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) (heval : archCondEval fl c = some b) :
    (Condition_Holds (sdmCondCode c)).run σ = .ok (b, σ) := by
  have hcf := hfl.cf
  have hzf := hfl.zf
  have hsf := hfl.sf
  have hof := hfl.of_
  cases c
  · -- eq (0x4)
    simp only [archCondEval] at heval
    have h1 := hzf b heval
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x4) 1 3 = Isa.bv 3 0x2 by decide,
        show Sliceable.slice (Isa.bv 4 0x4) 0 1 = Isa.bv 1 0x0 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x2 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x2 = Isa.bv 3 0x1) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, h1]
  · -- ne (0x5)
    simp only [archCondEval, Option.map_eq_some_iff] at heval
    obtain ⟨z, hz, rfl⟩ := heval
    have h1 := hzf z hz
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x5) 1 3 = Isa.bv 3 0x2 by decide,
        show Sliceable.slice (Isa.bv 4 0x5) 0 1 = Isa.bv 1 0x1 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x2 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x2 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 1 0x1 = Isa.bv 1 0x0) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, h1, Logic.not_bool]
  · -- unsignedLt (0x2)
    simp only [archCondEval] at heval
    have h1 := hcf b heval
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x2) 1 3 = Isa.bv 3 0x1 by decide,
        show Sliceable.slice (Isa.bv 4 0x2) 0 1 = Isa.bv 1 0x0 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x1 = Isa.bv 3 0x0) = false by decide,
      decide_true, Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, rflags_flag_eq_1, h1]
  · -- unsignedLe (0x6)
    simp only [archCondEval] at heval
    cases h1 : fl.carry <;> cases h2 : fl.zero <;> simp [h1, h2] at heval
    subst heval
    rename_i cf zf
    have hcf' := hcf cf h1; have hzf' := hzf zf h2
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x6) 1 3 = Isa.bv 3 0x3 by decide,
        show Sliceable.slice (Isa.bv 4 0x6) 0 1 = Isa.bv 1 0x0 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x3 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x3 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x3 = Isa.bv 3 0x2) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.CF, RFLAGS_Type.ZF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, hcf', hzf', Logic.or_bool]
  · -- unsignedGt (0x7)
    simp only [archCondEval] at heval
    cases h1 : fl.carry <;> cases h2 : fl.zero <;> simp [h1, h2] at heval
    subst heval
    rename_i cf zf
    have hcf' := hcf cf h1; have hzf' := hzf zf h2
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x7) 1 3 = Isa.bv 3 0x3 by decide,
        show Sliceable.slice (Isa.bv 4 0x7) 0 1 = Isa.bv 1 0x1 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x3 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x3 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x3 = Isa.bv 3 0x2) = false by decide,
      show decide (Isa.bv 1 0x1 = Isa.bv 1 0x0) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.CF, RFLAGS_Type.ZF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl,
      show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, hcf', hzf',
      Logic.or_bool, Logic.not_bool]
    cases cf <;> cases zf <;> rfl
  · -- unsignedGe (0x3)
    simp only [archCondEval, Option.map_eq_some_iff] at heval
    obtain ⟨cf, h1, rfl⟩ := heval
    have hcf' := hcf cf h1
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0x3) 1 3 = Isa.bv 3 0x1 by decide,
        show Sliceable.slice (Isa.bv 4 0x3) 0 1 = Isa.bv 1 0x1 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x1 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 1 0x1 = Isa.bv 1 0x0) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.CF, show ((0 : Int)) = ((0 : Nat) : Int) from rfl, rflags_flag_eq_1, hcf', Logic.not_bool]
  · -- signedLt (0xC)
    simp only [archCondEval] at heval
    cases h1 : fl.sign <;> cases h2 : fl.overflow <;> simp [h1, h2] at heval
    subst heval
    rename_i sf of_
    have hneq := rflags_sf_ne_of σ.rflags sf of_ (hsf sf h1) (hof of_ h2)
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0xC) 1 3 = Isa.bv 3 0x6 by decide,
        show Sliceable.slice (Isa.bv 4 0xC) 0 1 = Isa.bv 1 0x0 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x6 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x2) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x3) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x4) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x5) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind, hneq]
  · -- signedLe (0xE)
    simp only [archCondEval] at heval
    cases h1 : fl.sign <;> cases h2 : fl.overflow <;> cases h3 : fl.zero <;> simp [h1, h2, h3] at heval
    subst heval
    rename_i sf of_ zf
    have hzf' := hzf zf h3
    have hneq := rflags_sf_ne_of σ.rflags sf of_ (hsf sf h1) (hof of_ h2)
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0xE) 1 3 = Isa.bv 3 0x7 by decide,
        show Sliceable.slice (Isa.bv 4 0xE) 0 1 = Isa.bv 1 0x0 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x7 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x2) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x3) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x4) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x5) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x6) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, hzf', hneq,
      Logic.or_bool]
    cases sf <;> cases of_ <;> cases zf <;> rfl
  · -- signedGt (0xF)
    simp only [archCondEval] at heval
    cases h1 : fl.sign <;> cases h2 : fl.overflow <;> cases h3 : fl.zero <;> simp [h1, h2, h3] at heval
    subst heval
    rename_i sf of_ zf
    have hzf' := hzf zf h3
    have hneq := rflags_sf_ne_of σ.rflags sf of_ (hsf sf h1) (hof of_ h2)
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0xF) 1 3 = Isa.bv 3 0x7 by decide,
        show Sliceable.slice (Isa.bv 4 0xF) 0 1 = Isa.bv 1 0x1 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x7 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x2) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x3) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x4) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x5) = false by decide,
      show decide (Isa.bv 3 0x7 = Isa.bv 3 0x6) = false by decide,
      show decide (Isa.bv 1 0x1 = Isa.bv 1 0x0) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      RFLAGS_Type.ZF, show ((6 : Int)) = ((6 : Nat) : Int) from rfl, rflags_flag_eq_1, hzf', hneq,
      Logic.or_bool, Logic.not_bool]
    cases sf <;> cases of_ <;> cases zf <;> rfl
  · -- signedGe (0xD)
    simp only [archCondEval] at heval
    cases h1 : fl.sign <;> cases h2 : fl.overflow <;> simp [h1, h2] at heval
    rename_i sf of_
    have hb : b = !(sf ^^ of_) := by cases sf <;> cases of_ <;> cases b <;> simp_all
    subst hb
    have hneq := rflags_sf_ne_of σ.rflags sf of_ (hsf sf h1) (hof of_ h2)
    unfold Condition_Holds sdmCondCode; dsimp only
    rw [show Sliceable.slice (Isa.bv 4 0xD) 1 3 = Isa.bv 3 0x6 by decide,
        show Sliceable.slice (Isa.bv 4 0xD) 0 1 = Isa.bv 1 0x1 by decide]
    simp only [IsaEq.eq_bits, show decide (Isa.bv 3 0x6 = Isa.bv 3 0x0) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x1) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x2) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x3) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x4) = false by decide,
      show decide (Isa.bv 3 0x6 = Isa.bv 3 0x5) = false by decide,
      show decide (Isa.bv 1 0x1 = Isa.bv 1 0x0) = false by decide, decide_true,
      Bool.false_eq_true, ite_false, ite_true, run_bind, run_RFLAGS, run_pure, Outcome.bind,
      hneq, Logic.not_bool]

/-- `IxCC` `SETcc` exactly matches Intel SDM XML `Instr_SETcc` for all 10 conditions! -/
theorem ixcc_matches_sdm_setcc (c : Condition) (fl : ByteEval.Flags) (b : Bool) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) (heval : archCondEval fl c = some b) :
    (Instr_SETcc (sdmCondCode c)).run σ =
      .ok (⟨8, archBv .w8 (if b then 1 else 0)⟩, σ) := by
  have hcond := ixcc_matches_sdm_cond c fl b σ hfl heval
  simp only [Instr_SETcc, run_bind, hcond, Outcome.bind, run_pure]
  cases b <;> rfl

/-- `IxCC` `CMOVcc` exactly matches Intel SDM XML `Instr_CMOVcc` for all 10 conditions and widths! -/
theorem ixcc_matches_sdm_cmovcc (c : Condition) (w : Width) (dst src : Word)
    (fl : ByteEval.Flags) (b : Bool) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) (heval : archCondEval fl c = some b) :
    (Instr_CMOVcc (w.bits : Int) ⟨w.bits, archBv w dst⟩ ⟨w.bits, archBv w src⟩ (sdmCondCode c)).run σ =
      .ok (⟨w.bits, archBv w (if b then src else dst)⟩, σ) := by
  have hcond := ixcc_matches_sdm_cond c fl b σ hfl heval
  simp only [Instr_CMOVcc, run_bind, hcond, Outcome.bind, run_pure]
  cases b <;> rfl

/-- `IxCC` `Jcc` branch decision matches Intel SDM XML `Instr_Jcc` (not-taken branch is no-op,
leaving `branchTaken = false` so `RIP := Next_IP`). -/
theorem ixcc_matches_sdm_jcc_not_taken (c : Condition) (w : Width) (ctx : Instruction_Context)
    (disp : Word) (fl : ByteEval.Flags) (σ : St)
    (hfl : FlagsRefine fl σ.rflags) (heval : archCondEval fl c = some false) :
    (Instr_Jcc (w.bits : Int) ctx (sdmCondCode c) ⟨w.bits, archBv w disp⟩).run σ = .ok ((), σ) := by
  have hcond := ixcc_matches_sdm_cond c fl false σ hfl heval
  simp only [Instr_Jcc, run_bind, hcond, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]

end IxCCSdm.Proofs
