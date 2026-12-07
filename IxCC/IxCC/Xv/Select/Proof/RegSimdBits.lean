import IxCC.Xv.Select.RegSimd
import IxCC.Xv.Select.Proof.Exec

/-!
# Bit-level, memory, and `LaneDag` lemmas for `Xv.Select.Proof.RegSimd`

Provides the pure arithmetic, 128-bit/32-bit memory, static row disjointness,
and `LaneDag` evaluation lemmas used by `RegSimdVal` and `RegSimd`. -/

namespace IxCC.Xv.Select.Proof.RegSimd

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.X86 (Width Memory Vec128 XMM)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd32 vecSub32 vecShl32 vecShr32 vecShuf32)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Proof
open IxCC.Xv.Select.RegSimd

/-! ## 1. Bit-level & `pack4U32` vector algebra -/

theorem u8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u64_eq {a b : Word} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

theorem u32_lt (x : UInt32) : x.toNat < 2 ^ 32 := x.toBitVec.isLt
theorem u8_lt (x : UInt8) : x.toNat < 2 ^ 8 := x.toBitVec.isLt
theorem u64_lt (x : Word) : x.toNat < 2 ^ 64 := x.toBitVec.isLt

theorem u32_eq_of_testBit {a b : UInt32} (h : ∀ k < 32, a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  apply u32_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 32
  · exact h k hk
  · have ha : a.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_lt a) (Nat.pow_le_pow_right (by omega) (by omega)))
    have hb : b.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (u32_lt b) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha, hb]

theorem pack4U32_toNat (l0 l1 l2 l3 : UInt32) :
    (pack4U32 l0 l1 l2 l3).toNat =
      l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96 := by
  unfold pack4U32
  have h0 := u32_lt l0; have h1 := u32_lt l1; have h2 := u32_lt l2; have h3 := u32_lt l3
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem pack4U32_zero : pack4U32 0 0 0 0 = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [pack4U32_toNat]
  simp

theorem vecLane32_pack4U32 (l0 l1 l2 l3 : UInt32) (i : Fin 4) :
    vecLane32 (pack4U32 l0 l1 l2 l3) i.val = (Row4.mk l0 l1 l2 l3).get i := by
  apply u32_eq
  unfold vecLane32
  rw [UInt32.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pack4U32_toNat]
  have h0 := u32_lt l0; have h1 := u32_lt l1; have h2 := u32_lt l2; have h3 := u32_lt l3
  rcases i with ⟨i, hi⟩
  match i, hi with
  | 0, _ => simp [Row4.get]; omega
  | 1, _ => simp [Row4.get]; omega
  | 2, _ => simp [Row4.get]; omega
  | 3, _ => simp [Row4.get]; omega

theorem testBit_pack4U32 (l0 l1 l2 l3 : UInt32) {k : Nat} (hk : k < 128) :
    (pack4U32 l0 l1 l2 l3).toNat.testBit k =
      ((Row4.mk l0 l1 l2 l3).get ⟨k / 32, by omega⟩).toNat.testBit (k % 32) := by
  have hmod : (pack4U32 l0 l1 l2 l3).toNat.testBit k =
      ((pack4U32 l0 l1 l2 l3).toNat / 2 ^ (32 * (k / 32)) % 2 ^ 32).testBit (k % 32) := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    have hrem : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hmul : k % 32 + 32 * (k / 32) = k := by omega
    simp [hrem, hmul]
  rw [hmod]
  have hlane : (pack4U32 l0 l1 l2 l3).toNat / 2 ^ (32 * (k / 32)) % 2 ^ 32 =
      ((Row4.mk l0 l1 l2 l3).get ⟨k / 32, by omega⟩).toNat := by
    have h := congrArg UInt32.toNat (vecLane32_pack4U32 l0 l1 l2 l3 ⟨k / 32, by omega⟩)
    simpa [vecLane32, UInt32.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] using h
  rw [hlane]

theorem pack4U32_eq_of_lanes {u v : Vec128}
    (h : ∀ i : Fin 4, vecLane32 u i.val = vecLane32 v i.val) : u = v := by
  apply BitVec.eq_of_toNat_eq
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 128
  · have hdiv : k / 32 < 4 := by omega
    have hrem : k % 32 < 32 := Nat.mod_lt k (by decide)
    have hmul : k % 32 + 32 * (k / 32) = k := by omega
    have hu := congrArg (fun x : UInt32 => x.toNat.testBit (k % 32)) (h ⟨k / 32, hdiv⟩)
    simp only [vecLane32, UInt32.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hu
    change ((u.toNat / 2 ^ (32 * (k / 32))) % 2 ^ 32).testBit (k % 32) =
      ((v.toNat / 2 ^ (32 * (k / 32))) % 2 ^ 32).testBit (k % 32) at hu
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at hu
    simp only [hrem, decide_true, Bool.true_and, hmul] at hu
    exact hu
  · have hu : u.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hv : v.toNat.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hu, hv]

theorem pack4U32_bin_bitwise (a b : Row4 UInt32) :
    (pack4U32 a.l0 a.l1 a.l2 a.l3 ^^^ pack4U32 b.l0 b.l1 b.l2 b.l3 =
      pack4U32 (a.l0 ^^^ b.l0) (a.l1 ^^^ b.l1) (a.l2 ^^^ b.l2) (a.l3 ^^^ b.l3)) ∧
    (pack4U32 a.l0 a.l1 a.l2 a.l3 ||| pack4U32 b.l0 b.l1 b.l2 b.l3 =
      pack4U32 (a.l0 ||| b.l0) (a.l1 ||| b.l1) (a.l2 ||| b.l2) (a.l3 ||| b.l3)) ∧
    (pack4U32 a.l0 a.l1 a.l2 a.l3 &&& pack4U32 b.l0 b.l1 b.l2 b.l3 =
      pack4U32 (a.l0 &&& b.l0) (a.l1 &&& b.l1) (a.l2 &&& b.l2) (a.l3 &&& b.l3)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · rw [BitVec.toNat_xor, Nat.testBit_xor, testBit_pack4U32 _ _ _ _ hk,
          testBit_pack4U32 _ _ _ _ hk, testBit_pack4U32 _ _ _ _ hk]
      rcases hq : (⟨k / 32, by omega⟩ : Fin 4) with ⟨q, hq'⟩
      match q, hq' with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [Row4.get, UInt32.toNat_xor, Nat.testBit_xor]
    · have h1 : (pack4U32 a.l0 a.l1 a.l2 a.l3 ^^^ pack4U32 b.l0 b.l1 b.l2 b.l3).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (pack4U32 (a.l0 ^^^ b.l0) (a.l1 ^^^ b.l1) (a.l2 ^^^ b.l2) (a.l3 ^^^ b.l3)).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · rw [BitVec.toNat_or, Nat.testBit_or, testBit_pack4U32 _ _ _ _ hk,
          testBit_pack4U32 _ _ _ _ hk, testBit_pack4U32 _ _ _ _ hk]
      rcases hq : (⟨k / 32, by omega⟩ : Fin 4) with ⟨q, hq'⟩
      match q, hq' with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [Row4.get, UInt32.toNat_or, Nat.testBit_or]
    · have h1 : (pack4U32 a.l0 a.l1 a.l2 a.l3 ||| pack4U32 b.l0 b.l1 b.l2 b.l3).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (pack4U32 (a.l0 ||| b.l0) (a.l1 ||| b.l1) (a.l2 ||| b.l2) (a.l3 ||| b.l3)).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]
  · apply BitVec.eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 128
    · rw [BitVec.toNat_and, Nat.testBit_and, testBit_pack4U32 _ _ _ _ hk,
          testBit_pack4U32 _ _ _ _ hk, testBit_pack4U32 _ _ _ _ hk]
      rcases hq : (⟨k / 32, by omega⟩ : Fin 4) with ⟨q, hq'⟩
      match q, hq' with
      | 0, _ | 1, _ | 2, _ | 3, _ => simp [Row4.get, UInt32.toNat_and, Nat.testBit_and]
    · have h1 : (pack4U32 a.l0 a.l1 a.l2 a.l3 &&& pack4U32 b.l0 b.l1 b.l2 b.l3).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      have h2 : (pack4U32 (a.l0 &&& b.l0) (a.l1 &&& b.l1) (a.l2 &&& b.l2) (a.l3 &&& b.l3)).toNat.testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [h1, h2]

theorem vecBinOp_pack4U32 {op : X86.VecBinOp} {bop : U32BinOp}
    (h : U32BinOp.ofVecBinOp? op = some bop) (a b : Row4 UInt32) :
    op.apply (pack4U32 a.l0 a.l1 a.l2 a.l3) (pack4U32 b.l0 b.l1 b.l2 b.l3) =
      pack4U32 (bop.eval a.l0 b.l0) (bop.eval a.l1 b.l1) (bop.eval a.l2 b.l2) (bop.eval a.l3 b.l3) := by
  cases op <;> simp [U32BinOp.ofVecBinOp?] at h <;> subst h
  · exact (pack4U32_bin_bitwise a b).1
  · exact (pack4U32_bin_bitwise a b).2.1
  · exact (pack4U32_bin_bitwise a b).2.2
  · simp only [X86.VecBinOp.apply, vecAdd32, U32BinOp.eval]
    rw [vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩]
    rfl
  · simp only [X86.VecBinOp.apply, vecSub32, U32BinOp.eval]
    rw [vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
        vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩]
    rfl

theorem vecShiftOp_pack4U32 (op : X86.VecShiftOp) (a : Row4 UInt32) {imm : UInt8}
    (hk : imm.toNat < 32) :
    op.apply (pack4U32 a.l0 a.l1 a.l2 a.l3) imm =
      match op with
      | .pslld => pack4U32 (a.l0 <<< UInt32.ofNat imm.toNat) (a.l1 <<< UInt32.ofNat imm.toNat)
                    (a.l2 <<< UInt32.ofNat imm.toNat) (a.l3 <<< UInt32.ofNat imm.toNat)
      | .psrld => pack4U32 (a.l0 >>> UInt32.ofNat imm.toNat) (a.l1 >>> UInt32.ofNat imm.toNat)
                    (a.l2 >>> UInt32.ofNat imm.toNat) (a.l3 >>> UInt32.ofNat imm.toNat) := by
  have hse : (X86.signExtend8 imm).toUInt8 = imm := X86.VecReg.signExtend8_toUInt8 imm
  cases op with
  | pslld =>
      simp only [X86.VecShiftOp.apply, vecShl32, hse, show ¬(32 ≤ imm.toNat) by omega, ↓reduceIte]
      rw [vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
          vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩]
      rfl
  | psrld =>
      simp only [X86.VecShiftOp.apply, vecShr32, hse, show ¬(32 ≤ imm.toNat) by omega, ↓reduceIte]
      rw [vecLane32_pack4U32 _ _ _ _ ⟨0, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨1, by decide⟩,
          vecLane32_pack4U32 _ _ _ _ ⟨2, by decide⟩, vecLane32_pack4U32 _ _ _ _ ⟨3, by decide⟩]
      rfl

theorem vecShuf32_pack4U32 (a : Row4 UInt32) (imm : UInt8) :
    vecShuf32 (pack4U32 a.l0 a.l1 a.l2 a.l3) (X86.signExtend8 imm) =
      let m := imm.toNat
      pack4U32
        (a.get ⟨m % 4, Nat.mod_lt _ (by decide)⟩)
        (a.get ⟨(m / 4) % 4, Nat.mod_lt _ (by decide)⟩)
        (a.get ⟨(m / 16) % 4, Nat.mod_lt _ (by decide)⟩)
        (a.get ⟨(m / 64) % 4, Nat.mod_lt _ (by decide)⟩) := by
  have hse : (X86.signExtend8 imm).toUInt8 = imm := X86.VecReg.signExtend8_toUInt8 imm
  simp only [vecShuf32, hse]
  congr 1
  · exact vecLane32_pack4U32 a.l0 a.l1 a.l2 a.l3 ⟨imm.toNat % 4, Nat.mod_lt _ (by decide)⟩
  · exact vecLane32_pack4U32 a.l0 a.l1 a.l2 a.l3 ⟨(imm.toNat / 4) % 4, Nat.mod_lt _ (by decide)⟩
  · exact vecLane32_pack4U32 a.l0 a.l1 a.l2 a.l3 ⟨(imm.toNat / 16) % 4, Nat.mod_lt _ (by decide)⟩
  · exact vecLane32_pack4U32 a.l0 a.l1 a.l2 a.l3 ⟨(imm.toNat / 64) % 4, Nat.mod_lt _ (by decide)⟩

theorem u32_shl_zero (x : UInt32) : x <<< UInt32.ofNat 0 = x := by
  apply u32_eq; simp

theorem u32_shr_zero (x : UInt32) : x >>> UInt32.ofNat 0 = x := by
  apply u32_eq; simp

theorem ror32_zero (x : UInt32) : ror32 x 0 = x := by
  simp [ror32]

theorem ror32_eq_or_shr_shl (x : UInt32) {k : Nat} (hk0 : 0 < k) (hk32 : k < 32) :
    ror32 x k = (x >>> UInt32.ofNat k) ||| (x <<< UInt32.ofNat (32 - k)) := by
  unfold ror32
  have hmod : k % 32 = k := Nat.mod_eq_of_lt hk32
  simp [hmod, show k ≠ 0 by omega]

theorem u32_bin_comm {op : U32BinOp} (hc : op.isComm = true) (a b : UInt32) :
    op.eval a b = op.eval b a := by
  cases op with
  | add => exact UInt32.add_comm a b
  | xor => exact UInt32.xor_comm a b
  | or => exact UInt32.or_comm a b
  | and => exact UInt32.and_comm a b
  | sub => simp [U32BinOp.isComm] at hc

def toAluOp : U32BinOp → X86.AluOp
  | .add => .add
  | .sub => .sub
  | .xor => .xor
  | .or => .or
  | .and => .and

theorem truncate_w32_toUInt32 (w : Word) : (Width.w32.truncate w).toUInt32 = w.toUInt32 := by
  apply u32_eq
  simp only [Width.truncate, Width.mask, UInt64.toUInt32, UInt64.toNat_and, UInt32.toNat_ofNat']
  change (w.toNat &&& (2 ^ 32 - 1)) % 2 ^ 32 = w.toNat % 2 ^ 32
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

theorem aluOp_w32_toUInt32 (bop : U32BinOp) (va vb : Word) :
    (Width.w32.truncate ((toAluOp bop).eval va vb)).toUInt32 = bop.eval va.toUInt32 vb.toUInt32 := by
  rw [truncate_w32_toUInt32]
  cases bop with
  | add =>
      apply u32_eq
      simp only [toAluOp, X86.AluOp.eval, U32BinOp.eval, UInt64.toUInt32,
        UInt64.toNat_add, UInt32.toNat_add, UInt32.toNat_ofNat']
      have ha := u64_lt va; have hb := u64_lt vb
      omega
  | sub =>
      apply u32_eq
      simp only [toAluOp, X86.AluOp.eval, U32BinOp.eval, UInt64.toUInt32,
        UInt64.toNat_sub, UInt32.toNat_sub, UInt32.toNat_ofNat']
      have ha := u64_lt va; have hb := u64_lt vb
      omega
  | xor =>
      apply u32_eq_of_testBit; intro k hk
      simp only [toAluOp, X86.AluOp.eval, U32BinOp.eval, UInt64.toUInt32,
        UInt64.toNat_xor, UInt32.toNat_xor, UInt32.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_xor]
      simp [hk]
  | or =>
      apply u32_eq_of_testBit; intro k hk
      simp only [toAluOp, X86.AluOp.eval, U32BinOp.eval, UInt64.toUInt32,
        UInt64.toNat_or, UInt32.toNat_or, UInt32.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_or]
      simp [hk]
  | and =>
      apply u32_eq_of_testBit; intro k hk
      simp only [toAluOp, X86.AluOp.eval, U32BinOp.eval, UInt64.toUInt32,
        UInt64.toNat_and, UInt32.toNat_and, UInt32.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_and]
      simp [hk]

theorem shiftCount_w32 (c : Word) : X86.shiftCount .w32 c = c.toNat % 32 := by
  simp only [X86.shiftCount, UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod c.toNat 5

private theorem mk64_setWidth32_toUInt32 (b : BitVec 32) :
    (UInt64.ofBitVec (BitVec.setWidth 64 b)).toUInt32 = UInt32.ofBitVec b := by
  apply u32_eq
  have hb := b.isLt
  simp only [UInt64.toUInt32, UInt32.toNat_ofBitVec, UInt64.toNat_ofBitVec,
    BitVec.toNat_setWidth, Nat.toUInt32_eq, UInt32.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), Nat.mod_eq_of_lt hb]

private theorem u32_ofBitVec_setWidth (va : Word) :
    UInt32.ofBitVec (BitVec.setWidth 32 va.toBitVec) = va.toUInt32 := by
  apply u32_eq
  simp only [UInt64.toUInt32, UInt32.toNat_ofBitVec, BitVec.toNat_setWidth,
    UInt64.toNat_toBitVec, Nat.toUInt32_eq, UInt32.toNat_ofNat']

theorem shiftResult_shl_w32 (va c : Word) :
    (shiftResult .shl .w32 va c).toUInt32 = va.toUInt32 <<< UInt32.ofNat (c.toNat % 32) := by
  simp only [shiftResult, Xv.Validate.mergeWrite, shiftCount_w32, truncate_w32_toUInt32,
    X86.ShiftOp.apply, Width.bits]
  change (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 va.toBitVec <<< (c.toNat % 32)))).toUInt32 = _
  rw [mk64_setWidth32_toUInt32]
  apply u32_eq
  have hs : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [UInt32.toNat_ofBitVec, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    UInt64.toNat_toBitVec, UInt64.toUInt32, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat']
  have hs32 : c.toNat % 32 % 2 ^ 32 % 32 = c.toNat % 32 := by omega
  rw [hs32]

theorem shiftResult_shr_w32 (va c : Word) :
    (shiftResult .shr .w32 va c).toUInt32 = va.toUInt32 >>> UInt32.ofNat (c.toNat % 32) := by
  simp only [shiftResult, Xv.Validate.mergeWrite, shiftCount_w32, truncate_w32_toUInt32,
    X86.ShiftOp.apply, Width.bits]
  change (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 va.toBitVec >>> (c.toNat % 32)))).toUInt32 = _
  rw [mk64_setWidth32_toUInt32]
  apply u32_eq
  have hs : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  simp only [UInt32.toNat_ofBitVec, BitVec.toNat_ushiftRight, BitVec.toNat_setWidth,
    UInt64.toNat_toBitVec, UInt64.toUInt32, UInt32.toNat_shiftRight, UInt32.toNat_ofNat']
  have hs32 : c.toNat % 32 % 2 ^ 32 % 32 = c.toNat % 32 := by omega
  rw [hs32]

theorem rotateResult_ror_w32 (va c : Word) :
    (rotateResult .ror .w32 va c).toUInt32 = ror32 va.toUInt32 (c.toNat % 32) := by
  simp only [rotateResult, Xv.Validate.mergeWrite, shiftCount_w32, truncate_w32_toUInt32]
  unfold X86.RotateOp.apply ror32
  have hs : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_eq_of_lt hs
  simp only [Width.bits, hmod]
  split
  · change (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 va.toBitVec))).toUInt32 = va.toUInt32
    rw [mk64_setWidth32_toUInt32, u32_ofBitVec_setWidth]
  · rename_i hne
    have hpos : 0 < c.toNat % 32 := by
      have : c.toNat % 32 ≠ 0 := by simpa using hne
      omega
    have h32 : 32 - c.toNat % 32 < 32 := by omega
    change (UInt64.ofBitVec (BitVec.setWidth 64
      ((BitVec.setWidth 32 va.toBitVec >>> (c.toNat % 32)) |||
       (BitVec.setWidth 32 va.toBitVec <<< (32 - c.toNat % 32))))).toUInt32 = _
    rw [mk64_setWidth32_toUInt32]
    apply u32_eq
    simp only [UInt32.toNat_ofBitVec, BitVec.toNat_or, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
      UInt64.toUInt32, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      UInt32.toNat_ofNat']
    have hs1 : c.toNat % 32 % 2 ^ 32 % 32 = c.toNat % 32 := by omega
    have hs2 : (32 - c.toNat % 32) % 2 ^ 32 % 32 = 32 - c.toNat % 32 := by omega
    rw [hs1, hs2]

theorem rotateResult_rol_w32 (va c : Word) :
    (rotateResult .rol .w32 va c).toUInt32 =
      if c.toNat % 32 == 0 then va.toUInt32 else ror32 va.toUInt32 (32 - c.toNat % 32) := by
  simp only [rotateResult, Xv.Validate.mergeWrite, shiftCount_w32, truncate_w32_toUInt32]
  unfold X86.RotateOp.apply ror32
  have hs : c.toNat % 32 < 32 := Nat.mod_lt _ (by decide)
  have hmod : (c.toNat % 32) % 32 = c.toNat % 32 := Nat.mod_eq_of_lt hs
  simp only [Width.bits, hmod]
  by_cases hz : c.toNat % 32 = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    change (UInt64.ofBitVec (BitVec.setWidth 64 (BitVec.setWidth 32 va.toBitVec))).toUInt32 = va.toUInt32
    rw [mk64_setWidth32_toUInt32, u32_ofBitVec_setWidth]
  · have hpos : 0 < c.toNat % 32 := by omega
    have h32 : 32 - c.toNat % 32 < 32 := by omega
    have hne : (c.toNat % 32 == 0) = false := beq_false_of_ne hz
    have hne'' : (32 - c.toNat % 32 == 0) = false := beq_false_of_ne (by omega)
    have hsub : 32 - (32 - c.toNat % 32) = c.toNat % 32 := by omega
    simp only [hne, hne'', Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt h32, hsub]
    change (UInt64.ofBitVec (BitVec.setWidth 64
      ((BitVec.setWidth 32 va.toBitVec <<< (c.toNat % 32)) |||
       (BitVec.setWidth 32 va.toBitVec >>> (32 - c.toNat % 32))))).toUInt32 = _
    rw [mk64_setWidth32_toUInt32]
    apply u32_eq
    simp only [UInt32.toNat_ofBitVec, BitVec.toNat_or, BitVec.toNat_ushiftRight,
      BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, UInt64.toNat_toBitVec,
      UInt64.toUInt32, UInt32.toNat_or, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
      UInt32.toNat_ofNat']
    have hs1 : c.toNat % 32 % 2 ^ 32 % 32 = c.toNat % 32 := by omega
    have hs2 : (32 - c.toNat % 32) % 2 ^ 32 % 32 = 32 - c.toNat % 32 := by omega
    rw [hs1, hs2, Nat.or_comm]

/-! ## 2. Memory 4-byte / 16-byte lemmas -/

theorem rangeAllowed_iff {P : Word → Bool} {a : Word} {n : Nat} :
    Memory.rangeAllowed P a n = true ↔ ∀ i < n, P (a + UInt64.ofNat i) = true := by
  constructor
  · intro h i hi
    induction n with
    | zero => omega
    | succ m ih =>
        simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
        by_cases hm : i = m
        · subst hm; exact h.2
        · exact ih h.1 (by omega)
  · intro h
    induction n with
    | zero => rfl
    | succ m ih =>
        simp only [Memory.rangeAllowed, Bool.and_eq_true]
        exact ⟨ih (fun i hi => h i (by omega)), h m (by omega)⟩

theorem rangeAllowed_16_of_4x4 {P : Word → Bool} {a : Word}
    (h : ∀ l : Fin 4, Memory.rangeAllowed P (a + UInt64.ofNat (4 * l.val)) 4 = true) :
    Memory.rangeAllowed P a 16 = true := by
  rw [rangeAllowed_iff]
  intro i hi
  have hl : i / 4 < 4 := by omega
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  have h4 := (rangeAllowed_iff.1 (h ⟨i / 4, hl⟩)) (i % 4) hr
  have haddr : a + UInt64.ofNat (4 * (i / 4)) + UInt64.ofNat (i % 4) = a + UInt64.ofNat i := by
    rw [UInt64.add_assoc, ← UInt64.ofNat_add]
    congr 2; omega
  rwa [haddr] at h4

theorem writeLittle_perms (mem : Memory) (a v : Word) (n : Nat) :
    (mem.writeLittle a v n).readable = mem.readable ∧
    (mem.writeLittle a v n).writable = mem.writable := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih => exact ⟨by rw [Memory.writeLittle, Memory.writeByte]; exact ih.1, by rw [Memory.writeLittle, Memory.writeByte]; exact ih.2⟩

theorem write128_perms (mem : Memory) (a : Word) (v : Vec128) :
    (mem.write128 a v).readable = mem.readable ∧
    (mem.write128 a v).writable = mem.writable := by
  simp only [Memory.write128, Memory.write64, Memory.write]
  exact ⟨by rw [(writeLittle_perms _ _ _ _).1, (writeLittle_perms _ _ _ _).1],
         by rw [(writeLittle_perms _ _ _ _).2, (writeLittle_perms _ _ _ _).2]⟩

theorem writeLittle_bytes_other (mem : Memory) (a v : Word) (n : Nat) {p : Word}
    (h : ∀ i < n, p ≠ a + UInt64.ofNat i) :
    (mem.writeLittle a v n).bytes p = mem.bytes p := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [Memory.writeLittle, Memory.writeByte]
      have hne : (p == a + UInt64.ofNat m) = false := beq_false_of_ne (h m (by omega))
      simp [hne, ih (fun i hi => h i (by omega))]

theorem writeLittle_bytes_in (mem : Memory) (a v : Word) {n : Nat} (hn : n ≤ 8)
    {i : Nat} (hi : i < n) :
    (mem.writeLittle a v n).bytes (a + UInt64.ofNat i) = (v >>> UInt64.ofNat (8 * i)).toUInt8 := by
  induction n with
  | zero => omega
  | succ m ih =>
      simp only [Memory.writeLittle, Memory.writeByte]
      by_cases he : i = m
      · subst he; simp
      · have hne : (a + UInt64.ofNat i == a + UInt64.ofNat m) = false := by
          apply beq_false_of_ne
          intro heq
          have hsub : UInt64.ofNat i = UInt64.ofNat m := by
            have := congrArg (fun x => x - a) heq
            simpa [UInt64.add_comm] using this
          have hnat := congrArg UInt64.toNat hsub
          simp only [UInt64.toNat_ofNat'] at hnat
          rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)] at hnat
          omega
        simp [hne, ih (by omega) (by omega)]

theorem readLittle_congr {m1 m2 : Memory} {a : Word} {n : Nat}
    (h : ∀ i < n, m1.bytes (a + UInt64.ofNat i) = m2.bytes (a + UInt64.ofNat i)) :
    m1.readLittle a n = m2.readLittle a n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [Memory.readLittle]
      rw [ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem nat_or_mul_two_pow {x y s : Nat} (hx : x < 2 ^ s) :
    (x ||| (y * 2 ^ s)) = x + y * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_or]
  by_cases hk : k < s
  · have hd : (y * 2 ^ s).testBit k = false := by
      rw [Nat.mul_comm, Nat.testBit_two_pow_mul]; simp [show ¬(s ≤ k) by omega]
    rw [hd, Bool.or_false]
    have hm : (x + y * 2 ^ s) % 2 ^ s = x := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    have h1 := congrArg (fun z => z.testBit k) hm
    rw [Nat.testBit_mod_two_pow] at h1
    simpa [hk] using h1.symm
  · have hx0 : x.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hx0, Bool.false_or]
    have hdiv : (x + y * 2 ^ s) / 2 ^ s = y := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hx, Nat.zero_add]
    have h1 := congrArg (fun z => z.testBit (k - s)) hdiv
    rw [Nat.testBit_div_two_pow] at h1
    have hadd : k - s + s = k := by omega
    rw [hadd] at h1
    rw [Nat.mul_comm] at h1
    rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
    simpa [show s ≤ k by omega] using h1.symm

theorem readLittle_lt (mem : Memory) (a : Word) : ∀ k ≤ 8, (mem.readLittle a k).toNat < 2 ^ (8 * k) := by
  intro k hk
  induction k with
  | zero => simp [Memory.readLittle]
  | succ m ih =>
      have hih := ih (by omega)
      have hb := u8_lt (mem.bytes (a + UInt64.ofNat m))
      simp only [Memory.readLittle, UInt64.toNat_or, UInt64.toNat_shiftLeft,
        UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
      have h8m : 8 * m % 64 = 8 * m := Nat.mod_eq_of_lt (by omega)
      have h8m64 : 8 * m % 2 ^ 64 = 8 * m := Nat.mod_eq_of_lt (by omega)
      rw [h8m64, h8m, Nat.shiftLeft_eq]
      apply Nat.or_lt_two_pow
      · exact Nat.lt_of_lt_of_le hih (Nat.pow_le_pow_right (by omega) (by omega))
      · have h1 : (mem.bytes (a + UInt64.ofNat m)).toNat * 2 ^ (8 * m) < 2 ^ (8 * (m + 1)) := by
          have : 2 ^ (8 * (m + 1)) = 2 ^ 8 * 2 ^ (8 * m) := by rw [← Nat.pow_add]; congr 1; omega
          rw [this]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))
        exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h1

theorem readLittle_succ_toNat (mem : Memory) (a : Word) {m : Nat} (hm : m < 8) :
    (mem.readLittle a (m + 1)).toNat =
      (mem.readLittle a m).toNat + (mem.bytes (a + UInt64.ofNat m)).toNat * 2 ^ (8 * m) := by
  have hih := readLittle_lt mem a m (by omega)
  have hb := u8_lt (mem.bytes (a + UInt64.ofNat m))
  have hshift : ((mem.bytes (a + UInt64.ofNat m)).toUInt64 <<< UInt64.ofNat (8 * m)).toNat =
      (mem.bytes (a + UInt64.ofNat m)).toNat * 2 ^ (8 * m) := by
    simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_ofNat']
    have h8m64 : 8 * m % 2 ^ 64 = 8 * m := Nat.mod_eq_of_lt (by omega)
    have h8m : 8 * m % 64 = 8 * m := Nat.mod_eq_of_lt (by omega)
    rw [h8m64, h8m, Nat.shiftLeft_eq]
    have hpow : 2 ^ (8 * (m + 1)) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : (mem.bytes (a + UInt64.ofNat m)).toNat * 2 ^ (8 * m) < 2 ^ (8 * (m + 1)) := by
      have : 2 ^ (8 * (m + 1)) = 2 ^ 8 * 2 ^ (8 * m) := by rw [← Nat.pow_add]; congr 1; omega
      rw [this]; exact Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hmul hpow)
  simp only [Memory.readLittle, UInt64.toNat_or, hshift]
  exact nat_or_mul_two_pow hih

theorem readLittle_byte (mem : Memory) (a : Word) :
    ∀ k ≤ 8, ∀ i < k, ((mem.readLittle a k).toNat / 2 ^ (8 * i)) % 256 = (mem.bytes (a + UInt64.ofNat i)).toNat := by
  intro k hk
  induction k with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      have hih := readLittle_lt mem a m (by omega)
      have hb := u8_lt (mem.bytes (a + UInt64.ofNat m))
      rw [readLittle_succ_toNat mem a (by omega)]
      by_cases he : i = m
      · subst he
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hih, Nat.zero_add,
            Nat.mod_eq_of_lt hb]
      · have hpow : 2 ^ (8 * m) = 2 ^ (8 * (m - i)) * 2 ^ (8 * i) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
        have hdvd : 256 ∣ (mem.bytes (a + UInt64.ofNat m)).toNat * 2 ^ (8 * (m - i)) :=
          Nat.dvd_trans (show 2 ^ 8 ∣ 2 ^ (8 * (m - i)) from Nat.pow_dvd_pow 2 (by omega))
            (Nat.dvd_mul_left _ _)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
        exact ih (by omega) i (by omega)

theorem read32_eq_bytes (mem : Memory) (a : Word) :
    (mem.read .w32 a).toUInt32.toNat =
      (mem.bytes a).toNat + (mem.bytes (a + 1)).toNat * 2 ^ 8 +
      (mem.bytes (a + 2)).toNat * 2 ^ 16 + (mem.bytes (a + 3)).toNat * 2 ^ 24 := by
  have h0 := u8_lt (mem.bytes a)
  have h1 := u8_lt (mem.bytes (a + 1))
  have h2 := u8_lt (mem.bytes (a + 2))
  have h3 := u8_lt (mem.bytes (a + 3))
  simp only [Memory.read, Width.bytes, UInt64.toUInt32, UInt32.toNat_ofNat']
  rw [readLittle_succ_toNat mem a (by omega),
      readLittle_succ_toNat mem a (by omega),
      readLittle_succ_toNat mem a (by omega),
      readLittle_succ_toNat mem a (by omega)]
  simp only [Memory.readLittle, UInt64.toNat_zero, Nat.zero_add, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero,
      show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem read32_bytes_eq {m1 m2 : Memory} {a : Word}
    (h : (m1.read .w32 a).toUInt32 = (m2.read .w32 a).toUInt32) {j : Nat} (hj : j < 4) :
    m1.bytes (a + UInt64.ofNat j) = m2.bytes (a + UInt64.ofNat j) := by
  have hn := congrArg UInt32.toNat h
  rw [read32_eq_bytes, read32_eq_bytes] at hn
  have ha0 := u8_lt (m1.bytes a); have ha1 := u8_lt (m1.bytes (a + 1))
  have ha2 := u8_lt (m1.bytes (a + 2)); have ha3 := u8_lt (m1.bytes (a + 3))
  have hb0 := u8_lt (m2.bytes a); have hb1 := u8_lt (m2.bytes (a + 1))
  have hb2 := u8_lt (m2.bytes (a + 2)); have hb3 := u8_lt (m2.bytes (a + 3))
  apply u8_eq
  match j, hj with
  | 0, _ => rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]; omega
  | 1, _ => rw [show UInt64.ofNat 1 = 1 from rfl]; omega
  | 2, _ => rw [show UInt64.ofNat 2 = 2 from rfl]; omega
  | 3, _ => rw [show UInt64.ofNat 3 = 3 from rfl]; omega

theorem read32_write32_self (mem : Memory) (a v : Word) :
    ((mem.write .w32 a v).read .w32 a).toUInt32 = v.toUInt32 := by
  apply u32_eq
  rw [read32_eq_bytes]
  have h0 := writeLittle_bytes_in mem a v (n := 4) (by omega) (i := 0) (by omega)
  have h1 := writeLittle_bytes_in mem a v (n := 4) (by omega) (i := 1) (by omega)
  have h2 := writeLittle_bytes_in mem a v (n := 4) (by omega) (i := 2) (by omega)
  have h3 := writeLittle_bytes_in mem a v (n := 4) (by omega) (i := 3) (by omega)
  simp only [Memory.write, Width.bytes] at h0 h1 h2 h3 ⊢
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at h0
  rw [show UInt64.ofNat 1 = 1 from rfl] at h1
  rw [show UInt64.ofNat 2 = 2 from rfl] at h2
  rw [show UInt64.ofNat 3 = 3 from rfl] at h3
  rw [h0, h1, h2, h3]
  simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_zero,
    UInt8.toNat_ofNat', UInt64.toUInt32, UInt32.toNat_ofNat', Nat.toUInt32_eq,
    Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reduceMod, Nat.reducePow, Nat.div_one]
  omega

theorem read32_write32_disjoint (mem : Memory) (a b v : Word)
    (hdisj : ∀ i < 4, ∀ j < 4, b + UInt64.ofNat j ≠ a + UInt64.ofNat i) :
    ((mem.write .w32 a v).read .w32 b).toUInt32 = (mem.read .w32 b).toUInt32 := by
  congr 1
  exact readLittle_congr fun j hj => writeLittle_bytes_other mem a v 4 fun i hi => hdisj i hi j hj

theorem read128_eq_pack4U32 (mem : Memory) (a : Word) :
    mem.read128 a = pack4U32
      (mem.read .w32 a).toUInt32
      (mem.read .w32 (a + 4)).toUInt32
      (mem.read .w32 (a + 8)).toUInt32
      (mem.read .w32 (a + 12)).toUInt32 := by
  apply pack4U32_eq_of_lanes
  intro l
  rw [vecLane32_pack4U32]
  have h128 : (mem.read128 a).toNat = (mem.read64 a).toNat + (mem.read64 (a + 8)).toNat * 2 ^ 64 := by
    simp only [Memory.read128, X86.Vec128.ofWords, BitVec.toNat_ofNat]
    have hlo := u64_lt (mem.read64 a); have hhi := u64_lt (mem.read64 (a + 8))
    exact Nat.mod_eq_of_lt (by omega)
  have hlo := u64_lt (mem.read64 a); have hhi := u64_lt (mem.read64 (a + 8))
  apply u32_eq
  simp only [vecLane32, UInt32.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, h128]
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ =>
      simp only [Row4.get, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [read32_eq_bytes]
      have b0 := readLittle_byte mem a 8 (by omega) 0 (by omega)
      have b1 := readLittle_byte mem a 8 (by omega) 1 (by omega)
      have b2 := readLittle_byte mem a 8 (by omega) 2 (by omega)
      have b3 := readLittle_byte mem a 8 (by omega) 3 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
      rw [show UInt64.ofNat 1 = 1 from rfl] at b1
      rw [show UInt64.ofNat 2 = 2 from rfl] at b2
      rw [show UInt64.ofNat 3 = 3 from rfl] at b3
      simp only [Memory.read64, Memory.read, Width.bytes] at hlo hhi ⊢
      omega
  | 1, _ =>
      simp only [Row4.get]
      rw [read32_eq_bytes]
      have b4 := readLittle_byte mem a 8 (by omega) 4 (by omega)
      have b5 := readLittle_byte mem a 8 (by omega) 5 (by omega)
      have b6 := readLittle_byte mem a 8 (by omega) 6 (by omega)
      have b7 := readLittle_byte mem a 8 (by omega) 7 (by omega)
      rw [show UInt64.ofNat 4 = 4 from rfl] at b4
      rw [show UInt64.ofNat 5 = 5 from rfl] at b5
      rw [show UInt64.ofNat 6 = 6 from rfl] at b6
      rw [show UInt64.ofNat 7 = 7 from rfl] at b7
      have ha1 : a + 4 + 1 = a + 5 := by rw [UInt64.add_assoc]; rfl
      have ha2 : a + 4 + 2 = a + 6 := by rw [UInt64.add_assoc]; rfl
      have ha3 : a + 4 + 3 = a + 7 := by rw [UInt64.add_assoc]; rfl
      rw [ha1, ha2, ha3]
      simp only [Memory.read64, Memory.read, Width.bytes] at hlo hhi ⊢
      omega
  | 2, _ =>
      simp only [Row4.get]
      rw [read32_eq_bytes]
      have b0 := readLittle_byte mem (a + 8) 8 (by omega) 0 (by omega)
      have b1 := readLittle_byte mem (a + 8) 8 (by omega) 1 (by omega)
      have b2 := readLittle_byte mem (a + 8) 8 (by omega) 2 (by omega)
      have b3 := readLittle_byte mem (a + 8) 8 (by omega) 3 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
      rw [show UInt64.ofNat 1 = 1 from rfl] at b1
      rw [show UInt64.ofNat 2 = 2 from rfl] at b2
      rw [show UInt64.ofNat 3 = 3 from rfl] at b3
      simp only [Memory.read64, Memory.read, Width.bytes] at hlo hhi ⊢
      omega
  | 3, _ =>
      simp only [Row4.get]
      rw [read32_eq_bytes]
      have b4 := readLittle_byte mem (a + 8) 8 (by omega) 4 (by omega)
      have b5 := readLittle_byte mem (a + 8) 8 (by omega) 5 (by omega)
      have b6 := readLittle_byte mem (a + 8) 8 (by omega) 6 (by omega)
      have b7 := readLittle_byte mem (a + 8) 8 (by omega) 7 (by omega)
      rw [show UInt64.ofNat 4 = 4 from rfl] at b4
      rw [show UInt64.ofNat 5 = 5 from rfl] at b5
      rw [show UInt64.ofNat 6 = 6 from rfl] at b6
      rw [show UInt64.ofNat 7 = 7 from rfl] at b7
      have ha0 : a + 12 = a + 8 + 4 := by rw [UInt64.add_assoc]; rfl
      have ha1 : a + 12 + 1 = a + 8 + 5 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      have ha2 : a + 12 + 2 = a + 8 + 6 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      have ha3 : a + 12 + 3 = a + 8 + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      rw [ha3, ha2, ha1, ha0]
      simp only [Memory.read64, Memory.read, Width.bytes] at hlo hhi ⊢
      omega

theorem write128_bytes_other (mem : Memory) (a : Word) (v : Vec128) {p : Word}
    (h : ∀ i < 16, p ≠ a + UInt64.ofNat i) :
    (mem.write128 a v).bytes p = mem.bytes p := by
  simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
  rw [writeLittle_bytes_other _ _ _ 8 fun i hi => by
        have haddr : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
        rw [haddr]; exact h (8 + i) (by omega)]
  exact writeLittle_bytes_other _ _ _ 8 fun i hi => h i (by omega)

theorem write128_read32_lane (mem : Memory) (a : Word) (v : Row4 UInt32) (l : Fin 4) :
    ((mem.write128 a (pack4U32 v.l0 v.l1 v.l2 v.l3)).read .w32 (a + UInt64.ofNat (4 * l.val))).toUInt32 =
      v.get l := by
  let vec := pack4U32 v.l0 v.l1 v.l2 v.l3
  have hvec : vec.toNat = v.l0.toNat + v.l1.toNat * 2 ^ 32 + v.l2.toNat * 2 ^ 64 + v.l3.toNat * 2 ^ 96 :=
    pack4U32_toNat v.l0 v.l1 v.l2 v.l3
  have h0 := u32_lt v.l0; have h1 := u32_lt v.l1; have h2 := u32_lt v.l2; have h3 := u32_lt v.l3
  have hlo : vec.lo.toNat = v.l0.toNat + v.l1.toNat * 2 ^ 32 := by
    simp only [X86.Vec128.lo, UInt64.toNat_ofNat', hvec]; omega
  have hhi : vec.hi.toNat = v.l2.toNat + v.l3.toNat * 2 ^ 32 := by
    simp only [X86.Vec128.hi, UInt64.toNat_ofNat', hvec]; omega
  have hloByte : ∀ i < 8, (mem.write128 a vec).bytes (a + UInt64.ofNat i) = (vec.lo >>> UInt64.ofNat (8 * i)).toUInt8 := by
    intro i hi
    simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
    rw [writeLittle_bytes_other _ _ _ 8 fun j hj => by
          intro heq
          have haddr : a + 8 + UInt64.ofNat j = a + UInt64.ofNat (8 + j) := by
            rw [UInt64.add_assoc, show (8 : Word) = UInt64.ofNat 8 from rfl, ← UInt64.ofNat_add]
          rw [haddr] at heq
          have hsub : UInt64.ofNat i = UInt64.ofNat (8 + j) := by
            have := congrArg (fun x => x - a) heq; simpa [UInt64.add_comm] using this
          have hnat := congrArg UInt64.toNat hsub
          simp only [UInt64.toNat_ofNat'] at hnat
          rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 8 + j < 2 ^ 64)] at hnat
          omega]
    exact writeLittle_bytes_in mem a vec.lo (by omega) hi
  have hhiByte : ∀ i < 8, (mem.write128 a vec).bytes (a + 8 + UInt64.ofNat i) = (vec.hi >>> UInt64.ofNat (8 * i)).toUInt8 := by
    intro i hi
    simp only [Memory.write128, Memory.write64, Memory.write, Width.bytes]
    exact writeLittle_bytes_in _ (a + 8) vec.hi (by omega) hi
  apply u32_eq
  rw [read32_eq_bytes]
  rcases l with ⟨l, hl⟩
  match l, hl with
  | 0, _ =>
      simp only [Row4.get, Nat.mul_zero]
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
      have b0 := hloByte 0 (by omega); have b1 := hloByte 1 (by omega)
      have b2 := hloByte 2 (by omega); have b3 := hloByte 3 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
      rw [show UInt64.ofNat 1 = 1 from rfl] at b1
      rw [show UInt64.ofNat 2 = 2 from rfl] at b2
      rw [show UInt64.ofNat 3 = 3 from rfl] at b3
      rw [b0, b1, b2, b3]
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_zero,
        UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, hlo, Nat.reduceMul, Nat.reduceMod,
        Nat.reducePow, Nat.div_one]
      omega
  | 1, _ =>
      simp only [Row4.get]
      have b4 := hloByte 4 (by omega); have b5 := hloByte 5 (by omega)
      have b6 := hloByte 6 (by omega); have b7 := hloByte 7 (by omega)
      rw [show UInt64.ofNat 4 = 4 from rfl] at b4
      rw [show UInt64.ofNat 5 = 5 from rfl] at b5
      rw [show UInt64.ofNat 6 = 6 from rfl] at b6
      rw [show UInt64.ofNat 7 = 7 from rfl] at b7
      have ha1 : a + 4 + 1 = a + 5 := by rw [UInt64.add_assoc]; rfl
      have ha2 : a + 4 + 2 = a + 6 := by rw [UInt64.add_assoc]; rfl
      have ha3 : a + 4 + 3 = a + 7 := by rw [UInt64.add_assoc]; rfl
      rw [show UInt64.ofNat (4 * 1) = 4 from rfl, ha1, ha2, ha3, b4, b5, b6, b7]
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt8.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, hlo, Nat.reduceMul, Nat.reduceMod, Nat.reducePow]
      omega
  | 2, _ =>
      simp only [Row4.get]
      have b0 := hhiByte 0 (by omega); have b1 := hhiByte 1 (by omega)
      have b2 := hhiByte 2 (by omega); have b3 := hhiByte 3 (by omega)
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at b0
      rw [show UInt64.ofNat 1 = 1 from rfl] at b1
      rw [show UInt64.ofNat 2 = 2 from rfl] at b2
      rw [show UInt64.ofNat 3 = 3 from rfl] at b3
      rw [show UInt64.ofNat (4 * 2) = 8 from rfl, b0, b1, b2, b3]
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt64.toNat_zero,
        UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, hhi, Nat.reduceMul, Nat.reduceMod,
        Nat.reducePow, Nat.div_one]
      omega
  | 3, _ =>
      simp only [Row4.get]
      have b4 := hhiByte 4 (by omega); have b5 := hhiByte 5 (by omega)
      have b6 := hhiByte 6 (by omega); have b7 := hhiByte 7 (by omega)
      rw [show UInt64.ofNat 4 = 4 from rfl] at b4
      rw [show UInt64.ofNat 5 = 5 from rfl] at b5
      rw [show UInt64.ofNat 6 = 6 from rfl] at b6
      rw [show UInt64.ofNat 7 = 7 from rfl] at b7
      have ha0 : a + 12 = a + 8 + 4 := by rw [UInt64.add_assoc]; rfl
      have ha1 : a + 12 + 1 = a + 8 + 5 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      have ha2 : a + 12 + 2 = a + 8 + 6 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      have ha3 : a + 12 + 3 = a + 8 + 7 := by rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
      rw [show UInt64.ofNat (4 * 3) = 12 from rfl, ha3, ha2, ha1, ha0, b4, b5, b6, b7]
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', UInt8.toNat_ofNat',
        Nat.shiftRight_eq_div_pow, hhi, Nat.reduceMul, Nat.reduceMod, Nat.reducePow]
      omega

theorem write128_read32_disjoint (mem : Memory) (a b : Word) (v : Vec128)
    (hdisj : ∀ i < 16, ∀ j < 4, b + UInt64.ofNat j ≠ a + UInt64.ofNat i) :
    ((mem.write128 a v).read .w32 b).toUInt32 = (mem.read .w32 b).toUInt32 := by
  congr 1
  exact readLittle_congr fun j hj => write128_bytes_other mem a v fun i hi => hdisj i hi j hj

/-! ## 3. Static row disjointness & addressing -/

def evalBase (ρ : Env) (ctx : Word) : Option (Base VReg) → Option Word
  | none => some 0
  | some .ctx => some ctx
  | some (.r b) => ρ[b]?

theorem evalAmode_of_base (ρ : Env) (ctx : Word) (base : Option (Base VReg)) (d : Int32) :
    evalAmode ρ ctx { base, index := none, disp := d } =
      (evalBase ρ ctx base).map (· + X86.signExtend32 d.toUInt32) := by
  unfold evalAmode evalBase
  cases base with
  | none => simp
  | some b =>
      cases b with
      | ctx => simp
      | r reg =>
          cases h : ρ[reg]? <;> simp [h]

theorem signExtend32_toNat (d : Int32) :
    (X86.signExtend32 d.toUInt32).toNat =
      if d.toInt < 0 then 2 ^ 64 - (-d.toInt).toNat else d.toInt.toNat := by
  unfold X86.signExtend32
  have hlt : d.toUInt32.toNat < 2 ^ 32 := u32_lt d.toUInt32
  have hint : d.toInt = if d.toUInt32.toNat < 2 ^ 31 then (d.toUInt32.toNat : Int)
      else (d.toUInt32.toNat : Int) - 2 ^ 32 := by
    have hbv : d.toUInt32.toNat = d.toBitVec.toNat := rfl
    rw [Int32.toInt, BitVec.toInt, ← hbv]
    split <;> omega
  by_cases hs : d.toUInt32 < 0x80000000
  · have hlt31 : d.toUInt32.toNat < 2 ^ 31 := hs
    have hnonneg : ¬(d.toInt < 0) := by omega
    simp only [hs, ↓reduceIte, hnonneg, UInt32.toNat_toUInt64]
    omega
  · have hge31 : 2 ^ 31 ≤ d.toUInt32.toNat := Nat.le_of_not_lt hs
    have hneg : d.toInt < 0 := by omega
    simp only [hs, ↓reduceIte, hneg, UInt64.toNat_or, UInt32.toNat_toUInt64]
    have hor : (d.toUInt32.toNat ||| (0xffffffff00000000 : Word).toNat) =
        d.toUInt32.toNat + (2 ^ 64 - 2 ^ 32) := by
      have hhi : (0xffffffff00000000 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 32 := by decide
      rw [hhi]
      exact nat_or_mul_two_pow hlt
    rw [hor]
    omega

theorem signExtend32_add_nat {d oi : Int32} {k : Nat}
    (hk : k ≤ 16) (h : d.toInt = oi.toInt + (k : Int)) :
    X86.signExtend32 d.toUInt32 = X86.signExtend32 oi.toUInt32 + UInt64.ofNat k := by
  apply u64_eq
  rw [UInt64.toNat_add, UInt64.toNat_ofNat', signExtend32_toNat d, signExtend32_toNat oi]
  have h1 : d.toInt ≤ 2147483647 := d.toInt_le
  have h2 : -2147483648 ≤ d.toInt := d.le_toInt
  have h3 : oi.toInt ≤ 2147483647 := oi.toInt_le
  have h4 : -2147483648 ≤ oi.toInt := oi.le_toInt
  split <;> split <;> omega

theorem rowOffsOk_step {rowOffs : Array Int32} (hok : rowOffsOk rowOffs = true) :
    0 < rowOffs.size ∧
    (∀ i < rowOffs.size, (rowOffs[i]!).toInt + 16 ≤ 2147483647) ∧
    (∀ i, (h : i + 1 < rowOffs.size) → (rowOffs[i]!).toInt + 16 ≤ (rowOffs[i + 1]!).toInt) ∧
    ((rowOffs[rowOffs.size - 1]!).toInt - (rowOffs[0]!).toInt ≤ 2147483647) := by
  unfold rowOffsOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hpos, hall⟩, hspan⟩ := hok
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hall i hi
    simp only [Array.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at h1
    simpa [Array.getElem!_eq_getD, Array.getD, hi] using h1.1
  · intro i hi
    have hi0 : i < rowOffs.size := by omega
    have h1 := hall i hi0
    simp only [Array.getElem?_eq_getElem hi0, Array.getElem?_eq_getElem hi, Bool.and_eq_true, decide_eq_true_eq] at h1
    simpa [Array.getElem!_eq_getD, Array.getD, hi0, hi] using h1.2
  · have h0 : 0 < rowOffs.size := hpos
    have hl : rowOffs.size - 1 < rowOffs.size := by omega
    simp only [Array.getElem?_eq_getElem h0, Array.getElem?_eq_getElem hl, decide_eq_true_eq] at hspan
    simpa [Array.getElem!_eq_getD, Array.getD, h0, hl] using hspan

theorem rowOffsOk_mono {rowOffs : Array Int32} (hok : rowOffsOk rowOffs = true)
    {i j : Nat} (hij : i < j) (hj : j < rowOffs.size) :
    (rowOffs[i]!).toInt + 16 ≤ (rowOffs[j]!).toInt ∧
    (rowOffs[j]!).toInt - (rowOffs[i]!).toInt ≤ 2147483647 := by
  obtain ⟨_, _, hstep, hspan⟩ := rowOffsOk_step hok
  have hle : ∀ a b, a ≤ b → b < rowOffs.size → (rowOffs[a]!).toInt ≤ (rowOffs[b]!).toInt := by
    intro a b hab hb
    induction b with
    | zero =>
        have : a = 0 := by omega
        subst this; exact Int.le_refl _
    | succ m ih =>
        by_cases he : a = m + 1
        · subst he; exact Int.le_refl _
        · have h1 := ih (by omega) (by omega)
          have h2 := hstep m hb
          omega
  have hlt16 : (rowOffs[i]!).toInt + 16 ≤ (rowOffs[j]!).toInt := by
    have h1 := hstep i (by omega)
    have h2 := hle (i + 1) j (by omega) hj
    omega
  have h0i := hle 0 i (by omega) (by omega)
  have hjl := hle j (rowOffs.size - 1) (by omega) (by omega)
  exact ⟨hlt16, by omega⟩

theorem rowOffsOk_disjoint {rowOffs : Array Int32} (hok : rowOffsOk rowOffs = true)
    (baseAddr : Word) {r1 r2 : Nat} (hr1 : r1 < rowOffs.size) (hr2 : r2 < rowOffs.size)
    (hne : r1 ≠ r2) {b1 b2 : Nat} (hb1 : b1 < 16) (hb2 : b2 < 16) :
    baseAddr + X86.signExtend32 (rowOffs[r1]!).toUInt32 + UInt64.ofNat b1 ≠
      baseAddr + X86.signExtend32 (rowOffs[r2]!).toUInt32 + UInt64.ofNat b2 := by
  intro heq
  have hord : ∀ a c, a < c → c < rowOffs.size →
      ∀ x y, x < 16 → y < 16 →
      baseAddr + X86.signExtend32 (rowOffs[a]!).toUInt32 + UInt64.ofNat x ≠
        baseAddr + X86.signExtend32 (rowOffs[c]!).toUInt32 + UInt64.ofNat y := by
    intro a c hac hc x y hx hy he
    obtain ⟨h16, hsp⟩ := rowOffsOk_mono hok hac hc
    have hcancel : X86.signExtend32 (rowOffs[a]!).toUInt32 + UInt64.ofNat x =
        X86.signExtend32 (rowOffs[c]!).toUInt32 + UInt64.ofNat y := by
      have h1 : baseAddr + (X86.signExtend32 (rowOffs[a]!).toUInt32 + UInt64.ofNat x) =
          baseAddr + (X86.signExtend32 (rowOffs[c]!).toUInt32 + UInt64.ofNat y) := by
        simpa [UInt64.add_assoc] using he
      have h2 := congrArg (fun z => z - baseAddr) h1
      simpa [UInt64.add_comm] using h2
    have hnat := congrArg UInt64.toNat hcancel
    rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
        signExtend32_toNat (rowOffs[a]!), signExtend32_toNat (rowOffs[c]!)] at hnat
    have ha1 : (rowOffs[a]!).toInt ≤ 2147483647 := (rowOffs[a]!).toInt_le
    have ha2 : -2147483648 ≤ (rowOffs[a]!).toInt := (rowOffs[a]!).le_toInt
    have hc1 : (rowOffs[c]!).toInt ≤ 2147483647 := (rowOffs[c]!).toInt_le
    have hc2 : -2147483648 ≤ (rowOffs[c]!).toInt := (rowOffs[c]!).le_toInt
    split at hnat <;> split at hnat <;> omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hord r1 r2 hlt hr2 b1 b2 hb1 hb2 heq
  · exact hord r2 r1 hgt hr1 b2 b1 hb2 hb1 heq.symm

theorem lane_disjoint_same_row (rowAddr : Word) {l1 l2 : Fin 4} (hne : l1 ≠ l2)
    {j1 j2 : Nat} (hj1 : j1 < 4) (hj2 : j2 < 4) :
    rowAddr + UInt64.ofNat (4 * l1.val) + UInt64.ofNat j1 ≠
      rowAddr + UInt64.ofNat (4 * l2.val) + UInt64.ofNat j2 := by
  intro heq
  have h1 : rowAddr + UInt64.ofNat (4 * l1.val + j1) = rowAddr + UInt64.ofNat (4 * l2.val + j2) := by
    simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
  have hsub : UInt64.ofNat (4 * l1.val + j1) = UInt64.ofNat (4 * l2.val + j2) := by
    have := congrArg (fun z => z - rowAddr) h1; simpa [UInt64.add_comm] using this
  have hnat := congrArg UInt64.toNat hsub
  simp only [UInt64.toNat_ofNat'] at hnat
  have hl1 := l1.isLt; have hl2 := l2.isLt
  rw [Nat.mod_eq_of_lt (by omega : 4 * l1.val + j1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * l2.val + j2 < 2 ^ 64)] at hnat
  have : l1.val = l2.val := by omega
  exact hne (Fin.ext this)

theorem lookupLane_spec {base : Option (Base VReg)} {rowOffs : Array Int32} {am : Amode VReg}
    {r : Nat} {lane : Fin 4} (h : lookupLane base rowOffs am = some (r, lane)) :
    am.base = base ∧ am.index = none ∧ r < rowOffs.size ∧
      am.disp.toInt = (rowOffs[r]!).toInt + (4 * lane.val : Int) := by
  unfold lookupLane at h
  split at h
  · cases h
  · rename_i hcond
    have hba : am.base = base := by
      cases hb : am.base == base with
      | true => exact beq_iff_eq.1 hb
      | false => simp [bne, hb] at hcond
    have hidx : am.index = none := by
      cases hi : am.index with
      | none => rfl
      | some _ => simp [hi] at hcond
    suffices ∀ n, n ≤ rowOffs.size → lookupLane.go rowOffs am n = some (r, lane) →
        r < rowOffs.size ∧ am.disp.toInt = (rowOffs[r]!).toInt + (4 * lane.val : Int) by
      obtain ⟨hr, hd⟩ := this rowOffs.size (Nat.le_refl _) h
      exact ⟨hba, hidx, hr, hd⟩
    intro n hn hg
    induction n with
    | zero => simp [lookupLane.go] at hg
    | succ m ih =>
        unfold lookupLane.go at hg
        have hr0 : rowOffs.size - (m + 1) < rowOffs.size := by omega
        simp only [Array.getElem?_eq_getElem hr0] at hg
        split at hg
        · rename_i h0; cases hg
          have h0' : am.disp.toInt - rowOffs[rowOffs.size - (m + 1)].toInt = 0 := beq_iff_eq.1 h0
          exact ⟨hr0, by simp [hr0]; omega⟩
        · split at hg
          · rename_i h1; cases hg
            have h1' : am.disp.toInt - rowOffs[rowOffs.size - (m + 1)].toInt = 4 := beq_iff_eq.1 h1
            exact ⟨hr0, by simp [hr0]; omega⟩
          · split at hg
            · rename_i h2; cases hg
              have h2' : am.disp.toInt - rowOffs[rowOffs.size - (m + 1)].toInt = 8 := beq_iff_eq.1 h2
              exact ⟨hr0, by simp [hr0]; omega⟩
            · split at hg
              · rename_i h3; cases hg
                have h3' : am.disp.toInt - rowOffs[rowOffs.size - (m + 1)].toInt = 12 := beq_iff_eq.1 h3
                exact ⟨hr0, by simp [hr0]; omega⟩
              · exact ih (by omega) hg

theorem lookupRow_spec {base : Option (Base VReg)} {rowOffs : Array Int32} {am : Amode VReg}
    {r : Nat} (h : lookupRow base rowOffs am = some r) :
    am.base = base ∧ am.index = none ∧ r < rowOffs.size ∧ am.disp = rowOffs[r]! := by
  unfold lookupRow at h
  split at h
  · cases h
  · rename_i hcond
    have hba : am.base = base := by
      cases hb : am.base == base with
      | true => exact beq_iff_eq.1 hb
      | false => simp [bne, hb] at hcond
    have hidx : am.index = none := by
      cases hi : am.index with
      | none => rfl
      | some _ => simp [hi] at hcond
    suffices ∀ n, n ≤ rowOffs.size → lookupRow.go rowOffs am n = some r →
        r < rowOffs.size ∧ am.disp = rowOffs[r]! by
      obtain ⟨hr, hd⟩ := this rowOffs.size (Nat.le_refl _) h
      exact ⟨hba, hidx, hr, hd⟩
    intro n hn hg
    induction n with
    | zero => simp [lookupRow.go] at hg
    | succ m ih =>
        unfold lookupRow.go at hg
        have hr0 : rowOffs.size - (m + 1) < rowOffs.size := by omega
        simp only [Array.getElem?_eq_getElem hr0] at hg
        split at hg
        · rename_i heq
          cases hg
          exact ⟨hr0, by simp [hr0]; exact beq_iff_eq.1 heq⟩
        · exact ih (by omega) hg

/-! ## 4. `LaneDag` monotonicity & evaluation soundness -/

def NodeOk (n : Nat) : LaneNode → Prop
  | .row _ _ | .const _ => True
  | .bin _ a b => a < n ∧ b < n
  | .shl a _ | .shr a _ | .ror a _ => a < n

def DagWF (dag : LaneDag) : Prop :=
  ∀ i nd, dag[i]? = some nd → NodeOk i nd

def DagExtends (d1 d2 : LaneDag) : Prop :=
  d1.size ≤ d2.size ∧ ∀ i < d1.size, d2[i]? = d1[i]?

theorem DagExtends.refl (d : LaneDag) : DagExtends d d :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem DagExtends.trans {d1 d2 d3 : LaneDag} (h1 : DagExtends d1 d2) (h2 : DagExtends d2 d3) :
    DagExtends d1 d3 :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by rw [h2.2 i (Nat.lt_of_lt_of_le hi h1.1), h1.2 i hi]⟩

theorem DagExtends.push (d : LaneDag) (nd : LaneNode) : DagExtends d (d.push nd) := by
  refine ⟨by simp, fun i hi => ?_⟩
  rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem?_eq_getElem hi, Array.getElem_push_lt hi]

theorem DagWF.push {d : LaneDag} {nd : LaneNode} (hwf : DagWF d) (hnd : NodeOk d.size nd) :
    DagWF (d.push nd) := by
  intro i x hx
  have hlt : i < (d.push nd).size := (Array.getElem?_eq_some_iff.1 hx).1
  by_cases hi : i < d.size
  · rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_push_lt hi] at hx
    exact hwf i x (by rw [Array.getElem?_eq_getElem hi]; exact hx)
  · have he : i = d.size := by simp at hlt; omega
    subst he
    rw [Array.getElem?_eq_getElem (by simp), Array.getElem_push_eq] at hx
    cases hx; exact hnd

theorem eval_push (dag : LaneDag) (nd : LaneNode) (init : Nat → Fin 4 → UInt32) :
    LaneDag.eval (dag.push nd) init =
      (LaneDag.eval dag init).push (LaneDag.evalNode init (LaneDag.eval dag init) nd) := by
  unfold LaneDag.eval
  rw [Array.foldl_push]

theorem eval_size (dag : LaneDag) (init : Nat → Fin 4 → UInt32) :
    (LaneDag.eval dag init).size = dag.size := by
  unfold LaneDag.eval
  rw [← Array.foldl_toList]
  suffices ∀ (l : List LaneNode) (acc : Array UInt32),
      (l.foldl (fun vals nd => vals.push (LaneDag.evalNode init vals nd)) acc).size = acc.size + l.length by
    simpa using this dag.toList #[]
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; omega

theorem arr_getD_eq_getElem {α : Type _} (a : Array α) (i : Nat) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  unfold Array.getD
  simp only [h, ↓reduceDIte]
  rfl

theorem eval_getD_push_lt (dag : LaneDag) (nd : LaneNode) (init : Nat → Fin 4 → UInt32)
    {i : Nat} (hi : i < dag.size) :
    (LaneDag.eval (dag.push nd) init).getD i 0 = (LaneDag.eval dag init).getD i 0 := by
  rw [eval_push]
  have hsz : i < (LaneDag.eval dag init).size := by rw [eval_size]; exact hi
  rw [arr_getD_eq_getElem _ _ _ (by simp; omega), arr_getD_eq_getElem _ _ _ hsz, Array.getElem_push_lt hsz]

theorem eval_getD_push_eq (dag : LaneDag) (nd : LaneNode) (init : Nat → Fin 4 → UInt32) :
    (LaneDag.eval (dag.push nd) init).getD dag.size 0 = LaneDag.evalNode init (LaneDag.eval dag init) nd := by
  rw [eval_push]
  have hsz : (LaneDag.eval dag init).size = dag.size := eval_size dag init
  rw [arr_getD_eq_getElem _ _ _ (by simp; omega)]
  exact Array.getElem_push_eq (xs := LaneDag.eval dag init) (x := LaneDag.evalNode init (LaneDag.eval dag init) nd) |> fun h => by
    simpa [hsz] using h

theorem eval_getD_extends {d1 d2 : LaneDag} (hext : DagExtends d1 d2)
    (init : Nat → Fin 4 → UInt32) {i : Nat} (hi : i < d1.size) :
    (LaneDag.eval d2 init).getD i 0 = (LaneDag.eval d1 init).getD i 0 := by
  suffices ∀ (n : Nat) (a b : LaneDag), b.size = a.size + n → DagExtends a b →
      ∀ j < a.size, (LaneDag.eval b init).getD j 0 = (LaneDag.eval a init).getD j 0 by
    exact this (d2.size - d1.size) d1 d2 (by have := hext.1; omega) hext i hi
  intro n
  induction n with
  | zero =>
      intro a b hsz he j hj
      have heq : b = a := by
        apply Array.ext
        · omega
        · intro k hk1 hk2
          have h1 := he.2 k hk2
          rw [Array.getElem?_eq_getElem hk1, Array.getElem?_eq_getElem hk2] at h1
          exact Option.some.inj h1
      rw [heq]
  | succ m ih =>
      intro a b hsz he j hj
      have hpos : 0 < b.size := by omega
      have hpop : b = b.pop.push (b[b.size - 1]'(by omega)) := by
        apply Array.ext
        · simp; omega
        · intro k hk1 hk2
          by_cases hlt : k < b.size - 1
          · rw [Array.getElem_push_lt (by simp; omega), Array.getElem_pop]
          · have hk : k = b.size - 1 := by omega
            subst hk
            have hps : b.pop.size = b.size - 1 := by simp
            simp [Array.getElem_push, hps]
      have hePop : DagExtends a b.pop := by
        refine ⟨by simp; omega, fun k hk => ?_⟩
        have h1 := he.2 k hk
        rw [Array.getElem?_eq_getElem (by simp; omega), Array.getElem_pop]
        rw [Array.getElem?_eq_getElem (by omega)] at h1
        exact h1
      rw [hpop, eval_getD_push_lt _ _ _ (by simp; omega)]
      exact ih a b.pop (by simp; omega) hePop j hj

theorem eval_getD_at {dag : LaneDag} (hwf : DagWF dag) (init : Nat → Fin 4 → UInt32)
    {i : Nat} {nd : LaneNode} (h : dag[i]? = some nd) :
    (LaneDag.eval dag init).getD i 0 = LaneDag.evalNode init (LaneDag.eval dag init) nd := by
  have hi : i < dag.size := (Array.getElem?_eq_some_iff.1 h).1
  let pre := dag.extract 0 i
  have hpreSize : pre.size = i := by simp [pre]; omega
  have hpreExt : DagExtends pre dag := by
    refine ⟨by omega, fun k hk => ?_⟩
    have hk' : k < i := by omega
    rw [Array.getElem?_eq_getElem (by omega), Array.getElem?_eq_getElem hk]
    simp [pre]
  have hpushExt : DagExtends (pre.push nd) dag := by
    refine ⟨by simp [hpreSize]; omega, fun k hk => ?_⟩
    by_cases hlt : k < i
    · rw [Array.getElem?_eq_getElem hk, Array.getElem_push_lt (by omega), ← Array.getElem?_eq_getElem (by omega)]
      exact hpreExt.2 k (by omega)
    · have hk' : k = i := by simp [hpreSize] at hk; omega
      subst hk'
      rw [Array.getElem?_eq_getElem hk]
      have hget : (pre.push nd)[k] = nd := by simp [Array.getElem_push, hpreSize]
      rw [hget]; exact h
  have h1 := eval_getD_extends hpushExt init (i := i) (by simp [hpreSize])
  have h2 : (LaneDag.eval (pre.push nd) init).getD i 0 =
      LaneDag.evalNode init (LaneDag.eval pre init) nd := by
    rw [← hpreSize]; exact eval_getD_push_eq pre nd init
  rw [h1, h2]
  have hok := hwf i nd h
  cases nd with
  | row r l => rfl
  | const v => rfl
  | bin op a b =>
      simp only [NodeOk] at hok
      simp only [LaneDag.evalNode]
      rw [eval_getD_extends hpreExt init (by omega), eval_getD_extends hpreExt init (by omega)]
  | shl a k =>
      simp only [NodeOk] at hok
      simp only [LaneDag.evalNode]
      rw [eval_getD_extends hpreExt init (by omega)]
  | shr a k =>
      simp only [NodeOk] at hok
      simp only [LaneDag.evalNode]
      rw [eval_getD_extends hpreExt init (by omega)]
  | ror a k =>
      simp only [NodeOk] at hok
      simp only [LaneDag.evalNode]
      rw [eval_getD_extends hpreExt init (by omega)]

private theorem u32BinOp_beq_eq {a b : U32BinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem laneNode_beq_eq {a b : LaneNode} (h : (a == b) = true) : a = b := by
  match a, b with
  | .row r1 l1, .row r2 l2 =>
      have h' : (r1 == r2 && l1 == l2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
  | .const v1, .const v2 =>
      have h' : (v1 == v2) = true := h
      rw [beq_iff_eq.1 h']
  | .bin op1 a1 b1, .bin op2 a2 b2 =>
      have h' : (op1 == op2 && (a1 == a2 && b1 == b2)) = true := h
      simp only [Bool.and_eq_true] at h'
      rw [u32BinOp_beq_eq h'.1, beq_iff_eq.1 h'.2.1, beq_iff_eq.1 h'.2.2]
  | .shl a1 k1, .shl a2 k2 =>
      have h' : (a1 == a2 && k1 == k2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
  | .shr a1 k1, .shr a2 k2 =>
      have h' : (a1 == a2 && k1 == k2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
  | .ror a1 k1, .ror a2 k2 =>
      have h' : (a1 == a2 && k1 == k2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
  | .row _ _, .const _ | .row _ _, .bin _ _ _ | .row _ _, .shl _ _ | .row _ _, .shr _ _ | .row _ _, .ror _ _
  | .const _, .row _ _ | .const _, .bin _ _ _ | .const _, .shl _ _ | .const _, .shr _ _ | .const _, .ror _ _
  | .bin _ _ _, .row _ _ | .bin _ _ _, .const _ | .bin _ _ _, .shl _ _ | .bin _ _ _, .shr _ _ | .bin _ _ _, .ror _ _
  | .shl _ _, .row _ _ | .shl _ _, .const _ | .shl _ _, .bin _ _ _ | .shl _ _, .shr _ _ | .shl _ _, .ror _ _
  | .shr _ _, .row _ _ | .shr _ _, .const _ | .shr _ _, .bin _ _ _ | .shr _ _, .shl _ _ | .shr _ _, .ror _ _
  | .ror _ _, .row _ _ | .ror _ _, .const _ | .ror _ _, .bin _ _ _ | .ror _ _, .shl _ _ | .ror _ _, .shr _ _ =>
      cases h

theorem intern_spec {dag : LaneDag} (hwf : DagWF dag) {nd : LaneNode} (hnd : NodeOk dag.size nd)
    (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.intern dag nd
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
    (LaneDag.eval p.2 init).getD p.1 0 = LaneDag.evalNode init (LaneDag.eval dag init) nd := by
  unfold LaneDag.intern
  cases hf : dag.findIdx? (· == nd) with
  | none =>
      exact ⟨by simp, hwf.push hnd, DagExtends.push dag nd, eval_getD_push_eq dag nd init⟩
  | some idx =>
      have hiff := Array.findIdx?_eq_some_iff_getElem.1 hf
      obtain ⟨hlt, hpred, _⟩ := hiff
      have hget : dag[idx]? = some nd := by
        rw [Array.getElem?_eq_getElem hlt, laneNode_beq_eq hpred]
      exact ⟨hlt, hwf, DagExtends.refl dag, eval_getD_at hwf init hget⟩

theorem mkConst_spec {dag : LaneDag} (hwf : DagWF dag) (v : UInt32) (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkConst dag v
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧ (LaneDag.eval p.2 init).getD p.1 0 = v :=
  intern_spec hwf (nd := .const v) trivial init

theorem mkRow_spec {dag : LaneDag} (hwf : DagWF dag) (r : Nat) (l : Fin 4) (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkRow dag r l
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧ (LaneDag.eval p.2 init).getD p.1 0 = init r l :=
  intern_spec hwf (nd := .row r l) trivial init

theorem mkShl_spec {dag : LaneDag} (hwf : DagWF dag) {a : Nat} (ha : a < dag.size) (k : Nat)
    (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkShl dag a k
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
    (LaneDag.eval p.2 init).getD p.1 0 = (LaneDag.eval dag init).getD a 0 <<< UInt32.ofNat (k % 32) := by
  unfold LaneDag.mkShl
  by_cases hz : k % 32 = 0
  · simp [hz, ha, hwf, DagExtends.refl]
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact intern_spec hwf (nd := .shl a (k % 32)) ha init

theorem mkShr_spec {dag : LaneDag} (hwf : DagWF dag) {a : Nat} (ha : a < dag.size) (k : Nat)
    (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkShr dag a k
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
    (LaneDag.eval p.2 init).getD p.1 0 = (LaneDag.eval dag init).getD a 0 >>> UInt32.ofNat (k % 32) := by
  unfold LaneDag.mkShr
  by_cases hz : k % 32 = 0
  · simp [hz, ha, hwf, DagExtends.refl]
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact intern_spec hwf (nd := .shr a (k % 32)) ha init

theorem mkRor_spec {dag : LaneDag} (hwf : DagWF dag) {a : Nat} (ha : a < dag.size) (k : Nat)
    (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkRor dag a k
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
    (LaneDag.eval p.2 init).getD p.1 0 = ror32 ((LaneDag.eval dag init).getD a 0) (k % 32) := by
  unfold LaneDag.mkRor
  by_cases hz : k % 32 = 0
  · simp [hz, ha, hwf, DagExtends.refl, ror32_zero]
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    exact intern_spec hwf (nd := .ror a (k % 32)) ha init

theorem mkBin_spec {dag : LaneDag} (hwf : DagWF dag) (op : U32BinOp) {a b : Nat}
    (ha : a < dag.size) (hb : b < dag.size) (init : Nat → Fin 4 → UInt32) :
    let p := LaneDag.mkBin dag op a b
    p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
    (LaneDag.eval p.2 init).getD p.1 0 = op.eval ((LaneDag.eval dag init).getD a 0) ((LaneDag.eval dag init).getD b 0) := by
  have hdef : ∀ (op' : U32BinOp),
      let q := if op'.isComm && b < a then (b, a) else (a, b)
      let p := LaneDag.intern dag (.bin op' q.1 q.2)
      p.1 < p.2.size ∧ DagWF p.2 ∧ DagExtends dag p.2 ∧
      (LaneDag.eval p.2 init).getD p.1 0 = op'.eval ((LaneDag.eval dag init).getD a 0) ((LaneDag.eval dag init).getD b 0) := by
    intro op'
    by_cases hswap : op'.isComm && decide (b < a)
    · simp only [hswap, ↓reduceIte]
      have hcomm : op'.isComm = true := ((Bool.and_eq_true _ _).mp hswap).1
      obtain ⟨h1, h2, h3, h4⟩ := intern_spec hwf (nd := .bin op' b a) ⟨hb, ha⟩ init
      exact ⟨h1, h2, h3, by rw [h4]; exact u32_bin_comm hcomm _ _⟩
    · simp only [hswap, Bool.false_eq_true, ↓reduceIte]
      exact intern_spec hwf (nd := .bin op' a b) ⟨ha, hb⟩ init
  unfold LaneDag.mkBin
  cases op with
  | add => simpa [U32BinOp.isComm] using hdef .add
  | sub => simpa [U32BinOp.isComm] using hdef .sub
  | xor => simpa [U32BinOp.isComm] using hdef .xor
  | and => simpa [U32BinOp.isComm] using hdef .and
  | or =>
      cases hga : dag[a]? with
      | none => simpa [U32BinOp.isComm] using hdef .or
      | some na =>
          cases hgb : dag[b]? with
          | none => simpa [U32BinOp.isComm] using hdef .or
          | some nb =>
              cases na with
              | shr x k =>
                  cases nb with
                  | shl y j =>
                      by_cases hcond : x == y && decide (0 < k) && decide (k < 32) && j == 32 - k
                      · simp only [hcond, ↓reduceIte]
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨rfl, hk0⟩, hk32⟩, rfl⟩ := hcond
                        have hx : x < dag.size := Nat.lt_trans (hwf a _ hga) ha
                        obtain ⟨h1, h2, h3, h4⟩ := mkRor_spec hwf hx k init
                        refine ⟨h1, h2, h3, ?_⟩
                        rw [h4, Nat.mod_eq_of_lt hk32, ror32_eq_or_shr_shl _ hk0 hk32]
                        have eva := eval_getD_at hwf init hga
                        have evb := eval_getD_at hwf init hgb
                        simp only [LaneDag.evalNode] at eva evb
                        rw [eva, evb]; rfl
                      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                        simpa [U32BinOp.isComm] using hdef .or
                  | _ => simpa [U32BinOp.isComm] using hdef .or
              | shl y j =>
                  cases nb with
                  | shr x k =>
                      by_cases hcond : x == y && decide (0 < k) && decide (k < 32) && j == 32 - k
                      · simp only [hcond, ↓reduceIte]
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                        obtain ⟨⟨⟨rfl, hk0⟩, hk32⟩, rfl⟩ := hcond
                        have hx : x < dag.size := Nat.lt_trans (hwf b _ hgb) hb
                        obtain ⟨h1, h2, h3, h4⟩ := mkRor_spec hwf hx k init
                        refine ⟨h1, h2, h3, ?_⟩
                        rw [h4, Nat.mod_eq_of_lt hk32, ror32_eq_or_shr_shl _ hk0 hk32]
                        have eva := eval_getD_at hwf init hga
                        have evb := eval_getD_at hwf init hgb
                        simp only [LaneDag.evalNode] at eva evb
                        rw [eva, evb]; exact UInt32.or_comm _ _
                      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                        simpa [U32BinOp.isComm] using hdef .or
                  | _ => simpa [U32BinOp.isComm] using hdef .or
              | _ => simpa [U32BinOp.isComm] using hdef .or

theorem initRowsDag_spec (numRows : Nat) (init : Nat → Fin 4 → UInt32) :
    let res := initRowsDag numRows
    DagWF res.1 ∧ res.2.size = numRows ∧
    ∀ r < numRows, ∀ l : Fin 4,
      let id := (res.2[r]!).get l
      id < res.1.size ∧ (LaneDag.eval res.1 init).getD id 0 = init r l := by
  unfold initRowsDag
  let stepFn : LaneDag × Array (Row4 Nat) → Nat → LaneDag × Array (Row4 Nat) := fun p r =>
    let p0 := LaneDag.mkRow p.1 r ⟨0, by decide⟩
    let p1 := LaneDag.mkRow p0.2 r ⟨1, by decide⟩
    let p2 := LaneDag.mkRow p1.2 r ⟨2, by decide⟩
    let p3 := LaneDag.mkRow p2.2 r ⟨3, by decide⟩
    (p3.2, p.2.push ⟨p0.1, p1.1, p2.1, p3.1⟩)
  suffices ∀ (xs : List Nat) (dag0 : LaneDag) (rows0 : Array (Row4 Nat)),
      DagWF dag0 →
      (∀ i < rows0.size, ∀ l : Fin 4,
        let id := (rows0[i]!).get l
        id < dag0.size ∧ (LaneDag.eval dag0 init).getD id 0 = init i l) →
      (∀ k, k < xs.length → xs[k]! = rows0.size + k) →
      let res := xs.foldl stepFn (dag0, rows0)
      DagWF res.1 ∧ res.2.size = rows0.size + xs.length ∧
      ∀ i < res.2.size, ∀ l : Fin 4,
        let id := (res.2[i]!).get l
        id < res.1.size ∧ (LaneDag.eval res.1 init).getD id 0 = init i l by
    obtain ⟨h1, h2, h3⟩ := this (List.range numRows) #[] #[]
      (fun i nd h => by simp at h)
      (fun i hi => by simp at hi)
      (fun k hk => by simp at hk; simp [List.getElem!_eq_getElem?_getD, List.getElem?_range hk])
    simp only [Array.size_empty, List.length_range, Nat.zero_add] at h2
    exact ⟨h1, h2, fun r hr => h3 r (by rw [h2]; exact hr)⟩
  intro xs
  induction xs with
  | nil => intro dag0 rows0 hwf hprev _; exact ⟨hwf, by simp, hprev⟩
  | cons r rs ih =>
      intro dag0 rows0 hwf hprev hidx
      have hr : r = rows0.size := by
        have := hidx 0 (by simp); simpa using this
      subst hr
      obtain ⟨h0lt, hwf1, hext1, h0ev⟩ := mkRow_spec hwf rows0.size ⟨0, by decide⟩ init
      let p0 := LaneDag.mkRow dag0 rows0.size ⟨0, by decide⟩
      obtain ⟨h1lt, hwf2, hext2, h1ev⟩ := mkRow_spec hwf1 rows0.size ⟨1, by decide⟩ init
      let p1 := LaneDag.mkRow p0.2 rows0.size ⟨1, by decide⟩
      obtain ⟨h2lt, hwf3, hext3, h2ev⟩ := mkRow_spec hwf2 rows0.size ⟨2, by decide⟩ init
      let p2 := LaneDag.mkRow p1.2 rows0.size ⟨2, by decide⟩
      obtain ⟨h3lt, hwf4, hext4, h3ev⟩ := mkRow_spec hwf3 rows0.size ⟨3, by decide⟩ init
      let p3 := LaneDag.mkRow p2.2 rows0.size ⟨3, by decide⟩
      have hext04 : DagExtends dag0 p3.2 := hext1.trans (hext2.trans (hext3.trans hext4))
      have hext14 : DagExtends p0.2 p3.2 := hext2.trans (hext3.trans hext4)
      have hext24 : DagExtends p1.2 p3.2 := hext3.trans hext4
      have hprev' : ∀ i < (rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩).size, ∀ l : Fin 4,
          let id := ((rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩)[i]!).get l
          id < p3.2.size ∧ (LaneDag.eval p3.2 init).getD id 0 = init i l := by
        intro i hi l
        simp only [Array.size_push] at hi
        by_cases hlt : i < rows0.size
        · obtain ⟨hilt, hiev⟩ := hprev i hlt l
          have hget : (rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩)[i]! = rows0[i]! := by
            rw [Array.getElem!_eq_getD, Array.getElem!_eq_getD,
              arr_getD_eq_getElem _ _ _ (by simp; omega), arr_getD_eq_getElem _ _ _ hlt, Array.getElem_push_lt hlt]
          rw [hget]
          exact ⟨Nat.lt_of_lt_of_le hilt hext04.1, by rw [eval_getD_extends hext04 init hilt, hiev]⟩
        · have heq : i = rows0.size := by omega
          subst heq
          have hget : (rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩)[rows0.size]! = ⟨p0.1, p1.1, p2.1, p3.1⟩ := by
            rw [Array.getElem!_eq_getD, arr_getD_eq_getElem _ _ _ (by simp), Array.getElem_push_eq]
          rw [hget]
          rcases l with ⟨l, hl⟩
          match l, hl with
          | 0, _ => exact ⟨Nat.lt_of_lt_of_le h0lt hext14.1, by simp only [Row4.get]; rw [eval_getD_extends hext14 init h0lt]; exact h0ev⟩
          | 1, _ => exact ⟨Nat.lt_of_lt_of_le h1lt hext24.1, by simp only [Row4.get]; rw [eval_getD_extends hext24 init h1lt]; exact h1ev⟩
          | 2, _ => exact ⟨Nat.lt_of_lt_of_le h2lt hext4.1, by simp only [Row4.get]; rw [eval_getD_extends hext4 init h2lt]; exact h2ev⟩
          | 3, _ => exact ⟨h3lt, by simp only [Row4.get]; exact h3ev⟩
      have hres := ih p3.2 (rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩) hwf4 hprev'
        (fun k hk => by
          have := hidx (k + 1) (by simp; omega)
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, Array.size_push] at this ⊢
          rw [this]; omega)
      have hstepEq : stepFn (dag0, rows0) rows0.size = (p3.2, rows0.push ⟨p0.1, p1.1, p2.1, p3.1⟩) := rfl
      simp only [List.foldl_cons, hstepEq]
      refine ⟨hres.1, by simp [hres.2.1]; omega, hres.2.2⟩

end IxCC.Xv.Select.Proof.RegSimd
