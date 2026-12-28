import IxCC.Xv.Select.LoopXmm
import IxCC.Xv.Select.Proof.RegSimdBits
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Soundness of Cross-Block `XMM` Loop Promotion (`Xv.Select.Proof.LoopXmm`)

Proves `optFunc_spec`, `optFunc_sim`, `optProgram_eval_eq`, and `optProgram_sim`
(`Sem.Sim Eq id`, exact identity clock) for `IxCC.Xv.Select.LoopXmm`, depending
solely on the decidable fail-closed validator `validateLoopXmm`.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof.LoopXmm

open IxCC.X86 (Memory Vec128)
open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select.LoopXmm
open IxCC.Xv.Select.Proof.RegSimd

/-! ## 1. Memory, `Int32` Disjointness, and Memory-Independence -/

private theorem not_contains_iff {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {x : α} :
    xs.contains x = false ↔ x ∉ xs := by
  constructor
  · intro h hm
    have := List.contains_iff_mem.mpr hm
    rw [h] at this; cases this
  · intro h
    cases hc : xs.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.mp hc) h

private theorem Memory.ext {m1 m2 : Memory}
    (hb : ∀ p, m1.bytes p = m2.bytes p)
    (hr : m1.readable = m2.readable)
    (hw : m1.writable = m2.writable) : m1 = m2 := by
  cases m1; cases m2; simp only at hb hr hw
  subst hr; subst hw
  congr 1; exact funext hb

/-- Effective address of a promoted row `[baseVal + disp]`. -/
private def rowAddr (baseVal : Word) (disp : Int32) : Word :=
  baseVal + X86.signExtend32 disp.toUInt32

/-- Evaluate a `Base VReg` in `(ρ, ctx)`. -/
private def evalBase (ρ : Env) (ctx : Word) : Base VReg → Option Word
  | .ctx => some ctx
  | .r v => ρ[v]?

private theorem evalAmode_rowAmode (ρ : Env) (ctx : Word) (base : Base VReg) (disp : Int32) :
    evalAmode ρ ctx (rowAmode base disp) =
      (evalBase ρ ctx base).map (fun bv => rowAddr bv disp) := by
  cases base with
  | ctx => simp [evalAmode, rowAmode, evalBase, rowAddr]
  | r v =>
      simp only [evalAmode, rowAmode, evalBase, rowAddr, bind, Option.bind]
      cases h : ρ[v]? <;> simp

private theorem evalAmode_noIndex (ρ : Env) (ctx : Word) (a : Amode VReg)
    (base : Base VReg) (hb : a.base = some base) (hi : a.index = none) :
    evalAmode ρ ctx a = (evalBase ρ ctx base).map (fun bv => rowAddr bv a.disp) := by
  cases a with
  | mk b idx d =>
      simp only at hb hi; subst hb; subst hi
      exact evalAmode_rowAmode ρ ctx base d

private theorem u64_add_8_add (a : Word) (i : Nat) :
    (a + 8) + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
  apply UInt64.toNat_inj.mp
  have h8 : (8 : UInt64).toNat = 8 := rfl
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h8]
  omega

private theorem u64_add_ne_add_8 (a : Word) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    a + UInt64.ofNat i ≠ (a + 8) + UInt64.ofNat j := by
  intro heq
  have hn := congrArg UInt64.toNat heq
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have ha : a.toNat < 2 ^ 64 := a.toNat_lt_size
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', h8] at hn
  omega

private theorem readLittle8_shr_toUInt8 (mem : Memory) (a : Word) {i : Nat} (hi : i < 8) :
    ((mem.readLittle a 8) >>> UInt64.ofNat (8 * i)).toUInt8 = mem.bytes (a + UInt64.ofNat i) := by
  apply u8_eq
  have h1 := readLittle_byte mem a 8 (Nat.le_refl 8) i hi
  have hshift : (8 * i) % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  have hlt64 : 8 * i < 2 ^ 64 := by omega
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt hlt64, hshift, Nat.shiftRight_eq_div_pow]
  exact h1

private theorem int32_toInt_bounds (d : Int32) :
    -(2 ^ 31 : Int) ≤ d.toInt ∧ d.toInt < 2 ^ 31 := by
  have hd_lt : d.toBitVec.toNat < 2 ^ 32 := d.toBitVec.isLt
  have hmsb : d.toBitVec.msb = decide (2 ^ 31 ≤ d.toBitVec.toNat) :=
    BitVec.msb_eq_decide (x := d.toBitVec)
  have hint : d.toInt = d.toBitVec.toInt := rfl
  rw [hint, BitVec.toInt_eq_msb_cond, hmsb]
  by_cases h : 2 ^ 31 ≤ d.toBitVec.toNat
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem signExtend32_toNat_eq (d : Int32) :
    (X86.signExtend32 d.toUInt32).toNat =
      if 0 ≤ d.toInt then d.toInt.toNat else 2 ^ 64 - (-d.toInt).toNat := by
  have hd_u32 : d.toUInt32.toNat = d.toBitVec.toNat := rfl
  have hd_lt : d.toUInt32.toNat < 2 ^ 32 := d.toUInt32.toNat_lt_size
  have hd_int : d.toInt = d.toBitVec.toInt := rfl
  rw [hd_int, BitVec.toInt_eq_msb_cond]
  have hmsb : d.toBitVec.msb = decide (2 ^ 31 ≤ d.toUInt32.toNat) := by
    rw [hd_u32]; exact BitVec.msb_eq_decide (x := d.toBitVec)
  unfold X86.signExtend32
  have h80 : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
  have hlt_iff : (d.toUInt32 < (0x80000000 : UInt32)) ↔ d.toUInt32.toNat < 2 ^ 31 := by
    change d.toUInt32.toNat < (0x80000000 : UInt32).toNat ↔ _
    rw [h80]
  by_cases hlt : d.toUInt32 < (0x80000000 : UInt32)
  · have hnat : d.toUInt32.toNat < 2 ^ 31 := hlt_iff.mp hlt
    have hmsbf : d.toBitVec.msb = false := by
      rw [hmsb]; simp [show ¬(2 ^ 31 ≤ d.toUInt32.toNat) by omega]
    simp only [hlt, ↓reduceIte, hmsbf, Bool.false_eq_true, UInt32.toNat_toUInt64]
    rw [hd_u32]
    split <;> omega
  · have hnat : 2 ^ 31 ≤ d.toUInt32.toNat := by
      have := mt hlt_iff.mpr hlt; omega
    have hmsbt : d.toBitVec.msb = true := by rw [hmsb]; simp [hnat]
    simp only [hlt, ↓reduceIte, hmsbt]
    have hbv : ((d.toUInt32.toUInt64 ||| (0xffffffff00000000 : UInt64)).toNat) =
        2 ^ 64 - (2 ^ 32 - d.toUInt32.toNat) := by
      have hmask : (0xffffffff00000000 : UInt64).toNat = (2 ^ 32 - 1) * 2 ^ 32 := by decide
      have hor_add : ((2 ^ 32 - 1) * 2 ^ 32 ||| d.toUInt32.toNat) =
          (2 ^ 32 - 1) * 2 ^ 32 + d.toUInt32.toNat := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.testBit_or, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hd_lt]
        by_cases hk : k < 32
        · have h0 : ((2 ^ 32 - 1) * 2 ^ 32).testBit k = false := by
            rw [Nat.mul_comm, ← Nat.add_zero (2 ^ 32 * (2 ^ 32 - 1)),
              Nat.testBit_two_pow_mul_add _ (by decide)]; simp [hk]
          simp [hk, h0]
        · have h0 : d.toUInt32.toNat.testBit k = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) (by omega)))
          have h1 : ((2 ^ 32 - 1) * 2 ^ 32).testBit k = (2 ^ 32 - 1).testBit (k - 32) := by
            rw [Nat.mul_comm, ← Nat.add_zero (2 ^ 32 * (2 ^ 32 - 1)),
              Nat.testBit_two_pow_mul_add _ (by decide)]; simp [hk]
          simp [hk, h0, h1]
      rw [UInt64.toNat_or, Nat.or_comm, hmask, UInt32.toNat_toUInt64, hor_add]
      omega
    rw [hbv, ← hd_u32]
    split <;> omega

private theorem signExtend32_disjoint (baseVal : Word) {d1 d2 : Int32}
    (hd : rangesDisjointInt32 d1 16 d2 16 = true)
    {i j : Nat} (hi : i < 16) (hj : j < 16) :
    rowAddr baseVal d1 + UInt64.ofNat i ≠ rowAddr baseVal d2 + UInt64.ofNat j := by
  intro heq
  unfold rangesDisjointInt32 at hd
  simp only [decide_eq_true_eq] at hd
  have h1 := int32_toInt_bounds d1
  have h2 := int32_toInt_bounds d2
  have hdiff : X86.signExtend32 d1.toUInt32 + UInt64.ofNat i =
      X86.signExtend32 d2.toUInt32 + UInt64.ofNat j := by
    unfold rowAddr at heq
    have hsub : (baseVal + X86.signExtend32 d1.toUInt32 + UInt64.ofNat i) - baseVal =
        (baseVal + X86.signExtend32 d2.toUInt32 + UInt64.ofNat j) - baseVal :=
      congrArg (· - baseVal) heq
    have hcancel : ∀ x y : Word, (baseVal + x + y) - baseVal = x + y := fun x y => by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
      bv_omega
    rwa [hcancel, hcancel] at hsub
  have hnat := congrArg UInt64.toNat hdiff
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat', signExtend32_toNat_eq] at hnat
  split at hnat <;> split at hnat <;> omega

private theorem read128_congr {m1 m2 : Memory} {a : Word}
    (h : ∀ i < 16, m1.bytes (a + UInt64.ofNat i) = m2.bytes (a + UInt64.ofNat i)) :
    m1.read128 a = m2.read128 a := by
  unfold Memory.read128 Memory.read64
  congr 1
  · exact Memory.readLittle_congr m1 m2 a 8 (fun i hi => h i (by omega))
  · exact Memory.readLittle_congr m1 m2 (a + 8) 8 fun i hi => by
      rw [u64_add_8_add]; exact h (8 + i) (by omega)

private theorem read128_write128_self (mem : Memory) (a : Word) (v : Vec128) :
    (mem.write128 a v).read128 a = v := by
  unfold Memory.read128 Memory.write128
  have hlo : ((mem.write64 a v.lo).write64 (a + 8) v.hi).read64 a = v.lo := by
    have hcongr : ((mem.write64 a v.lo).write64 (a + 8) v.hi).read64 a =
        (mem.write64 a v.lo).read64 a := by
      apply Memory.readLittle_congr
      intro i hi
      apply Memory.write64_bytes_outside
      intro j hj
      exact u64_add_ne_add_8 a hi hj
    rw [hcongr, Memory.read64_write64]
  have hhi : ((mem.write64 a v.lo).write64 (a + 8) v.hi).read64 (a + 8) = v.hi :=
    Memory.read64_write64 _ _ _
  rw [hlo, hhi, X86.Vec128.ofWords_lo_hi]

private theorem write128_bytes_of_read128 (m1 m2 : Memory) (a : Word) {i : Nat} (hi : i < 16) :
    (m2.write128 a (m1.read128 a)).bytes (a + UInt64.ofNat i) = m1.bytes (a + UInt64.ofNat i) := by
  unfold Memory.write128 Memory.read128
  simp only [X86.Vec128.lo_ofWords, X86.Vec128.hi_ofWords]
  by_cases hlt : i < 8
  · rw [Memory.write64_bytes_outside _ _ _ _ (fun j hj => u64_add_ne_add_8 a hlt hj)]
    change (m2.writeLittle a (m1.readLittle a 8) 8).bytes (a + UInt64.ofNat i) = _
    rw [Memory.writeLittle_bytes m2 a (m1.readLittle a 8) (by omega) hlt]
    exact readLittle8_shr_toUInt8 m1 a hlt
  · have hi' : i - 8 < 8 := by omega
    have ha : a + UInt64.ofNat i = (a + 8) + UInt64.ofNat (i - 8) := by
      rw [u64_add_8_add, show 8 + (i - 8) = i by omega]
    rw [ha]
    change ((m2.write64 a (m1.read64 a)).writeLittle (a + 8) (m1.readLittle (a + 8) 8) 8).bytes
      ((a + 8) + UInt64.ofNat (i - 8)) = _
    rw [Memory.writeLittle_bytes _ (a + 8) (m1.readLittle (a + 8) 8) (by omega) hi']
    exact readLittle8_shr_toUInt8 m1 (a + 8) hi'

/-- `m2` agrees with `m1` on permissions and on every byte outside the modified promoted rows. -/
private def memEqOutside (rows : List PromotedRow) (baseVal : Word) (m1 m2 : Memory) : Prop :=
  m2.readable = m1.readable ∧
  m2.writable = m1.writable ∧
  ∀ p : Word,
    (∀ r ∈ rows, r.modified = true → ∀ i < 16, p ≠ rowAddr baseVal r.disp + UInt64.ofNat i) →
    m2.bytes p = m1.bytes p

private theorem memEqOutside_refl (rows : List PromotedRow) (baseVal : Word) (m : Memory) :
    memEqOutside rows baseVal m m := ⟨rfl, rfl, fun _ _ => rfl⟩

private theorem memEqOutside_write128_left {rows : List PromotedRow} {baseVal : Word}
    {m1 m2 : Memory} {r : PromotedRow} {v : Vec128}
    (hm : memEqOutside rows baseVal m1 m2) (hr : r ∈ rows) (hmod : r.modified = true) :
    memEqOutside rows baseVal (m1.write128 (rowAddr baseVal r.disp) v) m2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(write128_perms m1 _ v).1]; exact hm.1
  · rw [(write128_perms m1 _ v).2]; exact hm.2.1
  · intro p hout
    rw [write128_bytes_other m1 _ v (fun i hi => hout r hr hmod i hi)]
    exact hm.2.2 p hout

private theorem memEqOutside_write128_both {rows : List PromotedRow} {baseVal : Word}
    {m1 m2 : Memory} {disp : Int32} {v : Vec128}
    (hm : memEqOutside rows baseVal m1 m2) :
    memEqOutside rows baseVal (m1.write128 (rowAddr baseVal disp) v)
      (m2.write128 (rowAddr baseVal disp) v) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(write128_perms m2 _ v).1, (write128_perms m1 _ v).1]; exact hm.1
  · rw [(write128_perms m2 _ v).2, (write128_perms m1 _ v).2]; exact hm.2.1
  · intro p hout
    by_cases hin : ∃ i < 16, p = rowAddr baseVal disp + UInt64.ofNat i
    · obtain ⟨i, hi, rfl⟩ := hin
      unfold Memory.write128
      by_cases hlt : i < 8
      · have hne : ∀ j < 8, rowAddr baseVal disp + UInt64.ofNat i ≠
            (rowAddr baseVal disp + 8) + UInt64.ofNat j :=
          fun j hj => u64_add_ne_add_8 (rowAddr baseVal disp) hlt hj
        rw [Memory.write64_bytes_outside _ _ _ _ hne, Memory.write64_bytes_outside _ _ _ _ hne]
        change (m2.writeLittle _ _ 8).bytes _ = (m1.writeLittle _ _ 8).bytes _
        rw [Memory.writeLittle_bytes _ _ _ (by omega) hlt, Memory.writeLittle_bytes _ _ _ (by omega) hlt]
      · have hi' : i - 8 < 8 := by omega
        have ha : rowAddr baseVal disp + UInt64.ofNat i =
            (rowAddr baseVal disp + 8) + UInt64.ofNat (i - 8) := by
          rw [u64_add_8_add, show 8 + (i - 8) = i by omega]
        rw [ha]
        change ((m2.write64 _ _).writeLittle _ _ 8).bytes _ =
          ((m1.write64 _ _).writeLittle _ _ 8).bytes _
        rw [Memory.writeLittle_bytes _ _ _ (by omega) hi', Memory.writeLittle_bytes _ _ _ (by omega) hi']
    · have hne : ∀ i < 16, p ≠ rowAddr baseVal disp + UInt64.ofNat i :=
        fun i hi heq => hin ⟨i, hi, heq⟩
      rw [write128_bytes_other m2 _ v hne, write128_bytes_other m1 _ v hne]
      exact hm.2.2 p hout

/-! ### Memory-independence of register-only `X86.Op` rows -/

private def argNoMem : X86.Arg → Bool
  | .mem _ => false
  | _ => true

private theorem core_writeReg_eq {c1 c2 : X86.Core} (hreg : c1.registers = c2.registers)
    (hxmm : c1.xmms = c2.xmms) (w : X86.Width) (r : X86.GPR) (v : Word) :
    (c1.writeReg w r v).registers = (c2.writeReg w r v).registers ∧
    (c1.writeReg w r v).xmms = (c2.writeReg w r v).xmms ∧
    (c1.writeReg w r v).memory = c1.memory ∧
    (c2.writeReg w r v).memory = c2.memory := by
  unfold X86.Core.writeReg X86.Core.setReg X86.Core.readReg
  cases w <;> simp [hreg, hxmm]

private theorem arg_load_mem_indep {c1 c2 : X86.Core} {w : X86.Width} {a : X86.Arg}
    (hreg : c1.registers = c2.registers) (hnm : argNoMem a = true) :
    a.load c1 w = a.load c2 w := by
  cases a with
  | reg r => simp [X86.Arg.load, X86.Core.readReg, hreg]
  | xmm _ => rfl
  | imm _ => rfl
  | mem _ => simp [argNoMem] at hnm

private theorem arg_address_mem_indep {c1 c2 : X86.Core} {a : X86.Arg}
    (hreg : c1.registers = c2.registers) :
    a.address c1 = a.address c2 := by
  cases a with
  | reg r => simp [X86.Arg.address, X86.Core.readReg, hreg]
  | xmm _ => rfl
  | imm _ => rfl
  | mem m =>
      unfold X86.Arg.address X86.MemAddr.eval
      cases m.base <;> cases m.index <;> simp [X86.Core.readReg, hreg]

private theorem arg_store_mem_indep {b1 b2 c1 c2 : X86.Core} {w : X86.Width} {v : Word} {a : X86.Arg}
    (hreg : c1.registers = c2.registers) (hxmm : c1.xmms = c2.xmms) (hnm : argNoMem a = true) :
    ∃ c1' c2',
      a.store b1 w v c1 = .ok c1' ∧
      a.store b2 w v c2 = .ok c2' ∧
      c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧
      c1'.memory = c1.memory ∧ c2'.memory = c2.memory := by
  cases a with
  | reg r =>
      obtain ⟨h1, h2, h3, h4⟩ := core_writeReg_eq hreg hxmm w r v
      exact ⟨c1.writeReg w r v, c2.writeReg w r v, rfl, rfl, h1, h2, h3, h4⟩
  | xmm _ => exact ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | imm _ => exact ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | mem _ => simp [argNoMem] at hnm

private theorem arg_loadVec_mem_indep {c1 c2 : X86.Core} {s : X86.Slot} {a : X86.Arg}
    (hreg : c1.registers = c2.registers) (hxmm : c1.xmms = c2.xmms) (hnm : argNoMem a = true) :
    a.loadVec c1 s = a.loadVec c2 s := by
  cases a with
  | reg r => simp [X86.Arg.loadVec, X86.Core.readReg, hreg]
  | xmm r => simp [X86.Arg.loadVec, X86.Core.readXmm, hxmm]
  | imm _ => rfl
  | mem _ => simp [argNoMem] at hnm

private theorem arg_storeVec_mem_indep {b1 b2 c1 c2 : X86.Core} {s : X86.Slot}
    {v : X86.RegVal} {a : X86.Arg}
    (hreg : c1.registers = c2.registers) (hxmm : c1.xmms = c2.xmms) (hnm : argNoMem a = true) :
    ∃ c1' c2',
      a.storeVec b1 s v c1 = .ok c1' ∧
      a.storeVec b2 s v c2 = .ok c2' ∧
      c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧
      c1'.memory = c1.memory ∧ c2'.memory = c2.memory := by
  cases a with
  | reg r =>
      obtain ⟨h1, h2, h3, h4⟩ := core_writeReg_eq hreg hxmm s.width r v.asWord
      exact ⟨c1.writeReg s.width r v.asWord, c2.writeReg s.width r v.asWord, rfl, rfl, h1, h2, h3, h4⟩
  | xmm r =>
      refine ⟨c1.setXmm r v.asVec, c2.setXmm r v.asVec, rfl, rfl, hreg, ?_, rfl, rfl⟩
      simp [X86.Core.setXmm, hxmm]
  | imm _ => exact ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | mem _ => simp [argNoMem] at hnm

private def argsSafeForSlots : List X86.Slot → List X86.Arg → Prop
  | [], _ => True
  | _ :: _, [] => True
  | s :: ss, a :: as => (s.role = .address ∨ argNoMem a = true) ∧ argsSafeForSlots ss as

private theorem argsSafeForSlots_of_all :
    ∀ (ss : List X86.Slot) (as : List X86.Arg),
      (∀ a ∈ as, argNoMem a = true) → argsSafeForSlots ss as
  | [], _, _ => trivial
  | _ :: _, [], _ => trivial
  | _ :: ss, a :: as, h =>
      ⟨.inr (h a (.head _)), argsSafeForSlots_of_all ss as (fun x hx => h x (.tail _ hx))⟩

private theorem readSlots_mem_indep {c1 c2 : X86.Core} (hreg : c1.registers = c2.registers) :
    ∀ (ss : List X86.Slot) (as : List X86.Arg),
      argsSafeForSlots ss as →
      X86.readSlots c1 ss as = X86.readSlots c2 ss as
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | s :: ss, a :: as, ⟨ha, has⟩ => by
      unfold X86.readSlots
      cases hrole : s.role with
      | read | readWrite =>
          have hanm : argNoMem a = true := by rw [hrole] at ha; rcases ha with h | h; cases h; exact h
          rw [arg_load_mem_indep hreg hanm, readSlots_mem_indep hreg ss as has]
      | address =>
          rw [arg_address_mem_indep hreg, readSlots_mem_indep hreg ss as has]
      | write =>
          exact readSlots_mem_indep hreg ss as has

private theorem writeSlots_mem_indep {b1 b2 : X86.Core} :
    ∀ (c1 c2 : X86.Core) (ss : List X86.Slot) (as : List X86.Arg) (rs : List Word),
      c1.registers = c2.registers → c1.xmms = c2.xmms →
      argsSafeForSlots ss as →
      ∃ c1' c2',
        X86.writeSlots b1 c1 ss as rs = .ok c1' ∧
        X86.writeSlots b2 c2 ss as rs = .ok c2' ∧
        c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧
        c1'.memory = c1.memory ∧ c2'.memory = c2.memory
  | c1, c2, [], _, _, hreg, hxmm, _ => ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | c1, c2, _ :: _, [], _, hreg, hxmm, _ => ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | c1, c2, s :: ss, a :: as, rs, hreg, hxmm, ⟨ha, has⟩ => by
      unfold X86.writeSlots
      cases hrole : s.role with
      | write | readWrite =>
          have hanm : argNoMem a = true := by rw [hrole] at ha; rcases ha with h | h; cases h; exact h
          obtain ⟨d1, d2, hs1, hs2, hr, hx, hm1, hm2⟩ :=
            arg_store_mem_indep (b1 := b1) (b2 := b2) (w := s.width) (v := rs.headD 0) hreg hxmm hanm
          obtain ⟨e1, e2, hw1, hw2, hr', hx', hm1', hm2'⟩ :=
            writeSlots_mem_indep (b1 := b1) (b2 := b2) d1 d2 ss as rs.tail hr hx has
          refine ⟨e1, e2, ?_, ?_, hr', hx', hm1'.trans hm1, hm2'.trans hm2⟩
          · simp only [bind, Except.bind, hs1, hw1]
          · simp only [bind, Except.bind, hs2, hw2]
      | read | address =>
          exact writeSlots_mem_indep (b1 := b1) (b2 := b2) c1 c2 ss as rs hreg hxmm has

private theorem readVecSlots_mem_indep {c1 c2 : X86.Core}
    (hreg : c1.registers = c2.registers) (hxmm : c1.xmms = c2.xmms) :
    ∀ (ss : List X86.Slot) (as : List X86.Arg),
      argsSafeForSlots ss as →
      X86.readVecSlots c1 ss as = X86.readVecSlots c2 ss as
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | s :: ss, a :: as, ⟨ha, has⟩ => by
      unfold X86.readVecSlots
      cases hrole : s.role with
      | read | readWrite =>
          have hanm : argNoMem a = true := by rw [hrole] at ha; rcases ha with h | h; cases h; exact h
          rw [arg_loadVec_mem_indep hreg hxmm hanm, readVecSlots_mem_indep hreg hxmm ss as has]
      | address =>
          rw [arg_address_mem_indep hreg, readVecSlots_mem_indep hreg hxmm ss as has]
      | write =>
          exact readVecSlots_mem_indep hreg hxmm ss as has

private theorem writeVecSlots_mem_indep {b1 b2 : X86.Core} :
    ∀ (c1 c2 : X86.Core) (ss : List X86.Slot) (as : List X86.Arg) (rs : List X86.RegVal),
      c1.registers = c2.registers → c1.xmms = c2.xmms →
      argsSafeForSlots ss as →
      ∃ c1' c2',
        X86.writeVecSlots b1 c1 ss as rs = .ok c1' ∧
        X86.writeVecSlots b2 c2 ss as rs = .ok c2' ∧
        c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧
        c1'.memory = c1.memory ∧ c2'.memory = c2.memory
  | c1, c2, [], _, _, hreg, hxmm, _ => ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | c1, c2, _ :: _, [], _, hreg, hxmm, _ => ⟨c1, c2, rfl, rfl, hreg, hxmm, rfl, rfl⟩
  | c1, c2, s :: ss, a :: as, rs, hreg, hxmm, ⟨ha, has⟩ => by
      unfold X86.writeVecSlots
      cases hrole : s.role with
      | write | readWrite =>
          have hanm : argNoMem a = true := by rw [hrole] at ha; rcases ha with h | h; cases h; exact h
          obtain ⟨d1, d2, hs1, hs2, hr, hx, hm1, hm2⟩ :=
            arg_storeVec_mem_indep (b1 := b1) (b2 := b2) (s := s) (v := rs.headD (.vec 0)) hreg hxmm hanm
          obtain ⟨e1, e2, hw1, hw2, hr', hx', hm1', hm2'⟩ :=
            writeVecSlots_mem_indep (b1 := b1) (b2 := b2) d1 d2 ss as rs.tail hr hx has
          refine ⟨e1, e2, ?_, ?_, hr', hx', hm1'.trans hm1, hm2'.trans hm2⟩
          · simp only [bind, Except.bind, hs1, hw1]
          · simp only [bind, Except.bind, hs2, hw2]
      | read | address =>
          exact writeVecSlots_mem_indep (b1 := b1) (b2 := b2) c1 c2 ss as rs hreg hxmm has

private theorem readImplicits_mem_indep {c1 c2 : X86.Core} (hreg : c1.registers = c2.registers)
    (is : List X86.Implicit) :
    X86.readImplicits c1 is = X86.readImplicits c2 is := by
  unfold X86.readImplicits; simp [X86.Core.readReg, hreg]

private theorem writeImplicits_mem_indep :
    ∀ (c1 c2 : X86.Core) (is : List X86.Implicit) (rs : List Word),
      c1.registers = c2.registers → c1.xmms = c2.xmms →
      (X86.writeImplicits c1 is rs).registers = (X86.writeImplicits c2 is rs).registers ∧
      (X86.writeImplicits c1 is rs).xmms = (X86.writeImplicits c2 is rs).xmms ∧
      (X86.writeImplicits c1 is rs).memory = c1.memory ∧
      (X86.writeImplicits c2 is rs).memory = c2.memory
  | c1, c2, [], _, hreg, hxmm => ⟨hreg, hxmm, rfl, rfl⟩
  | c1, c2, i :: is, rs, hreg, hxmm => by
      unfold X86.writeImplicits
      split
      · obtain ⟨hr', hx', hm1, hm2⟩ := core_writeReg_eq hreg hxmm i.width i.reg (rs.headD 0)
        obtain ⟨a, b, c, d⟩ := writeImplicits_mem_indep _ _ is rs.tail hr' hx'
        exact ⟨a, b, c.trans hm1, d.trans hm2⟩
      · exact writeImplicits_mem_indep c1 c2 is rs hreg hxmm

private theorem execRow_mem_indep {o : X86.Op} {args : List X86.Arg}
    {c1 c2 c1' : X86.Core} {fl fl' : X86.ByteEval.Flags}
    (hreg : c1.registers = c2.registers) (hxmm : c1.xmms = c2.xmms)
    (hstack : (X86.desc o).stack = .none)
    (hnm : argsSafeForSlots (X86.desc o).slots args)
    (h : execRow o args c1 fl = some (c1', fl')) :
    c1'.memory = c1.memory ∧
    ∃ c2', execRow o args c2 fl = some (c2', fl') ∧
      c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧ c2'.memory = c2.memory := by
  unfold execRow X86.Op.exec X86.Op.run at h ⊢
  cases hv : (X86.desc o).vecSem with
  | some f =>
      simp only [hv, bind, Except.bind, Except.mapError] at h ⊢
      rw [readVecSlots_mem_indep hreg hxmm _ _ hnm] at h
      cases hrs : X86.readVecSlots c2 (X86.desc o).slots args with
      | error e => simp [hrs] at h
      | ok ins =>
          simp only [hrs] at h ⊢
          obtain ⟨d1, d2, hw1, hw2, hr, hx, hm1, hm2⟩ :=
            writeVecSlots_mem_indep (b1 := c1) (b2 := c2) c1 c2 (X86.desc o).slots args (f ins) hreg hxmm hnm
          simp only [hw1, hw2, pure, Except.pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hm1, d2, ⟨rfl, rfl⟩, hr, hx, hm2⟩
  | none =>
      simp only [hv, bind, Except.bind, Except.mapError] at h ⊢
      have hinp : o.inputs args c1 = o.inputs args c2 := by
        unfold X86.Op.inputs
        rw [readSlots_mem_indep hreg _ _ hnm, readImplicits_mem_indep hreg, hstack]
      rw [hinp] at h
      cases hi : o.inputs args c2 with
      | error e => simp [hi] at h
      | ok ins =>
          simp only [hi] at h ⊢
          cases hsem : (X86.desc o).sem ⟨ins, fl.restrict (X86.desc o).flagsIn⟩ with
          | error e => simp [hsem] at h
          | ok out =>
              simp only [hsem] at h ⊢
              have hst1 : o.stage c1 out = .ok c1 := by unfold X86.Op.stage; rw [hstack]; rfl
              have hst2 : o.stage c2 out = .ok c2 := by unfold X86.Op.stage; rw [hstack]; rfl
              simp only [hst1, hst2] at h ⊢
              obtain ⟨d1, d2, hw1, hw2, hr, hx, hm1, hm2⟩ :=
                writeSlots_mem_indep (b1 := c1) (b2 := c2) c1 c2 (X86.desc o).slots args out.results hreg hxmm hnm
              simp only [hw1, hw2, pure, Except.pure, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hr', hx', hm1', hm2'⟩ :=
                writeImplicits_mem_indep d1 d2 (X86.desc o).implicit out.implicit hr hx
              exact ⟨hm1'.trans hm1, _, ⟨rfl, rfl⟩, hr', hx', hm2'.trans hm2⟩

private theorem execRows_mem_indep :
    ∀ (parts : List (X86.Op × List X86.Arg)) (c1 c2 c1' : X86.Core) (fl fl' : X86.ByteEval.Flags),
      c1.registers = c2.registers → c1.xmms = c2.xmms →
      (∀ p ∈ parts, (X86.desc p.1).stack = .none ∧ argsSafeForSlots (X86.desc p.1).slots p.2) →
      parts.foldlM (init := (c1, fl)) (fun (core, flags) (o, args) => execRow o args core flags) = some (c1', fl') →
      c1'.memory = c1.memory ∧
      ∃ c2',
        parts.foldlM (init := (c2, fl)) (fun (core, flags) (o, args) => execRow o args core flags) = some (c2', fl') ∧
        c1'.registers = c2'.registers ∧ c1'.xmms = c2'.xmms ∧ c2'.memory = c2.memory
  | [], c1, c2, c1', fl, fl', hreg, hxmm, _, h => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, c2, rfl, hreg, hxmm, rfl⟩
  | (o, args) :: rest, c1, c2, c1', fl, fl', hreg, hxmm, hall, h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨d1, dfl⟩, h1, hrest⟩ := h
      have ⟨hst, hnm⟩ := hall (o, args) (.head _)
      obtain ⟨hm1, d2, h2, hr, hx, hm2⟩ := execRow_mem_indep hreg hxmm hst hnm h1
      obtain ⟨hm1', e2, hrest2, hr', hx', hm2'⟩ :=
        execRows_mem_indep rest d1 d2 c1' dfl fl' hr hx (fun p hp => hall p (.tail _ hp)) hrest
      refine ⟨hm1'.trans hm1, e2, ?_, hr', hx', hm2'.trans hm2⟩
      simp only [List.foldlM_cons, Option.bind_eq_bind, h2, Option.bind_some, hrest2]

private theorem execBound_unfold {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags} :
    execBound parts ρ mem ctx = some (ρ', mem', fl) ↔
    ∃ (margs : List (X86.Op × List X86.Arg)) (p : Placer) (vals : List (X86.GPR × Word)) (core : X86.Core),
      parts.foldlM (init := ([], ({ free := scratch.filter (!(parts.flatMap fun part => part.2.filterMap Bound.fixed?).contains ·) } : Placer)))
        placePart = some (margs, p) ∧
      p.loads.mapM (loadValue ρ) = some vals ∧
      (vals.all fun v => vals.all fun v' => v.1 != v'.1 || v.2 == v'.2) = true ∧
      execRows margs { registers := loadRegisters ctx vals, memory := mem } = some (core, fl) ∧
      ρ' = readBack core ρ p.reads.reverse ∧
      mem' = core.memory := by
  unfold execBound; dsimp only
  constructor
  · intro h
    cases hp : parts.foldlM (init := ([], ({ free := scratch.filter (!(parts.flatMap fun part => part.2.filterMap Bound.fixed?).contains ·) } : Placer))) placePart with
    | none => rw [hp] at h; cases h
    | some mp =>
        obtain ⟨margs, p⟩ := mp
        rw [hp] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        cases hvals : p.loads.mapM (loadValue ρ) with
        | none => rw [hvals] at h; cases h
        | some vals =>
            rw [hvals] at h
            simp only [Option.bind_some] at h
            cases hg : (vals.all fun v => vals.all fun v' => v.1 != v'.1 || v.2 == v'.2) with
            | false =>
                rw [hg] at h
                simp only [guard, Bool.false_eq_true, ↓reduceIte, failure, Option.bind_none] at h
                cases h
            | true =>
                rw [hg] at h
                simp only [guard, ↓reduceIte, pure, Option.bind_some] at h
                cases hex : execRows margs { registers := loadRegisters ctx vals, memory := mem } with
                | none => rw [hex] at h; cases h
                | some cf =>
                    obtain ⟨core, fl1⟩ := cf
                    rw [hex] at h
                    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                    obtain ⟨rfl, rfl, rfl⟩ := h
                    exact ⟨margs, p, vals, core, rfl, hvals, hg, hex, rfl, rfl⟩
  · rintro ⟨margs, p, vals, core, hp, hvals, hg, hex, rfl, rfl⟩
    simp only [hp, Option.bind_eq_bind, Option.bind_some, hvals, hg, guard, ↓reduceIte,
      pure, hex]

private def boundNoMem : Bound VReg → Bool
  | .input _ (.m _) | .memory _ _ => false
  | _ => true

private theorem bindSlots_noMem :
    ∀ (ss : List X86.Slot) (defs : List VReg) (args : List (XArg VReg))
      (bs : List (Bound VReg)) (defs' : List VReg) (args' : List (XArg VReg)),
      xargsNoMem args = true →
      bindSlots ss defs args = some (bs, defs', args') →
      (∀ b ∈ bs, boundNoMem b = true) ∧ xargsNoMem args' = true
  | [], defs, args, bs, defs', args', hnm, h => by
      cases h
      exact ⟨(fun _ hb => nomatch hb), hnm⟩
  | s :: ss, defs, args, bs, defs', args', hnm, h => by
      unfold bindSlots at h
      cases hr : s.role with
      | read | address =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
              cases heq
              simp only [xargsNoMem, List.all_cons, Bool.and_eq_true] at hnm
              obtain ⟨hbnm, hanm⟩ := bindSlots_noMem ss defs as bs1 defs' args' hnm.2 hrec
              refine ⟨fun b hb => ?_, hanm⟩
              rcases List.mem_cons.mp hb with rfl | hb'
              · cases a with
                | m _ => simp at hnm
                | r _ => rfl
                | i _ => rfl
              · exact hbnm b hb'
      | readWrite =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              cases a with
              | r x =>
                  cases defs with
                  | nil => simp at h
                  | cons d ds =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                      cases heq
                      simp only [xargsNoMem, List.all_cons, Bool.and_eq_true] at hnm
                      obtain ⟨hbnm, hanm⟩ := bindSlots_noMem ss ds as bs1 defs' args' hnm.2 hrec
                      refine ⟨fun b hb => ?_, hanm⟩
                      rcases List.mem_cons.mp hb with rfl | hb'
                      · rfl
                      · exact hbnm b hb'
              | m _ => simp [xargsNoMem] at hnm
              | i _ => simp at h
      | write =>
          rw [hr] at h
          cases args with
          | nil =>
              cases defs with
              | nil => simp at h
              | cons d ds =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                  cases heq
                  obtain ⟨hbnm, hanm⟩ := bindSlots_noMem ss ds [] bs1 defs' args' hnm hrec
                  refine ⟨fun b hb => ?_, hanm⟩
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · rfl
                  · exact hbnm b hb'
          | cons a as =>
              cases a with
              | m _ => simp [xargsNoMem] at hnm
              | r _ | i _ =>
                  cases defs with
                  | nil => simp at h
                  | cons d ds =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                      cases heq
                      obtain ⟨hbnm, hanm⟩ := bindSlots_noMem ss ds (_ :: as) bs1 defs' args' hnm hrec
                      refine ⟨fun b hb => ?_, hanm⟩
                      rcases List.mem_cons.mp hb with rfl | hb'
                      · rfl
                      · exact hbnm b hb'

private theorem bindImplicits_noMem :
    ∀ (is : List X86.Implicit) (defs : List VReg) (args : List (XArg VReg)) (bs : List (Bound VReg)),
      bindImplicits is defs args = some bs →
      ∀ b ∈ bs, boundNoMem b = true
  | [], [], [], bs, h => by
      simp only [bindImplicits, Option.some.injEq] at h; subst h; intro _ hb; nomatch hb
  | [], _ :: _, _, _, h => by simp [bindImplicits] at h
  | [], [], _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, defs, args, bs, h => by
      unfold bindImplicits at h
      split at h
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact bindImplicits_noMem is _ _ bs1 hrec b hb'
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact bindImplicits_noMem is _ _ bs1 hrec b hb'
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact bindImplicits_noMem is _ _ bs1 hrec b hb'
      · cases h

private theorem bindRow_noMem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hnm : xargsNoMem args = true)
    (h : bindRow o defs args = some bs) :
    ∀ b ∈ bs, boundNoMem b = true := by
  unfold bindRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨bs1, d1, a1⟩, hs, is1, hi, rfl⟩ := h
  obtain ⟨h1, _⟩ := bindSlots_noMem _ _ _ _ _ _ hnm hs
  have h2 := bindImplicits_noMem _ _ _ _ hi
  intro b hb
  rcases List.mem_append.mp hb with hb1 | hb2
  · exact h1 b hb1
  · exact h2 b hb2

private theorem placer_bound_noMem {p p' : Placer} {b : Bound VReg} {ma : Option X86.Arg}
    (hnm : boundNoMem b = true) (h : p.bound b = some (ma, p')) :
    ∀ a ∈ ma.toList, argNoMem a = true := by
  cases b with
  | input _ a =>
      cases a with
      | m _ => simp [boundNoMem] at hnm
      | r x =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨r, p1⟩, _, rfl, rfl⟩ := h; simp [argNoMem]
      | i w =>
          simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; simp [argNoMem]
  | memory _ _ => simp [boundNoMem] at hnm
  | output _ x =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, p1⟩, _, rfl, rfl⟩ := h; simp [argNoMem]
  | tied _ a x =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, p1⟩, _, rfl, rfl⟩ := h; simp [argNoMem]
  | fixedUse _ _ | fixedDef _ _ | fixedTied _ _ _ =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp

private theorem placer_bounds_noMem :
    ∀ (p : Placer) (bs : List (Bound VReg)) (args : List X86.Arg) (p' : Placer),
      (∀ b ∈ bs, boundNoMem b = true) →
      p.bounds bs = some (args, p') →
      ∀ a ∈ args, argNoMem a = true
  | _, [], args, _, _, h => by
      simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; intro _ ha; nomatch ha
  | p, b :: bs, args, p', hnm, h => by
      simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨ma, p1⟩, h1, ⟨as, p2⟩, h2, rfl, rfl⟩ := h
      have hm1 := placer_bound_noMem (hnm b (.head _)) h1
      have hm2 := placer_bounds_noMem p1 bs as p2 (fun x hx => hnm x (.tail _ hx)) h2
      intro a ha
      rcases List.mem_append.mp ha with ha1 | ha2
      · exact hm1 a ha1
      · exact hm2 a ha2

private def boundsSafeForOp (o : X86.Op) (bs : List (Bound VReg)) : Prop :=
  (∀ b ∈ bs, boundNoMem b = true) ∨
  (o = leaOp ∧ ∃ s0 x b1, bs = [.output s0 x, b1])

private theorem bindRow_opNoMem {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hnm : opNoMem o args = true)
    (h : bindRow o defs args = some bs) :
    (X86.desc o).stack = .none ∧ boundsSafeForOp o bs := by
  simp only [opNoMem, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hnm
  refine ⟨hnm.1, ?_⟩
  rcases hnm.2 with rfl | hxm
  · right; refine ⟨rfl, ?_⟩
    unfold bindRow at h
    have hslots : (X86.desc leaOp).slots =
        [{ role := .write, width := .w64, kinds := [.reg] },
         { role := .address, width := .w64, kinds := [.mem] }] := by decide
    have himp : (X86.desc leaOp).implicit = [] := by decide
    rw [hslots, himp] at h
    cases args with
    | nil => cases defs <;> simp [bindSlots] at h
    | cons a0 args' =>
        cases defs with
        | nil => cases a0 <;> simp [bindSlots] at h
        | cons d0 defs' =>
            cases args' with
            | cons _ _ => cases a0 <;> cases defs' <;> simp [bindSlots, bindImplicits] at h
            | nil =>
                cases defs' with
                | cons _ _ => cases a0 <;> simp [bindSlots, bindImplicits] at h
                | nil =>
                    cases a0 <;> simp [bindSlots, bindImplicits] at h
                    all_goals exact ⟨_, d0, _, h.symm⟩
  · exact .inl (bindRow_noMem hxm h)

private theorem placer_bounds_safeForOp {o : X86.Op} {p p' : Placer}
    {bs : List (Bound VReg)} {args : List X86.Arg}
    (hsafe : boundsSafeForOp o bs) (h : p.bounds bs = some (args, p')) :
    argsSafeForSlots (X86.desc o).slots args := by
  rcases hsafe with hall | ⟨rfl, s0, x, b1, rfl⟩
  · exact argsSafeForSlots_of_all _ _ (placer_bounds_noMem p bs args p' hall h)
  · simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨ma0, p1⟩, hb0, ⟨as1, p2⟩, hb1, rfl, rfl⟩ := h
    simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb0
    obtain ⟨⟨r0, p1'⟩, _, rfl, rfl⟩ := hb0
    have hslots : (X86.desc leaOp).slots =
        [{ role := .write, width := .w64, kinds := [.reg] },
         { role := .address, width := .w64, kinds := [.mem] }] := by decide
    rw [hslots]
    simp only [Option.toList, List.cons_append, List.nil_append]
    refine ⟨.inr rfl, ?_⟩
    cases as1 with
    | nil => trivial
    | cons a1 as2 => exact ⟨.inl rfl, trivial⟩

private theorem placePart_foldlM_noMem :
    ∀ (parts : List (X86.Op × List (Bound VReg))) (acc : List (X86.Op × List X86.Arg))
      (p : Placer) (margs : List (X86.Op × List X86.Arg)) (p' : Placer),
      (∀ q ∈ acc, (X86.desc q.1).stack = .none ∧ argsSafeForSlots (X86.desc q.1).slots q.2) →
      (∀ q ∈ parts, (X86.desc q.1).stack = .none ∧ boundsSafeForOp q.1 q.2) →
      parts.foldlM (init := (acc, p)) placePart = some (margs, p') →
      ∀ q ∈ margs, (X86.desc q.1).stack = .none ∧ argsSafeForSlots (X86.desc q.1).slots q.2
  | [], acc, _, margs, _, hacc, _, h => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h; exact hacc
  | (o, bs) :: rest, acc, p, margs, p', hacc, hparts, h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨acc1, p1⟩, h1, hrest⟩ := h
      unfold placePart at h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨as, p1'⟩, hb, rfl, rfl⟩ := h1
      have ⟨hst, hbnm⟩ := hparts (o, bs) (.head _)
      have hanm := placer_bounds_safeForOp hbnm hb
      have hacc1 : ∀ q ∈ acc ++ [(o, as)],
          (X86.desc q.1).stack = .none ∧ argsSafeForSlots (X86.desc q.1).slots q.2 := by
        intro q hq
        rcases List.mem_append.mp hq with hq1 | hq2
        · exact hacc q hq1
        · simp only [List.mem_singleton] at hq2; subst hq2; exact ⟨hst, hanm⟩
      exact placePart_foldlM_noMem rest (acc ++ [(o, as)]) p1' margs p' hacc1
        (fun q hq => hparts q (.tail _ hq)) hrest

private theorem execBound_mem_indep {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem1 mem1' mem2 : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (hall : ∀ p ∈ parts, (X86.desc p.1).stack = .none ∧ boundsSafeForOp p.1 p.2)
    (h : execBound parts ρ mem1 ctx = some (ρ', mem1', fl)) :
    mem1' = mem1 ∧ execBound parts ρ mem2 ctx = some (ρ', mem2, fl) := by
  obtain ⟨margs, p, vals, core1, hp, hvals, hguard, hex, rfl, rfl⟩ := execBound_unfold.mp h
  have hmnm := placePart_foldlM_noMem parts [] _ margs p (fun _ h => nomatch h) hall hp
  obtain ⟨hm1, core2, hex2, hr, _, hm2⟩ :=
    execRows_mem_indep margs
      { registers := loadRegisters ctx vals, memory := mem1 }
      { registers := loadRegisters ctx vals, memory := mem2 }
      core1 {} fl rfl rfl hmnm hex
  have hrb : readBack core1 ρ p.reads.reverse = readBack core2 ρ p.reads.reverse := by
    have hfold : ∀ (rs : List (VReg × X86.GPR)) (e : Env),
        rs.foldl (fun e d => e.insert d.1 (core1.readReg d.2)) e =
        rs.foldl (fun e d => e.insert d.1 (core2.readReg d.2)) e := by
      intro rs
      induction rs with
      | nil => intro e; rfl
      | cons d ds ih =>
          intro e; simp only [List.foldl_cons, X86.Core.readReg, hr]
    exact hfold p.reads.reverse ρ
  exact ⟨hm1, execBound_unfold.mpr ⟨margs, p, vals, core2, hp, hvals, hguard, hex2, hrb, hm2.symm⟩⟩

/-! ### Permission and XMM-size preservation for any `Xv` instruction -/

private theorem arg_store_perms {b c c' : X86.Core} {w : X86.Width} {v : Word} {a : X86.Arg}
    (h : a.store b w v c = .ok c') :
    c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable := by
  cases a with
  | reg _ =>
      simp only [X86.Arg.store, Except.ok.injEq] at h; subst h
      unfold X86.Core.writeReg X86.Core.setReg; cases w <;> exact ⟨rfl, rfl⟩
  | xmm _ | imm _ =>
      simp only [X86.Arg.store, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | mem addr =>
      simp only [X86.Arg.store, bind, Except.bind, pure, Except.pure] at h
      cases hallow : Memory.rangeAllowed c.memory.writable (addr.eval b) w.bytes with
      | false => simp [Memory.write?, hallow] at h
      | true =>
          simp only [Memory.write?, hallow, ↓reduceIte, Except.ok.injEq] at h
          subst h; exact writeLittle_perms c.memory _ _ _

private theorem arg_storeVec_perms {b c c' : X86.Core} {s : X86.Slot} {v : X86.RegVal} {a : X86.Arg}
    (h : a.storeVec b s v c = .ok c') :
    c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable := by
  cases a with
  | reg _ =>
      simp only [X86.Arg.storeVec, Except.ok.injEq] at h; subst h
      unfold X86.Core.writeReg X86.Core.setReg; cases s.width <;> exact ⟨rfl, rfl⟩
  | xmm _ =>
      simp only [X86.Arg.storeVec, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | imm _ =>
      simp only [X86.Arg.storeVec, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | mem addr =>
      simp only [X86.Arg.storeVec] at h
      split at h
      · simp only [bind, Except.bind, pure, Except.pure] at h
        cases hallow : Memory.rangeAllowed c.memory.writable (addr.eval b) 16 with
        | false => simp [Memory.write128?, hallow] at h
        | true =>
            simp only [Memory.write128?, hallow, ↓reduceIte, Except.ok.injEq] at h
            subst h; exact write128_perms c.memory _ _
      · simp only [bind, Except.bind, pure, Except.pure] at h
        cases hallow : Memory.rangeAllowed c.memory.writable (addr.eval b) s.width.bytes with
        | false => simp [Memory.write?, hallow] at h
        | true =>
            simp only [Memory.write?, hallow, ↓reduceIte, Except.ok.injEq] at h
            subst h; exact writeLittle_perms c.memory _ _ _

private theorem writeSlots_perms {b : X86.Core} :
    ∀ (c c' : X86.Core) (ss : List X86.Slot) (as : List X86.Arg) (rs : List Word),
      X86.writeSlots b c ss as rs = .ok c' →
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable
  | c, c', [], _, _, h => by simp only [X86.writeSlots, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | c, c', _ :: _, [], _, h => by simp only [X86.writeSlots, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | c, c', s :: ss, a :: as, rs, h => by
      unfold X86.writeSlots at h
      cases hr : s.role with
      | write | readWrite =>
          rw [hr] at h; simp only [bind, Except.bind] at h
          cases hs : a.store b s.width (rs.headD 0) c with
          | error e => rw [hs] at h; cases h
          | ok d =>
              rw [hs] at h
              obtain ⟨r1, w1⟩ := arg_store_perms hs
              obtain ⟨r2, w2⟩ := writeSlots_perms (b := b) d c' ss as rs.tail h
              exact ⟨r2.trans r1, w2.trans w1⟩
      | read | address =>
          rw [hr] at h; exact writeSlots_perms (b := b) c c' ss as rs h

private theorem writeVecSlots_perms {b : X86.Core} :
    ∀ (c c' : X86.Core) (ss : List X86.Slot) (as : List X86.Arg) (rs : List X86.RegVal),
      X86.writeVecSlots b c ss as rs = .ok c' →
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable
  | c, c', [], _, _, h => by simp only [X86.writeVecSlots, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | c, c', _ :: _, [], _, h => by simp only [X86.writeVecSlots, pure, Except.pure, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | c, c', s :: ss, a :: as, rs, h => by
      unfold X86.writeVecSlots at h
      cases hr : s.role with
      | write | readWrite =>
          rw [hr] at h; simp only [bind, Except.bind] at h
          cases hs : a.storeVec b s (rs.headD (.vec 0)) c with
          | error e => rw [hs] at h; cases h
          | ok d =>
              rw [hs] at h
              obtain ⟨r1, w1⟩ := arg_storeVec_perms hs
              obtain ⟨r2, w2⟩ := writeVecSlots_perms (b := b) d c' ss as rs.tail h
              exact ⟨r2.trans r1, w2.trans w1⟩
      | read | address =>
          rw [hr] at h; exact writeVecSlots_perms (b := b) c c' ss as rs h

private theorem writeImplicits_memory :
    ∀ (c : X86.Core) (is : List X86.Implicit) (rs : List Word),
      (X86.writeImplicits c is rs).memory = c.memory
  | _, [], _ => rfl
  | c, i :: is, rs => by
      unfold X86.writeImplicits
      split
      · rw [writeImplicits_memory]
        unfold X86.Core.writeReg X86.Core.setReg; cases i.width <;> rfl
      · exact writeImplicits_memory c is rs

private theorem execRow_perms {o : X86.Op} {args : List X86.Arg}
    {c c' : X86.Core} {fl fl' : X86.ByteEval.Flags}
    (h : execRow o args c fl = some (c', fl')) :
    c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable := by
  unfold execRow X86.Op.exec X86.Op.run at h
  cases hv : (X86.desc o).vecSem with
  | some f =>
      simp only [hv, bind, Except.bind, Except.mapError] at h
      cases h1 : X86.readVecSlots c (X86.desc o).slots args with
      | error e => simp [h1] at h
      | ok ins =>
          simp only [h1] at h
          cases h2 : X86.writeVecSlots c c (X86.desc o).slots args (f ins) with
          | error e => simp [h2] at h
          | ok fin =>
              simp only [h2, pure, Except.pure, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact writeVecSlots_perms c fin _ _ _ h2
  | none =>
      simp only [hv, bind, Except.bind, Except.mapError] at h
      cases h1 : o.inputs args c with
      | error e => simp [h1] at h
      | ok ins =>
          simp only [h1] at h
          cases h2 : (X86.desc o).sem ⟨ins, fl.restrict (X86.desc o).flagsIn⟩ with
          | error e => simp [h2] at h
          | ok out =>
              simp only [h2] at h
              cases h3 : o.stage c out with
              | error e => simp [h3] at h
              | ok st =>
                  simp only [h3] at h
                  have hst_p : st.memory.readable = c.memory.readable ∧ st.memory.writable = c.memory.writable := by
                    unfold X86.Op.stage at h3
                    cases hs : (X86.desc o).stack with
                    | none => rw [hs] at h3; simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3; exact ⟨rfl, rfl⟩
                    | pop => rw [hs] at h3; simp only [pure, Except.pure, Except.ok.injEq] at h3; subst h3; exact ⟨rfl, rfl⟩
                    | push =>
                        rw [hs] at h3
                        simp only [bind, Except.bind, pure, Except.pure] at h3
                        cases hallow : Memory.rangeAllowed c.memory.writable (c.readReg .rsp - 8) 8 with
                        | false => simp [Memory.write64?, Memory.write?, X86.Width.bytes, hallow] at h3
                        | true =>
                            simp only [Memory.write64?, Memory.write?, X86.Width.bytes, hallow,
                              ↓reduceIte, Except.ok.injEq] at h3
                            subst h3; exact writeLittle_perms c.memory _ _ _
                  cases h4 : X86.writeSlots c st (X86.desc o).slots args out.results with
                  | error e => simp [h4] at h
                  | ok fin =>
                      simp only [h4, pure, Except.pure, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      rw [writeImplicits_memory]
                      obtain ⟨r2, w2⟩ := writeSlots_perms st fin _ _ _ h4
                      exact ⟨r2.trans hst_p.1, w2.trans hst_p.2⟩

private theorem execRows_perms :
    ∀ (parts : List (X86.Op × List X86.Arg)) (c c' : X86.Core) (fl fl' : X86.ByteEval.Flags),
      parts.foldlM (init := (c, fl)) (fun (core, flags) (o, args) => execRow o args core flags) = some (c', fl') →
      c'.memory.readable = c.memory.readable ∧ c'.memory.writable = c.memory.writable
  | [], c, c', fl, fl', h => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | (o, args) :: rest, c, c', fl, fl', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨d, dfl⟩, h1, hrest⟩ := h
      obtain ⟨r1, w1⟩ := execRow_perms h1
      obtain ⟨r2, w2⟩ := execRows_perms rest d c' dfl fl' hrest
      exact ⟨r2.trans r1, w2.trans w1⟩

private theorem execBound_perms {parts : List (X86.Op × List (Bound VReg))}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (h : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable := by
  obtain ⟨_, _, _, core, _, _, _, hex, _, rfl⟩ := execBound_unfold.mp h
  exact execRows_perms _ _ core {} fl hex

private theorem vecInst_exec_perms {ρ ρ' : Env} {xs xs' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {vi : VecInst VReg}
    (h : vi.exec ρ xs mem ctx = some (ρ', xs', mem')) :
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧ xs'.size = xs.size := by
  cases vi with
  | vload128 d a =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨addr, _, h2⟩ := h
      cases hr : mem.read128? addr with
      | error e => rw [hr] at h2; cases h2
      | ok v =>
          rw [hr] at h2
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, ⟨rfl, rfl⟩⟩
          exact ⟨rfl, rfl, X86.Xmms.size_set _ _ _⟩
  | vstore128 a s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨addr, _, v, _, h2⟩ := h
      cases hw : mem.write128? addr v with
      | error e => rw [hw] at h2; cases h2
      | ok m' =>
          rw [hw] at h2
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
          rcases h2 with ⟨rfl, ⟨rfl, rfl⟩⟩
          unfold Memory.write128? at hw
          split at hw
          · injection hw with hm; subst hm
            exact ⟨(write128_perms mem _ _).1, (write128_perms mem _ _).2, rfl⟩
          · cases hw
  | vzero d =>
      simp only [VecInst.exec, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, ⟨rfl, rfl⟩⟩
      exact ⟨rfl, rfl, X86.Xmms.size_set _ _ _⟩
  | vmov d s | vshift _ d _ | vpshufd d s _ | vmovdFromGpr d s | vmovqFromGpr d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, X86.Xmms.size_set _ _ _⟩
  | vbin _ d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, X86.Xmms.size_set _ _ _⟩
  | vmovdToGpr _ _ | vmovqToGpr _ _ | vpmovmskb _ _ =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl⟩

private theorem inst_execXmm_perms_noVec16 {ρ ρ' : Env} {xs xs' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {i : Inst VReg} {ext : ExternSpec.ExternEnv}
    (hnv16 : ∀ op d s1 s2, i ≠ .vec16 op d s1 s2)
    (h : i.execXmm ρ xs mem ctx ext = some (ρ', xs', mem')) :
    mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
    (xs.size = 16 → xs'.size = 16) := by
  cases i with
  | call _ _ _ => simp [Inst.execXmm] at h
  | vec16 op d s1 s2 => exact absurd rfl (hnv16 op d s1 s2)
  | op o defs args =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨_, _, _⟩, hb, rfl, rfl, rfl⟩ := h
      obtain ⟨r, w⟩ := execBound_perms hb; exact ⟨r, w, id⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, ⟨_, _, _⟩, hb, rfl, rfl, rfl⟩ := h
      obtain ⟨r, w⟩ := execBound_perms hb; exact ⟨r, w, id⟩
  | chain parts =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨_, _, _⟩, hb, rfl, rfl, rfl⟩ := h
      obtain ⟨r, w⟩ := execBound_perms hb; exact ⟨r, w, id⟩
  | move dst src =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, id⟩
  | zero x =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl, rfl⟩ := h
      obtain ⟨r, w⟩ := execRows_perms _ _ core {} fl hr; exact ⟨r, w, id⟩
  | vec vi =>
      obtain ⟨r, w, sz⟩ := vecInst_exec_perms h
      exact ⟨r, w, fun hsz => sz.trans hsz⟩
  | externCall k args rets =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨op, _, _, _, _, _, ⟨_, _⟩, hk, _, _, rfl, rfl, rfl⟩ := h
      obtain ⟨r, w⟩ := op.exec_perms hk
      exact ⟨r, w, fun _ => X86.Xmms.size_empty⟩

private theorem inst_execXmm_size {ρ ρ' : Env} {xs xs' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {i : Inst VReg} {ext : ExternSpec.ExternEnv}
    (hsz : xs.size = 16)
    (h : i.execXmm ρ xs mem ctx ext = some (ρ', xs', mem')) :
    xs'.size = 16 := by
  cases i with
  | vec16 op d s1 s2 =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ := h
      rw [X86.Xmms.size_clear, X86.Xmms.size_clear]; exact hsz
  | _ =>
      exact (inst_execXmm_perms_noVec16 (fun _ _ _ _ heq => by cases heq) h).2.2 hsz

/-! ## 2. `Env`, `EnvRel`, `bindParams`, and `substVReg` Lemmas -/

private def EnvRel (dead : List VReg) (ρ1 ρ2 : Env) : Prop :=
  ∀ x, x ∉ dead → ρ2[x]? = ρ1[x]?

private theorem EnvRel.refl (dead : List VReg) (ρ : Env) : EnvRel dead ρ ρ :=
  fun _ _ => rfl

private theorem EnvRel.insert {dead : List VReg} {ρ1 ρ2 : Env}
    (h : EnvRel dead ρ1 ρ2) (k : VReg) (v : Word) :
    EnvRel dead (ρ1.insert k v) (ρ2.insert k v) := by
  intro x hx
  by_cases hkx : k = x
  · subst hkx; simp
  · simp [Std.HashMap.getElem?_insert, hkx, h x hx]

private theorem bindParams_get_of_not_mem :
    ∀ {ps : List VReg} {vs : List Word} {ρ ρ' : Env},
      Lir.bindParams ρ ps vs = some ρ' →
      ∀ x, x ∉ ps → ρ'[x]? = ρ[x]?
  | [], [], _, _, h, x, _ => by
      simp only [Lir.bindParams, Option.some.injEq] at h; subst h; rfl
  | p :: ps, v :: vs, ρ, ρ', h, x, hx => by
      simp only [Lir.bindParams] at h
      have hpx : p ≠ x := fun heq => hx (heq ▸ .head _)
      have hx' : x ∉ ps := fun hm => hx (.tail _ hm)
      rw [bindParams_get_of_not_mem h x hx']
      simp [Std.HashMap.getElem?_insert, hpx]
  | _ :: _, [], _, _, h, _, _ => by simp [Lir.bindParams] at h
  | [], _ :: _, _, _, h, _, _ => by simp [Lir.bindParams] at h

private theorem bindParams_get_of_distinct :
    ∀ {ps : List VReg} {vs : List Word} {ρ ρ' : Env},
      distinctList ps = true →
      Lir.bindParams ρ ps vs = some ρ' →
      ∀ (i : Nat) (p : VReg) (v : Word),
        ps[i]? = some p → vs[i]? = some v → ρ'[p]? = some v
  | [], [], _, _, _, _, _, _, _, hp, _ => by simp at hp
  | p :: ps, v :: vs, ρ, ρ', hd, h, i, q, w, hp, hv => by
      simp only [distinctList, Bool.and_eq_true, Bool.not_eq_true', not_contains_iff] at hd
      simp only [Lir.bindParams] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hv
          subst hp hv
          rw [bindParams_get_of_not_mem h p hd.1]
          simp
      | succ j =>
          simp only [List.getElem?_cons_succ] at hp hv
          exact bindParams_get_of_distinct hd.2 h j q w hp hv
  | _ :: _, [], _, _, _, h, _, _, _, _, _ => by simp [Lir.bindParams] at h
  | [], _ :: _, _, _, _, h, _, _, _, _, _ => by simp [Lir.bindParams] at h

private theorem bindParams_exists_of_length :
    ∀ {ps : List VReg} {vs : List Word} (ρ : Env),
      ps.length = vs.length → ∃ ρ', Lir.bindParams ρ ps vs = some ρ'
  | [], [], ρ, _ => ⟨ρ, rfl⟩
  | p :: ps, v :: vs, ρ, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      exact bindParams_exists_of_length (ρ.insert p v) h
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h

private theorem bindParams_length_eq :
    ∀ {ps : List VReg} {vs : List Word} {ρ ρ' : Env},
      Lir.bindParams ρ ps vs = some ρ' → ps.length = vs.length
  | [], [], _, _, _ => rfl
  | _ :: ps, _ :: vs, _, _, h => by
      simp only [Lir.bindParams] at h
      simp [bindParams_length_eq h]
  | _ :: _, [], _, _, h => by simp [Lir.bindParams] at h
  | [], _ :: _, _, _, h => by simp [Lir.bindParams] at h

private theorem bindParams_envRel {dead : List VReg} :
    ∀ {ps : List VReg} {vs : List Word} {ρ1 ρ2 ρ1' : Env},
      EnvRel dead ρ1 ρ2 →
      Lir.bindParams ρ1 ps vs = some ρ1' →
      ∃ ρ2', Lir.bindParams ρ2 ps vs = some ρ2' ∧ EnvRel dead ρ1' ρ2'
  | [], [], ρ1, ρ2, ρ1', hrel, h => by
      simp only [Lir.bindParams, Option.some.injEq] at h; subst h
      exact ⟨ρ2, rfl, hrel⟩
  | p :: ps, v :: vs, ρ1, ρ2, ρ1', hrel, h => by
      simp only [Lir.bindParams] at h
      exact bindParams_envRel (ρ1 := ρ1.insert p v) (ρ2 := ρ2.insert p v) (hrel.insert p v) h
  | _ :: _, [], _, _, _, _, h => by simp [Lir.bindParams] at h
  | [], _ :: _, _, _, _, _, h => by simp [Lir.bindParams] at h

private theorem bindParams_heals_envRel :
    ∀ {ps : List VReg} {vs : List Word} {ρ1 ρ2 ρ1' ρ2' : Env},
      EnvRel ps ρ1 ρ2 →
      Lir.bindParams ρ1 ps vs = some ρ1' →
      Lir.bindParams ρ2 ps vs = some ρ2' →
      ∀ (x : VReg), ρ2'[x]? = ρ1'[x]?
  | [], [], ρ1, ρ2, ρ1', ρ2', hrel, h1, h2, x => by
      simp only [Lir.bindParams, Option.some.injEq] at h1 h2; subst h1 h2
      exact hrel x (by simp)
  | p :: ps, v :: vs, ρ1, ρ2, ρ1', ρ2', hrel, h1, h2, x => by
      simp only [Lir.bindParams] at h1 h2
      have hrel' : EnvRel ps (ρ1.insert p v) (ρ2.insert p v) := by
        intro y hy
        by_cases hpy : p = y
        · subst hpy; simp
        · simp [Std.HashMap.getElem?_insert, hpy]
          exact hrel y (fun hm => by rcases List.mem_cons.mp hm with rfl | hm'; exact hpy rfl; exact hy hm')
      exact bindParams_heals_envRel hrel' h1 h2 x
  | _ :: _, [], _, _, _, _, _, h1, _, _ => by simp [Lir.bindParams] at h1
  | [], _ :: _, _, _, _, _, _, h1, _, _ => by simp [Lir.bindParams] at h1

private theorem readAll_getElem? :
    ∀ {ρ : Env} {xs : List VReg} {vs : List Word},
      readAll ρ xs = some vs →
      xs.length = vs.length ∧ ∀ (i : Nat) (x : VReg), xs[i]? = some x → ∃ v, vs[i]? = some v ∧ ρ[x]? = some v
  | _, [], vs, h => by
      simp only [readAll, List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
      exact ⟨rfl, fun _ _ hx => by simp at hx⟩
  | ρ, x :: xs, vs, h => by
      unfold readAll at h
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, ws, hws, rfl⟩ := h
      obtain ⟨hlen, hrec⟩ := readAll_getElem? (ρ := ρ) (xs := xs) (vs := ws) hws
      refine ⟨by simp [hlen], fun i y hy => ?_⟩
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy
          exact ⟨v, rfl, hv⟩
      | succ j =>
          simp only [List.getElem?_cons_succ] at hy
          exact hrec j y hy

private theorem readAll_envRel {dead : List VReg} {ρ1 ρ2 : Env}
    (hrel : EnvRel dead ρ1 ρ2) :
    ∀ {xs : List VReg}, (∀ x ∈ xs, x ∉ dead) → readAll ρ2 xs = readAll ρ1 xs
  | [], _ => rfl
  | x :: xs, h => by
      have ih := readAll_envRel hrel (fun y hy => h y (.tail _ hy))
      unfold readAll at ih ⊢
      simp only [List.mapM_cons, Option.bind_eq_bind]
      rw [hrel x (h x (.head _)), ih]

private theorem substVReg_lookup :
    ∀ (ps args : List VReg) (x : VReg),
      ps.length = args.length →
      (x ∉ ps → substVReg ps args x = x) ∧
      (x ∈ ps → ∃ (i : Nat) (a : VReg), ps[i]? = some x ∧ args[i]? = some a ∧ substVReg ps args x = a)
  | [], [], x, _ => ⟨fun _ => rfl, fun hx => nomatch hx⟩
  | p :: ps, a :: args, x, hlen => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      constructor
      · intro hx
        have hne : (x == p) = false := beq_false_of_ne (fun h => hx (h ▸ .head _))
        simp only [substVReg, hne, Bool.false_eq_true, ↓reduceIte]
        exact (substVReg_lookup ps args x hlen).1 (fun hm => hx (.tail _ hm))
      · intro hx
        by_cases hxp : x = p
        · subst hxp
          exact ⟨0, a, rfl, rfl, by simp [substVReg]⟩
        · have hne : (x == p) = false := beq_false_of_ne hxp
          have hmem : x ∈ ps := by
            rcases List.mem_cons.mp hx with rfl | hm
            · exact absurd rfl hxp
            · exact hm
          obtain ⟨i, b, hp, ha, hsub⟩ := (substVReg_lookup ps args x hlen).2 hmem
          refine ⟨i + 1, b, hp, ha, ?_⟩
          simp only [substVReg, hne, Bool.false_eq_true, ↓reduceIte]
          exact hsub
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h

private theorem bindParams_subst_eq {ps args : List VReg} {vs : List Word} {ρ1 ρ1' ρ2 : Env}
    (hd : distinctList ps = true)
    (hlen : ps.length = args.length)
    (hr : readAll ρ1 args = some vs)
    (hb : Lir.bindParams ρ1 ps vs = some ρ1')
    (hrel : EnvRel ps ρ1 ρ2)
    (hargs : ∀ a ∈ args, a ∉ ps) :
    ∀ (x : VReg), ρ2[substVReg ps args x]? = ρ1'[x]? := by
  intro x
  obtain ⟨_, hget⟩ := readAll_getElem? hr
  by_cases hx : x ∈ ps
  · obtain ⟨i, a, hp, ha, hsub⟩ := (substVReg_lookup ps args x hlen).2 hx
    obtain ⟨v, hv, hva⟩ := hget i a ha
    have hamem : a ∈ args := List.mem_of_getElem? ha
    rw [hsub, hrel a (hargs a hamem), hva, bindParams_get_of_distinct hd hb i x v hp hv]
  · rw [(substVReg_lookup ps args x hlen).1 hx, hrel x hx, bindParams_get_of_not_mem hb x hx]

private theorem evalAmode_envRel {dead : List VReg} {ρ1 ρ2 : Env} {ctx : Word} {a : Amode VReg}
    (hrel : EnvRel dead ρ1 ρ2) (hu : ∀ x ∈ a.regs, x ∉ dead) :
    evalAmode ρ2 ctx a = evalAmode ρ1 ctx a := by
  unfold evalAmode
  cases hb : a.base with
  | none =>
      cases hi : a.index with
      | none => rfl
      | some p =>
          have hp : p.1 ∈ a.regs := by simp [Amode.regs, hb, hi]
          simp [hrel p.1 (hu p.1 hp)]
  | some b =>
      cases b with
      | ctx =>
          cases hi : a.index with
          | none => rfl
          | some p =>
              have hp : p.1 ∈ a.regs := by simp [Amode.regs, hb, hi]
              simp [hrel p.1 (hu p.1 hp)]
      | r v =>
          have hv : v ∈ a.regs := by simp [Amode.regs, hb]
          simp only [hrel v (hu v hv)]
          cases hi : a.index with
          | none => rfl
          | some p =>
              have hp : p.1 ∈ a.regs := by simp [Amode.regs, hb, hi]
              simp [hrel p.1 (hu p.1 hp)]

private theorem bindSlots_uses_subset :
    ∀ (ss : List X86.Slot) (defs : List VReg) (args : List (XArg VReg))
      (bs : List (Bound VReg)) (defs' : List VReg) (args' : List (XArg VReg)),
      bindSlots ss defs args = some (bs, defs', args') →
      (∀ b ∈ bs, ∀ x ∈ b.uses, x ∈ xargsRegs args) ∧
      (∀ x ∈ xargsRegs args', x ∈ xargsRegs args)
  | [], defs, args, bs, defs', args', h => by
      cases h
      exact ⟨(fun _ hb => nomatch hb), fun _ hx => hx⟩
  | s :: ss, defs, args, bs, defs', args', h => by
      unfold bindSlots at h
      cases hr : s.role with
      | read | address =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
              cases heq
              obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss defs as bs1 defs' args' hrec
              refine ⟨fun b hb x hx => ?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hb with rfl | hb'
                · exact List.mem_append.mpr (.inl hx)
                · exact List.mem_append.mpr (.inr (h1 b hb' x hx))
              · exact List.mem_append.mpr (.inr (h2 x hx))
      | readWrite =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              cases a with
              | r v =>
                  cases defs with
                  | nil => simp at h
                  | cons d ds =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                      cases heq
                      obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss ds as bs1 defs' args' hrec
                      refine ⟨fun b hb x hx => ?_, fun x hx => ?_⟩
                      · rcases List.mem_cons.mp hb with rfl | hb'
                        · simp only [Bound.uses, List.mem_singleton] at hx; subst hx
                          exact List.mem_append.mpr (.inl (by simp [XArg.regs]))
                        · exact List.mem_append.mpr (.inr (h1 b hb' x hx))
                      · exact List.mem_append.mpr (.inr (h2 x hx))
              | m m =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                  cases heq
                  obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss defs as bs1 defs' args' hrec
                  refine ⟨fun b hb x hx => ?_, fun x hx => ?_⟩
                  · rcases List.mem_cons.mp hb with rfl | hb'
                    · exact List.mem_append.mpr (.inl hx)
                    · exact List.mem_append.mpr (.inr (h1 b hb' x hx))
                  · exact List.mem_append.mpr (.inr (h2 x hx))
              | i _ => simp at h
      | write =>
          rw [hr] at h
          cases args with
          | nil =>
              cases defs with
              | nil => simp at h
              | cons d ds =>
                  simp only [Functor.map, Option.map_eq_some_iff] at h
                  obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                  cases heq
                  obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss ds [] bs1 defs' args' hrec
                  refine ⟨fun b hb x hx => ?_, h2⟩
                  rcases List.mem_cons.mp hb with rfl | hb'
                  · simp [Bound.uses] at hx
                  · exact h1 b hb' x hx
          | cons a as =>
              cases a with
              | m m =>
                  by_cases hk : s.kinds.contains .mem
                  · simp only [hk, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at h
                    obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                    cases heq
                    obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss defs as bs1 defs' args' hrec
                    refine ⟨fun b hb x hx => ?_, fun x hx => List.mem_append.mpr (.inr (h2 x hx))⟩
                    rcases List.mem_cons.mp hb with rfl | hb'
                    · exact List.mem_append.mpr (.inl hx)
                    · exact List.mem_append.mpr (.inr (h1 b hb' x hx))
                  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
                    cases defs with
                    | nil => simp at h
                    | cons d ds =>
                        simp only [Functor.map, Option.map_eq_some_iff] at h
                        obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                        cases heq
                        obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss ds (.m m :: as) bs1 defs' args' hrec
                        refine ⟨fun b hb x hx => ?_, h2⟩
                        rcases List.mem_cons.mp hb with rfl | hb'
                        · simp [Bound.uses] at hx
                        · exact h1 b hb' x hx
              | r _ | i _ =>
                  cases defs with
                  | nil => simp at h
                  | cons d ds =>
                      simp only [Functor.map, Option.map_eq_some_iff] at h
                      obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
                      cases heq
                      obtain ⟨h1, h2⟩ := bindSlots_uses_subset ss ds (_ :: as) bs1 defs' args' hrec
                      refine ⟨fun b hb x hx => ?_, h2⟩
                      rcases List.mem_cons.mp hb with rfl | hb'
                      · simp [Bound.uses] at hx
                      · exact h1 b hb' x hx

private theorem bindImplicits_uses_subset :
    ∀ (is : List X86.Implicit) (defs : List VReg) (args : List (XArg VReg)) (bs : List (Bound VReg)),
      bindImplicits is defs args = some bs →
      ∀ b ∈ bs, ∀ x ∈ b.uses, x ∈ xargsRegs args
  | [], [], [], bs, h => by
      simp only [bindImplicits, Option.some.injEq] at h; subst h; intro _ hb; nomatch hb
  | [], _ :: _, _, _, h => by simp [bindImplicits] at h
  | [], [], _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, defs, args, bs, h => by
      unfold bindImplicits at h
      split at h
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb x hx
        rcases List.mem_cons.mp hb with rfl | hb'
        · simp only [Bound.uses, List.mem_singleton] at hx; subst hx
          exact List.mem_append.mpr (.inl (by simp [XArg.regs]))
        · exact List.mem_append.mpr (.inr (bindImplicits_uses_subset is _ _ bs1 hrec b hb' x hx))
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb x hx
        rcases List.mem_cons.mp hb with rfl | hb'
        · simp only [Bound.uses, List.mem_singleton] at hx; subst hx
          exact List.mem_append.mpr (.inl (by simp [XArg.regs]))
        · exact List.mem_append.mpr (.inr (bindImplicits_uses_subset is _ _ bs1 hrec b hb' x hx))
      · simp only [Functor.map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        intro b hb x hx
        rcases List.mem_cons.mp hb with rfl | hb'
        · simp [Bound.uses] at hx
        · exact bindImplicits_uses_subset is _ _ bs1 hrec b hb' x hx
      · cases h

private theorem bindRow_uses_subset {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (h : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ x ∈ b.uses, x ∈ xargsRegs args := by
  unfold bindRow at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨⟨bs1, d1, a1⟩, hs, is1, hi, rfl⟩ := h
  obtain ⟨h1, h2⟩ := bindSlots_uses_subset _ _ _ _ _ _ hs
  have h3 := bindImplicits_uses_subset _ _ _ _ hi
  intro b hb x hx
  rcases List.mem_append.mp hb with hb1 | hb2
  · exact h1 b hb1 x hx
  · exact h2 x (h3 b hb2 x hx)

private theorem placer_take_loads_reads {p p' : Placer} {r : X86.GPR}
    (h : p.take = some (r, p')) : p'.loads = p.loads ∧ p'.reads = p.reads := by
  cases p with | mk fr ld rd =>
  cases fr with
  | nil => cases h
  | cons _ _ => simp only [Placer.take, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩

private theorem placer_use_loads_reads {p p' : Placer} {x : VReg} {r : X86.GPR}
    (h : p.use x = some (r, p')) : p'.loads = (r, x) :: p.loads ∧ p'.reads = p.reads := by
  simp only [Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨r1, p1⟩, ht, rfl, rfl⟩ := h
  obtain ⟨hl, hr⟩ := placer_take_loads_reads ht
  exact ⟨by simp [hl], hr⟩

private theorem placer_amode_loads_reads {p p' : Placer} {a : Amode VReg} {m : X86.MemAddr}
    (h : p.amode a = some (m, p')) :
    (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ a.regs) ∧ p'.reads = p.reads := by
  unfold Placer.amode at h
  cases hab : a.base with
  | none =>
      rw [hab] at h
      cases hai : a.index with
      | none =>
          rw [hai] at h
          simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, rfl⟩
      | some idx =>
          rw [hai] at h
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨r, p0⟩, hu, _, _, _, rfl⟩ := h
          obtain ⟨hl, hr⟩ := placer_use_loads_reads hu
          refine ⟨fun l hlm => ?_, hr⟩
          rw [hl] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
          · exact .inr (by simp [Amode.regs, hai])
          · exact .inl hlm'
  | some bs =>
      rw [hab] at h
      cases bs with
      | ctx =>
          cases hai : a.index with
          | none =>
              rw [hai] at h
              simp only [Option.bind_eq_bind, Option.pure_def, Option.bind_some, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, rfl⟩
          | some idx =>
              rw [hai] at h
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨⟨r, p0⟩, hu, _, _, _, rfl⟩ := h
              obtain ⟨hl, hr⟩ := placer_use_loads_reads hu
              refine ⟨fun l hlm => ?_, hr⟩
              rw [hl] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
              · exact .inr (by simp [Amode.regs, hai])
              · exact .inl hlm'
      | r v =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.bind_some] at h
          obtain ⟨⟨r1, p1⟩, hu1, h2⟩ := h
          obtain ⟨hl1, hr1⟩ := placer_use_loads_reads hu1
          cases hai : a.index with
          | none =>
              rw [hai] at h2
              simp only [Option.some.injEq, Prod.mk.injEq] at h2
              obtain ⟨_, rfl⟩ := h2
              refine ⟨fun l hlm => ?_, hr1⟩
              rw [hl1] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
              · exact .inr (by simp [Amode.regs, hab])
              · exact .inl hlm'
          | some idx =>
              rw [hai] at h2
              simp only [Option.bind_eq_some_iff, Option.some.injEq,
                Prod.mk.injEq] at h2
              obtain ⟨⟨r2, p2⟩, hu2, _, _, _, rfl⟩ := h2
              obtain ⟨hl2, hr2⟩ := placer_use_loads_reads hu2
              refine ⟨fun l hlm => ?_, hr2.trans hr1⟩
              rw [hl2] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
              · exact .inr (by simp [Amode.regs, hai])
              · rw [hl1] at hlm'; rcases List.mem_cons.mp hlm' with rfl | hlm''
                · exact .inr (by simp [Amode.regs, hab])
                · exact .inl hlm''

private theorem placer_bound_loads_reads {p p' : Placer} {b : Bound VReg} {ma : Option X86.Arg}
    (h : p.bound b = some (ma, p')) :
    (∀ l ∈ p'.loads, l ∈ p.loads ∨ l.2 ∈ b.uses) ∧
    (∀ d ∈ p'.reads, d ∈ p.reads ∨ d.1 ∈ b.defs) := by
  cases b with
  | input _ a =>
      cases a with
      | r x =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨r, p1⟩, hu, _, rfl⟩ := h
          obtain ⟨hl, hr⟩ := placer_use_loads_reads hu
          refine ⟨fun l hlm => ?_, fun d hdm => .inl (hr ▸ hdm)⟩
          rw [hl] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
          · exact .inr (by simp [Bound.uses, XArg.regs])
          · exact .inl hlm'
      | m a =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨m, p1⟩, ham, _, rfl⟩ := h
          obtain ⟨hl, hr⟩ := placer_amode_loads_reads ham
          exact ⟨hl, fun d hdm => .inl (hr ▸ hdm)⟩
      | i _ =>
          simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, fun _ hd => .inl hd⟩
  | memory _ a =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨m, p1⟩, ham, _, rfl⟩ := h
      obtain ⟨hl, hr⟩ := placer_amode_loads_reads ham
      exact ⟨hl, fun d hdm => .inl (hr ▸ hdm)⟩
  | output _ x =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, p1⟩, ht, _, rfl⟩ := h
      obtain ⟨hl, hr⟩ := placer_take_loads_reads ht
      refine ⟨fun l hlm => .inl (hl ▸ hlm), fun d hdm => ?_⟩
      rcases List.mem_cons.mp hdm with rfl | hdm'
      · exact .inr (by simp [Bound.defs])
      · exact .inl (hr ▸ hdm')
  | tied _ a x =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, p1⟩, hu, _, rfl⟩ := h
      obtain ⟨hl, hr⟩ := placer_use_loads_reads hu
      refine ⟨fun l hlm => ?_, fun d hdm => ?_⟩
      · rw [hl] at hlm; rcases List.mem_cons.mp hlm with rfl | hlm'
        · exact .inr (by simp [Bound.uses])
        · exact .inl hlm'
      · rcases List.mem_cons.mp hdm with rfl | hdm'
        · exact .inr (by simp [Bound.defs])
        · exact .inl (hr ▸ hdm')
  | fixedUse _ _ =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨fun l hlm => ?_, fun _ hd => .inl hd⟩
      rcases List.mem_cons.mp hlm with rfl | hlm'
      · exact .inr (by simp [Bound.uses])
      · exact .inl hlm'
  | fixedDef _ _ =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨fun _ hl => .inl hl, fun d hdm => ?_⟩
      rcases List.mem_cons.mp hdm with rfl | hdm'
      · exact .inr (by simp [Bound.defs])
      · exact .inl hdm'
  | fixedTied _ _ _ =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      refine ⟨fun l hlm => ?_, fun d hdm => ?_⟩
      · rcases List.mem_cons.mp hlm with rfl | hlm'
        · exact .inr (by simp [Bound.uses])
        · exact .inl hlm'
      · rcases List.mem_cons.mp hdm with rfl | hdm'
        · exact .inr (by simp [Bound.defs])
        · exact .inl hdm'

private theorem placer_bounds_loads_reads :
    ∀ (p : Placer) (bs : List (Bound VReg)) (args : List X86.Arg) (p' : Placer),
      p.bounds bs = some (args, p') →
      (∀ l ∈ p'.loads, l ∈ p.loads ∨ ∃ b ∈ bs, l.2 ∈ b.uses) ∧
      (∀ d ∈ p'.reads, d ∈ p.reads ∨ ∃ b ∈ bs, d.1 ∈ b.defs)
  | p, [], _, p', h => by
      simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, fun _ hd => .inl hd⟩
  | p, b :: bs, args, p', h => by
      simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨ma, p1⟩, h1, ⟨as, p2⟩, h2, rfl, rfl⟩ := h
      obtain ⟨hl1, hr1⟩ := placer_bound_loads_reads h1
      obtain ⟨hl2, hr2⟩ := placer_bounds_loads_reads p1 bs as p2 h2
      refine ⟨fun l hl => ?_, fun d hd => ?_⟩
      · rcases hl2 l hl with h1m | ⟨b', hb', hu⟩
        · rcases hl1 l h1m with h0 | hu0
          · exact .inl h0
          · exact .inr ⟨b, .head _, hu0⟩
        · exact .inr ⟨b', .tail _ hb', hu⟩
      · rcases hr2 d hd with h1m | ⟨b', hb', hd'⟩
        · rcases hr1 d h1m with h0 | hd0
          · exact .inl h0
          · exact .inr ⟨b, .head _, hd0⟩
        · exact .inr ⟨b', .tail _ hb', hd'⟩

private theorem placePart_foldlM_loads_reads :
    ∀ (parts : List (X86.Op × List (Bound VReg))) (acc : List (X86.Op × List X86.Arg))
      (p : Placer) (margs : List (X86.Op × List X86.Arg)) (p' : Placer),
      parts.foldlM (init := (acc, p)) placePart = some (margs, p') →
      (∀ l ∈ p'.loads, l ∈ p.loads ∨ ∃ q ∈ parts, ∃ b ∈ q.2, l.2 ∈ b.uses) ∧
      (∀ d ∈ p'.reads, d ∈ p.reads ∨ ∃ q ∈ parts, ∃ b ∈ q.2, d.1 ∈ b.defs)
  | [], _, p, _, p', h => by
      simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hl => .inl hl, fun _ hd => .inl hd⟩
  | (o, bs) :: rest, acc, p, margs, p', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨acc1, p1⟩, h1, hrest⟩ := h
      unfold placePart at h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨as, p1'⟩, hb, rfl, rfl⟩ := h1
      obtain ⟨hl1, hr1⟩ := placer_bounds_loads_reads p bs as p1' hb
      obtain ⟨hl2, hr2⟩ := placePart_foldlM_loads_reads rest _ p1' margs p' hrest
      refine ⟨fun l hl => ?_, fun d hd => ?_⟩
      · rcases hl2 l hl with h1m | ⟨q, hq, b, hbm, hu⟩
        · rcases hl1 l h1m with h0 | ⟨b, hbm, hu⟩
          · exact .inl h0
          · exact .inr ⟨(o, bs), .head _, b, hbm, hu⟩
        · exact .inr ⟨q, .tail _ hq, b, hbm, hu⟩
      · rcases hr2 d hd with h1m | ⟨q, hq, b, hbm, hd'⟩
        · rcases hr1 d h1m with h0 | ⟨b, hbm, hd'⟩
          · exact .inl h0
          · exact .inr ⟨(o, bs), .head _, b, hbm, hd'⟩
        · exact .inr ⟨q, .tail _ hq, b, hbm, hd'⟩

private theorem readBack_envRel {dead : List VReg} (core : X86.Core) :
    ∀ (rs : List (VReg × X86.GPR)) {ρ1 ρ2 : Env},
      EnvRel dead ρ1 ρ2 →
      EnvRel dead (readBack core ρ1 rs) (readBack core ρ2 rs)
  | [], _, _, hrel => hrel
  | d :: ds, _, _, hrel => readBack_envRel core ds (hrel.insert d.1 (core.readReg d.2))

private theorem execBound_envRel {dead : List VReg}
    {parts : List (X86.Op × List (Bound VReg))} {ρ1 ρ2 ρ1' : Env}
    {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (hrel : EnvRel dead ρ1 ρ2)
    (hu : ∀ q ∈ parts, ∀ b ∈ q.2, ∀ x ∈ b.uses, x ∉ dead)
    (h : execBound parts ρ1 mem ctx = some (ρ1', mem', fl)) :
    ∃ ρ2', execBound parts ρ2 mem ctx = some (ρ2', mem', fl) ∧ EnvRel dead ρ1' ρ2' := by
  obtain ⟨margs, p, vals, core, hp, hvals, hguard, hex, rfl, rfl⟩ := execBound_unfold.mp h
  have hloadEq : p.loads.mapM (loadValue ρ2) = p.loads.mapM (loadValue ρ1) := by
    have hsub := (placePart_foldlM_loads_reads parts [] _ margs p hp).1
    have hgo : ∀ (ls : List (X86.GPR × VReg)),
        (∀ l ∈ ls, l.2 ∉ dead) → ls.mapM (loadValue ρ2) = ls.mapM (loadValue ρ1) := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih =>
          intro hall
          simp only [List.mapM_cons, Option.bind_eq_bind, loadValue]
          rw [hrel l.2 (hall l (.head _)), ih (fun m hm => hall m (.tail _ hm))]
    apply hgo
    intro l hl
    rcases hsub l hl with h0 | ⟨q, hq, b, hbm, hx⟩
    · simp at h0
    · exact hu q hq b hbm l.2 hx
  refine ⟨readBack core ρ2 p.reads.reverse,
    execBound_unfold.mpr ⟨margs, p, vals, core, hp, by rw [hloadEq]; exact hvals, hguard, hex, rfl, rfl⟩,
    readBack_envRel core p.reads.reverse hrel⟩

/-! ### Substitution equivalence for pure `jcc` (`mkEntryGuard`) -/

private def substBound (f : VReg → VReg) : Bound VReg → Bound VReg
  | .input s (.r x) => .input s (.r (f x))
  | .input s (.m a) => .input s (.m a)
  | .input s (.i w) => .input s (.i w)
  | .output s x => .output s x
  | .tied s a x => .tied s (f a) x
  | .memory s m => .memory s m
  | .fixedUse i a => .fixedUse i (f a)
  | .fixedDef i x => .fixedDef i x
  | .fixedTied i a x => .fixedTied i (f a) x

private theorem bindSlots_subst (f : VReg → VReg) :
    ∀ (ss : List X86.Slot) (args : List (XArg VReg))
      (bs : List (Bound VReg)) (args' : List (XArg VReg)),
      xargsNoMem args = true →
      bindSlots ss [] args = some (bs, [], args') →
      bindSlots ss [] (args.map fun | .r x => .r (f x) | .m m => .m m | .i w => .i w) =
        some (bs.map (substBound f), [], args'.map fun | .r x => .r (f x) | .m m => .m m | .i w => .i w)
  | [], args, bs, args', _, h => by
      cases h; rfl
  | s :: ss, args, bs, args', hnm, h => by
      unfold bindSlots at h ⊢
      cases hr : s.role with
      | read | address =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              simp only [Functor.map, Option.map_eq_some_iff] at h
              obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := h
              cases heq
              simp only [xargsNoMem, List.all_cons, Bool.and_eq_true] at hnm
              have ih := bindSlots_subst f ss as bs1 args' hnm.2 hrec
              cases a with
              | r x => simp [ih, substBound]
              | i w => simp [ih, substBound]
              | m _ => simp at hnm
      | readWrite =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              cases a with
              | r _ => simp at h
              | i _ => simp at h
              | m _ => simp [xargsNoMem] at hnm
      | write =>
          rw [hr] at h
          cases args with
          | nil => simp at h
          | cons a as =>
              cases a with
              | m _ => simp [xargsNoMem] at hnm
              | r _ | i _ => simp at h

private theorem bindImplicits_subst (f : VReg → VReg) :
    ∀ (is : List X86.Implicit) (args : List (XArg VReg)) (bs : List (Bound VReg)),
      bindImplicits is [] args = some bs →
      bindImplicits is [] (args.map fun | .r x => .r (f x) | .m m => .m m | .i w => .i w) =
        some (bs.map (substBound f))
  | [], [], bs, h => by
      simp only [bindImplicits, Option.some.injEq] at h; subst h; rfl
  | [], _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, args, bs, h => by
      unfold bindImplicits at h ⊢
      cases hr : i.role.reads <;> cases hw : i.role.writes <;> simp only [hr, hw] at h ⊢
      · cases h
      · cases h
      · cases args with
        | nil => cases h
        | cons a as =>
            cases a with
            | r x =>
                simp only [Functor.map, Option.map_eq_some_iff] at h
                obtain ⟨bs1, hrec, rfl⟩ := h
                have ih := bindImplicits_subst f is as bs1 hrec
                simp [ih, substBound]
            | m _ | i _ => cases h
      · cases args with
        | nil => cases h
        | cons a as => cases a <;> cases h

private theorem substXArg_noMem_eq (ps args : List VReg) :
    ∀ (as : List (XArg VReg)), xargsNoMem as = true →
      as.map (substXArg ps args) =
        as.map (fun | .r x => .r (substVReg ps args x) | .m m => .m m | .i w => .i w)
  | [], _ => rfl
  | a :: as, hnm => by
      simp only [xargsNoMem, List.all_cons, Bool.and_eq_true] at hnm
      cases a with
      | r x => simp [substXArg, substXArg_noMem_eq ps args as hnm.2]
      | i w => simp [substXArg, substXArg_noMem_eq ps args as hnm.2]
      | m _ => simp at hnm

private theorem bindSlots_defs_subset :
    ∀ (ss : List X86.Slot) (ds : List VReg) (as : List (XArg VReg))
      (bs : List (Bound VReg)) (ds' : List VReg) (as' : List (XArg VReg)),
      bindSlots ss ds as = some (bs, ds', as') →
      (∀ b ∈ bs, ∀ x ∈ b.defs, x ∈ ds) ∧ (∀ x ∈ ds', x ∈ ds)
  | [], ds, _, _, _, _, hb => by
      cases hb; exact ⟨(fun _ hm => nomatch hm), fun _ hx => hx⟩
  | s :: ss, ds, as, _, ds', as', hb => by
      unfold bindSlots at hb
      cases hr : s.role <;> rw [hr] at hb
      · cases as with | nil => cases hb | cons a as =>
        simp only [Functor.map, Option.map_eq_some_iff] at hb
        obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
        obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds as bs1 ds' as' hrec
        exact ⟨fun b hm x hx => by rcases List.mem_cons.mp hm with rfl | hm'; simp [Bound.defs] at hx; exact ha1 b hm' x hx, hb1⟩
      · cases as with
        | nil =>
            cases ds with | nil => cases hb | cons d ds =>
            simp only [Functor.map, Option.map_eq_some_iff] at hb
            obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
            obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds [] bs1 ds' as' hrec
            refine ⟨fun b hm x hx => ?_, fun x hx => .tail _ (hb1 x hx)⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
            · exact .tail _ (ha1 b hm' x hx)
        | cons a as =>
            cases a with
            | m m =>
                by_cases hk : s.kinds.contains .mem
                · simp only [hk, ↓reduceIte, Functor.map, Option.map_eq_some_iff] at hb
                  obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
                  obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds as bs1 ds' as' hrec
                  exact ⟨fun b hm x hx => by rcases List.mem_cons.mp hm with rfl | hm'; simp [Bound.defs] at hx; exact ha1 b hm' x hx, hb1⟩
                · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hb
                  cases ds with | nil => cases hb | cons d ds =>
                  simp only [Functor.map, Option.map_eq_some_iff] at hb
                  obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
                  obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds (.m m :: as) bs1 ds' as' hrec
                  refine ⟨fun b hm x hx => ?_, fun x hx => .tail _ (hb1 x hx)⟩
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
                  · exact .tail _ (ha1 b hm' x hx)
            | r _ | i _ =>
                cases ds with | nil => cases hb | cons d ds =>
                simp only [Functor.map, Option.map_eq_some_iff] at hb
                obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
                obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds (_ :: as) bs1 ds' as' hrec
                refine ⟨fun b hm x hx => ?_, fun x hx => .tail _ (hb1 x hx)⟩
                rcases List.mem_cons.mp hm with rfl | hm'
                · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
                · exact .tail _ (ha1 b hm' x hx)
      · cases as with | nil => cases hb | cons a as =>
        cases a with
        | r _ =>
            cases ds with | nil => cases hb | cons d ds =>
            simp only [Functor.map, Option.map_eq_some_iff] at hb
            obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
            obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds as bs1 ds' as' hrec
            refine ⟨fun b hm x hx => ?_, fun x hx => .tail _ (hb1 x hx)⟩
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
            · exact .tail _ (ha1 b hm' x hx)
        | m _ =>
            simp only [Functor.map, Option.map_eq_some_iff] at hb
            obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
            obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds as bs1 ds' as' hrec
            exact ⟨fun b hm x hx => by rcases List.mem_cons.mp hm with rfl | hm'; simp [Bound.defs] at hx; exact ha1 b hm' x hx, hb1⟩
        | i _ => cases hb
      · cases as with | nil => cases hb | cons a as =>
        simp only [Functor.map, Option.map_eq_some_iff] at hb
        obtain ⟨⟨bs1, d1, a1⟩, hrec, heq⟩ := hb; cases heq
        obtain ⟨ha1, hb1⟩ := bindSlots_defs_subset ss ds as bs1 ds' as' hrec
        exact ⟨fun b hm x hx => by rcases List.mem_cons.mp hm with rfl | hm'; simp [Bound.defs] at hx; exact ha1 b hm' x hx, hb1⟩

private theorem bindImplicits_defs_subset :
    ∀ (is : List X86.Implicit) (ds : List VReg) (as : List (XArg VReg)) (bs : List (Bound VReg)),
      bindImplicits is ds as = some bs → ∀ b ∈ bs, ∀ x ∈ b.defs, x ∈ ds
  | [], [], [], bs, hb => by
      simp only [bindImplicits, Option.some.injEq] at hb; subst hb; exact fun _ hm => nomatch hm
  | [], _ :: _, _, _, hb => by simp [bindImplicits] at hb
  | [], [], _ :: _, _, hb => by simp [bindImplicits] at hb
  | i :: is, ds, as, bs, hb => by
      unfold bindImplicits at hb
      split at hb
      · simp only [Functor.map, Option.map_eq_some_iff] at hb
        obtain ⟨bs1, hrec, rfl⟩ := hb
        intro b hm x hx
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
        · exact .tail _ (bindImplicits_defs_subset is _ _ bs1 hrec b hm' x hx)
      · simp only [Functor.map, Option.map_eq_some_iff] at hb
        obtain ⟨bs1, hrec, rfl⟩ := hb
        intro b hm x hx
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp [Bound.defs] at hx
        · exact bindImplicits_defs_subset is _ _ bs1 hrec b hm' x hx
      · simp only [Functor.map, Option.map_eq_some_iff] at hb
        obtain ⟨bs1, hrec, rfl⟩ := hb
        intro b hm x hx
        rcases List.mem_cons.mp hm with rfl | hm'
        · simp only [Bound.defs, List.mem_singleton] at hx; subst hx; exact .head _
        · exact .tail _ (bindImplicits_defs_subset is _ _ bs1 hrec b hm' x hx)
      · cases hb

private theorem bindRow_defs_subset {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)}
    {bs : List (Bound VReg)} (hbr : bindRow o defs args = some bs) :
    ∀ b ∈ bs, ∀ x ∈ b.defs, x ∈ defs := by
  unfold bindRow at hbr
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hbr
  obtain ⟨⟨bs1, d1, a1⟩, hs, is1, hi, rfl⟩ := hbr
  obtain ⟨hs1, hd1⟩ := bindSlots_defs_subset _ _ _ _ _ _ hs
  have hi1 := bindImplicits_defs_subset _ _ _ _ hi
  intro b hm x hx
  rcases List.mem_append.mp hm with hm1 | hm2
  · exact hs1 b hm1 x hx
  · exact hd1 x (hi1 b hm2 x hx)

private theorem bindRow_subst {o : X86.Op} {ps args : List VReg} {pargs : List (XArg VReg)}
    {bs : List (Bound VReg)} (hnm : xargsNoMem pargs = true)
    (h : bindRow o [] pargs = some bs) :
    bindRow o [] (pargs.map (substXArg ps args)) = some (bs.map (substBound (substVReg ps args))) := by
  rw [substXArg_noMem_eq ps args pargs hnm]
  unfold bindRow at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h ⊢
  obtain ⟨⟨bs1, d1, a1⟩, hs, is1, hi, rfl⟩ := h
  have hd1 : d1 = [] := by
    have hsub := (bindSlots_defs_subset _ _ _ _ _ _ hs).2
    cases d1 with
    | nil => rfl
    | cons x _ => exact nomatch (hsub x (.head _))
  subst hd1
  have hs' := bindSlots_subst (substVReg ps args) _ pargs bs1 a1 hnm hs
  have hi' := bindImplicits_subst (substVReg ps args) _ a1 is1 hi
  refine ⟨⟨bs1.map (substBound (substVReg ps args)), [], _⟩, hs',
    is1.map (substBound (substVReg ps args)), hi', by simp⟩

private theorem substBound_fixed (f : VReg → VReg) (b : Bound VReg) :
    (substBound f b).fixed? = b.fixed? := by
  cases b with
  | input _ a => cases a <;> rfl
  | _ => rfl

private theorem placer_bound_subst (f : VReg → VReg) (p1 p2 p1' : Placer)
    (b : Bound VReg) (ma : Option X86.Arg)
    (hfree : p2.free = p1.free)
    (hloads : p2.loads = p1.loads.map fun (r, x) => (r, f x))
    (hreads : p2.reads = p1.reads)
    (hnm : boundNoMem b = true)
    (h : p1.bound b = some (ma, p1')) :
    ∃ p2', p2.bound (substBound f b) = some (ma, p2') ∧
      p2'.free = p1'.free ∧
      p2'.loads = p1'.loads.map (fun (r, x) => (r, f x)) ∧
      p2'.reads = p1'.reads := by
  cases b with
  | input s a =>
      cases a with
      | m _ => simp [boundNoMem] at hnm
      | i w =>
          simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨p2, rfl, hfree, hloads, hreads⟩
      | r x =>
          simp only [Placer.bound, Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨r, pa⟩, ⟨⟨r', pb⟩, ht, heq1⟩, rfl, rfl⟩ := h
          rcases heq1 with ⟨rfl, rfl⟩
          cases p1 with | mk fr1 ld1 rd1 =>
          cases p2 with | mk fr2 ld2 rd2 =>
          simp only at hfree hloads hreads; subst hfree hloads hreads
          cases fr2 with | nil => cases ht | cons g gs =>
          simp only [Placer.take, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl⟩ := ht
          exact ⟨{ free := gs, loads := (g, f x) :: ld1.map fun (r, x) => (r, f x), reads := rd2 },
            by simp [substBound, Placer.bound, Placer.use, Placer.take], rfl, rfl, rfl⟩
  | memory _ _ => simp [boundNoMem] at hnm
  | output s x =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, pb⟩, ht, rfl, rfl⟩ := h
      cases p1 with | mk fr1 ld1 rd1 =>
      cases p2 with | mk fr2 ld2 rd2 =>
      simp only at hfree hloads hreads; subst hfree hloads hreads
      cases fr2 with | nil => cases ht | cons g gs =>
      simp only [Placer.take, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨{ free := gs, loads := ld1.map fun (r, x) => (r, f x), reads := (x, g) :: rd2 },
        by simp [substBound, Placer.bound, Placer.take], rfl, rfl, rfl⟩
  | tied s a x =>
      simp only [Placer.bound, Placer.use, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨r, pa⟩, ⟨⟨r', pb⟩, ht, heq1⟩, rfl, rfl⟩ := h
      rcases heq1 with ⟨rfl, rfl⟩
      cases p1 with | mk fr1 ld1 rd1 =>
      cases p2 with | mk fr2 ld2 rd2 =>
      simp only at hfree hloads hreads; subst hfree hloads hreads
      cases fr2 with | nil => cases ht | cons g gs =>
      simp only [Placer.take, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨{ free := gs, loads := (g, f a) :: ld1.map fun (r, x) => (r, f x), reads := (x, g) :: rd2 },
        by simp [substBound, Placer.bound, Placer.use, Placer.take], rfl, rfl, rfl⟩
  | fixedUse i a =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨{ p2 with loads := (i.reg, f a) :: p2.loads }, rfl, hfree, by simp [hloads], hreads⟩
  | fixedDef i x =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨{ p2 with reads := (x, i.reg) :: p2.reads }, rfl, hfree, hloads, by simp [hreads]⟩
  | fixedTied i a x =>
      simp only [Placer.bound, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨{ p2 with loads := (i.reg, f a) :: p2.loads, reads := (x, i.reg) :: p2.reads },
        rfl, hfree, by simp [hloads], by simp [hreads]⟩

private theorem placer_bounds_subst (f : VReg → VReg) :
    ∀ (bs : List (Bound VReg)) (p1 p2 p1' : Placer) (args : List X86.Arg),
      p2.free = p1.free →
      p2.loads = p1.loads.map (fun (r, x) => (r, f x)) →
      p2.reads = p1.reads →
      (∀ b ∈ bs, boundNoMem b = true) →
      p1.bounds bs = some (args, p1') →
      ∃ p2', p2.bounds (bs.map (substBound f)) = some (args, p2') ∧
        p2'.free = p1'.free ∧
        p2'.loads = p1'.loads.map (fun (r, x) => (r, f x)) ∧
        p2'.reads = p1'.reads
  | [], p1, p2, p1', args, hfr, hld, hrd, _, h => by
      simp only [Placer.bounds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨p2, rfl, hfr, hld, hrd⟩
  | b :: bs, p1, p2, p1', args, hfr, hld, hrd, hnm, h => by
      simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨ma, pa1⟩, h1, ⟨as, pb1⟩, h2, rfl, rfl⟩ := h
      obtain ⟨pa2, h1', hfr1, hld1, hrd1⟩ :=
        placer_bound_subst f p1 p2 pa1 b ma hfr hld hrd (hnm b (.head _)) h1
      obtain ⟨pb2, h2', hfr2, hld2, hrd2⟩ :=
        placer_bounds_subst f bs pa1 pa2 pb1 as hfr1 hld1 hrd1 (fun x hx => hnm x (.tail _ hx)) h2
      refine ⟨pb2, ?_, hfr2, hld2, hrd2⟩
      simp [Placer.bounds, h1', h2']

private theorem execJcc_subst_eq {p : X86.Op} {pargs : List (XArg VReg)} {c : X86.Condition}
    {ps args : List VReg} {ρ1 ρ1' ρ2 : Env} {mem mem' : Memory} {ctx : Word} {taken : Bool}
    (hstack : (X86.desc p).stack = .none)
    (hnm : xargsNoMem pargs = true)
    (hsub : ∀ (x : VReg), ρ2[substVReg ps args x]? = ρ1[x]?)
    (h : execJcc p pargs [] c ρ1 mem ctx = some (ρ1', mem', taken)) :
    mem' = mem ∧
    ρ1' = ρ1 ∧
    execJcc p (pargs.map (substXArg ps args)) [] c ρ2 mem ctx = some (ρ2, mem, taken) := by
  unfold execJcc at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, tk, htk, rfl, rfl, rfl⟩ := h
  have hbnm := bindRow_noMem hnm hbs
  have hm_eq : mema = mem :=
    (execBound_mem_indep (mem2 := mem) (fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; exact ⟨hstack, .inl hbnm⟩) heb).1
  cases hm_eq
  have hbs' := bindRow_subst (ps := ps) (args := args) hnm hbs
  obtain ⟨margs, pl1', vals, core, hp1, hvals, hguard, hex, rfl, hmem_eq⟩ := execBound_unfold.mp heb
  simp only [List.foldlM_cons, List.foldlM_nil, placePart, Option.bind_eq_bind,
    Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp1
  obtain ⟨⟨margs0, pl0⟩, ⟨⟨as, pl_a⟩, hpb, heq1⟩, heq2⟩ := hp1
  cases heq1; cases heq2
  have hpl_reads : pl_a.reads = [] := by
    have hr := (placer_bounds_loads_reads _ bs as pl_a hpb).2
    cases h : pl_a.reads with
    | nil => rfl
    | cons d _ =>
        rcases hr d (by rw [h]; exact .head _) with h0 | ⟨b, hbm, hdx⟩
        · simp at h0
        · exact nomatch (bindRow_defs_subset hbs b hbm d.1 hdx)
  have hfixed_eq :
      (bs.map (substBound (substVReg ps args))).filterMap Bound.fixed? = bs.filterMap Bound.fixed? := by
    rw [List.filterMap_map]
    congr 1; funext b; exact substBound_fixed _ b
  obtain ⟨pl2', hpb2, _, hld2, hrd2⟩ :=
    placer_bounds_subst (substVReg ps args) bs
      { free := scratch.filter (!(([(p, bs)].flatMap fun part => part.2.filterMap Bound.fixed?)).contains ·) }
      { free := scratch.filter (!(([(p, bs.map (substBound (substVReg ps args)))].flatMap fun part => part.2.filterMap Bound.fixed?)).contains ·) }
      pl_a as (by simp [hfixed_eq]) rfl rfl hbnm hpb
  have hloads2 : pl2'.loads.mapM (loadValue ρ2) = some vals := by
    rw [hld2]
    have hgo : ∀ (ls : List (X86.GPR × VReg)),
        (ls.map fun (r, x) => (r, substVReg ps args x)).mapM (loadValue ρ2) = ls.mapM (loadValue ρ1) := by
      intro ls
      induction ls with
      | nil => rfl
      | cons l ls ih =>
          simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, loadValue]
          rw [hsub l.2, ih]
    rw [hgo]; exact hvals
  have heb2 : execBound [(p, bs.map (substBound (substVReg ps args)))] ρ2 mem ctx =
      some (ρ2, mem, fl) := by
    apply execBound_unfold.mpr
    refine ⟨[(p, as)], pl2', vals, core, ?_, hloads2, hguard, hex, by rw [hrd2, hpl_reads]; rfl, hmem_eq⟩
    simp only [List.foldlM_cons, List.foldlM_nil, placePart, Option.bind_eq_bind, hpb2,
      Option.bind_some, List.nil_append, Option.pure_def]
  refine ⟨rfl, by rw [hpl_reads]; rfl, ?_⟩
  exact ⟨bs.map (substBound (substVReg ps args)), hbs', ⟨ρ2, mem, fl⟩, heb2, tk, htk, rfl, rfl, rfl⟩

/-! ## 3. `ValidPlan` Extraction and `applyPlan` Structural Lemmas -/

private structure ValidPlan (f : Func VReg) (plan : LoopPlan) where
  rowsNonEmpty : 1 ≤ plan.rows.length
  rowsLe14 : plan.rows.length ≤ 14
  noXmm15 : ∀ r ∈ plan.rows, r.reg ≠ .xmm15
  regsDistinct : distinctList (plan.rows.map (·.reg)) = true
  rowsDisjoint : rowsPairwiseDisjoint plan.rows = true
  hdrPos : 0 < plan.header
  hdrLtExit : plan.header < plan.exitTarget
  exitLtSize : plan.exitTarget < f.blocks.size
  predLtHdr : plan.entryPred < plan.header
  bodyDistinct : distinctList plan.bodyBlocks = true
  hdrInBody : plan.header ∈ plan.bodyBlocks
  entryBodyInBody : plan.entryBody ∈ plan.bodyBlocks
  zeroNotInBody : 0 ∉ plan.bodyBlocks
  predNotInBody : plan.entryPred ∉ plan.bodyBlocks
  exitNotInBody : plan.exitTarget ∉ plan.bodyBlocks
  bodyInRange : ∀ l ∈ plan.bodyBlocks, plan.header ≤ l ∧ l < plan.exitTarget
  predBlk : Block VReg
  hdrBlk : Block VReg
  entryBlk : Block VReg
  getPred : f.blocks[plan.entryPred]? = some predBlk
  getHdr : f.blocks[plan.header]? = some hdrBlk
  getEntry : f.blocks[plan.entryBody]? = some entryBlk
  predTerm : predBlk.term = .jmp { target := plan.header, args := plan.entryArgs }
  entryArity : plan.entryArgs.length = hdrBlk.params.length
  extBlocks : ∀ l < f.blocks.size, l ∉ plan.bodyBlocks →
    ∃ b, f.blocks[l]? = some b ∧
      (∀ e ∈ b.term.edges, e.target ∉ plan.bodyBlocks ∨
        (l = plan.entryPred ∧ e.target = plan.header ∧ e.args = plan.entryArgs)) ∧
      (∀ i ∈ b.body.toList, match i with
        | .vec vi => ∀ x ∈ vecInstReadXmms vi, x ∉ plan.rows.map (·.reg)
        | _ => True)
  loopBlocks : ∀ l ∈ plan.bodyBlocks,
    ∃ b, f.blocks[l]? = some b ∧
      termSafeInLoop b.term = true ∧
      baseInvariantInBlock plan.base b = true ∧
      (∀ i ∈ b.body.toList, instSafeInLoop plan.base plan.rows i = true) ∧
      (∀ e ∈ b.term.edges, e.target ∈ plan.bodyBlocks ∨
        (e.target = plan.exitTarget ∧ e.args = plan.exitArgs))
  directMode : plan.guarded = false → plan.entryBody = plan.header
  guardedMode : plan.guarded = true →
    hdrBlk.body.isEmpty = true ∧
    distinctList hdrBlk.params = true ∧
    plan.exitArgs = [] ∧
    plan.header < plan.entryBody ∧
    (∃ p pargs c t e,
      hdrBlk.term = .jcc p pargs [] c t e ∧
      (X86.desc p).stack = .none ∧ xargsNoMem pargs = true ∧
      ((t = { target := plan.exitTarget, args := [] } ∧ e = { target := plan.entryBody, args := [] }) ∨
       (e = { target := plan.exitTarget, args := [] } ∧ t = { target := plan.entryBody, args := [] }))) ∧
    (∀ l < f.blocks.size, l ∉ plan.bodyBlocks →
      ∀ b, f.blocks[l]? = some b → ∀ x ∈ hdrBlk.params, x ∉ blockAllUses b)
  entryLoads : ∀ r ∈ plan.rows, bodyLoadsRow plan.base r.disp entryBlk.body = true
  entryStores : ∀ r ∈ plan.rows, r.modified = true → bodyStoresRow plan.base r.disp entryBlk.body = true

private theorem validPlan_of_validate {f : Func VReg} {plan : LoopPlan}
    (h : validateLoopXmm f plan = true) : Nonempty (ValidPlan f plan) := by
  unfold validateLoopXmm at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne,
    Bool.not_eq_true', not_contains_iff, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, _⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, hmatch⟩ := h
  cases hp : f.blocks[plan.entryPred]? with
  | none => rw [hp] at hmatch; simp at hmatch
  | some predBlk =>
  cases hh : f.blocks[plan.header]? with
  | none => rw [hp, hh] at hmatch; simp at hmatch
  | some hdrBlk =>
  cases he : f.blocks[plan.entryBody]? with
  | none => rw [hp, hh, he] at hmatch; simp at hmatch
  | some entryBlk =>
  rw [hp, hh, he] at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
  obtain ⟨⟨⟨⟨⟨hpt, har⟩, hext⟩, hloop⟩, hmode⟩, hmem⟩ := hmatch
  exact Nonempty.intro ({
    rowsNonEmpty := h1
    rowsLe14 := h2
    noXmm15 := fun r hr => h3 r.reg (List.mem_map_of_mem hr)
    regsDistinct := h4
    rowsDisjoint := h5
    hdrPos := h7
    hdrLtExit := h8
    exitLtSize := h9
    predLtHdr := h10
    bodyDistinct := h11
    hdrInBody := h12
    entryBodyInBody := h13
    zeroNotInBody := h14
    predNotInBody := h15
    exitNotInBody := h16
    bodyInRange := fun l hl => h17 l hl
    predBlk := predBlk
    hdrBlk := hdrBlk
    entryBlk := entryBlk
    getPred := hp
    getHdr := hh
    getEntry := he
    predTerm := hpt
    entryArity := har
    extBlocks := fun l hlt hnot => by
      have hl := hext l (List.mem_range.mpr hlt)
      simp only [hnot, ↓reduceIte] at hl
      cases hb : f.blocks[l]? with
      | none => rw [hb] at hl; cases hl
      | some b =>
          rw [hb] at hl
          simp only [Bool.and_eq_true, List.all_eq_true] at hl
          refine ⟨b, rfl, fun e hem => ?_, fun i him => ?_⟩
          · have h1 := hl.1 e hem
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq,
              not_contains_iff] at h1
            rcases h1 with h1 | ⟨⟨h1a, h1b⟩, h1c⟩
            · exact .inl h1
            · exact .inr ⟨h1a, h1b, h1c⟩
          · have h2 := hl.2 i him
            cases i with
            | vec vi =>
                simp only [List.all_eq_true, Bool.not_eq_true', not_contains_iff] at h2
                exact h2
            | _ => trivial
    loopBlocks := fun l hl => by
      have hbl := hloop l hl
      cases hb : f.blocks[l]? with
      | none => rw [hb] at hbl; cases hbl
      | some b =>
          rw [hb] at hbl
          simp only [Bool.and_eq_true, List.all_eq_true] at hbl
          obtain ⟨⟨⟨ht, hbi⟩, hins⟩, hed⟩ := hbl
          refine ⟨b, rfl, ht, hbi, hins, fun e hem => ?_⟩
          have he' := hed e hem
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at he'
          exact he'
    directMode := fun hg => by
      rw [hg] at hmode; simp only [↓reduceIte, beq_iff_eq] at hmode; exact hmode
    guardedMode := fun hg => by
      simp only [hg, Bool.true_eq_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true] at hmode
      obtain ⟨⟨⟨⟨⟨hbe, hpd⟩, hex0⟩, hlt⟩, hterm⟩, hnou⟩ := hmode
      refine ⟨hbe, hpd, ?_, hlt, ?_, ?_⟩
      · cases h : plan.exitArgs
        · rfl
        · rw [h] at hex0; cases hex0
      · cases ht : hdrBlk.term with
        | jcc p pargs defs c t e =>
            rw [ht] at hterm
            cases defs with
            | cons _ _ => cases hterm
            | nil =>
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hterm
                exact ⟨p, pargs, c, t, e, rfl, hterm.1.1, hterm.1.2, hterm.2⟩
        | _ => rw [ht] at hterm; cases hterm
      · intro l hltl hnot b hb x hx
        have h1 := hnou l (List.mem_range.mpr hltl)
        simp only [hnot, ↓reduceIte, hb, List.all_eq_true,
          Bool.not_eq_true', not_contains_iff] at h1
        exact h1 x hx
    entryLoads := fun r hr => (hmem r hr).1
    entryStores := fun r hr hmod => by
      have h2 := (hmem r hr).2
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h2
      rcases h2 with h0 | h1
      · rw [hmod] at h0; cases h0
      · exact h1
  } : ValidPlan f plan)

/-! ### `mapLabel` and `applyPlan` block-lookup lemmas -/

private theorem mapLabel_false_eq (h e l : Nat) :
    mapLabel h e false l = if l < h then l else if l < e then l + 1 else l + 2 := rfl

private theorem mapLabel_true_eq (h e l : Nat) :
    mapLabel h e true l = if l < h then l else if l < e then l + 3 else l + 4 := rfl

private theorem mapLabel_mono_lt {h e : Nat} {g : Bool} (_hlte : h < e) {a b : Nat} (hab : a < b) :
    mapLabel h e g a < mapLabel h e g b := by
  have hstep : ∀ x, mapLabel h e g x =
      if x < h then x else if x < e then x + preInsertCount g else x + preInsertCount g + 1 :=
    fun _ => rfl
  rw [hstep a, hstep b]
  by_cases ha1 : a < h
  · simp only [eq_true ha1, ↓reduceIte]
    by_cases hb1 : b < h
    · simp only [eq_true hb1, ↓reduceIte]; exact hab
    · simp only [eq_false hb1, ↓reduceIte]
      by_cases hb2 : b < e
      · simp only [eq_true hb2, ↓reduceIte]; exact Nat.lt_of_lt_of_le hab (Nat.le_add_right b _)
      · simp only [eq_false hb2, ↓reduceIte]
        exact Nat.lt_of_lt_of_le hab (Nat.le_trans (Nat.le_add_right b _) (Nat.le_succ _))
  · simp only [eq_false ha1, ↓reduceIte]
    have hb1 : ¬ b < h := by omega
    simp only [eq_false hb1, ↓reduceIte]
    by_cases ha2 : a < e
    · simp only [eq_true ha2, ↓reduceIte]
      by_cases hb2 : b < e
      · simp only [eq_true hb2, ↓reduceIte]; exact Nat.add_lt_add_right hab _
      · simp only [eq_false hb2, ↓reduceIte]; exact Nat.lt_succ_of_lt (Nat.add_lt_add_right hab _)
    · simp only [eq_false ha2, ↓reduceIte]
      have hb2 : ¬ b < e := by omega
      simp only [eq_false hb2, ↓reduceIte]; exact Nat.add_lt_add_right (Nat.add_lt_add_right hab _) 1

private theorem mapLabel_le_iff {h e : Nat} {g : Bool} (hlte : h < e) (a b : Nat) :
    mapLabel h e g a ≤ mapLabel h e g b ↔ a ≤ b := by
  constructor
  · intro hle
    cases Nat.lt_or_ge b a with
    | inl hgt => exact absurd (mapLabel_mono_lt hlte hgt) (Nat.not_lt.mpr hle)
    | inr h => exact h
  · intro hle
    cases Nat.eq_or_lt_of_le hle with
    | inl heq => subst heq; exact Nat.le_refl _
    | inr hlt => exact Nat.le_of_lt (mapLabel_mono_lt hlte hlt)

private theorem mapLabel_lt_iff {h e : Nat} {g : Bool} (hlte : h < e) (a b : Nat) :
    mapLabel h e g a < mapLabel h e g b ↔ a < b := by
  constructor
  · intro hlt
    cases Nat.lt_or_ge a b with
    | inl h => exact h
    | inr hge => exact absurd hlt (Nat.not_lt.mpr ((mapLabel_le_iff hlte b a).mpr hge))
  · exact mapLabel_mono_lt hlte

private theorem rewriteOrigBlock_body_in {plan : LoopPlan} {l : Label} {b : Block VReg}
    (h : l ∈ plan.bodyBlocks) :
    (rewriteOrigBlock plan l b).body = rewriteLoopBody plan.base plan.rows b.body := by
  unfold rewriteOrigBlock; dsimp only; rw [List.contains_iff_mem.mpr h]; rfl

private theorem rewriteOrigBlock_body_out {plan : LoopPlan} {l : Label} {b : Block VReg}
    (h : l ∉ plan.bodyBlocks) :
    (rewriteOrigBlock plan l b).body = b.body := by
  unfold rewriteOrigBlock; dsimp only; rw [not_contains_iff.mpr h]; rfl

private theorem rewriteEdge_out_normal {plan : LoopPlan} {l : Label} {e : Edge VReg}
    (h1 : l ∉ plan.bodyBlocks) (h2 : e.target ≠ plan.header) :
    rewriteEdge plan l e = { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target } := by
  unfold rewriteEdge; dsimp only; rw [not_contains_iff.mpr h1, beq_false_of_ne h2]; simp

private theorem rewriteEdge_in_normal {plan : LoopPlan} {l : Label} {e : Edge VReg}
    (h1 : l ∈ plan.bodyBlocks) (h2 : e.target ≠ plan.exitTarget) :
    rewriteEdge plan l e = { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target } := by
  unfold rewriteEdge; dsimp only; rw [List.contains_iff_mem.mpr h1, beq_false_of_ne h2]; simp

private theorem rewriteEdge_in_exit {plan : LoopPlan} {l : Label} {e : Edge VReg}
    (h1 : l ∈ plan.bodyBlocks) (h2 : e.target = plan.exitTarget) :
    rewriteEdge plan l e = { target := exitSinkLabel plan, args := [] } := by
  unfold rewriteEdge; dsimp only; rw [List.contains_iff_mem.mpr h1, h2]; simp

private theorem rewriteEdge_entry {plan : LoopPlan} {l : Label} {e : Edge VReg}
    (h1 : l ∉ plan.bodyBlocks) (h2 : l = plan.entryPred) (h3 : e.target = plan.header) :
    rewriteEdge plan l e =
      if plan.guarded then { target := entryGuardLabel plan, args := [] }
      else { target := preheaderLabel plan, args := [] } := by
  unfold rewriteEdge; dsimp only; rw [not_contains_iff.mpr h1, h2, h3]; simp

private theorem applyPlan_blocks_toList {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) :
    let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
    let pre := if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan]
               else [mkPreheader plan]
    (applyPlan f plan).blocks.toList =
      orig.take plan.header ++ pre ++
      ((orig.drop plan.header).take (plan.exitTarget - plan.header)) ++
      [mkExitSink plan] ++ orig.drop plan.exitTarget := by
  unfold applyPlan
  cases hg : plan.guarded <;> simp [vp.getHdr]

private theorem applyPlan_get_mapLabel {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {l : Label} {b : Block VReg}
    (hb : f.blocks[l]? = some b) :
    (applyPlan f plan).blocks[mapLabel plan.header plan.exitTarget plan.guarded l]? =
      some (rewriteOrigBlock plan l b) := by
  have hhe : plan.header < plan.exitTarget := vp.hdrLtExit
  have hes : plan.exitTarget < f.blocks.size := vp.exitLtSize
  have hhs : plan.header ≤ f.blocks.size := Nat.le_of_lt (Nat.lt_trans hhe hes)
  have hlt : l < f.blocks.size := by
    cases Nat.lt_or_ge l f.blocks.size with
    | inl h => exact h
    | inr hge => rw [Array.getElem?_eq_none hge] at hb; cases hb
  have hpre_len : (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan]
      else [mkPreheader plan]).length = preInsertCount plan.guarded := by
    cases plan.guarded <;> rfl
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  have horig_len : orig.length = f.blocks.size := by simp [orig]
  have horig_get : orig[l]? = some (rewriteOrigBlock plan l b) := by
    simp only [orig, List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, hb]
    simp
  have htake_len : (orig.take plan.header).length = plan.header := by
    rw [List.length_take, horig_len]; exact Nat.min_eq_left hhs
  have hmid_len : ((orig.drop plan.header).take (plan.exitTarget - plan.header)).length =
      plan.exitTarget - plan.header := by
    rw [List.length_take, List.length_drop, horig_len]
    exact Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt hes) plan.header)
  rw [← Array.getElem?_toList, applyPlan_blocks_toList vp]
  unfold mapLabel
  by_cases h1 : l < plan.header
  · simp only [h1, ↓reduceIte]
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by rw [htake_len]; exact h1), List.getElem?_take_of_lt h1]
    exact horig_get
  · have hge1 : plan.header ≤ l := Nat.le_of_not_lt h1
    by_cases h2 : l < plan.exitTarget
    · simp only [h1, h2, ↓reduceIte]
      have hidx : l + preInsertCount plan.guarded =
          (orig.take plan.header ++ (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan] else [mkPreheader plan])).length +
          (l - plan.header) := by
        rw [List.length_append, htake_len, hpre_len, Nat.add_right_comm, Nat.add_sub_of_le hge1]
      rw [hidx, List.append_assoc _ ((orig.drop plan.header).take _) _,
        List.append_assoc _ _ (orig.drop plan.exitTarget),
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      have hlt_mid : l - plan.header < plan.exitTarget - plan.header :=
        Nat.sub_lt_sub_right hge1 h2
      rw [List.getElem?_append_left (by rw [List.length_append, hmid_len]; exact Nat.lt_add_right _ hlt_mid),
        List.getElem?_append_left (by rw [hmid_len]; exact hlt_mid),
        List.getElem?_take_of_lt hlt_mid, List.getElem?_drop, Nat.add_sub_of_le hge1]
      exact horig_get
    · have hge2 : plan.exitTarget ≤ l := Nat.le_of_not_lt h2
      simp only [h1, h2, ↓reduceIte]
      have hpref_len :
          (orig.take plan.header ++
            (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan] else [mkPreheader plan]) ++
            (orig.drop plan.header).take (plan.exitTarget - plan.header) ++ [mkExitSink plan]).length =
          plan.exitTarget + preInsertCount plan.guarded + 1 := by
        simp only [List.length_append, htake_len, hpre_len, hmid_len, List.length_singleton]
        rw [Nat.add_right_comm plan.header (preInsertCount plan.guarded) (plan.exitTarget - plan.header),
          Nat.add_sub_of_le (Nat.le_of_lt hhe)]
      have hidx : l + preInsertCount plan.guarded + 1 =
          (orig.take plan.header ++
            (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan] else [mkPreheader plan]) ++
            (orig.drop plan.header).take (plan.exitTarget - plan.header) ++ [mkExitSink plan]).length +
          (l - plan.exitTarget) := by
        rw [hpref_len, Nat.add_right_comm (plan.exitTarget + preInsertCount plan.guarded) 1 (l - plan.exitTarget),
          Nat.add_right_comm plan.exitTarget (preInsertCount plan.guarded) (l - plan.exitTarget),
          Nat.add_sub_of_le hge2]
      rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _)]
      simp only [Nat.add_sub_cancel_left]
      rw [List.getElem?_drop, Nat.add_sub_of_le hge2]
      exact horig_get

private theorem applyPlan_get_preheader {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) :
    (applyPlan f plan).blocks[preheaderLabel plan]? = some (mkPreheader plan) := by
  have hhs : plan.header ≤ f.blocks.size := Nat.le_of_lt (Nat.lt_trans vp.hdrLtExit vp.exitLtSize)
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  have horig_len : orig.length = f.blocks.size := by simp [orig]
  have htake_len : (orig.take plan.header).length = plan.header := by
    rw [List.length_take, horig_len]; exact Nat.min_eq_left hhs
  rw [← Array.getElem?_toList, applyPlan_blocks_toList vp]
  unfold preheaderLabel
  cases hg : plan.guarded <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [htake_len]; exact Nat.le_refl _), htake_len, Nat.sub_self]; rfl
  · rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [htake_len]; exact Nat.le_add_right _ _), htake_len,
      Nat.add_sub_cancel_left]; rfl

private theorem applyPlan_get_entryGuard {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) (hg : plan.guarded = true) :
    (applyPlan f plan).blocks[entryGuardLabel plan]? = some (mkEntryGuard vp.hdrBlk plan) := by
  have hhs : plan.header ≤ f.blocks.size := Nat.le_of_lt (Nat.lt_trans vp.hdrLtExit vp.exitLtSize)
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  have horig_len : orig.length = f.blocks.size := by simp [orig]
  have htake_len : (orig.take plan.header).length = plan.header := by
    rw [List.length_take, horig_len]; exact Nat.min_eq_left hhs
  rw [← Array.getElem?_toList, applyPlan_blocks_toList vp]
  simp only [hg, ↓reduceIte, entryGuardLabel]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [htake_len]; exact Nat.le_refl _), htake_len, Nat.sub_self]; rfl

private theorem applyPlan_get_exitBypass {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) (hg : plan.guarded = true) :
    (applyPlan f plan).blocks[exitBypassLabel plan]? = some (mkExitBypass plan) := by
  have hhs : plan.header ≤ f.blocks.size := Nat.le_of_lt (Nat.lt_trans vp.hdrLtExit vp.exitLtSize)
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  have horig_len : orig.length = f.blocks.size := by simp [orig]
  have htake_len : (orig.take plan.header).length = plan.header := by
    rw [List.length_take, horig_len]; exact Nat.min_eq_left hhs
  rw [← Array.getElem?_toList, applyPlan_blocks_toList vp]
  simp only [hg, ↓reduceIte, exitBypassLabel]
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by rw [htake_len]; exact Nat.le_add_right _ _), htake_len,
    Nat.add_sub_cancel_left]; rfl

private theorem applyPlan_get_exitSink {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) :
    (applyPlan f plan).blocks[exitSinkLabel plan]? = some (mkExitSink plan) := by
  have hhe : plan.header < plan.exitTarget := vp.hdrLtExit
  have hes : plan.exitTarget < f.blocks.size := vp.exitLtSize
  have hhs : plan.header ≤ f.blocks.size := Nat.le_of_lt (Nat.lt_trans hhe hes)
  let orig := f.blocks.toList.zipIdx.map fun (b, l) => rewriteOrigBlock plan l b
  have horig_len : orig.length = f.blocks.size := by simp [orig]
  have htake_len : (orig.take plan.header).length = plan.header := by
    rw [List.length_take, horig_len]; exact Nat.min_eq_left hhs
  have hpre_len : (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan]
      else [mkPreheader plan]).length = preInsertCount plan.guarded := by
    cases plan.guarded <;> rfl
  have hmid_len : ((orig.drop plan.header).take (plan.exitTarget - plan.header)).length =
      plan.exitTarget - plan.header := by
    rw [List.length_take, List.length_drop, horig_len]
    exact Nat.min_eq_left (Nat.sub_le_sub_right (Nat.le_of_lt hes) plan.header)
  have hpref_len :
      (orig.take plan.header ++
        (if plan.guarded then [mkEntryGuard vp.hdrBlk plan, mkExitBypass plan, mkPreheader plan] else [mkPreheader plan]) ++
        (orig.drop plan.header).take (plan.exitTarget - plan.header)).length =
      exitSinkLabel plan := by
    simp only [List.length_append, htake_len, hpre_len, hmid_len, exitSinkLabel]
    rw [Nat.add_right_comm plan.header (preInsertCount plan.guarded) (plan.exitTarget - plan.header),
      Nat.add_sub_of_le (Nat.le_of_lt hhe)]
  rw [← Array.getElem?_toList, applyPlan_blocks_toList vp]
  rw [List.append_assoc _ [mkExitSink plan] _,
    List.getElem?_append_right (by rw [hpref_len]; exact Nat.le_refl _), hpref_len, Nat.sub_self]; rfl

/-- Position map inside a rewritten loop block. -/
private def loopPosOff (base : Base VReg) (rows : List PromotedRow)
    (body : Array (Inst VReg)) (pos : Nat) : Nat :=
  ((body.toList.take pos).flatMap (rewriteLoopInst base rows)).length

private theorem loopPosOff_zero (base : Base VReg) (rows : List PromotedRow)
    (body : Array (Inst VReg)) : loopPosOff base rows body 0 = 0 := rfl

private theorem loopPosOff_size (base : Base VReg) (rows : List PromotedRow)
    (body : Array (Inst VReg)) :
    loopPosOff base rows body body.size = (rewriteLoopBody base rows body).size := by
  unfold loopPosOff rewriteLoopBody
  rw [List.take_of_length_le (by simp)]
  simp

private theorem loopPosOff_succ (base : Base VReg) (rows : List PromotedRow)
    (body : Array (Inst VReg)) {pos : Nat} (hlt : pos < body.size) :
    loopPosOff base rows body (pos + 1) =
      loopPosOff base rows body pos + (rewriteLoopInst base rows (body[pos]'hlt)).length := by
  unfold loopPosOff
  have htake : body.toList.take (pos + 1) = body.toList.take pos ++ [body[pos]'hlt] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hlt)]
    simp
  rw [htake, List.flatMap_append, List.length_append, List.flatMap_singleton]

private theorem rewriteLoopBody_get {base : Base VReg} {rows : List PromotedRow}
    {body : Array (Inst VReg)} {pos : Nat} (hlt : pos < body.size) {i' : Inst VReg}
    (hrew : rewriteLoopInst base rows (body[pos]'hlt) = [i']) :
    ∃ hlt' : loopPosOff base rows body pos < (rewriteLoopBody base rows body).size,
      (rewriteLoopBody base rows body)[loopPosOff base rows body pos]'hlt' = i' := by
  have hsplit : body.toList = body.toList.take pos ++ [body[pos]'hlt] ++ body.toList.drop (pos + 1) := by
    have h1 := (List.take_append_drop pos body.toList).symm
    have h2 : body.toList.drop pos = (body[pos]'hlt) :: body.toList.drop (pos + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    rw [h2] at h1; simpa [List.append_assoc] using h1
  have hflat : (rewriteLoopBody base rows body).toList =
      (body.toList.take pos).flatMap (rewriteLoopInst base rows) ++ [i'] ++
      (body.toList.drop (pos + 1)).flatMap (rewriteLoopInst base rows) := by
    calc (rewriteLoopBody base rows body).toList
        = body.toList.flatMap (rewriteLoopInst base rows) := rfl
      _ = (body.toList.take pos ++ [body[pos]'hlt] ++ body.toList.drop (pos + 1)).flatMap
            (rewriteLoopInst base rows) := congrArg (List.flatMap (rewriteLoopInst base rows)) hsplit
      _ = (body.toList.take pos).flatMap (rewriteLoopInst base rows) ++ [i'] ++
            (body.toList.drop (pos + 1)).flatMap (rewriteLoopInst base rows) := by
          rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton, hrew]
  have hlt' : loopPosOff base rows body pos < (rewriteLoopBody base rows body).size := by
    have := congrArg List.length hflat
    simp only [Array.length_toList, List.length_append, List.length_singleton] at this
    unfold loopPosOff; omega
  refine ⟨hlt', ?_⟩
  have hget : (rewriteLoopBody base rows body).toList[loopPosOff base rows body pos]? = some i' := by
    rw [hflat]; unfold loopPosOff; simp
  rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt'] at hget
  exact Option.some.inj hget

/-! ## 4. Non-Speculation (`entryBody_mem_ok`) -/

private theorem execBound_get_of_not_def {v : VReg}
    {parts : List (X86.Op × List (Bound VReg))} {ρ ρ' : Env} {mem mem' : Memory}
    {ctx : Word} {fl : X86.ByteEval.Flags}
    (hnd : ∀ q ∈ parts, ∀ b ∈ q.2, v ∉ b.defs)
    (heb : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ρ'[v]? = ρ[v]? := by
  have hrb : ∀ (rs : List (VReg × X86.GPR)) (core : X86.Core) (e : Env),
      (∀ d ∈ rs, d.1 ≠ v) → (readBack core e rs)[v]? = e[v]? := by
    intro rs core
    induction rs with
    | nil => intro e _; rfl
    | cons d ds ih =>
        intro e hall
        change (readBack core (e.insert d.1 (core.readReg d.2)) ds)[v]? = e[v]?
        rw [ih (e.insert d.1 (core.readReg d.2)) (fun m hm => hall m (.tail _ hm))]
        simp [Std.HashMap.getElem?_insert, hall d (.head _)]
  obtain ⟨margs, pl, _, _, hp, _, _, _, rfl, _⟩ := execBound_unfold.mp heb
  apply hrb
  intro d hd
  have hd' : d ∈ pl.reads := List.mem_reverse.mp hd
  rcases (placePart_foldlM_loads_reads parts [] _ margs pl hp).2 d hd' with h0 | ⟨q, hq, b, hbm, hdx⟩
  · simp at h0
  · exact fun heq => hnd q hq b hbm (heq ▸ hdx)

private theorem base_preserved_by_inst {base : Base VReg} {i : Inst VReg}
    {ρ ρ' : Env} {xs xs' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    (hbi : match base with | .ctx => true | .r v => !i.defs.contains v)
    {ext : ExternSpec.ExternEnv} (h : i.execXmm ρ xs mem ctx ext = some (ρ', xs', mem')) :
    evalBase ρ' ctx base = evalBase ρ ctx base := by
  cases base with
  | ctx => rfl
  | r v =>
      simp only [Bool.not_eq_true', not_contains_iff] at hbi
      simp only [evalBase]
      cases i with
      | call _ _ _ => simp [Inst.execXmm] at h
      | externCall k args rets =>
          simp only [Inst.defs] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, _, _, _, ⟨retVals, _⟩, _, ρ1, hbp, rfl, _, _⟩ := h
          have hnot : ∀ ps vs (r r' : Env), v ∉ ps → Lir.bindParams r ps vs = some r' → r'[v]? = r[v]? := by
            intro ps; induction ps with
            | nil =>
                intro vs r r' _ hb
                cases vs with
                | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; rfl
                | cons _ _ => simp [Lir.bindParams] at hb
            | cons p ps ih =>
                intro vs r r' hnv hb
                cases vs with
                | nil => simp [Lir.bindParams] at hb
                | cons w ws =>
                    simp only [List.mem_cons, not_or] at hnv
                    rw [ih ws (r.insert p w) r' hnv.2 hb, Std.HashMap.getElem?_insert]
                    simp [beq_false_of_ne (Ne.symm hnv.1)]
          exact hnot rets retVals ρ ρ1 hbi hbp
      | vec16 _ _ _ _ =>
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, _, _, _, _, _, _, rfl, _, _⟩ := h; rfl
      | move dst src =>
          simp only [Inst.defs, List.mem_singleton] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl, _, _⟩ := h
          simp [Std.HashMap.getElem?_insert, Ne.symm hbi]
      | zero x =>
          simp only [Inst.defs, List.mem_singleton] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨⟨_, _⟩, _, rfl, _, _⟩ := h
          simp [Std.HashMap.getElem?_insert, Ne.symm hbi]
      | op o defs args =>
          simp only [Inst.defs] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨bs, hbs, ⟨_, _, _⟩, heb, rfl, _, _⟩ := h
          exact execBound_get_of_not_def (fun q hq b hbm hxv => by
            simp only [List.mem_singleton] at hq; subst hq
            exact hbi (bindRow_defs_subset hbs b hbm v hxv)) heb
      | fused p pargs c defs cargs =>
          simp only [Inst.defs] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨pb, hpb, cb, hcb, ⟨_, _, _⟩, heb, rfl, _, _⟩ := h
          exact execBound_get_of_not_def (fun q hq b hbm hxv => by
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact nomatch (bindRow_defs_subset hpb b hbm v hxv)
            · simp only [List.mem_singleton] at hq'; subst hq'
              exact hbi (bindRow_defs_subset hcb b hbm v hxv)) heb
      | chain parts =>
          simp only [Inst.defs] at hbi
          simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨bss, hbss, ⟨_, _, _⟩, heb, rfl, _, _⟩ := h
          have hchain : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg)))
              (bsl : List (X86.Op × List (Bound VReg))),
              bindParts ps = some bsl →
              (∀ p ∈ ps, v ∉ p.2.1) →
              ∀ q ∈ bsl, ∀ b ∈ q.2, v ∉ b.defs := by
            intro ps
            induction ps with
            | nil =>
                intro bsl hb _; simp only [bindParts, List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
                subst hb; exact fun _ hm => nomatch hm
            | cons pt pts ih =>
                intro bsl hb hnd
                simp only [bindParts, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
                  Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at hb
                obtain ⟨q, ⟨bs1, hbr, rfl⟩, qs, hqs, rfl⟩ := hb
                intro r hr b hbm hxv
                rcases List.mem_cons.mp hr with rfl | hr'
                · exact hnd pt (.head _) (bindRow_defs_subset hbr b hbm v hxv)
                · exact ih qs hqs (fun p hp => hnd p (.tail _ hp)) r hr' b hbm hxv
          exact execBound_get_of_not_def (hchain parts bss hbss fun p hp hvp =>
            hbi (List.mem_flatMap.mpr ⟨p, hp, hvp⟩)) heb
      | vec vi =>
          cases vi with
          | vmovdToGpr dst _ | vmovqToGpr dst _ | vpmovmskb dst _ =>
              simp only [Inst.defs, VecInst.defs, List.mem_singleton] at hbi
              simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl, _, _⟩ := h
              simp [Std.HashMap.getElem?_insert, Ne.symm hbi]
          | vload128 _ _ =>
              simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨addr, _, h2⟩ := h
              cases hr : mem.read128? addr with
              | error _ => rw [hr] at h2; cases h2
              | ok _ => rw [hr] at h2; simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _, _⟩ := h2; rfl
          | vstore128 _ _ =>
              simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨addr, _, _, _, h2⟩ := h
              cases hw : mem.write128? addr _ with
              | error _ => rw [hw] at h2; cases h2
              | ok _ => rw [hw] at h2; simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, _, _⟩ := h2; rfl
          | vzero _ =>
              simp only [Inst.execXmm, VecInst.exec, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _, _⟩ := h; rfl
          | vmov _ _ | vshift _ _ _ | vpshufd _ _ _ | vmovdFromGpr _ _ | vmovqFromGpr _ _ =>
              simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, rfl, _, _⟩ := h; rfl
          | vbin _ _ _ =>
              simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
                Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, _, _, rfl, _, _⟩ := h; rfl

private theorem entryBody_mem_ok_aux {q : VProgram} {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {rest : List Frame} {ctx : Word} {k : Nat} {res : Lir.Outcome}
    (hne : res ≠ .stuck) :
    ∀ (rem : Nat) (fr : Frame) (mem : Memory) (xmms : X86.Xmms),
      q.funcs[fr.fn]? = some f →
      fr.label = plan.entryBody →
      fr.pos + rem = vp.entryBlk.body.size →
      Sem.Reaches (Xv.step q) { mem, ctx, xmms, stack := fr :: rest } k res →
      ∀ (idx : Nat) (hidx : idx < vp.entryBlk.body.size),
        fr.pos ≤ idx →
        match vp.entryBlk.body[idx]'hidx with
        | .vec (.vload128 _ a) =>
            match a.base, a.index with
            | some b, none =>
                b = plan.base →
                ∃ bv, evalBase fr.env ctx plan.base = some bv ∧
                  Memory.rangeAllowed mem.readable (rowAddr bv a.disp) 16 = true
            | _, _ => True
        | .vec (.vstore128 a _) =>
            match a.base, a.index with
            | some b, none =>
                b = plan.base →
                ∃ bv, evalBase fr.env ctx plan.base = some bv ∧
                  Memory.rangeAllowed mem.writable (rowAddr bv a.disp) 16 = true
            | _, _ => True
        | _ => True
  | 0, fr, _, _, _, _, hrem, _, idx, hidx, hle => by omega
  | rem + 1, fr, mem, xmms, hfn, hlab, hrem, hreach, idx, hidx, hle => by
      have hposlt : fr.pos < vp.entryBlk.body.size := by omega
      have hblk_get : f.blocks[fr.label]? = some vp.entryBlk := by rw [hlab]; exact vp.getEntry
      obtain ⟨b', hb', _, hbi, hsafe, _⟩ := vp.loopBlocks plan.entryBody vp.entryBodyInBody
      have hbeq : b' = vp.entryBlk := Option.some.inj (hb'.symm.trans vp.getEntry)
      subst hbeq
      have hisafe : instSafeInLoop plan.base plan.rows (vp.entryBlk.body[fr.pos]'hposlt) = true :=
        hsafe _ (Array.mem_toList_iff.mpr (Array.getElem_mem hposlt))
      have hnc : ∀ g vs rs, vp.entryBlk.body[fr.pos]'hposlt ≠ .call g vs rs := by
        intro g vs rs heq; rw [heq] at hisafe; simp [instSafeInLoop] at hisafe
      have hnv16 : ∀ op d s1 s2, vp.entryBlk.body[fr.pos]'hposlt ≠ .vec16 op d s1 s2 := by
        intro op d s1 s2 heq; rw [heq] at hisafe; simp [instSafeInLoop] at hisafe
      have hstep_eq : Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
          match (vp.entryBlk.body[fr.pos]'hposlt).execXmm fr.env xmms mem ctx with
          | some (ρ, xmms', mem') =>
              .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env := ρ } :: rest } false
          | none => .stuck := by
        unfold Xv.step; simp only [hfn, hblk_get, hposlt, ↓reduceDIte]
        cases hi : vp.entryBlk.body[fr.pos]'hposlt with
        | call g vs rs => exact absurd hi (hnc g vs rs)
        | externCall _ _ _ => rw [hi] at hisafe; simp [instSafeInLoop] at hisafe
        | _ => rfl
      cases hex : (vp.entryBlk.body[fr.pos]'hposlt).execXmm fr.env xmms mem ctx with
      | none =>
          rw [hex] at hstep_eq
          have hfin : Sem.Final (Xv.step q { mem, ctx, xmms, stack := fr :: rest }) .stuck := by
            rw [hstep_eq]; exact .stuck
          exact absurd (Sem.Reaches.inv_final hfin hreach) hne
      | some triple =>
          obtain ⟨ρ', xmms', mem'⟩ := triple
          rw [hex] at hstep_eq
          by_cases heq_idx : idx = fr.pos
          · subst heq_idx
            cases hi : vp.entryBlk.body[fr.pos]'hposlt with
            | vec vi =>
                rw [hi] at hex
                cases vi with
                | vload128 d a =>
                    dsimp only
                    cases hab : a.base with
                    | none => trivial
                    | some b =>
                        cases hai : a.index with
                        | some _ => trivial
                        | none =>
                            dsimp only
                            intro hbe; subst hbe
                            simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind,
                              Option.bind_eq_some_iff] at hex
                            obtain ⟨addr, hev, h2⟩ := hex
                            rw [evalAmode_noIndex fr.env ctx a plan.base hab hai] at hev
                            cases heb : evalBase fr.env ctx plan.base with
                            | none => simp [heb] at hev
                            | some bv =>
                                simp only [heb, Option.map_some, Option.some.injEq] at hev; subst hev
                                cases hallow : Memory.rangeAllowed mem.readable (rowAddr bv a.disp) 16 with
                                | false => simp [Memory.read128?, hallow] at h2
                                | true => exact ⟨bv, rfl, hallow⟩
                | vstore128 a s =>
                    dsimp only
                    cases hab : a.base with
                    | none => trivial
                    | some b =>
                        cases hai : a.index with
                        | some _ => trivial
                        | none =>
                            dsimp only
                            intro hbe; subst hbe
                            simp only [Inst.execXmm, VecInst.exec, Option.bind_eq_bind,
                              Option.bind_eq_some_iff] at hex
                            obtain ⟨addr, hev, v, _, h2⟩ := hex
                            rw [evalAmode_noIndex fr.env ctx a plan.base hab hai] at hev
                            cases heb : evalBase fr.env ctx plan.base with
                            | none => simp [heb] at hev
                            | some bv =>
                                simp only [heb, Option.map_some, Option.some.injEq] at hev; subst hev
                                cases hallow : Memory.rangeAllowed mem.writable (rowAddr bv a.disp) 16 with
                                | false => simp [Memory.write128?, hallow] at h2
                                | true => exact ⟨bv, rfl, hallow⟩
                | _ => trivial
            | _ => trivial
          · have hreach' := Sem.Reaches.inv_free hstep_eq hreach
            have hbi_i : match plan.base with | .ctx => true | .r v => !(vp.entryBlk.body[fr.pos]'hposlt).defs.contains v := by
              cases hb0 : plan.base with
              | ctx => rfl
              | r v =>
                  rw [hb0] at hbi
                  simp only [baseInvariantInBlock, Bool.and_eq_true, List.all_eq_true] at hbi
                  exact hbi.1.2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hposlt))
            have hbase_eq := base_preserved_by_inst hbi_i hex
            obtain ⟨hperm_r, hperm_w, _⟩ := inst_execXmm_perms_noVec16 hnv16 hex
            have hrec := entryBody_mem_ok_aux vp hne rem { fr with pos := fr.pos + 1, env := ρ' }
              mem' xmms' hfn hlab (by simp; omega) hreach' idx hidx (by simp; omega)
            rw [hbase_eq, hperm_r, hperm_w] at hrec
            exact hrec

private theorem entryBody_mem_ok {q : VProgram} {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {fr : Frame} {rest : List Frame} {mem : Memory} {xmms : X86.Xmms}
    {ctx : Word} {k : Nat} {res : Lir.Outcome}
    (hfn : q.funcs[fr.fn]? = some f)
    (hlab : fr.label = plan.entryBody)
    (hpos : fr.pos = 0)
    (hreach : Sem.Reaches (Xv.step q) { mem, ctx, xmms, stack := fr :: rest } k res)
    (hne : res ≠ .stuck) :
    ∃ baseVal,
      evalBase fr.env ctx plan.base = some baseVal ∧
      (∀ r ∈ plan.rows, Memory.rangeAllowed mem.readable (rowAddr baseVal r.disp) 16 = true) ∧
      (∀ r ∈ plan.rows, r.modified = true → Memory.rangeAllowed mem.writable (rowAddr baseVal r.disp) 16 = true) := by
  have haux := entryBody_mem_ok_aux vp hne vp.entryBlk.body.size fr mem xmms hfn hlab (by omega) hreach
  have hfirst : ∃ r0, r0 ∈ plan.rows := by
    cases hr : plan.rows with
    | nil => have := vp.rowsNonEmpty; rw [hr] at this; simp at this
    | cons r0 rs => exact ⟨r0, .head _⟩
  obtain ⟨r0, hr0⟩ := hfirst
  have hload0 := vp.entryLoads r0 hr0
  unfold bodyLoadsRow at hload0
  rw [List.any_eq_true] at hload0
  obtain ⟨i0, hi0m, hi0p⟩ := hload0
  obtain ⟨idx0, hidx0, hget0⟩ := List.getElem_of_mem hi0m
  have hidx0' : idx0 < vp.entryBlk.body.size := by simpa using hidx0
  have hget0' : vp.entryBlk.body[idx0]'hidx0' = i0 := hget0
  cases hi0 : i0 with
  | vec vi =>
      rw [hi0] at hi0p hget0'
      cases vi with
      | vload128 d a =>
          simp only [beq_iff_eq] at hi0p
          have ha0 := haux idx0 hidx0' (by omega)
          rw [hget0', hi0p] at ha0
          obtain ⟨baseVal, hbv, _⟩ := ha0 rfl
          refine ⟨baseVal, hbv, fun r hr => ?_, fun r hr hmod => ?_⟩
          · have hl := vp.entryLoads r hr
            unfold bodyLoadsRow at hl; rw [List.any_eq_true] at hl
            obtain ⟨ir, hirm, hirp⟩ := hl
            obtain ⟨idxr, hidxr, hgetr⟩ := List.getElem_of_mem hirm
            have hidxr' : idxr < vp.entryBlk.body.size := by simpa using hidxr
            have hgetr' : vp.entryBlk.body[idxr]'hidxr' = ir := hgetr
            cases hir : ir with
            | vec vir =>
                rw [hir] at hirp hgetr'
                cases vir with
                | vload128 dr ar =>
                    simp only [beq_iff_eq] at hirp
                    have har := haux idxr hidxr' (by omega)
                    rw [hgetr', hirp] at har
                    obtain ⟨bv', hbv', hok⟩ := har rfl
                    rw [hbv] at hbv'; cases hbv'; exact hok
                | _ => cases hirp
            | _ => rw [hir] at hirp; cases hirp
          · have hs := vp.entryStores r hr hmod
            unfold bodyStoresRow at hs; rw [List.any_eq_true] at hs
            obtain ⟨ir, hirm, hirp⟩ := hs
            obtain ⟨idxr, hidxr, hgetr⟩ := List.getElem_of_mem hirm
            have hidxr' : idxr < vp.entryBlk.body.size := by simpa using hidxr
            have hgetr' : vp.entryBlk.body[idxr]'hidxr' = ir := hgetr
            cases hir : ir with
            | vec vir =>
                rw [hir] at hirp hgetr'
                cases vir with
                | vstore128 ar sr =>
                    simp only [beq_iff_eq] at hirp
                    have har := haux idxr hidxr' (by omega)
                    rw [hgetr', hirp] at har
                    obtain ⟨bv', hbv', hok⟩ := har rfl
                    rw [hbv] at hbv'; cases hbv'; exact hok
                | _ => cases hirp
            | _ => rw [hir] at hirp; cases hirp
      | _ => cases hi0p
  | _ => rw [hi0] at hi0p; cases hi0p

/-! ## 5. Preheader Hoisted Loads and Exit Sink Sunk Stores -/

private theorem distinctList_cons_iff {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α} :
    distinctList (x :: xs) = true ↔ x ∉ xs ∧ distinctList xs = true := by
  simp [distinctList]

private theorem rowsPairwiseDisjoint_of_ne :
    ∀ {rows : List PromotedRow},
      rowsPairwiseDisjoint rows = true →
      distinctList (rows.map (·.reg)) = true →
      ∀ {r1 r2 : PromotedRow}, r1 ∈ rows → r2 ∈ rows → r1 ≠ r2 →
        r1.reg ≠ r2.reg ∧ rangesDisjointInt32 r1.disp 16 r2.disp 16 = true
  | [], _, _, _, _, hr1, _, _ => nomatch hr1
  | r :: rs, hdisj, hreg, r1, r2, hr1, hr2, hne => by
      simp only [rowsPairwiseDisjoint, Bool.and_eq_true, List.all_eq_true] at hdisj
      simp only [List.map_cons, distinctList_cons_iff] at hreg
      rcases List.mem_cons.mp hr1 with rfl | hr1' <;> rcases List.mem_cons.mp hr2 with rfl | hr2'
      · exact absurd rfl hne
      · refine ⟨fun heq => hreg.1 (heq ▸ List.mem_map_of_mem hr2'), hdisj.1 r2 hr2'⟩
      · refine ⟨fun heq => hreg.1 (heq.symm ▸ List.mem_map_of_mem hr1'), ?_⟩
        have h := hdisj.1 r1 hr1'
        unfold rangesDisjointInt32 at h ⊢
        simp only [decide_eq_true_eq] at h ⊢
        omega
      · exact rowsPairwiseDisjoint_of_ne hdisj.2 hreg.2 hr1' hr2' hne

private theorem findPromotedRow?_some {base : Base VReg} {rows : List PromotedRow}
    {a : Amode VReg} {r : PromotedRow}
    (h : findPromotedRow? base rows a = some r) :
    r ∈ rows ∧ a = rowAmode base r.disp := by
  unfold findPromotedRow? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa [beq_iff_eq] using List.find?_some h⟩

private theorem execHoistedLoads_star_aux {q' : VProgram} {f' : Func VReg} {plan : LoopPlan}
    {rest : List Frame} {mem : Memory} {ctx baseVal : Word}
    (hfn : ∀ fr : Frame, fr.fn = fr.fn → True)
    (hf' : ∀ fn : FunId, q'.funcs[fn]? = some f' → f'.blocks[preheaderLabel plan]? = some (mkPreheader plan)) :
    ∀ (pref suff : List PromotedRow) (fr : Frame) (xmms : X86.Xmms),
      q'.funcs[fr.fn]? = some f' →
      fr.label = preheaderLabel plan →
      fr.pos = pref.length →
      plan.rows = pref ++ suff →
      distinctList (suff.map (·.reg)) = true →
      evalBase fr.env ctx plan.base = some baseVal →
      xmms.size = 16 →
      (∀ r ∈ suff, Memory.rangeAllowed mem.readable (rowAddr baseVal r.disp) 16 = true) →
      ∃ xmms',
        Sem.Star (Xv.step q')
          { mem, ctx, xmms, stack := fr :: rest } 0
          { mem, ctx, xmms := xmms', stack := { fr with pos := plan.rows.length } :: rest } ∧
        xmms'.size = 16 ∧
        (∀ x, x ∉ suff.map (·.reg) → xmms'.get x = xmms.get x) ∧
        (∀ r ∈ suff, xmms'.get r.reg = some (mem.read128 (rowAddr baseVal r.disp)))
  | pref, [], fr, xmms, _, _, hpos, hrows, _, _, hsz, _ => by
      have hlen : plan.rows.length = pref.length := by rw [hrows]; simp
      have hfr : { fr with pos := plan.rows.length } = fr := by
        cases fr; simp only at hpos; simp [hlen, hpos]
      rw [hfr]
      exact ⟨xmms, .refl _, hsz, fun _ _ => rfl, fun _ hr => nomatch hr⟩
  | pref, r :: suff, fr, xmms, hqf, hlab, hpos, hrows, hdist, hbv, hsz, hread => by
      have hblk := hf' fr.fn hqf
      have hpre_get : f'.blocks[fr.label]? = some (mkPreheader plan) := by rw [hlab]; exact hblk
      have hlt : fr.pos < (mkPreheader plan).body.size := by
        simp only [mkPreheader, hoistedLoads, List.size_toArray, List.length_map, hrows,
          List.length_append, List.length_cons, hpos]; omega
      have hinst : (mkPreheader plan).body[fr.pos]'hlt =
          Inst.vec (.vload128 r.reg (rowAmode plan.base r.disp)) := by
        have h1 : (mkPreheader plan).body.toList[fr.pos]? =
            some (Inst.vec (.vload128 r.reg (rowAmode plan.base r.disp))) := by
          simp only [mkPreheader, hoistedLoads, List.toList_toArray, hrows, List.map_append,
            List.map_cons, hpos]
          rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1
        exact Option.some.inj h1
      have hr0 := hread r (.head _)
      have hstep : Xv.step q' { mem, ctx, xmms, stack := fr :: rest } =
          .next { mem, ctx, xmms := xmms.set r.reg (some (mem.read128 (rowAddr baseVal r.disp))),
                  stack := { fr with pos := fr.pos + 1 } :: rest } false := by
        unfold Xv.step
        simp only [hqf, hpre_get, hlt, ↓reduceDIte, hinst, Inst.execXmm, VecInst.exec,
          evalAmode_rowAmode, hbv, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          Memory.read128?, hr0, ↓reduceIte, Option.pure_def]
      simp only [List.map_cons, distinctList_cons_iff] at hdist
      have hrows' : plan.rows = (pref ++ [r]) ++ suff := by rw [hrows]; simp
      obtain ⟨xmms', hstar, hsz', hout, hin⟩ :=
        execHoistedLoads_star_aux (rest := rest) (mem := mem) (ctx := ctx) (baseVal := baseVal)
          hfn hf' (pref ++ [r]) suff { fr with pos := fr.pos + 1 }
          (xmms.set r.reg (some (mem.read128 (rowAddr baseVal r.disp))))
          hqf hlab (by simp [hpos]) hrows' hdist.2 hbv (by rw [X86.Xmms.size_set]; exact hsz)
          (fun r' hr' => hread r' (.tail _ hr'))
      refine ⟨xmms', .free hstep hstar, hsz', ?_, ?_⟩
      · intro x hx
        have hne : x ≠ r.reg := fun heq => hx (heq ▸ .head _)
        have hns : x ∉ suff.map (·.reg) := fun hm => hx (.tail _ hm)
        rw [hout x hns, X86.Xmms.get_set xmms hsz r.reg x]; simp [hne]
      · intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hr''
        · rw [hout r'.reg hdist.1, X86.Xmms.get_set xmms hsz r'.reg r'.reg]; simp
        · exact hin r' hr''

private def modRows (rows : List PromotedRow) : List PromotedRow :=
  rows.filter (·.modified)

private theorem sunkStores_toList (plan : LoopPlan) :
    (sunkStores plan).toList =
      (modRows plan.rows).map (fun r => Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg)) := by
  unfold sunkStores modRows
  suffices ∀ rs : List PromotedRow,
      rs.filterMap (fun r => if r.modified then some (Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg)) else none) =
      (rs.filter (·.modified)).map (fun r => Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg)) from this plan.rows
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      cases hm : r.modified <;> simp [hm, ih]

private theorem execSunkStores_star_aux {q' : VProgram} {f' : Func VReg} {plan : LoopPlan}
    {rest : List Frame} {m1 : Memory} {xmms : X86.Xmms} {ctx baseVal : Word}
    (hf' : ∀ fn : FunId, q'.funcs[fn]? = some f' → f'.blocks[exitSinkLabel plan]? = some (mkExitSink plan)) :
    ∀ (pref suff : List PromotedRow) (fr : Frame) (m2 : Memory),
      q'.funcs[fr.fn]? = some f' →
      fr.label = exitSinkLabel plan →
      fr.pos = pref.length →
      modRows plan.rows = pref ++ suff →
      evalBase fr.env ctx plan.base = some baseVal →
      m2.readable = m1.readable →
      m2.writable = m1.writable →
      (∀ p : Word, (∀ r ∈ suff, ∀ i < 16, p ≠ rowAddr baseVal r.disp + UInt64.ofNat i) → m2.bytes p = m1.bytes p) →
      (∀ r ∈ suff, xmms.get r.reg = some (m1.read128 (rowAddr baseVal r.disp)) ∧
        Memory.rangeAllowed m1.writable (rowAddr baseVal r.disp) 16 = true) →
      Sem.Star (Xv.step q')
        { mem := m2, ctx, xmms, stack := fr :: rest } 0
        { mem := m1, ctx, xmms, stack := { fr with pos := (sunkStores plan).size } :: rest }
  | pref, [], fr, m2, _, _, hpos, hmod, _, hr, hw, hbytes, _ => by
      have hm_eq : m2 = m1 := Memory.ext (fun p => hbytes p (fun _ h => nomatch h)) hr hw
      have hlen : (sunkStores plan).size = pref.length := by
        rw [← Array.length_toList, sunkStores_toList, hmod]; simp
      have hfr : { fr with pos := (sunkStores plan).size } = fr := by
        cases fr; simp only at hpos; simp [hlen, hpos]
      subst hm_eq; rw [hfr]
      exact .refl _
  | pref, r :: suff, fr, m2, hqf, hlab, hpos, hmod, hbv, hr, hw, hbytes, hregs => by
      have hblk := hf' fr.fn hqf
      have hsink_get : f'.blocks[fr.label]? = some (mkExitSink plan) := by rw [hlab]; exact hblk
      have hlt : fr.pos < (mkExitSink plan).body.size := by
        change fr.pos < (sunkStores plan).size
        rw [← Array.length_toList, sunkStores_toList, hmod]
        simp only [List.length_map, List.length_append, List.length_cons, hpos]; omega
      have hinst : (mkExitSink plan).body[fr.pos]'hlt =
          Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg) := by
        have h1 : (mkExitSink plan).body.toList[fr.pos]? =
            some (Inst.vec (.vstore128 (rowAmode plan.base r.disp) r.reg)) := by
          change (sunkStores plan).toList[fr.pos]? = _
          rw [sunkStores_toList, hmod]
          simp only [List.map_append, List.map_cons, hpos]
          rw [List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]; rfl
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem hlt] at h1
        exact Option.some.inj h1
      obtain ⟨hx_r, hw_r⟩ := hregs r (.head _)
      have hw_r2 : Memory.rangeAllowed m2.writable (rowAddr baseVal r.disp) 16 = true := by
        rw [hw]; exact hw_r
      let m2' := m2.write128 (rowAddr baseVal r.disp) (m1.read128 (rowAddr baseVal r.disp))
      have hstep : Xv.step q' { mem := m2, ctx, xmms, stack := fr :: rest } =
          .next { mem := m2', ctx, xmms, stack := { fr with pos := fr.pos + 1 } :: rest } false := by
        unfold Xv.step
        simp only [hqf, hsink_get, hlt, ↓reduceDIte, hinst, Inst.execXmm, VecInst.exec,
          evalAmode_rowAmode, hbv, Option.map_some, Option.bind_eq_bind, Option.bind_some,
          hx_r, Memory.write128?, hw_r2, ↓reduceIte, Option.pure_def, m2']
      have hmod' : modRows plan.rows = (pref ++ [r]) ++ suff := by rw [hmod]; simp
      have hbytes' : ∀ p : Word,
          (∀ r' ∈ suff, ∀ i < 16, p ≠ rowAddr baseVal r'.disp + UInt64.ofNat i) →
          m2'.bytes p = m1.bytes p := by
        intro p hout
        by_cases hin : ∃ i < 16, p = rowAddr baseVal r.disp + UInt64.ofNat i
        · obtain ⟨i, hi, rfl⟩ := hin
          exact write128_bytes_of_read128 m1 m2 (rowAddr baseVal r.disp) hi
        · have hne : ∀ i < 16, p ≠ rowAddr baseVal r.disp + UInt64.ofNat i :=
            fun i hi heq => hin ⟨i, hi, heq⟩
          rw [write128_bytes_other m2 _ _ hne]
          exact hbytes p (fun r' hr' i hi => by
            rcases List.mem_cons.mp hr' with rfl | hr''
            · exact hne i hi
            · exact hout r' hr'' i hi)
      have htail := execSunkStores_star_aux (rest := rest) (m1 := m1) (xmms := xmms)
        (ctx := ctx) (baseVal := baseVal) hf' (pref ++ [r]) suff { fr with pos := fr.pos + 1 } m2'
        hqf hlab (by simp [hpos]) hmod' hbv
        ((write128_perms m2 _ _).1.trans hr) ((write128_perms m2 _ _).2.trans hw)
        hbytes' (fun r' hr' => hregs r' (.tail _ hr'))
      exact .free hstep htail

/-! ## 6. Simulation Relation, Main Induction, and Capstone Theorems -/

/-- Canonical validated plan selected by `optFunc`, if any. -/
private def optPlan? (f : Func VReg) : Option LoopPlan :=
  match findPlan? f with
  | some plan => if validateLoopXmm f plan then some plan else none
  | none => none

private theorem optFunc_eq_of_optPlan?_none {f : Func VReg} (h : optPlan? f = none) :
    optFunc f = f := by
  unfold optPlan? at h; unfold optFunc
  cases hf : findPlan? f with
  | none => rfl
  | some plan =>
      cases hv : validateLoopXmm f plan with
      | false => simp [hv]
      | true => simp [hf, hv] at h

private theorem optFunc_eq_of_optPlan?_some {f : Func VReg} {plan : LoopPlan}
    (h : optPlan? f = some plan) :
    validateLoopXmm f plan = true ∧ optFunc f = applyPlan f plan := by
  unfold optPlan? at h; unfold optFunc
  cases hf : findPlan? f with
  | none => simp [hf] at h
  | some p =>
      cases hv : validateLoopXmm f p with
      | false => simp [hf, hv] at h
      | true =>
          simp only [hf, hv, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨hv, by simp [hv]⟩

private theorem optProgram_externs (q : VProgram) : (optProgram q).externs = q.externs := rfl

private theorem optProgram_getFunc (q : VProgram) (fn : FunId) :
    (optProgram q).funcs[fn]? = (q.funcs[fn]?).map optFunc := by
  unfold optProgram
  simp only [← Array.getElem?_toList, List.getElem?_map]

private inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Dead header-parameter list for a promoted function (empty in direct mode). -/
private def deadParamsOf (f : Func VReg) (plan : LoopPlan) : List VReg :=
  if plan.guarded then (f.blocks[plan.header]?.map (·.params)).getD [] else []

private theorem deadParamsOf_valid {f : Func VReg} {plan : LoopPlan} (vp : ValidPlan f plan) :
    deadParamsOf f plan = if plan.guarded then vp.hdrBlk.params else [] := by
  unfold deadParamsOf; rw [vp.getHdr]; rfl

/-- Frame relation for suspended caller frames on the call stack (always outside the loop). -/
private def CallerRel (q : VProgram) (fr1 fr2 : Frame) : Prop :=
  fr2.fn = fr1.fn ∧
  fr2.dsts = fr1.dsts ∧
  fr2.pos = fr1.pos ∧
  match q.funcs[fr1.fn]? with
  | none => fr2.label = fr1.label ∧ fr2.env = fr1.env
  | some f =>
      match optPlan? f with
      | none => fr2.label = fr1.label ∧ fr2.env = fr1.env
      | some plan =>
          fr1.label ∉ plan.bodyBlocks ∧
          fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label ∧
          EnvRel (deadParamsOf f plan) fr1.env fr2.env

/-- Top-frame + memory + XMM relation for one function `f` with plan `plan`. -/
private inductive PromotedTopRel (f : Func VReg) (plan : LoopPlan) (vp : ValidPlan f plan)
    (fr1 fr2 : Frame) (m1 m2 : Memory) (xs1 xs2 : X86.Xmms) (ctx : Word) : Prop
  | outside :
      fr1.label ∉ plan.bodyBlocks →
      fr2.fn = fr1.fn →
      fr2.dsts = fr1.dsts →
      fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label →
      fr2.pos = fr1.pos →
      EnvRel (deadParamsOf f plan) fr1.env fr2.env →
      m2 = m1 →
      (∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x) →
      PromotedTopRel f plan vp fr1 fr2 m1 m2 xs1 xs2 ctx
  | atGuard :
      plan.guarded = true →
      fr1.label = plan.header →
      fr1.pos = 0 →
      fr2.fn = fr1.fn →
      fr2.dsts = fr1.dsts →
      fr2.label = entryGuardLabel plan →
      fr2.pos = 0 →
      (∀ x : VReg, fr2.env[substVReg vp.hdrBlk.params plan.entryArgs x]? = fr1.env[x]?) →
      EnvRel vp.hdrBlk.params fr1.env fr2.env →
      (∃ vals, readAll fr2.env plan.entryArgs = some vals ∧
        ∃ ρ2', Lir.bindParams fr2.env vp.hdrBlk.params vals = some ρ2' ∧
          ∀ x : VReg, ρ2'[x]? = fr1.env[x]?) →
      m2 = m1 →
      (∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x) →
      PromotedTopRel f plan vp fr1 fr2 m1 m2 xs1 xs2 ctx
  | inLoop (baseVal : Word) (blk : Block VReg) :
      fr1.label ∈ plan.bodyBlocks →
      f.blocks[fr1.label]? = some blk →
      fr1.pos ≤ blk.body.size →
      fr2.fn = fr1.fn →
      fr2.dsts = fr1.dsts →
      fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label →
      fr2.pos = loopPosOff plan.base plan.rows blk.body fr1.pos →
      (∀ x : VReg, fr2.env[x]? = fr1.env[x]?) →
      evalBase fr1.env ctx plan.base = some baseVal →
      memEqOutside plan.rows baseVal m1 m2 →
      (∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x) →
      (∀ r ∈ plan.rows, xs2.get r.reg = some (m1.read128 (rowAddr baseVal r.disp))) →
      (∀ r ∈ plan.rows, r.modified = true → Memory.rangeAllowed m1.writable (rowAddr baseVal r.disp) 16 = true) →
      PromotedTopRel f plan vp fr1 fr2 m1 m2 xs1 xs2 ctx

/-- Full program state relation between `q` and `optProgram q`. -/
private def StateRel (q : VProgram) (s1 s2 : State) : Prop :=
  s2.ctx = s1.ctx ∧
  s1.xmms.size = 16 ∧
  s2.xmms.size = 16 ∧
  match s1.stack, s2.stack with
  | [], [] => s2.mem = s1.mem
  | fr1 :: rest1, fr2 :: rest2 =>
      ListRel (CallerRel q) rest1 rest2 ∧
      match q.funcs[fr1.fn]? with
      | none => fr2 = fr1 ∧ s2.mem = s1.mem ∧ s2.xmms = s1.xmms
      | some f =>
          match optPlan? f with
          | none => fr2 = fr1 ∧ s2.mem = s1.mem ∧ s2.xmms = s1.xmms
          | some plan =>
              ∃ vp : ValidPlan f plan,
                PromotedTopRel f plan vp fr1 fr2 s1.mem s2.mem s1.xmms s2.xmms s1.ctx
  | _, _ => False

/-! ### Helper lemmas for `Inst.execXmm` and `execJcc` under `EnvRel` and `xmms` agreement -/

private theorem vecInst_exec_outside {dead : List VReg} {pregs : List X86.XMM}
    {ρ1 ρ2 ρ1' : Env} {xs1 xs2 xs1' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {vi : VecInst VReg}
    (hrel : EnvRel dead ρ1 ρ2)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ pregs → xs2.get x = xs1.get x)
    (huses : ∀ x ∈ vi.uses, x ∉ dead)
    (hrx : ∀ x ∈ vecInstReadXmms vi, x ∉ pregs)
    (h : vi.exec ρ1 xs1 mem ctx = some (ρ1', xs1', mem')) :
    ∃ ρ2' xs2',
      vi.exec ρ2 xs2 mem ctx = some (ρ2', xs2', mem') ∧
      EnvRel dead ρ1' ρ2' ∧
      xs1'.size = 16 ∧ xs2'.size = 16 ∧
      (∀ x, x ∉ pregs → xs2'.get x = xs1'.get x) := by
  cases vi with
  | vload128 d a =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨addr, hev, h2⟩ := h
      cases hr : mem.read128? addr with
      | error _ => rw [hr] at h2; cases h2
      | ok v =>
          rw [hr] at h2; simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          have hev2 : evalAmode ρ2 ctx a = some addr := by
            rw [evalAmode_envRel hrel huses]; exact hev
          refine ⟨ρ2, xs2.set d (some v), ?_, hrel, by rw [X86.Xmms.size_set]; exact hsz1,
            by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
          · simp [VecInst.exec, hev2, hr]
          · rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
            split <;> first | rfl | exact hxm x hx
  | vstore128 a s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨addr, hev, v, hv, h2⟩ := h
      cases hw : mem.write128? addr v with
      | error _ => rw [hw] at h2; cases h2
      | ok m' =>
          rw [hw] at h2; simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          have hev2 : evalAmode ρ2 ctx a = some addr := by
            rw [evalAmode_envRel hrel huses]; exact hev
          have hv2 : xs2.get s = some v := by
            rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
          refine ⟨ρ2, xs2, by simp [VecInst.exec, hev2, hv2, hw], hrel, hsz1, hsz2, hxm⟩
  | vzero d =>
      simp only [VecInst.exec, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨ρ2, xs2.set d (some 0), rfl, hrel, by rw [X86.Xmms.size_set]; exact hsz1,
        by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vmov d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get s = some v := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2, xs2.set d (some v), by simp [VecInst.exec, hv2], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vbin op d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := h
      have hv1' : xs2.get d = some v1 := by rw [hxm d (hrx d (by simp [vecInstReadXmms]))]; exact hv1
      have hv2' : xs2.get s = some v2 := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv2
      refine ⟨ρ2, xs2.set d (some (op.apply v1 v2)), by simp [VecInst.exec, hv1', hv2'], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vshift op d imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get d = some v := by rw [hxm d (hrx d (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2, xs2.set d (some (op.apply v imm)), by simp [VecInst.exec, hv2], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vpshufd d s imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get s = some v := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2, xs2.set d (some (X86.Table.vecShuf32 v (X86.signExtend8 imm))),
        by simp [VecInst.exec, hv2], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vmovdFromGpr d src =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      have hw2 : ρ2[src]? = some w := by rw [hrel src (huses src (by simp [VecInst.uses]))]; exact hw
      refine ⟨ρ2, xs2.set d (some (BitVec.ofNat 128 (w &&& 0xffffffff).toNat)),
        by simp [VecInst.exec, hw2], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vmovqFromGpr d src =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      have hw2 : ρ2[src]? = some w := by rw [hrel src (huses src (by simp [VecInst.uses]))]; exact hw
      refine ⟨ρ2, xs2.set d (some (X86.Vec128.ofWords w 0)),
        by simp [VecInst.exec, hw2], hrel,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
      split <;> first | rfl | exact hxm x hx
  | vmovdToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get s = some v := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2.insert dst _, xs2, by simp [VecInst.exec, hv2], hrel.insert dst _, hsz1, hsz2, hxm⟩
  | vmovqToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get s = some v := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2.insert dst v.lo, xs2, by simp [VecInst.exec, hv2], hrel.insert dst v.lo, hsz1, hsz2, hxm⟩
  | vpmovmskb dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : xs2.get s = some v := by rw [hxm s (hrx s (by simp [vecInstReadXmms]))]; exact hv
      refine ⟨ρ2.insert dst _, xs2, by simp [VecInst.exec, hv2], hrel.insert dst _, hsz1, hsz2, hxm⟩

private theorem inst_execXmm_outside {dead : List VReg} {pregs : List X86.XMM}
    {ρ1 ρ2 ρ1' : Env} {xs1 xs2 xs1' : X86.Xmms} {mem mem' : Memory} {ctx : Word} {i : Inst VReg}
    (hrel : EnvRel dead ρ1 ρ2)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ pregs → xs2.get x = xs1.get x)
    (huses : ∀ x ∈ i.uses, x ∉ dead)
    (hrx : ∀ vi, i = .vec vi → ∀ x ∈ vecInstReadXmms vi, x ∉ pregs)
    {ext : ExternSpec.ExternEnv} (h : i.execXmm ρ1 xs1 mem ctx ext = some (ρ1', xs1', mem')) :
    ∃ ρ2' xs2',
      i.execXmm ρ2 xs2 mem ctx ext = some (ρ2', xs2', mem') ∧
      EnvRel dead ρ1' ρ2' ∧
      xs1'.size = 16 ∧ xs2'.size = 16 ∧
      (∀ x, x ∉ pregs → xs2'.get x = xs1'.get x) := by
  cases i with
  | call _ _ _ => simp [Inst.execXmm] at h
  | externCall k args rets =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨op, hop, _, hguard, argVals, hargs, ⟨retVals, m'⟩, hk, ρ1a, hbp, rfl, rfl, rfl⟩ := h
      have hread : ∀ (xs : List VReg), (∀ x ∈ xs, x ∉ dead) → xs.mapM (fun x => ρ2[x]?) = xs.mapM (fun x => ρ1[x]?) := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons x xs ih =>
            intro hxs
            have hx0 : ρ2[x]? = ρ1[x]? := hrel x (hxs x List.mem_cons_self)
            have htl := ih (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            simp only [List.mapM_cons, hx0, bind] at htl ⊢
            cases ρ1[x]? <;> simp [htl]
      have hbpCon : ∀ ps vs (r1 r2 r1' : Env), EnvRel dead r1 r2 → Lir.bindParams r1 ps vs = some r1' →
          ∃ r2', Lir.bindParams r2 ps vs = some r2' ∧ EnvRel dead r1' r2' := by
        intro ps; induction ps with
        | nil =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp only [Lir.bindParams, Option.some.injEq] at hb; subst hb; exact ⟨r2, rfl, hr⟩
            | cons _ _ => simp [Lir.bindParams] at hb
        | cons p ps ih =>
            intro vs r1 r2 r1' hr hb
            cases vs with
            | nil => simp [Lir.bindParams] at hb
            | cons v vs => exact ih vs (r1.insert p v) (r2.insert p v) r1' (hr.insert p v) hb
      have hrEq := hread args (fun x hx => huses x (by simpa [Inst.uses] using hx))
      obtain ⟨ρ2', hbp2, hrel'⟩ := hbpCon rets retVals ρ1 ρ2 ρ1a hrel hbp
      exact ⟨ρ2', X86.Xmms.empty, by simp only [Inst.execXmm, Option.bind_eq_bind, hop, hguard, Option.bind_some, hrEq, hargs, hk, hbp2, Option.pure_def],
        hrel', X86.Xmms.size_empty, X86.Xmms.size_empty, fun _ _ => rfl⟩
  | vec vi => exact vecInst_exec_outside hrel hsz1 hsz2 hxm huses (hrx vi rfl) h
  | move dst src =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : ρ2[src]? = some v := by rw [hrel src (huses src (by simp [Inst.uses]))]; exact hv
      exact ⟨ρ2.insert dst v, xs2, by simp [Inst.execXmm, hv2], hrel.insert dst v, hsz1, hsz2, hxm⟩
  | zero x =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core, fl⟩, hr, rfl, rfl, rfl⟩ := h
      exact ⟨ρ2.insert x (core.readReg .rax), xs2, by simp [Inst.execXmm, hr],
        hrel.insert x _, hsz1, hsz2, hxm⟩
  | op o defs args =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hu : ∀ q ∈ [(o, bs)], ∀ b ∈ q.2, ∀ x ∈ b.uses, x ∉ dead := fun q hq b hbm x hx => by
        simp only [List.mem_singleton] at hq; subst hq
        exact huses x (bindRow_uses_subset hbs b hbm x hx)
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel hrel hu heb
      exact ⟨ρ2', xs2, by simp [Inst.execXmm, hbs, heb2], hrel', hsz1, hsz2, hxm⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨pb, hpb, cb, hcb, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hu : ∀ q ∈ [(p, pb), (c, cb)], ∀ b ∈ q.2, ∀ x ∈ b.uses, x ∉ dead := fun q hq b hbm x hx => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact huses x (List.mem_append.mpr (.inl (bindRow_uses_subset hpb b hbm x hx)))
        · simp only [List.mem_singleton] at hq'; subst hq'
          exact huses x (List.mem_append.mpr (.inr (bindRow_uses_subset hcb b hbm x hx)))
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel hrel hu heb
      exact ⟨ρ2', xs2, by simp [Inst.execXmm, hpb, hcb, heb2], hrel', hsz1, hsz2, hxm⟩
  | chain parts =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hcu : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg)))
          (bsl : List (X86.Op × List (Bound VReg))),
          bindParts ps = some bsl →
          (∀ pt ∈ ps, ∀ x ∈ xargsRegs pt.2.2, x ∉ dead) →
          ∀ q ∈ bsl, ∀ b ∈ q.2, ∀ x ∈ b.uses, x ∉ dead := by
        intro ps
        induction ps with
        | nil =>
            intro bsl hb _; simp only [bindParts, List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
            subst hb; exact fun _ hm => nomatch hm
        | cons pt pts ih =>
            intro bsl hb hall
            simp only [bindParts, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at hb
            obtain ⟨q, ⟨bs1, hbr, rfl⟩, qs, hqs, rfl⟩ := hb
            intro r hr b hbm x hx
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hall pt (.head _) x (bindRow_uses_subset hbr b hbm x hx)
            · exact ih qs hqs (fun p hp => hall p (.tail _ hp)) r hr' b hbm x hx
      have hu := hcu parts bss hbss (fun pt hpt x hx =>
        huses x (List.mem_flatMap.mpr ⟨pt, hpt, hx⟩))
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel hrel hu heb
      exact ⟨ρ2', xs2, by simp [Inst.execXmm, hbss, heb2], hrel', hsz1, hsz2, hxm⟩
  | vec16 vop dst s1 s2 =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d, hd, a1, ha1, a2, ha2, m', hm', rfl, rfl, rfl⟩ := h
      have hd2 : evalAmode ρ2 ctx dst = some d := by
        rw [evalAmode_envRel hrel (fun x hx => huses x (by simp [Inst.uses, hx]))]; exact hd
      have ha1_2 : s1.mapM (evalAmode ρ2 ctx) = some a1 := by
        cases s1 with
        | none => exact ha1
        | some s =>
            simp only [Option.mapM_some] at ha1 ⊢
            rw [evalAmode_envRel hrel (fun x hx => huses x (by simp [Inst.uses, hx]))]; exact ha1
      have ha2_2 : s2.mapM (evalAmode ρ2 ctx) = some a2 := by
        cases s2 with
        | none => exact ha2
        | some s =>
            simp only [Option.mapM_some] at ha2 ⊢
            rw [evalAmode_envRel hrel (fun x hx => huses x (by simp [Inst.uses, hx]))]; exact ha2
      refine ⟨ρ2, (xs2.clear .xmm0).clear .xmm1, by simp [Inst.execXmm, hd2, ha1_2, ha2_2, hm'],
        hrel, by rw [X86.Xmms.size_clear, X86.Xmms.size_clear]; exact hsz1,
        by rw [X86.Xmms.size_clear, X86.Xmms.size_clear]; exact hsz2, fun x hx => ?_⟩
      rw [X86.Xmms.get_clear (xs2.clear .xmm0) (by rw [X86.Xmms.size_clear]; exact hsz2),
        X86.Xmms.get_clear (xs1.clear .xmm0) (by rw [X86.Xmms.size_clear]; exact hsz1),
        X86.Xmms.get_clear xs2 hsz2, X86.Xmms.get_clear xs1 hsz1]
      split <;> first | rfl | (split <;> first | rfl | exact hxm x hx)

private theorem execJcc_envRel {dead : List VReg}
    {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg} {c : X86.Condition}
    {ρ1 ρ2 ρ1' : Env} {mem mem' : Memory} {ctx : Word} {taken : Bool}
    (hrel : EnvRel dead ρ1 ρ2)
    (huses : ∀ x ∈ xargsRegs pargs, x ∉ dead)
    (h : execJcc p pargs defs c ρ1 mem ctx = some (ρ1', mem', taken)) :
    ∃ ρ2', execJcc p pargs defs c ρ2 mem ctx = some (ρ2', mem', taken) ∧ EnvRel dead ρ1' ρ2' := by
  unfold execJcc at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, tk, htk, rfl, rfl, rfl⟩ := h
  have hu : ∀ q ∈ [(p, bs)], ∀ b ∈ q.2, ∀ x ∈ b.uses, x ∉ dead := fun q hq b hbm x hx => by
    simp only [List.mem_singleton] at hq; subst hq
    exact huses x (bindRow_uses_subset hbs b hbm x hx)
  obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel hrel hu heb
  exact ⟨ρ2', ⟨bs, hbs, ⟨ρ2', mema, fl⟩, heb2, tk, htk, rfl, rfl, rfl⟩, hrel'⟩

private theorem execJcc_mem_indep {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg}
    {c : X86.Condition} {ρ1 ρ2 ρ1' : Env} {m1 m1' m2 : Memory} {ctx : Word} {taken : Bool}
    (henv : ∀ x : VReg, ρ2[x]? = ρ1[x]?)
    (hstack : (X86.desc p).stack = .none)
    (hnm : xargsNoMem pargs = true)
    (h : execJcc p pargs defs c ρ1 m1 ctx = some (ρ1', m1', taken)) :
    m1' = m1 ∧
    ∃ ρ2', execJcc p pargs defs c ρ2 m2 ctx = some (ρ2', m2, taken) ∧
      (∀ x : VReg, ρ2'[x]? = ρ1'[x]?) := by
  unfold execJcc at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, tk, htk, rfl, rfl, rfl⟩ := h
  have hbnm := bindRow_noMem hnm hbs
  obtain ⟨hm_eq, heb_m2⟩ := execBound_mem_indep (mem2 := m2)
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact ⟨hstack, .inl hbnm⟩) heb
  subst hm_eq
  obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel (dead := []) (fun x _ => henv x)
    (fun _ _ _ _ _ _ => by simp) heb_m2
  refine ⟨rfl, ρ2', ⟨bs, hbs, ⟨ρ2', m2, fl⟩, heb2, tk, htk, rfl, rfl, rfl⟩, fun x => hrel' x (by simp)⟩

private theorem inst_execXmm_inLoop_nonVec {ρ1 ρ2 ρ1' : Env} {xs1 xs2 xs1' : X86.Xmms}
    {m1 m1' m2 : Memory} {ctx : Word} {i : Inst VReg} {base : Base VReg} {rows : List PromotedRow}
    {ext : ExternSpec.ExternEnv}
    (henv : ∀ x : VReg, ρ2[x]? = ρ1[x]?)
    (hnv : ∀ vi, i ≠ .vec vi)
    (hsafe : instSafeInLoop base rows i = true)
    (h : i.execXmm ρ1 xs1 m1 ctx ext = some (ρ1', xs1', m1')) :
    m1' = m1 ∧ xs1' = xs1 ∧
    ∃ ρ2', i.execXmm ρ2 xs2 m2 ctx ext = some (ρ2', xs2, m2) ∧ (∀ x : VReg, ρ2'[x]? = ρ1'[x]?) := by
  cases i with
  | call _ _ _ => simp [instSafeInLoop] at hsafe
  | externCall _ _ _ => simp [instSafeInLoop] at hsafe
  | vec16 _ _ _ _ => simp [instSafeInLoop] at hsafe
  | vec vi => exact absurd rfl (hnv vi)
  | move dst src =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hv2 : ρ2[src]? = some v := by rw [henv]; exact hv
      refine ⟨rfl, rfl, ρ2.insert dst v, by simp [Inst.execXmm, hv2], fun x => ?_⟩
      by_cases hdx : dst = x <;> simp [Std.HashMap.getElem?_insert, hdx, henv]
  | zero x =>
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨core1, fl⟩, hr, rfl, rfl, rfl⟩ := h
      have hzero_nm : ∀ p ∈ [(zeroRow, [X86.Arg.reg .rax, X86.Arg.reg .rax])],
          (X86.desc p.1).stack = .none ∧ argsSafeForSlots (X86.desc p.1).slots p.2 := by
        intro p hp; simp only [List.mem_singleton] at hp; subst hp
        refine ⟨by decide, argsSafeForSlots_of_all _ _ (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | ha'; rfl; simp at ha'; subst ha'; rfl)⟩
      obtain ⟨hm1, core2, hr2, hreg, _, hm2⟩ :=
        execRows_mem_indep [(zeroRow, [.reg .rax, .reg .rax])]
          { registers := fun _ => 0, memory := m1 } { registers := fun _ => 0, memory := m2 }
          core1 {} fl rfl rfl hzero_nm hr
      refine ⟨hm1, rfl, ρ2.insert x (core2.readReg .rax), ?_, fun y => ?_⟩
      · simp only [Inst.execXmm, execRows, hr2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, hm2]
      · simp only [X86.Core.readReg, hreg]
        by_cases hxy : x = y <;> simp [Std.HashMap.getElem?_insert, hxy, henv]
  | op o defs args =>
      simp only [instSafeInLoop] at hsafe
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hbnm := bindRow_opNoMem hsafe hbs
      obtain ⟨hm1, heb_m2⟩ := execBound_mem_indep (mem2 := m2)
        (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; exact hbnm) heb
      subst hm1
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel (dead := []) (fun x _ => henv x)
        (fun _ _ _ _ _ _ => by simp) heb_m2
      exact ⟨rfl, rfl, ρ2', by simp [Inst.execXmm, hbs, heb2], fun x => hrel' x (by simp)⟩
  | fused p pargs c defs cargs =>
      simp only [instSafeInLoop, Bool.and_eq_true] at hsafe
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨pb, hpb, cb, hcb, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hpnm := bindRow_opNoMem hsafe.1 hpb
      have hcnm := bindRow_opNoMem hsafe.2 hcb
      obtain ⟨hm1, heb_m2⟩ := execBound_mem_indep (mem2 := m2) (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hpnm
        · simp only [List.mem_singleton] at hq'; subst hq'; exact hcnm) heb
      subst hm1
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel (dead := []) (fun x _ => henv x)
        (fun _ _ _ _ _ _ => by simp) heb_m2
      exact ⟨rfl, rfl, ρ2', by simp [Inst.execXmm, hpb, hcb, heb2], fun x => hrel' x (by simp)⟩
  | chain parts =>
      simp only [instSafeInLoop, List.all_eq_true] at hsafe
      simp only [Inst.execXmm, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨bss, hbss, ⟨ρa, mema, fl⟩, heb, rfl, rfl, rfl⟩ := h
      have hcnm : ∀ (ps : List (X86.Op × List VReg × List (XArg VReg)))
          (bsl : List (X86.Op × List (Bound VReg))),
          bindParts ps = some bsl →
          (∀ pt ∈ ps, opNoMem pt.1 pt.2.2 = true) →
          ∀ q ∈ bsl, (X86.desc q.1).stack = .none ∧ boundsSafeForOp q.1 q.2 := by
        intro ps
        induction ps with
        | nil =>
            intro bsl hb _; simp only [bindParts, List.mapM_nil, Option.pure_def, Option.some.injEq] at hb
            subst hb; exact fun _ hm => nomatch hm
        | cons pt pts ih =>
            intro bsl hb hall
            simp only [bindParts, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq, Option.map_eq_some_iff] at hb
            obtain ⟨q, ⟨bs1, hbr, rfl⟩, qs, hqs, rfl⟩ := hb
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact bindRow_opNoMem (hall pt (.head _)) hbr
            · exact ih qs hqs (fun p hp => hall p (.tail _ hp)) r hr'
      obtain ⟨hm1, heb_m2⟩ := execBound_mem_indep (mem2 := m2) (hcnm parts bss hbss hsafe) heb
      subst hm1
      obtain ⟨ρ2', heb2, hrel'⟩ := execBound_envRel (dead := []) (fun x _ => henv x)
        (fun _ _ _ _ _ _ => by simp) heb_m2
      exact ⟨rfl, rfl, ρ2', by simp [Inst.execXmm, hbss, heb2], fun x => hrel' x (by simp)⟩

/-! ### Helper lemma: stepping one instruction inside a promoted loop block -/

private theorem vecInst_exec_noMem_noPregs {pregs : List X86.XMM}
    {ρ1 ρ2 ρ1' : Env} {xs1 xs2 xs1' : X86.Xmms} {m1 m1' m2 : Memory} {ctx : Word} {vi : VecInst VReg}
    (henv : ∀ x : VReg, ρ2[x]? = ρ1[x]?)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ pregs → xs2.get x = xs1.get x)
    (hnoMem : (∀ d a, vi ≠ .vload128 d a) ∧ (∀ a s, vi ≠ .vstore128 a s))
    (hdisj : ∀ x ∈ vecInstXmms vi, x ∉ pregs)
    (h : vi.exec ρ1 xs1 m1 ctx = some (ρ1', xs1', m1')) :
    m1' = m1 ∧
    ∃ ρ2' xs2',
      vi.exec ρ2 xs2 m2 ctx = some (ρ2', xs2', m2) ∧
      (∀ x : VReg, ρ2'[x]? = ρ1'[x]?) ∧
      xs1'.size = 16 ∧ xs2'.size = 16 ∧
      (∀ x, x ∉ pregs → xs2'.get x = xs1'.get x) ∧
      (∀ x ∈ pregs, xs2'.get x = xs2.get x) := by
  cases vi with
  | vload128 d a => exact absurd rfl (hnoMem.1 d a)
  | vstore128 a s => exact absurd rfl (hnoMem.2 a s)
  | vzero d =>
      simp only [VecInst.exec, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      refine ⟨rfl, ρ2, xs2.set d (some 0), rfl, henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vmov d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hv2 : xs2.get s = some v := by rw [hxm s hs]; exact hv
      refine ⟨rfl, ρ2, xs2.set d (some v), by simp [VecInst.exec, hv2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vbin op d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vd, hvd, vs, hvs, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hvd2 : xs2.get d = some vd := by rw [hxm d hd]; exact hvd
      have hvs2 : xs2.get s = some vs := by rw [hxm s hs]; exact hvs
      refine ⟨rfl, ρ2, xs2.set d (some (op.apply vd vs)), by simp [VecInst.exec, hvd2, hvs2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vshift op d imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vd, hvd, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hvd2 : xs2.get d = some vd := by rw [hxm d hd]; exact hvd
      refine ⟨rfl, ρ2, xs2.set d (some (op.apply vd imm)), by simp [VecInst.exec, hvd2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vpshufd d s imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, hvs, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hvs2 : xs2.get s = some vs := by rw [hxm s hs]; exact hvs
      refine ⟨rfl, ρ2, xs2.set d (some (X86.Table.vecShuf32 vs (X86.signExtend8 imm))), by simp [VecInst.exec, hvs2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vmovdFromGpr d src =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hw2 : ρ2[src]? = some w := by rw [henv]; exact hw
      refine ⟨rfl, ρ2, xs2.set d (some (BitVec.ofNat 128 (w &&& 0xffffffff).toNat)), by simp [VecInst.exec, hw2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vmovqFromGpr d src =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := h
      have hd : d ∉ pregs := hdisj d (by simp [vecInstXmms])
      have hw2 : ρ2[src]? = some w := by rw [henv]; exact hw
      refine ⟨rfl, ρ2, xs2.set d (some (X86.Vec128.ofWords w 0)), by simp [VecInst.exec, hw2], henv,
        by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]; split <;> first | rfl | exact hxm x hx,
        fun x hx => by rw [X86.Xmms.get_set xs2 hsz2 d x]; have hne : x ≠ d := fun heq => hd (heq ▸ hx); simp [hne]⟩
  | vmovdToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, hvs, rfl, rfl, rfl⟩ := h
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hvs2 : xs2.get s = some vs := by rw [hxm s hs]; exact hvs
      refine ⟨rfl, ρ2.insert dst (X86.Width.w32.truncate (UInt64.ofNat (X86.Table.vecLane32 vs 0).toNat)),
        xs2, by simp [VecInst.exec, hvs2],
        fun x => by by_cases hdx : dst = x <;> simp [Std.HashMap.getElem?_insert, hdx, henv],
        hsz1, hsz2, hxm, fun _ _ => rfl⟩
  | vmovqToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, hvs, rfl, rfl, rfl⟩ := h
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hvs2 : xs2.get s = some vs := by rw [hxm s hs]; exact hvs
      refine ⟨rfl, ρ2.insert dst vs.lo, xs2, by simp [VecInst.exec, hvs2],
        fun x => by by_cases hdx : dst = x <;> simp [Std.HashMap.getElem?_insert, hdx, henv],
        hsz1, hsz2, hxm, fun _ _ => rfl⟩
  | vpmovmskb dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨vs, hvs, rfl, rfl, rfl⟩ := h
      have hs : s ∉ pregs := hdisj s (by simp [vecInstXmms])
      have hvs2 : xs2.get s = some vs := by rw [hxm s hs]; exact hvs
      refine ⟨rfl, ρ2.insert dst (X86.Width.w32.truncate (X86.Table.vecMovMask8 vs)),
        xs2, by simp [VecInst.exec, hvs2],
        fun x => by by_cases hdx : dst = x <;> simp [Std.HashMap.getElem?_insert, hdx, henv],
        hsz1, hsz2, hxm, fun _ _ => rfl⟩

private theorem inLoop_inst_step {q : VProgram} {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {fr1 fr2 : Frame} {rest2 : List Frame}
    {m1 m2 m1' : Memory} {xs1 xs2 xs1' : X86.Xmms} {ctx baseVal : Word}
    {blk : Block VReg} {ρ1' : Env}
    (hqf : q.funcs[fr1.fn]? = some f)
    (hopt : optPlan? f = some plan)
    (hlab : fr1.label ∈ plan.bodyBlocks)
    (hblk : f.blocks[fr1.label]? = some blk)
    (hlt : fr1.pos < blk.body.size)
    (hfn2 : fr2.fn = fr1.fn)
    (hdsts2 : fr2.dsts = fr1.dsts)
    (hlab2 : fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label)
    (hpos2 : fr2.pos = loopPosOff plan.base plan.rows blk.body fr1.pos)
    (henv : ∀ x : VReg, fr2.env[x]? = fr1.env[x]?)
    (hbv : evalBase fr1.env ctx plan.base = some baseVal)
    (hmem : memEqOutside plan.rows baseVal m1 m2)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x)
    (hrows : ∀ r ∈ plan.rows, xs2.get r.reg = some (m1.read128 (rowAddr baseVal r.disp)))
    (hwrit : ∀ r ∈ plan.rows, r.modified = true → Memory.rangeAllowed m1.writable (rowAddr baseVal r.disp) 16 = true)
    (hex : (blk.body[fr1.pos]'hlt).execXmm fr1.env xs1 m1 ctx (ExternSpec.defaultEnv q.externs) = some (ρ1', xs1', m1')) :
    ∃ fr2' m2' xs2',
      Sem.Star (Xv.step (optProgram q))
        { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } 0
        { mem := m2', ctx, xmms := xs2', stack := fr2' :: rest2 } ∧
      xs1'.size = 16 ∧ xs2'.size = 16 ∧
      PromotedTopRel f plan vp { fr1 with pos := fr1.pos + 1, env := ρ1' } fr2' m1' m2' xs1' xs2' ctx := by
  obtain ⟨b0, hb0, _, hbi, hsafeAll, _⟩ := vp.loopBlocks fr1.label hlab
  have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk)
  subst b0
  have hisafe := hsafeAll _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
  have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
    rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hopt).2]
  have hblk' : (applyPlan f plan).blocks[fr2.label]? = some (rewriteOrigBlock plan fr1.label blk) := by
    rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
  have hbody' : (rewriteOrigBlock plan fr1.label blk).body = rewriteLoopBody plan.base plan.rows blk.body :=
    rewriteOrigBlock_body_in hlab
  have hbv' : evalBase ρ1' ctx plan.base = some baseVal := by
    have hbi_i : match plan.base with | .ctx => true | .r v => !(blk.body[fr1.pos]'hlt).defs.contains v := by
      cases hb_eq : plan.base with
      | ctx => rfl
      | r v =>
          rw [hb_eq] at hbi
          simp only [baseInvariantInBlock, Bool.and_eq_true, List.all_eq_true] at hbi
          exact hbi.1.2 _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
    rw [base_preserved_by_inst hbi_i hex]; exact hbv
  have hbv2 : evalBase fr2.env ctx plan.base = some baseVal := by
    cases hb_eq : plan.base with
    | ctx => rw [hb_eq] at hbv; exact hbv
    | r v => simp only [evalBase, henv]; rw [hb_eq] at hbv; exact hbv
  cases hi : blk.body[fr1.pos]'hlt with
  | call _ _ _ => rw [hi] at hisafe; simp [instSafeInLoop] at hisafe
  | externCall _ _ _ => rw [hi] at hisafe; simp [instSafeInLoop] at hisafe
  | vec16 _ _ _ _ => rw [hi] at hisafe; simp [instSafeInLoop] at hisafe
  | op _ _ _ | fused _ _ _ _ _ | chain _ | move _ _ | zero _ =>
      have hnv : ∀ vi, blk.body[fr1.pos]'hlt ≠ .vec vi := fun vi heq => by rw [hi] at heq; cases heq
      obtain ⟨hm1_eq, hxs1_eq, ρ2', hex2, henv'⟩ :=
        inst_execXmm_inLoop_nonVec (xs2 := xs2) (m2 := m2) henv hnv hisafe (by rw [hi] at hex ⊢; exact hex)
      subst hm1_eq; subst hxs1_eq
      have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) = [blk.body[fr1.pos]'hlt] := by
        rw [hi]; rfl
      obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
      have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
        rw [hbody', hpos2]; exact hlt'
      have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk = blk.body[fr1.pos]'hlt := by
        simp only [hbody', hpos2]; exact hget'
      have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
          .next { mem := m2, ctx, xmms := xs2, stack := { fr2 with pos := fr2.pos + 1, env := ρ2' } :: rest2 } false := by
        unfold Xv.step
        simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, hi, optProgram_externs]
        rw [hi] at hex2; rw [hex2]
      have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
        rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
      exact ⟨_, m2, xs2, .single hstep2, hsz1, hsz2,
        .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv' hbv' hmem hxm hrows hwrit⟩
  | vec vi =>
      rw [hi] at hex hisafe
      cases vi with
      | vload128 d a =>
          cases hfind : findPromotedRow? plan.base plan.rows a with
          | some r =>
              obtain ⟨hrm, ha_eq⟩ := findPromotedRow?_some hfind
              subst ha_eq
              simp only [instSafeInLoop, hfind, Bool.or_eq_true, Bool.not_eq_true',
                not_contains_iff, beq_iff_eq] at hisafe
              simp only [Inst.execXmm, VecInst.exec, evalAmode_rowAmode, hbv, Option.map_some,
                Option.bind_eq_bind, Option.bind_some] at hex
              cases hread : m1.read128? (rowAddr baseVal r.disp) with
              | error _ => rw [hread] at hex; cases hex
              | ok v =>
                  rw [hread] at hex
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
                  obtain ⟨rfl, rfl, rfl⟩ := hex
                  have hv_eq : v = m1.read128 (rowAddr baseVal r.disp) := by
                    cases hallow : Memory.rangeAllowed m1.readable (rowAddr baseVal r.disp) 16 <;>
                      simp [Memory.read128?, hallow] at hread
                    exact hread.symm
                  subst hv_eq
                  by_cases hdr : d = r.reg
                  · subst hdr
                    have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) = [] := by
                      rw [hi]; simp [rewriteLoopInst, hfind]
                    have hpos_next : fr2.pos = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
                      rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; simp
                    refine ⟨fr2, m2, xs2, .refl _, by rw [X86.Xmms.size_set]; exact hsz1, hsz2,
                      .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv hbv' hmem
                        (fun x hx => ?_) hrows hwrit⟩
                    have hne : x ≠ r.reg := fun heq => hx (heq ▸ List.mem_map_of_mem hrm)
                    rw [X86.Xmms.get_set xs1 hsz1 r.reg x]; simp [hne, hxm x hx]
                  · have hd_not : d ∉ plan.rows.map (·.reg) := by
                      rcases hisafe with h1 | h2
                      · exact h1
                      · exact absurd h2 hdr
                    have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) =
                        [.vec (.vmov d r.reg)] := by
                      rw [hi]; simp [rewriteLoopInst, hfind, beq_false_of_ne hdr]
                    obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
                    have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                      rw [hbody', hpos2]; exact hlt'
                    have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk =
                        .vec (.vmov d r.reg) := by
                      simp only [hbody', hpos2]; exact hget'
                    have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
                        .next { mem := m2, ctx,
                                xmms := xs2.set d (some (m1.read128 (rowAddr baseVal r.disp))),
                                stack := { fr2 with pos := fr2.pos + 1 } :: rest2 } false := by
                      unfold Xv.step
                      simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, Inst.execXmm,
                        VecInst.exec, Option.bind_eq_bind, hrows r hrm, Option.bind_some, Option.pure_def]
                    have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
                      rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
                    refine ⟨_, m2, _, .single hstep2,
                      by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
                      .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv hbv' hmem
                        (fun x hx => ?_) (fun r' hr' => ?_) hwrit⟩
                    · rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
                      split <;> first | rfl | exact hxm x hx
                    · have hne : r'.reg ≠ d := fun heq => hd_not (heq ▸ List.mem_map_of_mem hr')
                      rw [X86.Xmms.get_set xs2 hsz2 d r'.reg]; simp [hne, hrows r' hr']
          | none =>
              simp only [instSafeInLoop, hfind, Bool.and_eq_true, Bool.not_eq_true',
                not_contains_iff, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true,
                Bool.or_eq_true] at hisafe
              obtain ⟨⟨⟨hd_not, hab⟩, hai⟩, hdisj⟩ := hisafe
              simp only [Inst.execXmm, VecInst.exec, evalAmode_noIndex fr1.env ctx a plan.base hab hai,
                hbv, Option.map_some, Option.bind_eq_bind, Option.bind_some] at hex
              cases hread : m1.read128? (rowAddr baseVal a.disp) with
              | error _ => rw [hread] at hex; cases hex
              | ok v =>
                  rw [hread] at hex
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hex
                  obtain ⟨rfl, rfl, rfl⟩ := hex
                  have hread2 : m2.read128? (rowAddr baseVal a.disp) = .ok v := by
                    cases hallow : Memory.rangeAllowed m1.readable (rowAddr baseVal a.disp) 16 <;>
                      simp [Memory.read128?, hallow] at hread
                    subst hread
                    simp only [Memory.read128?, hmem.1, hallow, ↓reduceIte, Except.ok.injEq]
                    apply read128_congr
                    intro i hi'
                    apply hmem.2.2
                    intro r hr hmod j hj
                    have hdj := hdisj r hr
                    rcases hdj with hnm | hdj'
                    · rw [hmod] at hnm; cases hnm
                    · exact signExtend32_disjoint baseVal hdj' hi' hj
                  have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) =
                      [.vec (.vload128 d a)] := by
                    rw [hi]; simp [rewriteLoopInst, hfind]
                  obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
                  have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                    rw [hbody', hpos2]; exact hlt'
                  have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk =
                      .vec (.vload128 d a) := by
                    simp only [hbody', hpos2]; exact hget'
                  have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
                      .next { mem := m2, ctx, xmms := xs2.set d (some v),
                              stack := { fr2 with pos := fr2.pos + 1 } :: rest2 } false := by
                    unfold Xv.step
                    simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, Inst.execXmm,
                      VecInst.exec, evalAmode_noIndex fr2.env ctx a plan.base hab hai, hbv2,
                      Option.map_some, Option.bind_eq_bind, Option.bind_some, hread2, Option.pure_def]
                  have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
                    rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
                  refine ⟨_, m2, _, .single hstep2,
                    by rw [X86.Xmms.size_set]; exact hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
                    .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv hbv' hmem
                      (fun x hx => ?_) (fun r' hr' => ?_) hwrit⟩
                  · rw [X86.Xmms.get_set xs2 hsz2 d x, X86.Xmms.get_set xs1 hsz1 d x]
                    split <;> first | rfl | exact hxm x hx
                  · have hne : r'.reg ≠ d := fun heq => hd_not (heq ▸ List.mem_map_of_mem hr')
                    rw [X86.Xmms.get_set xs2 hsz2 d r'.reg]; simp [hne, hrows r' hr']
      | vstore128 a s =>
          cases hfind : findPromotedRow? plan.base plan.rows a with
          | some r =>
              obtain ⟨hrm, ha_eq⟩ := findPromotedRow?_some hfind
              subst ha_eq
              simp only [instSafeInLoop, hfind, Bool.and_eq_true, Bool.not_eq_true',
                not_contains_iff] at hisafe
              obtain ⟨hrmod, hs_not⟩ := hisafe
              simp only [Inst.execXmm, VecInst.exec, evalAmode_rowAmode, hbv, Option.map_some,
                Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hex
              obtain ⟨v, hv, h2⟩ := hex
              cases hwr : m1.write128? (rowAddr baseVal r.disp) v with
              | error _ => rw [hwr] at h2; cases h2
              | ok m1_new =>
                  rw [hwr] at h2
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
                  obtain ⟨rfl, rfl, rfl⟩ := h2
                  have hm1_eq : m1_new = m1.write128 (rowAddr baseVal r.disp) v := by
                    cases hallow : Memory.rangeAllowed m1.writable (rowAddr baseVal r.disp) 16 <;>
                      simp [Memory.write128?, hallow] at hwr
                    exact hwr.symm
                  subst hm1_eq
                  have hsr_ne : s ≠ r.reg := fun heq => hs_not (heq ▸ List.mem_map_of_mem hrm)
                  have hv2 : xs2.get s = some v := by rw [hxm s hs_not]; exact hv
                  have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) =
                      [.vec (.vmov r.reg s)] := by
                    rw [hi]; simp [rewriteLoopInst, hfind, beq_false_of_ne hsr_ne]
                  obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
                  have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                    rw [hbody', hpos2]; exact hlt'
                  have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk =
                      .vec (.vmov r.reg s) := by
                    simp only [hbody', hpos2]; exact hget'
                  have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
                      .next { mem := m2, ctx, xmms := xs2.set r.reg (some v),
                              stack := { fr2 with pos := fr2.pos + 1 } :: rest2 } false := by
                    unfold Xv.step
                    simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, Inst.execXmm,
                      VecInst.exec, Option.bind_eq_bind, hv2, Option.bind_some, Option.pure_def]
                  have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
                    rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
                  refine ⟨_, m2, _, .single hstep2, hsz1, by rw [X86.Xmms.size_set]; exact hsz2,
                    .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv hbv'
                      (memEqOutside_write128_left hmem hrm hrmod)
                      (fun x hx => ?_) (fun r' hr' => ?_) (fun r' hr' hm' => ?_)⟩
                  · have hne : x ≠ r.reg := fun heq => hx (heq ▸ List.mem_map_of_mem hrm)
                    rw [X86.Xmms.get_set xs2 hsz2 r.reg x]; simp [hne, hxm x hx]
                  · by_cases heq : r' = r
                    · subst heq
                      rw [X86.Xmms.get_set xs2 hsz2 r'.reg r'.reg]; simp [read128_write128_self]
                    · obtain ⟨hreg_ne, hdj⟩ := rowsPairwiseDisjoint_of_ne vp.rowsDisjoint vp.regsDistinct hr' hrm heq
                      rw [X86.Xmms.get_set xs2 hsz2 r.reg r'.reg]; simp only [hreg_ne, ↓reduceIte, hrows r' hr']
                      congr 1; apply read128_congr
                      intro i hi'
                      exact (write128_bytes_other m1 _ v (fun j hj => signExtend32_disjoint baseVal hdj hi' hj)).symm
                  · rw [(write128_perms m1 _ v).2]; exact hwrit r' hr' hm'
          | none =>
              simp only [instSafeInLoop, hfind, Bool.and_eq_true, Bool.not_eq_true',
                not_contains_iff, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true] at hisafe
              obtain ⟨⟨⟨hs_not, hab⟩, hai⟩, hdisj⟩ := hisafe
              simp only [Inst.execXmm, VecInst.exec, evalAmode_noIndex fr1.env ctx a plan.base hab hai,
                hbv, Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at hex
              obtain ⟨v, hv, h2⟩ := hex
              cases hwr : m1.write128? (rowAddr baseVal a.disp) v with
              | error _ => rw [hwr] at h2; cases h2
              | ok m1_new =>
                  rw [hwr] at h2
                  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
                  obtain ⟨rfl, rfl, rfl⟩ := h2
                  cases hallow : Memory.rangeAllowed m1.writable (rowAddr baseVal a.disp) 16 <;>
                    simp [Memory.write128?, hallow] at hwr
                  subst hwr
                  have hwr2 : m2.write128? (rowAddr baseVal a.disp) v =
                      .ok (m2.write128 (rowAddr baseVal a.disp) v) := by
                    simp [Memory.write128?, hmem.2.1, hallow]
                  have hv2 : xs2.get s = some v := by rw [hxm s hs_not]; exact hv
                  have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) =
                      [.vec (.vstore128 a s)] := by
                    rw [hi]; simp [rewriteLoopInst, hfind]
                  obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
                  have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                    rw [hbody', hpos2]; exact hlt'
                  have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk =
                      .vec (.vstore128 a s) := by
                    simp only [hbody', hpos2]; exact hget'
                  have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
                      .next { mem := m2.write128 (rowAddr baseVal a.disp) v, ctx, xmms := xs2,
                              stack := { fr2 with pos := fr2.pos + 1 } :: rest2 } false := by
                    unfold Xv.step
                    simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, Inst.execXmm,
                      VecInst.exec, evalAmode_noIndex fr2.env ctx a plan.base hab hai, hbv2,
                      Option.map_some, Option.bind_eq_bind, Option.bind_some, hv2, hwr2, Option.pure_def]
                  have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
                    rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
                  refine ⟨_, _, xs2, .single hstep2, hsz1, hsz2,
                    .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next henv hbv'
                      (memEqOutside_write128_both hmem) hxm (fun r' hr' => ?_) (fun r' hr' hm' => ?_)⟩
                  · rw [hrows r' hr']
                    congr 1; apply read128_congr
                    intro i hi'
                    have hdj := hdisj r' hr'
                    have hdj_sym : rangesDisjointInt32 r'.disp 16 a.disp 16 = true := by
                      unfold rangesDisjointInt32 at hdj ⊢; simp only [decide_eq_true_eq] at hdj ⊢; omega
                    exact (write128_bytes_other m1 _ v (fun j hj => signExtend32_disjoint baseVal hdj_sym hi' hj)).symm
                  · rw [(write128_perms m1 _ v).2]; exact hwrit r' hr' hm'
      | vmov d s | vzero d | vbin _ d s | vshift _ d _ | vpshufd d s _
      | vmovdFromGpr d _ | vmovqFromGpr d _ | vmovdToGpr _ s | vmovqToGpr _ s | vpmovmskb _ s =>
          simp only [instSafeInLoop, List.all_eq_true, Bool.not_eq_true', not_contains_iff] at hisafe
          simp only [Inst.execXmm] at hex
          obtain ⟨hm1_eq, ρ2', xs2', hex2, henv', hsz1', hsz2', hxm', hpregs_eq⟩ :=
            vecInst_exec_noMem_noPregs (pregs := plan.rows.map (·.reg)) (m2 := m2)
              henv hsz1 hsz2 hxm ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩ hisafe hex
          subst m1'
          have hrows' : ∀ r ∈ plan.rows, xs2'.get r.reg = some (m1.read128 (rowAddr baseVal r.disp)) :=
            fun r hr => (hpregs_eq r.reg (List.mem_map_of_mem hr)).trans (hrows r hr)
          have hrew : rewriteLoopInst plan.base plan.rows (blk.body[fr1.pos]'hlt) =
              [blk.body[fr1.pos]'hlt] := by rw [hi]; rfl
          obtain ⟨hlt', hget'⟩ := rewriteLoopBody_get hlt hrew
          have hlt_blk : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
            rw [hbody', hpos2]; exact hlt'
          have hget_blk : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt_blk =
              blk.body[fr1.pos]'hlt := by
            simp only [hbody', hpos2]; exact hget'
          have hstep2 : Xv.step (optProgram q) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 } =
              .next { mem := m2, ctx, xmms := xs2',
                      stack := { fr2 with pos := fr2.pos + 1, env := ρ2' } :: rest2 } false := by
            unfold Xv.step
            simp only [hqf', hblk', hlt_blk, ↓reduceDIte, hget_blk, hi, Inst.execXmm]
            rw [hex2]
          have hpos_next : fr2.pos + 1 = loopPosOff plan.base plan.rows blk.body (fr1.pos + 1) := by
            rw [loopPosOff_succ _ _ _ hlt, hrew, hpos2]; rfl
          exact ⟨_, m2, xs2', .single hstep2, hsz1', hsz2',
            .inLoop baseVal blk hlab hblk (Nat.succ_le_of_lt hlt) hfn2 hdsts2 hlab2 hpos_next
              henv' hbv' hmem hxm' hrows' hwrit⟩

/-! ### Helper: `enter` and `takeEdge` relation lemmas -/

private theorem enter_rel (q : VProgram) {g : FunId} {vals : List Word} {fr : Frame}
    (he : enter q g vals = some fr) :
    enter (optProgram q) g vals = some fr ∧
    fr.label = 0 ∧ fr.pos = 0 ∧
    (∀ f, q.funcs[fr.fn]? = some f →
      match optPlan? f with
      | none => True
      | some plan =>
          ∀ (vp : ValidPlan f plan) (m : Memory) (ctx : Word),
            PromotedTopRel f plan vp fr fr m m X86.Xmms.empty X86.Xmms.empty ctx) := by
  unfold enter at he ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at he ⊢
  obtain ⟨callee, hcal, ρ, hbp, rfl⟩ := he
  have hparams : (optFunc callee).params = callee.params := by
    cases hop : optPlan? callee with
    | none => rw [optFunc_eq_of_optPlan?_none hop]
    | some plan => rw [(optFunc_eq_of_optPlan?_some hop).2]; rfl
  refine ⟨⟨optFunc callee, by rw [optProgram_getFunc, hcal]; rfl, ρ, by rw [hparams]; exact hbp, rfl⟩,
    rfl, rfl, fun f hf => ?_⟩
  rw [hcal] at hf; cases hf
  cases hop : optPlan? callee with
  | none => trivial
  | some plan =>
      intro vp m ctx
      have h0 : mapLabel plan.header plan.exitTarget plan.guarded 0 = 0 := by
        unfold mapLabel; simp [vp.hdrPos]
      exact .outside vp.zeroNotInBody rfl rfl h0.symm rfl (EnvRel.refl _ _) rfl (fun _ _ => rfl)

private theorem CallerRel_to_top {q : VProgram} {fr1 fr2 : Frame} {ρ1 : Env}
    (hc : CallerRel q fr1 fr2) (m : Memory) (ctx : Word)
    {vals : List Word}
    (hbp1 : Lir.bindParams fr1.env fr1.dsts vals = some ρ1) :
    ∃ ρ2', Lir.bindParams fr2.env fr2.dsts vals = some ρ2' ∧
      match q.funcs[fr1.fn]? with
      | none => { fr2 with env := ρ2', dsts := [] } = { fr1 with env := ρ1, dsts := [] }
      | some f =>
          match optPlan? f with
          | none => { fr2 with env := ρ2', dsts := [] } = { fr1 with env := ρ1, dsts := [] }
          | some plan =>
              ∃ vp : ValidPlan f plan,
                PromotedTopRel f plan vp { fr1 with env := ρ1, dsts := [] }
                  { fr2 with env := ρ2', dsts := [] } m m X86.Xmms.empty X86.Xmms.empty ctx := by
  obtain ⟨hfn, hdsts, hpos, hrest⟩ := hc
  cases hqf : q.funcs[fr1.fn]? with
  | none =>
      rw [hqf] at hrest; obtain ⟨hlab, henv⟩ := hrest
      refine ⟨ρ1, by rw [hdsts, henv]; exact hbp1, ?_⟩
      cases fr1; cases fr2; simp only at hfn hdsts hpos hlab henv; subst hfn hdsts hpos hlab henv; rfl
  | some f =>
      simp only [hqf] at hrest
      cases hop : optPlan? f with
      | none =>
          simp only [hop] at hrest; obtain ⟨hlab, henv⟩ := hrest
          refine ⟨ρ1, by rw [hdsts, henv]; exact hbp1, ?_⟩
          simp only [hop]
          cases fr1; cases fr2; simp only at hfn hdsts hpos hlab henv; subst hfn hdsts hpos hlab henv; rfl
      | some plan =>
          simp only [hop] at hrest; obtain ⟨hnot, hlab, hrel⟩ := hrest
          obtain ⟨vp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hop).1
          obtain ⟨ρ2', hbp2, hrel'⟩ := bindParams_envRel hrel hbp1
          refine ⟨ρ2', by rw [hdsts]; exact hbp2, ?_⟩
          simp only [hop]
          exact ⟨vp, .outside hnot hfn rfl hlab hpos hrel' rfl (fun _ _ => rfl)⟩

private theorem takeEdge_ne_final {f : Func VReg} {s : State} {fr : Frame} {rest : List Frame}
    {ρ : Env} {e : Edge VReg} :
    (∀ v, takeEdge f s fr rest ρ e ≠ .done v) ∧
    (∀ r, takeEdge f s fr rest ρ e ≠ .fail r) ∧
    takeEdge f s fr rest ρ e ≠ .trap := by
  unfold takeEdge
  cases readAll ρ e.args <;> cases f.blocks[e.target]? <;> simp
  · rename_i vs blk; cases Lir.bindParams ρ blk.params vs <;> simp

private theorem step_lt_ne_final {q : VProgram} {s : State} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {blk : Block VReg}
    (hst : s.stack = fr :: rest) (hf : q.funcs[fr.fn]? = some f)
    (hb : f.blocks[fr.label]? = some blk) (hlt : fr.pos < blk.body.size) :
    (∀ v, Xv.step q s ≠ .done v) ∧ (∀ r, Xv.step q s ≠ .fail r) ∧ Xv.step q s ≠ .trap := by
  unfold Xv.step; simp only [hst, hf, hb, hlt, ↓reduceDIte]
  cases hi : blk.body[fr.pos]'hlt with
  | call g args rets =>
      cases h1 : (readAll fr.env args >>= enter q g) <;> simp [h1]
  | op _ _ _ | fused _ _ _ _ _ | chain _ | move _ _ | zero _ | vec16 _ _ _ _ | vec _ | externCall _ _ _ =>
      cases h1 : (blk.body[fr.pos]'hlt).execXmm fr.env s.xmms s.mem s.ctx (ExternSpec.defaultEnv q.externs) <;> rw [hi] at h1 <;> simp [h1]

private theorem final_of_ne {sv : Sem.Step State (List Word × Memory)} {r : Lir.Outcome}
    (hf : Sem.Final sv r) (hr : r ≠ .stuck)
    (hd : ∀ v, sv ≠ .done v) (hfa : ∀ e, sv ≠ .fail e) (ht : sv ≠ .trap) : False := by
  cases hf with
  | stuck => exact absurd rfl hr
  | done => exact absurd rfl (hd _)
  | fail => exact absurd rfl (hfa _)
  | trap => exact absurd rfl ht

private theorem final_bindParams_false {ρ : Env} {ps : List VReg} {vals : List Word}
    {m : Memory} {ctx : Word} {c : Frame} {rest : List Frame} {r : Lir.Outcome}
    (hf : Sem.Final (match Lir.bindParams ρ ps vals with
      | some ρ' => Sem.Step.next
          ({ mem := m, ctx := ctx, xmms := X86.Xmms.empty,
             stack := { c with env := ρ', dsts := [] } :: rest } : State) false
      | none => Sem.Step.stuck) r)
    (hr : r ≠ .stuck) : False := by
  cases h : Lir.bindParams ρ ps vals with
  | none => rw [h] at hf; cases hf; exact absurd rfl hr
  | some _ => rw [h] at hf; cases hf

private theorem final_bind_enter_false {q : VProgram} {ρ : Env} {args : List VReg} {g : FunId}
    {m : Memory} {ctx : Word} {rest : List Frame} {r : Lir.Outcome}
    (hf : Sem.Final (match readAll ρ args >>= enter q g with
      | some callee => Sem.Step.next
          ({ mem := m, ctx := ctx, xmms := X86.Xmms.empty, stack := callee :: rest } : State) true
      | none => Sem.Step.stuck) r)
    (hr : r ≠ .stuck) : False := by
  cases h : readAll ρ args >>= enter q g with
  | none => rw [h] at hf; cases hf; exact absurd rfl hr
  | some _ => rw [h] at hf; cases hf

private theorem optFunc_final_match {q : VProgram} {s1 s2 : State} {r : Lir.Outcome}
    (hm : StateRel q s1 s2) (hf : Sem.Final (Xv.step q s1) r) (hr : r ≠ .stuck) :
    Sem.Final (Xv.step (optProgram q) s2) r := by
  obtain ⟨hctx, hsz1, hsz2, hstk⟩ := hm
  cases hs1 : s1.stack with
  | nil =>
      rw [hs1] at hstk
      cases hs2 : s2.stack with
      | nil =>
          unfold Xv.step at hf; simp only [hs1] at hf
          cases hf; exact absurd rfl hr
      | cons _ _ => rw [hs2] at hstk; exact False.elim hstk
  | cons fr1 rest1 =>
      rw [hs1] at hstk
      cases hs2 : s2.stack with
      | nil => rw [hs2] at hstk; exact False.elim hstk
      | cons fr2 rest2 =>
          rw [hs2] at hstk
          obtain ⟨hrest, htop⟩ := hstk
          cases hqf : q.funcs[fr1.fn]? with
          | none =>
              unfold Xv.step at hf; simp only [hs1, hqf] at hf
              cases hf; exact absurd rfl hr
          | some f =>
              simp only [hqf] at htop
              cases hop : optPlan? f with
              | none =>
                  simp only [hop] at htop
                  obtain ⟨hfr_eq, hmem, hxm⟩ := htop; subst fr2
                  have hqf' : (optProgram q).funcs[fr1.fn]? = some f := by
                    rw [optProgram_getFunc, hqf, Option.map_some, optFunc_eq_of_optPlan?_none hop]
                  cases hblk : f.blocks[fr1.label]? with
                  | none =>
                      unfold Xv.step at hf; simp only [hs1, hqf, hblk] at hf
                      cases hf; exact absurd rfl hr
                  | some blk =>
                      by_cases hlt : fr1.pos < blk.body.size
                      · have hnf := step_lt_ne_final hs1 hqf hblk hlt
                        exact False.elim (final_of_ne hf hr hnf.1 hnf.2.1 hnf.2.2)
                      · unfold Xv.step at hf ⊢
                        simp only [hs1, hs2, hqf, hqf', hblk, hlt, ↓reduceDIte, hmem, hctx, hxm] at hf ⊢
                        cases ht : blk.term with
                        | ret vs =>
                            simp only [ht] at hf ⊢
                            cases hra : readAll fr1.env vs with
                            | none => simp only [hra] at hf; cases hf; exact absurd rfl hr
                            | some vals =>
                                simp only [hra] at hf ⊢
                                cases hrest with
                                | nil => exact hf
                                | cons _ _ => exact False.elim (final_bindParams_false hf hr)
                        | fail _ | trap => simp only [ht] at hf ⊢; exact hf
                        | jmp e =>
                            simp only [ht] at hf
                            exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                        | jcc _ _ _ _ _ _ =>
                            simp only [ht] at hf
                            cases hje : execJcc _ _ _ _ fr1.env s1.mem s1.ctx with
                            | none => rw [hje] at hf; cases hf; exact absurd rfl hr
                            | some _ =>
                                rw [hje] at hf
                                exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                        | tail _ _ =>
                            simp only [ht] at hf
                            exact False.elim (final_bind_enter_false hf hr)
              | some plan =>
                  simp only [hop] at htop
                  obtain ⟨vp, hpr⟩ := htop
                  have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                    cases hpr with
                    | outside _ hfn _ _ _ _ _ _
                    | atGuard _ _ _ hfn _ _ _ _ _ _ _ _
                    | inLoop _ _ _ _ _ hfn _ _ _ _ _ _ _ _ _ =>
                        rw [hfn, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
                  cases hpr with
                  | inLoop _ blk hlab hblk _ _ _ _ _ _ _ _ _ _ _ =>
                      obtain ⟨b0, hb0, htsafe, _, _, _⟩ := vp.loopBlocks fr1.label hlab
                      have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
                      by_cases hlt : fr1.pos < blk.body.size
                      · have hnf := step_lt_ne_final hs1 hqf hblk hlt
                        exact False.elim (final_of_ne hf hr hnf.1 hnf.2.1 hnf.2.2)
                      · unfold Xv.step at hf; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hf
                        cases ht : blk.term with
                        | jmp e =>
                            simp only [ht] at hf
                            exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                        | jcc _ _ _ _ _ _ =>
                            simp only [ht] at hf
                            cases hje : execJcc _ _ _ _ fr1.env s1.mem s1.ctx with
                            | none => rw [hje] at hf; cases hf; exact absurd rfl hr
                            | some _ =>
                                rw [hje] at hf
                                exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                        | ret _ | tail _ _ | fail _ | trap => rw [ht] at htsafe; simp [termSafeInLoop] at htsafe
                  | atGuard hg hlab hpos _ _ _ _ _ _ _ _ _ =>
                      obtain ⟨hbe, _, _, _, ⟨p, pargs, c, t, e, hterm, _, _, _⟩, _⟩ := vp.guardedMode hg
                      have hblk : f.blocks[fr1.label]? = some vp.hdrBlk := by rw [hlab]; exact vp.getHdr
                      have hnlt : ¬ fr1.pos < vp.hdrBlk.body.size := by rw [Array.isEmpty_iff.mp hbe]; simp
                      unfold Xv.step at hf; simp only [hs1, hqf, hblk, hnlt, ↓reduceDIte, hterm] at hf
                      cases hje : execJcc p pargs [] c fr1.env s1.mem s1.ctx with
                      | none => rw [hje] at hf; cases hf; exact absurd rfl hr
                      | some _ =>
                          rw [hje] at hf
                          exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                  | outside hnot hfn hdsts hlab hpos hrel hmem hxm =>
                      cases hblk : f.blocks[fr1.label]? with
                      | none =>
                          unfold Xv.step at hf; simp only [hs1, hqf, hblk] at hf
                          cases hf; exact absurd rfl hr
                      | some blk =>
                          by_cases hlt : fr1.pos < blk.body.size
                          · have hnf := step_lt_ne_final hs1 hqf hblk hlt
                            exact False.elim (final_of_ne hf hr hnf.1 hnf.2.1 hnf.2.2)
                          · have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                                some (rewriteOrigBlock plan fr1.label blk) := by
                              rw [hlab]; exact applyPlan_get_mapLabel vp hblk
                            have hbody_eq : (rewriteOrigBlock plan fr1.label blk).body = blk.body :=
                              rewriteOrigBlock_body_out hnot
                            have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                              rw [hbody_eq, hpos]; exact hlt
                            unfold Xv.step at hf ⊢
                            simp only [hs1, hs2, hqf, hqf', hblk, hblk', hlt, hnlt2, ↓reduceDIte, hmem] at hf ⊢
                            cases ht : blk.term with
                            | ret vs =>
                                simp only [ht] at hf; simp only [rewriteOrigBlock, rewriteTerm, ht]
                                have huses : ∀ x ∈ vs, x ∉ deadParamsOf f plan := by
                                  intro x hx
                                  rw [deadParamsOf_valid vp]
                                  cases hg : plan.guarded with
                                  | false => simp
                                  | true =>
                                      simp only [↓reduceIte]
                                      have hlt_blk : fr1.label < f.blocks.size := by
                                        cases Nat.lt_or_ge fr1.label f.blocks.size with
                                        | inl h => exact h
                                        | inr hge => rw [Array.getElem?_eq_none hge] at hblk; cases hblk
                                      intro hxp
                                      exact (vp.guardedMode hg).2.2.2.2.2 fr1.label hlt_blk hnot blk hblk x hxp
                                        (by simp [blockAllUses, ht, Term.uses, hx])
                                rw [readAll_envRel hrel huses]
                                cases hra : readAll fr1.env vs with
                                | none => simp only [hra] at hf; cases hf; exact absurd rfl hr
                                | some vals =>
                                    simp only [hra] at hf ⊢
                                    cases hrest with
                                    | nil => exact hf
                                    | cons _ _ => exact False.elim (final_bindParams_false hf hr)
                            | fail _ | trap =>
                                simp only [ht] at hf; simp only [rewriteOrigBlock, rewriteTerm, ht]; exact hf
                            | jmp e =>
                                simp only [ht] at hf
                                exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                            | jcc _ _ _ _ _ _ =>
                                simp only [ht] at hf
                                cases hje : execJcc _ _ _ _ fr1.env s1.mem s1.ctx with
                                | none => rw [hje] at hf; cases hf; exact absurd rfl hr
                                | some _ =>
                                    rw [hje] at hf
                                    exact False.elim (final_of_ne hf hr takeEdge_ne_final.1 takeEdge_ne_final.2.1 takeEdge_ne_final.2.2)
                            | tail _ _ =>
                                simp only [ht] at hf
                                exact False.elim (final_bind_enter_false hf hr)

/-! ### Helper: single `takeEdge` simulation for `outside` and `inLoop` -/

private theorem outside_takeEdge_step {q : VProgram} {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {fr1 fr2 : Frame} {rest1 rest2 : List Frame}
    {m1 : Memory} {xs1 xs2 : X86.Xmms} {ctx : Word} {ρ1 ρ2 : Env} {e : Edge VReg}
    {s1' : State} {b : Bool} {k : Nat} {res : Lir.Outcome}
    (hqf : q.funcs[fr1.fn]? = some f)
    (hopt : optPlan? f = some plan)
    (hnot : fr1.label ∉ plan.bodyBlocks)
    (hfn2 : fr2.fn = fr1.fn)
    (hdsts2 : fr2.dsts = fr1.dsts)
    (hlab2 : fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label)
    (hrel : EnvRel (deadParamsOf f plan) ρ1 ρ2)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x)
    (hrest : ListRel (CallerRel q) rest1 rest2)
    (he_valid : e.target ∉ plan.bodyBlocks ∨
      (fr1.label = plan.entryPred ∧ e.target = plan.header ∧ e.args = plan.entryArgs))
    (he_uses : ∀ x ∈ e.args, x ∉ deadParamsOf f plan)
    (hte : takeEdge f { mem := m1, ctx, xmms := xs1, stack := fr1 :: rest1 } fr1 rest1 ρ1 e = .next s1' b)
    (hreach : Sem.Reaches (Xv.step q) s1' k res)
    (hne : res ≠ .stuck) :
    ∃ s2' s2_mid,
      takeEdge (applyPlan f plan) { mem := m1, ctx, xmms := xs2, stack := fr2 :: rest2 }
        fr2 rest2 ρ2 (rewriteEdge plan fr1.label e) = .next s2_mid b ∧
      Sem.Star (Xv.step (optProgram q)) s2_mid 0 s2' ∧
      StateRel q s1' s2' := by
  unfold takeEdge at hte
  cases hra : readAll ρ1 e.args with
  | none => simp [hra] at hte
  | some vals =>
      cases htb : f.blocks[e.target]? with
      | none => simp [hra, htb] at hte
      | some tblk =>
          cases hbp : Lir.bindParams ρ1 tblk.params vals with
          | none => simp [hra, htb, hbp] at hte
          | some ρ1' =>
              simp only [hra, htb, hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              have hra2 : readAll ρ2 e.args = some vals := by rw [readAll_envRel hrel he_uses]; exact hra
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hopt).2]
              rcases he_valid with htnot | ⟨hpred, hhdr, hargs⟩
              · -- Normal external edge (never enters `plan.bodyBlocks`)
                have hrew : rewriteEdge plan fr1.label e =
                    { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target } :=
                  rewriteEdge_out_normal hnot (fun heq => htnot (heq ▸ vp.hdrInBody))
                obtain ⟨ρ2', hbp2, hrel'⟩ := bindParams_envRel hrel hbp
                have htb' : (applyPlan f plan).blocks[mapLabel plan.header plan.exitTarget plan.guarded e.target]? =
                    some (rewriteOrigBlock plan e.target tblk) := applyPlan_get_mapLabel vp htb
                have htick : decide (mapLabel plan.header plan.exitTarget plan.guarded e.target ≤ fr2.label) =
                    decide (e.target ≤ fr1.label) := by
                  rw [hlab2]; exact decide_eq_decide.mpr (mapLabel_le_iff vp.hdrLtExit e.target fr1.label)
                let s2_next : State :=
                  { mem := m1, ctx, xmms := xs2,
                    stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded e.target,
                                        pos := 0, env := ρ2' } :: rest2 }
                refine ⟨s2_next, s2_next, ?_, .refl _, rfl, hsz1, hsz2, hrest, ?_⟩
                · unfold takeEdge
                  simp only [hrew, hra2, htb']
                  have hpar : (rewriteOrigBlock plan e.target tblk).params = tblk.params := rfl
                  rw [hpar, hbp2, htick]
                · simp only [hqf, hopt]
                  exact ⟨vp, .outside htnot hfn2 hdsts2 rfl rfl hrel' rfl hxm⟩
              · -- Entry edge `entryPred → header`!
                have htb_eq : tblk = vp.hdrBlk := Option.some.inj (htb.symm.trans (by rw [hhdr]; exact vp.getHdr))
                subst htb_eq
                have hrew_pred : rewriteEdge plan fr1.label e =
                    if plan.guarded then { target := entryGuardLabel plan, args := [] }
                    else { target := preheaderLabel plan, args := [] } :=
                  rewriteEdge_entry hnot hpred hhdr
                have htick0 : decide (e.target ≤ fr1.label) = false := by
                  rw [hpred, hhdr]; exact decide_eq_false (Nat.not_le_of_lt vp.predLtHdr)
                have hlab_pred : fr2.label = plan.entryPred := by
                  rw [hlab2, hpred]; simp [mapLabel, vp.predLtHdr]
                cases hg : plan.guarded with
                | true =>
                    -- Mode 2: step `entryPred → entryGuard` (0 ticks), entering `atGuard`!
                    have hrew_g : rewriteEdge plan fr1.label e =
                        { target := entryGuardLabel plan, args := [] } := by rw [hrew_pred, hg]; rfl
                    have heg_blk := applyPlan_get_entryGuard vp hg
                    have htick_g : decide (entryGuardLabel plan ≤ fr2.label) = false := by
                      rw [hlab_pred, entryGuardLabel]; exact decide_eq_false (Nat.not_le_of_lt vp.predLtHdr)
                    have hdead_eq : deadParamsOf f plan = vp.hdrBlk.params := by
                      rw [deadParamsOf_valid vp, hg]; rfl
                    rw [hdead_eq] at hrel he_uses
                    have hgm := vp.guardedMode hg
                    have hsub := bindParams_subst_eq hgm.2.1 vp.entryArity.symm (by rw [← hargs]; exact hra)
                      hbp hrel (by rw [← hargs]; exact he_uses)
                    have hrel_guard : EnvRel vp.hdrBlk.params ρ1' ρ2 := fun x hx => by
                      rw [hrel x hx, bindParams_get_of_not_mem hbp x hx]
                    obtain ⟨ρ2', hbp2⟩ := bindParams_exists_of_length ρ2 (bindParams_length_eq hbp)
                    have hheal := bindParams_heals_envRel hrel hbp hbp2
                    let s2_g : State :=
                      { mem := m1, ctx, xmms := xs2,
                        stack := { fr2 with label := entryGuardLabel plan, pos := 0, env := ρ2 } :: rest2 }
                    refine ⟨s2_g, s2_g, ?_, .refl _, rfl, hsz1, hsz2, hrest, ?_⟩
                    · unfold takeEdge
                      rw [hrew_g, heg_blk, htick_g, htick0]; rfl
                    · simp only [hqf, hopt]
                      exact ⟨vp, .atGuard hg hhdr rfl hfn2 hdsts2 rfl rfl hsub hrel_guard
                        ⟨vals, by rw [← hargs]; exact hra2, ρ2', hbp2, hheal⟩ rfl hxm⟩
                | false =>
                    -- Mode 1: step `entryPred → preheader`, run `hoistedLoads`, jump `preheader → mapLabel header`!
                    have hrew_p : rewriteEdge plan fr1.label e =
                        { target := preheaderLabel plan, args := [] } := by rw [hrew_pred, hg]; rfl
                    have hpre_blk := applyPlan_get_preheader vp
                    have htick_p : decide (preheaderLabel plan ≤ fr2.label) = false := by
                      rw [hlab_pred, preheaderLabel, hg]; simp only [Bool.false_eq_true, ↓reduceIte]
                      exact decide_eq_false (Nat.not_le_of_lt vp.predLtHdr)
                    have hdead_eq : deadParamsOf f plan = [] := by rw [deadParamsOf_valid vp, hg]; rfl
                    rw [hdead_eq] at hrel
                    have hdm := vp.directMode hg
                    -- Use `entryBody_mem_ok` on `hreach`!
                    obtain ⟨baseVal, hbv1, hreadable, hwritable⟩ :=
                      entryBody_mem_ok (fr := { fr1 with label := e.target, pos := 0, env := ρ1' })
                        vp hqf (by dsimp only; rw [hhdr, hdm]) rfl hreach hne
                    -- `base` is invariant in `hdrBlk.params`, so `evalBase ρ2 ctx plan.base = some baseVal`
                    have hbv2 : evalBase ρ2 ctx plan.base = some baseVal := by
                      cases hbe : plan.base with
                      | ctx => rw [hbe] at hbv1; exact hbv1
                      | r v =>
                          rw [hbe] at hbv1
                          obtain ⟨b0, hb0, _, hbi, _, _⟩ := vp.loopBlocks plan.header vp.hdrInBody
                          have hbeq : b0 = vp.hdrBlk := Option.some.inj (hb0.symm.trans vp.getHdr); subst hbeq
                          rw [hbe] at hbi
                          simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                            not_contains_iff] at hbi
                          simp only [evalBase, hrel v (by simp)]
                          rw [← bindParams_get_of_not_mem hbp v hbi.1.1]; exact hbv1
                    -- Run `execHoistedLoads_star_aux` on `preheader`
                    obtain ⟨xmms', hstar_loads, hsz2', hxm_out, hxm_in⟩ :=
                      execHoistedLoads_star_aux (q' := optProgram q) (f' := applyPlan f plan)
                        (plan := plan) (rest := rest2) (mem := m1) (ctx := ctx) (baseVal := baseVal)
                        (fun _ _ => trivial) (fun _ _ => hpre_blk)
                        [] plan.rows { fr2 with label := preheaderLabel plan, pos := 0, env := ρ2 } xs2
                        hqf' rfl rfl rfl vp.regsDistinct hbv2 hsz2 hreadable
                    -- Jump from `preheader` to `mapLabel header` with `plan.entryArgs`
                    obtain ⟨ρ2', hbp2, hrel'⟩ := bindParams_envRel hrel hbp
                    have hhdr_blk' := applyPlan_get_mapLabel vp vp.getHdr
                    have hstep_jmp : Xv.step (optProgram q)
                        { mem := m1, ctx, xmms := xmms',
                          stack := { fr2 with label := preheaderLabel plan, pos := plan.rows.length, env := ρ2 } :: rest2 } =
                        .next { mem := m1, ctx, xmms := xmms',
                                stack := { fr2 with label := mapLabel plan.header plan.exitTarget false plan.header,
                                                    pos := 0, env := ρ2' } :: rest2 } false := by
                      unfold Xv.step
                      have hnlt : ¬ plan.rows.length < (mkPreheader plan).body.size := by
                        simp [mkPreheader, hoistedLoads]
                      simp only [hqf', hpre_blk, hnlt, ↓reduceDIte]
                      simp only [mkPreheader, takeEdge, hg]
                      rw [hg] at hhdr_blk'
                      rw [← hargs, hra2, hhdr_blk']
                      have hpar : (rewriteOrigBlock plan plan.header vp.hdrBlk).params = vp.hdrBlk.params := rfl
                      simp only [hpar, hbp2]
                      have hlt_ph : ¬ mapLabel plan.header plan.exitTarget false plan.header ≤ preheaderLabel plan := by
                        rw [mapLabel_false_eq, preheaderLabel]; simp [hg, vp.hdrLtExit]
                      simp [hlt_ph]
                    let s2_mid : State :=
                      { mem := m1, ctx, xmms := xs2,
                        stack := { fr2 with label := preheaderLabel plan, pos := 0, env := ρ2 } :: rest2 }
                    let s2_end : State :=
                      { mem := m1, ctx, xmms := xmms',
                        stack := { fr2 with label := mapLabel plan.header plan.exitTarget false plan.header,
                                            pos := 0, env := ρ2' } :: rest2 }
                    refine ⟨s2_end, s2_mid, ?_, hstar_loads.trans (.single hstep_jmp), rfl, hsz1, hsz2', hrest, ?_⟩
                    · unfold takeEdge; rw [hrew_p, hpre_blk, htick_p, htick0]; rfl
                    · simp only [hqf, hopt]
                      refine ⟨vp, .inLoop baseVal vp.hdrBlk (hhdr ▸ vp.hdrInBody)
                        (by rw [hhdr]; exact vp.getHdr) (Nat.zero_le _) hfn2 hdsts2 (by rw [hhdr, hg])
                        rfl (fun x => hrel' x (by simp)) hbv1 (memEqOutside_refl _ _ _)
                        (fun x hx => (hxm_out x hx).trans (hxm x hx)) hxm_in hwritable⟩

private theorem inLoop_takeEdge_step {q : VProgram} {f : Func VReg} {plan : LoopPlan}
    (vp : ValidPlan f plan) {fr1 fr2 : Frame} {rest1 rest2 : List Frame}
    {m1 m2 : Memory} {xs1 xs2 : X86.Xmms} {ctx baseVal : Word} {ρ1 ρ2 : Env} {e : Edge VReg}
    {s1' : State} {b : Bool}
    (hqf : q.funcs[fr1.fn]? = some f)
    (hopt : optPlan? f = some plan)
    (hlab : fr1.label ∈ plan.bodyBlocks)
    (hfn2 : fr2.fn = fr1.fn)
    (hdsts2 : fr2.dsts = fr1.dsts)
    (hlab2 : fr2.label = mapLabel plan.header plan.exitTarget plan.guarded fr1.label)
    (henv : ∀ x : VReg, ρ2[x]? = ρ1[x]?)
    (hbv : evalBase ρ1 ctx plan.base = some baseVal)
    (hmem : memEqOutside plan.rows baseVal m1 m2)
    (hsz1 : xs1.size = 16) (hsz2 : xs2.size = 16)
    (hxm : ∀ x, x ∉ plan.rows.map (·.reg) → xs2.get x = xs1.get x)
    (hrows : ∀ r ∈ plan.rows, xs2.get r.reg = some (m1.read128 (rowAddr baseVal r.disp)))
    (hwrit : ∀ r ∈ plan.rows, r.modified = true → Memory.rangeAllowed m1.writable (rowAddr baseVal r.disp) 16 = true)
    (hrest : ListRel (CallerRel q) rest1 rest2)
    (he_valid : e.target ∈ plan.bodyBlocks ∨ (e.target = plan.exitTarget ∧ e.args = plan.exitArgs))
    (hte : takeEdge f { mem := m1, ctx, xmms := xs1, stack := fr1 :: rest1 } fr1 rest1 ρ1 e = .next s1' b) :
    ∃ s2' s2_mid,
      takeEdge (applyPlan f plan) { mem := m2, ctx, xmms := xs2, stack := fr2 :: rest2 }
        fr2 rest2 ρ2 (rewriteEdge plan fr1.label e) = .next s2_mid b ∧
      Sem.Star (Xv.step (optProgram q)) s2_mid 0 s2' ∧
      StateRel q s1' s2' := by
  unfold takeEdge at hte
  cases hra : readAll ρ1 e.args with
  | none => simp [hra] at hte
  | some vals =>
      cases htb : f.blocks[e.target]? with
      | none => simp [hra, htb] at hte
      | some tblk =>
          cases hbp : Lir.bindParams ρ1 tblk.params vals with
          | none => simp [hra, htb, hbp] at hte
          | some ρ1' =>
              simp only [hra, htb, hbp, Sem.Step.next.injEq] at hte
              obtain ⟨rfl, rfl⟩ := hte
              have hra2 : readAll ρ2 e.args = some vals := by
                rw [readAll_envRel (dead := []) (fun x _ => henv x) (fun _ _ => by simp)]; exact hra
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hopt).2]
              obtain ⟨ρ2', hbp2, hrel'⟩ := bindParams_envRel (dead := []) (fun x _ => henv x) hbp
              rcases he_valid with htin | ⟨htex, hargs⟩
              · -- Internal loop edge (stays inside `plan.bodyBlocks`, forward or back-edge)
                have hne_ex : e.target ≠ plan.exitTarget := fun heq => vp.exitNotInBody (heq ▸ htin)
                have hrew : rewriteEdge plan fr1.label e =
                    { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target } :=
                  rewriteEdge_in_normal hlab hne_ex
                have htb' := applyPlan_get_mapLabel vp htb
                have htick : decide (mapLabel plan.header plan.exitTarget plan.guarded e.target ≤ fr2.label) =
                    decide (e.target ≤ fr1.label) := by
                  rw [hlab2]; exact decide_eq_decide.mpr (mapLabel_le_iff vp.hdrLtExit e.target fr1.label)
                have hbv' : evalBase ρ1' ctx plan.base = some baseVal := by
                  cases hbe : plan.base with
                  | ctx => rw [hbe] at hbv; exact hbv
                  | r v =>
                      rw [hbe] at hbv
                      obtain ⟨b0, hb0, _, hbi, _, _⟩ := vp.loopBlocks e.target htin
                      have hbeq : b0 = tblk := Option.some.inj (hb0.symm.trans htb); subst b0
                      rw [hbe] at hbi
                      simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                        not_contains_iff] at hbi
                      simp only [evalBase, bindParams_get_of_not_mem hbp v hbi.1.1]; exact hbv
                let s2_in : State :=
                  { mem := m2, ctx, xmms := xs2,
                    stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded e.target,
                                        pos := 0, env := ρ2' } :: rest2 }
                refine ⟨s2_in, s2_in, ?_, .refl _, rfl, hsz1, hsz2, hrest, ?_⟩
                · unfold takeEdge
                  simp only [hrew, hra2, htb']
                  have hpar : (rewriteOrigBlock plan e.target tblk).params = tblk.params := rfl
                  rw [hpar, hbp2, htick]
                · simp only [hqf, hopt]
                  exact ⟨vp, .inLoop baseVal tblk htin htb (Nat.zero_le _) hfn2 hdsts2 rfl rfl
                    (fun x => hrel' x (by simp)) hbv' hmem hxm hrows hwrit⟩
              · -- Loop exit edge: `fr1.label → exitSink`, run `sunkStores`, jump `exitSink → mapLabel exitTarget`!
                have hrew : rewriteEdge plan fr1.label e = { target := exitSinkLabel plan, args := [] } :=
                  rewriteEdge_in_exit hlab htex
                have hlt_ex : fr1.label < plan.exitTarget := (vp.bodyInRange fr1.label hlab).2
                have htick0 : decide (e.target ≤ fr1.label) = false := by
                  rw [htex]; exact decide_eq_false (Nat.not_le_of_lt hlt_ex)
                have htick_sink : decide (exitSinkLabel plan ≤ fr2.label) = false := by
                  rw [hlab2]
                  have hge_hdr := (vp.bodyInRange fr1.label hlab).1
                  have hml : mapLabel plan.header plan.exitTarget plan.guarded fr1.label =
                      fr1.label + preInsertCount plan.guarded := by
                    simp [mapLabel, Nat.not_lt_of_ge hge_hdr, hlt_ex]
                  rw [hml, exitSinkLabel]
                  exact decide_eq_false (Nat.not_le_of_lt (Nat.add_lt_add_right hlt_ex _))
                have hsink_blk := applyPlan_get_exitSink vp
                have hbv2 : evalBase ρ2 ctx plan.base = some baseVal := by
                  cases hbe : plan.base with
                  | ctx => rw [hbe] at hbv; exact hbv
                  | r v => simp only [evalBase, henv]; rw [hbe] at hbv; exact hbv
                -- Run `execSunkStores_star_aux` restoring `s2'.mem = m1`!
                have hstar_stores := execSunkStores_star_aux (q' := optProgram q) (f' := applyPlan f plan)
                  (plan := plan) (rest := rest2) (m1 := m1) (xmms := xs2) (ctx := ctx) (baseVal := baseVal)
                  (fun _ _ => hsink_blk) [] (modRows plan.rows)
                  { fr2 with label := exitSinkLabel plan, pos := 0, env := ρ2 } m2
                  hqf' rfl rfl rfl hbv2 hmem.1 hmem.2.1
                  (fun p hout => hmem.2.2 p (fun r hr hmod i hi =>
                    hout r (by unfold modRows; exact List.mem_filter.mpr ⟨hr, hmod⟩) i hi))
                  (fun r hr => by
                    unfold modRows at hr; obtain ⟨hrm, hmod⟩ := List.mem_filter.mp hr
                    exact ⟨hrows r hrm, hwrit r hrm hmod⟩)
                -- Step `exitSink → mapLabel exitTarget` with `plan.exitArgs` (0 ticks!)
                have htb_ex : (applyPlan f plan).blocks[mapLabel plan.header plan.exitTarget plan.guarded plan.exitTarget]? =
                    some (rewriteOrigBlock plan plan.exitTarget tblk) := by
                  have h := applyPlan_get_mapLabel vp htb; rw [htex] at h; exact h
                have hstep_jmp : Xv.step (optProgram q)
                    { mem := m1, ctx, xmms := xs2,
                      stack := { fr2 with label := exitSinkLabel plan, pos := (sunkStores plan).size, env := ρ2 } :: rest2 } =
                    .next { mem := m1, ctx, xmms := xs2,
                            stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded e.target,
                                                pos := 0, env := ρ2' } :: rest2 } false := by
                  unfold Xv.step
                  have hnlt : ¬ (sunkStores plan).size < (mkExitSink plan).body.size := Nat.lt_irrefl _
                  simp only [hqf', hsink_blk, hnlt, ↓reduceDIte]
                  simp only [mkExitSink, takeEdge]
                  rw [← hargs, hra2, htb_ex]
                  have hpar : (rewriteOrigBlock plan plan.exitTarget tblk).params = tblk.params := rfl
                  simp only [hpar, hbp2]
                  have hlt_se : ¬ mapLabel plan.header plan.exitTarget plan.guarded plan.exitTarget ≤ exitSinkLabel plan := by
                    rw [exitSinkLabel]; simp [mapLabel, Nat.not_lt_of_ge (Nat.le_of_lt vp.hdrLtExit), Nat.lt_irrefl]
                  simp [hlt_se, htex]
                let s2_mid : State :=
                  { mem := m2, ctx, xmms := xs2,
                    stack := { fr2 with label := exitSinkLabel plan, pos := 0, env := ρ2 } :: rest2 }
                let s2_end : State :=
                  { mem := m1, ctx, xmms := xs2,
                    stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded e.target,
                                        pos := 0, env := ρ2' } :: rest2 }
                refine ⟨s2_end, s2_mid, ?_, hstar_stores.trans (.single hstep_jmp), rfl, hsz1, hsz2, hrest, ?_⟩
                · unfold takeEdge; rw [hrew, hsink_blk, htick_sink, htick0]; rfl
                · simp only [hqf, hopt]
                  exact ⟨vp, .outside (htex ▸ vp.exitNotInBody) hfn2 hdsts2 rfl rfl
                    (fun x _ => hrel' x (by simp)) rfl hxm⟩

/-! ### Main induction: `reaches_sim` -/

private theorem reaches_sim (q : VProgram) {s1 : State} {k : Nat} {res : Lir.Outcome}
    (h : Sem.Reaches (Xv.step q) s1 k res) (hne : res ≠ .stuck) :
    ∀ {s2 : State}, StateRel q s1 s2 → Sem.Reaches (Xv.step (optProgram q)) s2 k res := by
  induction h with
  | final hf =>
      intro s2 hm
      exact .final (optFunc_final_match hm hf hne)
  | @free s1 s1' _ _ hstep hrest ih =>
      intro s2 hm
      obtain ⟨hctx, hsz1, hsz2, hstk⟩ := hm
      cases hs1 : s1.stack with
      | nil => unfold Xv.step at hstep; simp [hs1] at hstep
      | cons fr1 rest1 =>
      rw [hs1] at hstk
      cases hs2 : s2.stack with
      | nil => rw [hs2] at hstk; exact False.elim hstk
      | cons fr2 rest2 =>
      rw [hs2] at hstk
      obtain ⟨hrest_rel, htop⟩ := hstk
      cases hqf : q.funcs[fr1.fn]? with
      | none => unfold Xv.step at hstep; simp [hs1, hqf] at hstep
      | some f =>
      simp only [hqf] at htop
      cases hop : optPlan? f with
      | none =>
          simp only [hop] at htop
          obtain ⟨hfr_eq, hmem, hxm⟩ := htop; subst fr2
          have hqf' : (optProgram q).funcs[fr1.fn]? = some f := by
            rw [optProgram_getFunc, hqf, Option.map_some, optFunc_eq_of_optPlan?_none hop]
          cases hblk : f.blocks[fr1.label]? with
          | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
          | some blk =>
          by_cases hlt : fr1.pos < blk.body.size
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases hi : blk.body[fr1.pos]'hlt with
            | call g args rets =>
                simp only [hi] at hstep; split at hstep <;> cases hstep
            | _ =>
                simp only [hi] at hstep
                cases hex : (blk.body[fr1.pos]'hlt).execXmm fr1.env s1.xmms s1.mem s1.ctx (ExternSpec.defaultEnv q.externs) with
                | none => rw [hi] at hex; rw [hex] at hstep; cases hstep
                | some tr =>
                    obtain ⟨ρ1', xs1', m1'⟩ := tr
                    rw [hi] at hex; rw [hex] at hstep
                    simp only [Sem.Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                    have hstep2 : Xv.step (optProgram q) s2 =
                        .next { s2 with mem := m1', xmms := xs1',
                                        stack := { fr1 with pos := fr1.pos + 1, env := ρ1' } :: rest2 } false := by
                      unfold Xv.step
                      simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, hi, hmem, hxm, hctx, optProgram_externs, hex]
                    have hsz' : xs1'.size = 16 := inst_execXmm_size hsz1 hex
                    exact .free hstep2 (ih hne ⟨hctx, hsz', hsz', hrest_rel, by simp [hqf, hop]⟩)
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases ht : blk.term with
            | fail _ | trap => simp only [ht] at hstep; cases hstep
            | tail _ _ => simp only [ht] at hstep; split at hstep <;> cases hstep
            | jmp e =>
                simp only [ht] at hstep
                unfold takeEdge at hstep
                cases hra : readAll fr1.env e.args with
                | none => simp only [hra] at hstep; cases hstep
                | some vals =>
                    simp only [hra] at hstep
                    cases htb : f.blocks[e.target]? with
                    | none => simp only [htb] at hstep; cases hstep
                    | some tblk =>
                        simp only [htb] at hstep
                        cases hbp : Lir.bindParams fr1.env tblk.params vals with
                        | none => simp only [hbp] at hstep; cases hstep
                        | some ρ1' =>
                            simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            obtain ⟨rfl, htk⟩ := hstep
                            have hstep2 : Xv.step (optProgram q) s2 =
                                .next { s2 with stack := { fr1 with label := e.target, pos := 0, env := ρ1' } :: rest2 } false := by
                              unfold Xv.step; simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, takeEdge, hra, htb, hbp, htk]
                            exact .free hstep2 (ih hne ⟨hctx, hsz1, hsz2, hrest_rel, by simp [hqf, hop, hmem, hxm]⟩)
            | jcc p pargs defs c t e =>
                simp only [ht] at hstep
                cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                | none => simp only [hj] at hstep; cases hstep
                | some tr =>
                    obtain ⟨ρ1, m1', taken⟩ := tr; simp only [hj] at hstep
                    unfold takeEdge at hstep
                    cases hra : readAll ρ1 (if taken then t else e).args with
                    | none => simp only [hra] at hstep; cases hstep
                    | some vals =>
                        simp only [hra] at hstep
                        cases htb : f.blocks[(if taken then t else e).target]? with
                        | none => simp only [htb] at hstep; cases hstep
                        | some tblk =>
                            simp only [htb] at hstep
                            cases hbp : Lir.bindParams ρ1 tblk.params vals with
                            | none => simp only [hbp] at hstep; cases hstep
                            | some ρ1' =>
                                simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                obtain ⟨rfl, htk⟩ := hstep
                                have hstep2 : Xv.step (optProgram q) s2 =
                                    .next { s2 with mem := m1',
                                                    stack := { fr1 with label := (if taken then t else e).target, pos := 0, env := ρ1' } :: rest2 } false := by
                                  unfold Xv.step
                                  simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hmem, hctx, hj, takeEdge, hra, htb, hbp, htk]
                                exact .free hstep2 (ih hne ⟨hctx, hsz1, hsz2, hrest_rel, by simp [hqf, hop, hxm]⟩)
            | ret vs =>
                simp only [ht] at hstep
                cases hra : readAll fr1.env vs with
                | none => simp only [hra] at hstep; cases hstep
                | some vals =>
                    simp only [hra] at hstep
                    cases hrest_rel with
                    | nil => cases hstep
                    | @cons c1 c2 r1' r2' hc hrest' =>
                        cases hbp : Lir.bindParams c1.env c1.dsts vals with
                        | none => simp only [hbp] at hstep; cases hstep
                        | some ρ1' =>
                            simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            obtain ⟨rfl, _⟩ := hstep
                            obtain ⟨ρ2', hbp2, hctop⟩ := CallerRel_to_top hc s1.mem s1.ctx hbp
                            have hstep2 : Xv.step (optProgram q) s2 =
                                .next { s2 with xmms := X86.Xmms.empty,
                                                stack := { c2 with env := ρ2', dsts := [] } :: r2' } false := by
                              unfold Xv.step; simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hra, hbp2]
                            refine .free hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty, hrest', ?_⟩)
                            cases hcf : q.funcs[c1.fn]? with
                            | none => simp only [hcf] at hctop; exact ⟨hctop, hmem, rfl⟩
                            | some cf =>
                                simp only [hcf] at hctop
                                cases hcop : optPlan? cf with
                                | none => simp only [hcop] at hctop; simp [hcop, hctop, hmem]
                                | some cplan => simp only [hcop] at hctop ⊢; rw [hmem]; exact hctop
      | some plan =>
          simp only [hop] at htop
          obtain ⟨vp, hpr⟩ := htop
          cases hpr with
          | outside hnot hfn2 hdsts2 hlab2 hpos2 hrel hmem hxm =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              cases hblk : f.blocks[fr1.label]? with
              | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
              | some blk =>
              have hlt_blk : fr1.label < f.blocks.size := by
                cases Nat.lt_or_ge fr1.label f.blocks.size with
                | inl h => exact h
                | inr hge => rw [Array.getElem?_eq_none hge] at hblk; cases hblk
              obtain ⟨b0, hb0, hed_ext, hvec_ext⟩ := vp.extBlocks fr1.label hlt_blk hnot
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                  some (rewriteOrigBlock plan fr1.label blk) := by
                rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
              have hbody_eq : (rewriteOrigBlock plan fr1.label blk).body = blk.body :=
                rewriteOrigBlock_body_out hnot
              have hno_dead : ∀ x ∈ blockAllUses blk, x ∉ deadParamsOf f plan := by
                intro x hx
                rw [deadParamsOf_valid vp]
                cases hg : plan.guarded with
                | false => simp
                | true =>
                    simp only [↓reduceIte]
                    intro hxp
                    exact (vp.guardedMode hg).2.2.2.2.2 fr1.label hlt_blk hnot blk hblk x hxp hx
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call g args rets =>
                    simp only [hi] at hstep; split at hstep <;> cases hstep
                | _ =>
                    simp only [hi] at hstep
                    cases hex : (blk.body[fr1.pos]'hlt).execXmm fr1.env s1.xmms s1.mem s1.ctx (ExternSpec.defaultEnv q.externs) with
                    | none => rw [hi] at hex; rw [hex] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', xs1', m1'⟩ := tr
                        rw [hi] at hex; rw [hex] at hstep
                        simp only [Sem.Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                        have him := Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
                        have hi_uses : ∀ x ∈ (blk.body[fr1.pos]'hlt).uses, x ∉ deadParamsOf f plan :=
                          fun x hx => hno_dead x (by
                            unfold blockAllUses
                            exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_, him, hx⟩)))))
                        have hi_vec : ∀ vi, blk.body[fr1.pos]'hlt = .vec vi →
                            ∀ x ∈ vecInstReadXmms vi, x ∉ plan.rows.map (·.reg) := by
                          intro vi hvi
                          have hve := hvec_ext _ him
                          rw [hvi] at hve; exact hve
                        obtain ⟨ρ2', xs2', hex2, hrel', hsz1', hsz2', hxm'⟩ :=
                          inst_execXmm_outside hrel hsz1 hsz2 hxm hi_uses hi_vec
                            (by rw [hi]; exact hex)
                        have hlt2 : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                          rw [hbody_eq, hpos2]; exact hlt
                        have hget2 : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt2 =
                            blk.body[fr1.pos]'hlt := by
                          simp only [hbody_eq, hpos2]
                        have hstep2 : Xv.step (optProgram q) s2 =
                            .next { s2 with mem := m1', xmms := xs2',
                                            stack := { fr2 with pos := fr2.pos + 1, env := ρ2' } :: rest2 } false := by
                          unfold Xv.step
                          simp only [hs2, hqf', hblk', hlt2, ↓reduceDIte, hget2, optProgram_externs]
                          rw [hi] at hex2 ⊢; dsimp only; rw [hmem, hctx, hex2]
                        refine .free hstep2 (ih hne ⟨hctx, hsz1', hsz2', hrest_rel, ?_⟩)
                        simp only [hqf, hop]
                        exact ⟨vp, .outside hnot hfn2 hdsts2 hlab2 (by dsimp; rw [hpos2]) hrel' rfl hxm'⟩
              · have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [hbody_eq, hpos2]; exact hlt
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | fail _ | trap => simp only [ht] at hstep; cases hstep
                | tail _ _ => simp only [ht] at hstep; split at hstep <;> cases hstep
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_ext e (by simp [ht, Term.edges])
                    have he_u : ∀ x ∈ e.args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.edgeUses, Term.edges, hx])
                    have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                        fr1 rest1 fr1.env e = .next s1' false := by
                      cases s1; simp only at hs1; subst hs1; exact hstep
                    obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                      outside_takeEdge_step vp hqf hop hnot hfn2 hdsts2 hlab2 hrel hsz1 hsz2 hxm
                        hrest_rel he_v he_u hte hrest hne
                    have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid false := by
                      cases s2; simp only at hs2 hmem hctx; subst hs2 hmem hctx
                      unfold Xv.step; simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                      simp only [rewriteOrigBlock, rewriteTerm, ht]
                      exact hte2
                    exact .free hstep2 ((ih hne hrel').star hstar)
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        have hpu : ∀ x ∈ xargsRegs pargs, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                        obtain ⟨ρ2', hj2, hrel'⟩ := execJcc_envRel hrel hpu hj
                        have he_v := hed_ext (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have he_u : ∀ x ∈ (if taken then t else e).args, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by
                            unfold blockAllUses
                            apply List.mem_append.mpr; right
                            rw [ht]; simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil,
                              List.append_nil, List.mem_append]
                            cases taken
                            · exact .inr hx
                            · exact .inl hx)
                        have hte : takeEdge f { mem := m1', ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                            fr1 rest1 ρ1' (if taken then t else e) = .next s1' false := by
                          cases s1; simp only at hs1; subst hs1; exact hstep
                        obtain ⟨s2', s2_mid, hte2, hstar, hrel''⟩ :=
                          outside_takeEdge_step vp hqf hop hnot hfn2 hdsts2 hlab2 hrel' hsz1 hsz2 hxm
                            hrest_rel he_v he_u hte hrest hne
                        have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid false := by
                          cases s2; simp only at hs2 hmem hctx; subst hs2 hmem hctx
                          unfold Xv.step
                          simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                          simp only [rewriteOrigBlock, rewriteTerm, ht, hj2]
                          cases taken <;> exact hte2
                        exact .free hstep2 ((ih hne hrel'').star hstar)
                | ret vs =>
                    simp only [ht] at hstep
                    have hvu : ∀ x ∈ vs, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                    cases hra : readAll fr1.env vs with
                    | none => simp only [hra] at hstep; cases hstep
                    | some vals =>
                        simp only [hra] at hstep
                        cases hrest_rel with
                        | nil => cases hstep
                        | @cons c1 c2 r1' r2' hc hrest' =>
                            cases hbp : Lir.bindParams c1.env c1.dsts vals with
                            | none => simp only [hbp] at hstep; cases hstep
                            | some ρ1' =>
                                simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                obtain ⟨rfl, _⟩ := hstep
                                obtain ⟨ρ2', hbp2, hctop⟩ := CallerRel_to_top hc s1.mem s1.ctx hbp
                                have hstep2 : Xv.step (optProgram q) s2 =
                                    .next { s2 with xmms := X86.Xmms.empty,
                                                    stack := { c2 with env := ρ2', dsts := [] } :: r2' } false := by
                                  unfold Xv.step
                                  simp only [hs2, hqf', hblk', hnlt2, ↓reduceDIte]
                                  simp only [rewriteOrigBlock, rewriteTerm, ht, readAll_envRel hrel hvu, hra, hbp2]
                                refine .free hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty, hrest', ?_⟩)
                                cases hcf : q.funcs[c1.fn]? with
                                | none => simp only [hcf] at hctop; exact ⟨hctop, hmem, rfl⟩
                                | some cf =>
                                    simp only [hcf] at hctop
                                    cases hcop : optPlan? cf with
                                    | none => simp only [hcop] at hctop; simp [hcop, hctop, hmem]
                                    | some cplan => simp only [hcop] at hctop ⊢; rw [hmem]; exact hctop
          | atGuard hg hlab1 hpos1 hfn2 hdsts2 hlab2 hpos2 hsub hrel_g hbind hmem hxm =>
              -- Mode 2: `s1` is at `(header, 0)`, `s2` is at `(entryGuard, 0)`!
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              obtain ⟨hbe, hdp, hex0, hlt_eb, ⟨p, pargs, c, t, e, hterm, hstack, hnm, hbr⟩, _⟩ := vp.guardedMode hg
              have hblk : f.blocks[fr1.label]? = some vp.hdrBlk := by rw [hlab1]; exact vp.getHdr
              have hnlt1 : ¬ fr1.pos < vp.hdrBlk.body.size := by
                rw [Array.isEmpty_iff.mp hbe]; simp
              unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hnlt1, ↓reduceDIte, hterm] at hstep
              cases hj : execJcc p pargs [] c fr1.env s1.mem s1.ctx with
              | none => simp only [hj] at hstep; cases hstep
              | some tr =>
                  obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                  obtain ⟨hm1_eq, hρ1_eq, hj_guard⟩ := execJcc_subst_eq hstack hnm hsub hj
                  subst hm1_eq; subst hρ1_eq
                  have heg_blk : (applyPlan f plan).blocks[fr2.label]? =
                      some (mkEntryGuard vp.hdrBlk plan) := by rw [hlab2]; exact applyPlan_get_entryGuard vp hg
                  have hnlt2 : ¬ fr2.pos < (mkEntryGuard vp.hdrBlk plan).body.size := by simp [mkEntryGuard]
                  have hte_eq : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                      fr1 rest1 fr1.env (if taken then t else e) = .next s1' false := by
                    cases s1; simp only at hs1; subst hs1; exact hstep
                  unfold takeEdge at hte_eq
                  have hexit_or_body : (if taken then t else e) = { target := plan.exitTarget, args := [] } ∨
                      (if taken then t else e) = { target := plan.entryBody, args := [] } := by
                    rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases taken <;> simp
                  have hguard_branch :
                      ((if taken then t else e) = { target := plan.exitTarget, args := [] } ∧
                        (if taken then (if t.target == plan.exitTarget then ({ target := exitBypassLabel plan, args := [] } : Edge VReg) else { target := preheaderLabel plan, args := [] })
                         else (if t.target == plan.exitTarget then ({ target := preheaderLabel plan, args := [] } : Edge VReg) else { target := exitBypassLabel plan, args := [] })) =
                        { target := exitBypassLabel plan, args := [] }) ∨
                      ((if taken then t else e) = { target := plan.entryBody, args := [] } ∧
                        (if taken then (if t.target == plan.exitTarget then ({ target := exitBypassLabel plan, args := [] } : Edge VReg) else { target := preheaderLabel plan, args := [] })
                         else (if t.target == plan.exitTarget then ({ target := preheaderLabel plan, args := [] } : Edge VReg) else { target := exitBypassLabel plan, args := [] })) =
                        { target := preheaderLabel plan, args := [] }) := by
                    have hne_eb : plan.entryBody ≠ plan.exitTarget :=
                      fun heq => vp.exitNotInBody (heq ▸ vp.entryBodyInBody)
                    rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases taken <;>
                      simp [beq_false_of_ne hne_eb]
                  rcases hguard_branch with ⟨hbr_ex, hg_ex⟩ | ⟨hbr_eb, hg_eb⟩
                  · -- Zero-trip branch! `s1`: `header → exitTarget`; `s2`: `entryGuard → exitBypass → mapLabel exitTarget`!
                    rw [hbr_ex] at hte_eq
                    cases htb : f.blocks[plan.exitTarget]? with
                    | none => rw [htb] at hte_eq; simp [readAll] at hte_eq
                    | some tblk =>
                        rw [htb] at hte_eq; simp only [readAll, List.mapM_nil, Option.pure_def] at hte_eq
                        cases hbp : Lir.bindParams fr1.env tblk.params [] with
                        | none => rw [hbp] at hte_eq; cases hte_eq
                        | some ρ1_ex =>
                            rw [hbp] at hte_eq; simp only [Sem.Step.next.injEq] at hte_eq
                            obtain ⟨rfl, _⟩ := hte_eq
                            have hparams0 : tblk.params = [] := by
                              have := bindParams_length_eq hbp; exact List.eq_nil_of_length_eq_zero this
                            have hρ1_ex : ρ1_ex = fr1.env := by rw [hparams0] at hbp; exact (Option.some.inj hbp).symm
                            subst hρ1_ex
                            have hstep2_1 : Xv.step (optProgram q) s2 =
                                .next { s2 with stack := { fr2 with label := exitBypassLabel plan, pos := 0 } :: rest2 } false := by
                              unfold Xv.step
                              simp only [hs2, hqf', heg_blk, hnlt2, ↓reduceDIte]
                              simp only [mkEntryGuard, hterm, hmem, hctx, hj_guard]
                              rw [hg_ex]; unfold takeEdge
                              rw [applyPlan_get_exitBypass vp hg]
                              have hlt_b : ¬ exitBypassLabel plan ≤ fr2.label := by
                                rw [hlab2, entryGuardLabel, exitBypassLabel]
                                exact Nat.not_le_of_lt (Nat.lt_succ_self _)
                              simp [mkExitBypass, readAll, Lir.bindParams, hlt_b]
                            have hstep2_2 : Xv.step (optProgram q)
                                { s2 with stack := { fr2 with label := exitBypassLabel plan, pos := 0 } :: rest2 } =
                                .next { s2 with stack := { fr2 with label := mapLabel plan.header plan.exitTarget true plan.exitTarget, pos := 0 } :: rest2 } false := by
                              unfold Xv.step
                              simp only [hqf', applyPlan_get_exitBypass vp hg, mkExitBypass,
                                Array.size_empty, Nat.not_lt_zero, ↓reduceDIte, takeEdge, readAll,
                                List.mapM_nil, Option.pure_def, hg]
                              have htb' := applyPlan_get_mapLabel vp htb
                              rw [hg] at htb'; rw [htb']
                              have hlt_e : ¬ mapLabel plan.header plan.exitTarget true plan.exitTarget ≤ exitBypassLabel plan := by
                                rw [mapLabel_true_eq, exitBypassLabel]
                                have hlt_he : plan.header < plan.exitTarget := vp.hdrLtExit
                                simp only [eq_false (Nat.not_lt_of_ge (Nat.le_of_lt hlt_he)),
                                  eq_false (Nat.lt_irrefl _), ↓reduceIte]
                                exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_right hlt_he 1)
                                  (Nat.add_le_add_left (by decide : 1 ≤ 4) _))
                              have hpar : (rewriteOrigBlock plan plan.exitTarget tblk).params = tblk.params := rfl
                              simp only [hpar, hparams0, Lir.bindParams, hlt_e, decide_false]
                            refine .free hstep2_1 (.free hstep2_2 (ih hne ⟨hctx, hsz1, hsz2, hrest_rel, ?_⟩))
                            simp only [hqf, hop]
                            exact ⟨vp, .outside vp.exitNotInBody hfn2 hdsts2 (by rw [hg]) rfl
                              (by rw [deadParamsOf_valid vp, hg]; exact hrel_g) hmem hxm⟩
                  · -- Loop-entry branch! `s1`: `header → entryBody`; `s2`: `entryGuard → preheader → hoistedLoads → mapLabel header → mapLabel entryBody`!
                    rw [hbr_eb] at hte_eq
                    rw [vp.getEntry] at hte_eq
                    simp only [readAll, List.mapM_nil, Option.pure_def] at hte_eq
                    cases hbp : Lir.bindParams fr1.env vp.entryBlk.params [] with
                    | none => rw [hbp] at hte_eq; cases hte_eq
                    | some ρ1_eb =>
                        rw [hbp] at hte_eq; simp only [Sem.Step.next.injEq] at hte_eq
                        obtain ⟨rfl, _⟩ := hte_eq
                        have hparams0 : vp.entryBlk.params = [] := by
                          have := bindParams_length_eq hbp; exact List.eq_nil_of_length_eq_zero this
                        have hρ1_eb : ρ1_eb = fr1.env := by rw [hparams0] at hbp; exact (Option.some.inj hbp).symm
                        subst hρ1_eb
                        -- Use `entryBody_mem_ok` on `hrest`!
                        obtain ⟨baseVal, hbv1, hreadable, hwritable⟩ :=
                          entryBody_mem_ok (fr := { fr1 with label := plan.entryBody, pos := 0 })
                            vp hqf rfl rfl hrest hne
                        have hbv2 : evalBase fr2.env s1.ctx plan.base = some baseVal := by
                          cases hbe : plan.base with
                          | ctx => rw [hbe] at hbv1; exact hbv1
                          | r v =>
                              rw [hbe] at hbv1
                              obtain ⟨b0, hb0, _, hbi, _, _⟩ := vp.loopBlocks plan.header vp.hdrInBody
                              have hbeq : b0 = vp.hdrBlk := Option.some.inj (hb0.symm.trans vp.getHdr); subst hbeq
                              rw [hbe] at hbi
                              simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                                not_contains_iff] at hbi
                              simp only [evalBase, hrel_g v hbi.1.1]; exact hbv1
                        -- Step 1: `entryGuard → preheader` (0 ticks)
                        have hstep2_1 : Xv.step (optProgram q) s2 =
                            .next { mem := s1.mem, ctx := s1.ctx, xmms := s2.xmms,
                                    stack := { fr2 with label := preheaderLabel plan, pos := 0 } :: rest2 } false := by
                          cases s2; simp only at hs2 hmem hctx; subst hs2 hmem hctx
                          unfold Xv.step
                          simp only [hqf', heg_blk, hnlt2, ↓reduceDIte]
                          simp only [mkEntryGuard, hterm, hj_guard]
                          rw [hg_eb]; unfold takeEdge
                          rw [applyPlan_get_preheader vp]
                          have hlt_p : ¬ preheaderLabel plan ≤ fr2.label := by
                            rw [hlab2, entryGuardLabel, preheaderLabel, hg]; simp
                          simp [mkPreheader, readAll, Lir.bindParams, hlt_p]
                        -- Step 2: `hoistedLoads` in `preheader` (0 ticks)
                        obtain ⟨xmms', hstar_loads, hsz2', hxm_out, hxm_in⟩ :=
                          execHoistedLoads_star_aux (q' := optProgram q) (f' := applyPlan f plan)
                            (plan := plan) (rest := rest2) (mem := s1.mem) (ctx := s1.ctx) (baseVal := baseVal)
                            (fun _ _ => trivial) (fun _ _ => applyPlan_get_preheader vp)
                            [] plan.rows { fr2 with label := preheaderLabel plan, pos := 0 } s2.xmms
                            hqf' rfl rfl rfl vp.regsDistinct hbv2 hsz2 hreadable
                        -- Step 3: `preheader → mapLabel header` with `plan.entryArgs` (0 ticks), healing `env`!
                        obtain ⟨entryVals, hra_ent, ρ2_hdr, hbp_hdr, hheal⟩ := hbind
                        have hhdr_blk' := applyPlan_get_mapLabel vp vp.getHdr
                        have hstep2_3 : Xv.step (optProgram q)
                            { mem := s1.mem, ctx := s1.ctx, xmms := xmms',
                              stack := { fr2 with label := preheaderLabel plan, pos := plan.rows.length } :: rest2 } =
                            .next { mem := s1.mem, ctx := s1.ctx, xmms := xmms',
                                    stack := { fr2 with label := mapLabel plan.header plan.exitTarget true plan.header,
                                                        pos := 0, env := ρ2_hdr } :: rest2 } false := by
                          unfold Xv.step
                          have hnlt : ¬ plan.rows.length < (mkPreheader plan).body.size := by
                            simp [mkPreheader, hoistedLoads]
                          simp only [hqf', applyPlan_get_preheader vp, hnlt, ↓reduceDIte]
                          simp only [mkPreheader, takeEdge, hra_ent, hg]
                          rw [hg] at hhdr_blk'; rw [hhdr_blk']
                          have hpar : (rewriteOrigBlock plan plan.header vp.hdrBlk).params = vp.hdrBlk.params := rfl
                          simp only [hpar, hbp_hdr]
                          have hlt_ph : ¬ mapLabel plan.header plan.exitTarget true plan.header ≤ preheaderLabel plan := by
                            rw [mapLabel_true_eq, preheaderLabel, hg]; simp [vp.hdrLtExit]
                          simp [hlt_ph]
                        -- Step 4: `mapLabel header → mapLabel entryBody` (0 ticks, same `jcc`!)
                        obtain ⟨_, ρ2_j, hj_hdr, hheal_j⟩ :=
                          execJcc_mem_indep (m2 := s1.mem) hheal hstack hnm hj
                        have hstep2_4 : Xv.step (optProgram q)
                            { mem := s1.mem, ctx := s1.ctx, xmms := xmms',
                              stack := { fr2 with label := mapLabel plan.header plan.exitTarget true plan.header,
                                                  pos := 0, env := ρ2_hdr } :: rest2 } =
                            .next { mem := s1.mem, ctx := s1.ctx, xmms := xmms',
                                    stack := { fr2 with label := mapLabel plan.header plan.exitTarget true plan.entryBody,
                                                        pos := 0, env := ρ2_j } :: rest2 } false := by
                          unfold Xv.step
                          rw [hg] at hhdr_blk'
                          have hbody_hdr0 : (rewriteOrigBlock plan plan.header vp.hdrBlk).body.size = 0 := by
                            rw [rewriteOrigBlock_body_in vp.hdrInBody, Array.isEmpty_iff.mp hbe]; rfl
                          have hnlt_h : ¬ 0 < (rewriteOrigBlock plan plan.header vp.hdrBlk).body.size := by
                            rw [hbody_hdr0]; exact Nat.lt_irrefl 0
                          simp only [hqf', hhdr_blk', hnlt_h, ↓reduceDIte]
                          simp only [rewriteOrigBlock, rewriteTerm, hterm, hj_hdr]
                          have hrew_eb : (if taken then rewriteEdge plan plan.header t else rewriteEdge plan plan.header e) =
                              { target := mapLabel plan.header plan.exitTarget true plan.entryBody, args := [] } := by
                            have hne_ex : plan.entryBody ≠ plan.exitTarget :=
                              fun heq => vp.exitNotInBody (heq ▸ vp.entryBodyInBody)
                            rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases taken <;>
                              simp only [↓reduceIte, Bool.false_eq_true] at hbr_eb ⊢
                            · rw [rewriteEdge_in_normal vp.hdrInBody hne_ex, hg]
                            · exact absurd (congrArg Edge.target hbr_eb).symm hne_ex
                            · exact absurd (congrArg Edge.target hbr_eb).symm hne_ex
                            · rw [rewriteEdge_in_normal vp.hdrInBody hne_ex, hg]
                          rw [hrew_eb]; unfold takeEdge
                          have heb_blk' := applyPlan_get_mapLabel vp vp.getEntry
                          rw [hg] at heb_blk'; rw [heb_blk']
                          simp only [readAll, List.mapM_nil, Option.pure_def]
                          have hpar : (rewriteOrigBlock plan plan.entryBody vp.entryBlk).params = vp.entryBlk.params := rfl
                          simp only [hpar, hparams0, Lir.bindParams]
                          have hlt_he : ¬ mapLabel plan.header plan.exitTarget true plan.entryBody ≤
                              mapLabel plan.header plan.exitTarget true plan.header := by
                            rw [mapLabel_le_iff vp.hdrLtExit]; exact Nat.not_le_of_lt hlt_eb
                          simp [hlt_he]
                        have hstar_all := (Sem.Star.single hstep2_1).trans
                          (hstar_loads.trans ((Sem.Star.single hstep2_3).trans (Sem.Star.single hstep2_4)))
                        exact Sem.Reaches.star hstar_all (ih hne ⟨rfl, hsz1, hsz2', hrest_rel, by
                          simp only [hqf, hop]
                          exact ⟨vp, .inLoop baseVal vp.entryBlk vp.entryBodyInBody vp.getEntry (Nat.zero_le _)
                            hfn2 hdsts2 (by rw [hg]) rfl hheal_j hbv1 (memEqOutside_refl _ _ _)
                            (fun x hx => (hxm_out x hx).trans (hxm x hx)) hxm_in hwritable⟩⟩)
          | inLoop baseVal blk hlab hblk hposle hfn2 hdsts2 hlab2 hpos2 henv hbv hmem hxm hrows hwrit =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              obtain ⟨b0, hb0, htsafe, hbi, hsafeAll, hed_loop⟩ := vp.loopBlocks fr1.label hlab
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call _ _ _ =>
                    have := hsafeAll _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
                    rw [hi] at this; simp [instSafeInLoop] at this
                | _ =>
                    simp only [hi] at hstep
                    cases hex : (blk.body[fr1.pos]'hlt).execXmm fr1.env s1.xmms s1.mem s1.ctx (ExternSpec.defaultEnv q.externs) with
                    | none => rw [hi] at hex; rw [hex] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', xs1', m1'⟩ := tr
                        rw [hi] at hex; rw [hex] at hstep
                        simp only [Sem.Step.next.injEq] at hstep; obtain ⟨rfl, _⟩ := hstep
                        obtain ⟨fr2', m2', xs2', hstar, hsz1', hsz2', hpr'⟩ :=
                          inLoop_inst_step (rest2 := rest2) vp hqf hop hlab hblk hlt
                            hfn2 hdsts2 hlab2 hpos2 henv hbv hmem hsz1 hsz2 hxm hrows hwrit
                            (by rw [hi]; exact hex)
                        have hstar' : Sem.Star (Xv.step (optProgram q)) s2 0
                            { mem := m2', ctx := s1.ctx, xmms := xs2', stack := fr2' :: rest2 } := by
                          cases s2; simp only at hs2 hctx; subst hs2 hctx; exact hstar
                        exact Sem.Reaches.star hstar' (ih hne ⟨rfl, hsz1', hsz2', hrest_rel, by
                          simp only [hqf, hop]; exact ⟨vp, hpr'⟩⟩)
              · -- Terminator inside the loop!
                have hpos_eq : fr1.pos = blk.body.size := by omega
                have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                    some (rewriteOrigBlock plan fr1.label blk) := by
                  rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
                have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [rewriteOrigBlock_body_in hlab, hpos2, hpos_eq, loopPosOff_size]; exact Nat.lt_irrefl _
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | ret _ | tail _ _ | fail _ | trap => rw [ht] at htsafe; simp [termSafeInLoop] at htsafe
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_loop e (by simp [ht, Term.edges])
                    have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                        fr1 rest1 fr1.env e = .next s1' false := by
                      cases s1; simp only at hs1; subst hs1; exact hstep
                    obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                      inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv hbv hmem
                        hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                    have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid false := by
                      cases s2; simp only at hs2 hctx; subst hs2 hctx
                      unfold Xv.step; simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                      simp only [rewriteOrigBlock, rewriteTerm, ht]
                      exact hte2
                    exact .free hstep2 ((ih hne hrel').star hstar)
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep htsafe
                    simp only [termSafeInLoop, Bool.and_eq_true, beq_iff_eq] at htsafe
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        obtain ⟨hm1_eq, ρ2', hj2, henv'⟩ :=
                          execJcc_mem_indep (m2 := s2.mem) henv htsafe.1 htsafe.2 hj
                        subst hm1_eq
                        have hbv' : evalBase ρ1' s1.ctx plan.base = some baseVal := by
                          cases hbe : plan.base with
                          | ctx => rw [hbe] at hbv; exact hbv
                          | r v =>
                              rw [hbe] at hbv hbi
                              simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                                not_contains_iff, ht, Term.defs] at hbi
                              unfold execJcc at hj
                              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                                Option.some.injEq, Prod.mk.injEq] at hj
                              obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, _, _, rfl, _, _⟩ := hj
                              have := execBound_get_of_not_def (v := v) (fun q hq b hbm hxv => by
                                simp only [List.mem_singleton] at hq; subst hq
                                exact hbi.2 (bindRow_defs_subset hbs b hbm v hxv)) heb
                              simp only [evalBase, this]; exact hbv
                        have he_v := hed_loop (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                            fr1 rest1 ρ1' (if taken then t else e) = .next s1' false := by
                          cases s1; simp only at hs1; subst hs1; exact hstep
                        obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                          inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv' hbv' hmem
                            hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                        have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid false := by
                          cases s2; simp only at hs2 hctx; subst hs2 hctx
                          unfold Xv.step
                          simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                          simp only [rewriteOrigBlock, rewriteTerm, ht, hj2]
                          cases taken <;> exact hte2
                        exact .free hstep2 ((ih hne hrel').star hstar)
  | @charge s1 s1' _ _ hstep hrest ih =>
      intro s2 hm
      obtain ⟨hctx, hsz1, hsz2, hstk⟩ := hm
      cases hs1 : s1.stack with
      | nil => unfold Xv.step at hstep; simp [hs1] at hstep
      | cons fr1 rest1 =>
      rw [hs1] at hstk
      cases hs2 : s2.stack with
      | nil => rw [hs2] at hstk; exact False.elim hstk
      | cons fr2 rest2 =>
      rw [hs2] at hstk
      obtain ⟨hrest_rel, htop⟩ := hstk
      cases hqf : q.funcs[fr1.fn]? with
      | none => unfold Xv.step at hstep; simp [hs1, hqf] at hstep
      | some f =>
      simp only [hqf] at htop
      cases hop : optPlan? f with
      | none =>
          simp only [hop] at htop
          obtain ⟨hfr_eq, hmem, hxm⟩ := htop; subst fr2
          have hqf' : (optProgram q).funcs[fr1.fn]? = some f := by
            rw [optProgram_getFunc, hqf, Option.map_some, optFunc_eq_of_optPlan?_none hop]
          cases hblk : f.blocks[fr1.label]? with
          | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
          | some blk =>
          by_cases hlt : fr1.pos < blk.body.size
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases hi : blk.body[fr1.pos]'hlt with
            | call g args rets =>
                simp only [hi] at hstep
                cases hra : readAll fr1.env args with
                | none => simp only [hra] at hstep; simp at hstep
                | some vals =>
                    simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                    cases hent : enter q g vals with
                    | none => simp only [hent] at hstep; cases hstep
                    | some callee =>
                        simp only [hent] at hstep; simp only [Sem.Step.next.injEq] at hstep
                        obtain ⟨rfl, _⟩ := hstep
                        obtain ⟨hent', _, _, htop_c⟩ := enter_rel q hent
                        have hstep2 : Xv.step (optProgram q) s2 =
                            .next { s2 with xmms := X86.Xmms.empty,
                                            stack := callee :: { fr1 with pos := fr1.pos + 1, dsts := rets } :: rest2 } true := by
                          unfold Xv.step
                          simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, hi, hra, Option.bind_eq_bind,
                            Option.bind_some, hent']
                        have hcaller : CallerRel q { fr1 with pos := fr1.pos + 1, dsts := rets }
                            { fr1 with pos := fr1.pos + 1, dsts := rets } :=
                          ⟨rfl, rfl, rfl, by simp [hqf, hop]⟩
                        refine .charge hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty,
                          .cons hcaller hrest_rel, ?_⟩)
                        cases hcf : q.funcs[callee.fn]? with
                        | none => exact ⟨rfl, hmem, rfl⟩
                        | some cf =>
                            have htc := htop_c cf hcf
                            cases hcop : optPlan? cf with
                            | none => simp [hcop, hmem]
                            | some cplan =>
                                simp only [hcop] at htc ⊢
                                obtain ⟨cvp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hcop).1
                                rw [hmem]; exact ⟨cvp, htc cvp s1.mem s1.ctx⟩
            | _ =>
                simp only [hi] at hstep; split at hstep <;> cases hstep
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases ht : blk.term with
            | fail _ | trap => simp only [ht] at hstep; cases hstep
            | ret _ =>
                simp only [ht] at hstep; split at hstep <;> (try cases hstep); split at hstep <;> (try cases hstep); split at hstep <;> cases hstep
            | tail g args =>
                simp only [ht] at hstep
                cases hra : readAll fr1.env args with
                | none => simp only [hra] at hstep; simp at hstep
                | some vals =>
                    simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                    cases hent : enter q g vals with
                    | none => simp only [hent] at hstep; cases hstep
                    | some callee =>
                        simp only [hent] at hstep; simp only [Sem.Step.next.injEq] at hstep
                        obtain ⟨rfl, _⟩ := hstep
                        obtain ⟨hent', _, _, htop_c⟩ := enter_rel q hent
                        have hstep2 : Xv.step (optProgram q) s2 =
                            .next { s2 with xmms := X86.Xmms.empty, stack := callee :: rest2 } true := by
                          unfold Xv.step
                          simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hra, Option.bind_eq_bind,
                            Option.bind_some, hent']
                        refine .charge hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty,
                          hrest_rel, ?_⟩)
                        cases hcf : q.funcs[callee.fn]? with
                        | none => exact ⟨rfl, hmem, rfl⟩
                        | some cf =>
                            have htc := htop_c cf hcf
                            cases hcop : optPlan? cf with
                            | none => simp [hcop, hmem]
                            | some cplan =>
                                simp only [hcop] at htc ⊢
                                obtain ⟨cvp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hcop).1
                                rw [hmem]; exact ⟨cvp, htc cvp s1.mem s1.ctx⟩
            | jmp e =>
                simp only [ht] at hstep; unfold takeEdge at hstep
                cases hra : readAll fr1.env e.args with
                | none => simp only [hra] at hstep; cases hstep
                | some vals =>
                    simp only [hra] at hstep
                    cases htb : f.blocks[e.target]? with
                    | none => simp only [htb] at hstep; cases hstep
                    | some tblk =>
                        simp only [htb] at hstep
                        cases hbp : Lir.bindParams fr1.env tblk.params vals with
                        | none => simp only [hbp] at hstep; cases hstep
                        | some ρ1' =>
                            simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            obtain ⟨rfl, htk⟩ := hstep
                            have hstep2 : Xv.step (optProgram q) s2 =
                                .next { s2 with stack := { fr1 with label := e.target, pos := 0, env := ρ1' } :: rest2 } true := by
                              unfold Xv.step; simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, takeEdge, hra, htb, hbp, htk]
                            exact .charge hstep2 (ih hne ⟨hctx, hsz1, hsz2, hrest_rel, by simp [hqf, hop, hmem, hxm]⟩)
            | jcc p pargs defs c t e =>
                simp only [ht] at hstep
                cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                | none => simp only [hj] at hstep; cases hstep
                | some tr =>
                    obtain ⟨ρ1, m1', taken⟩ := tr; simp only [hj] at hstep
                    unfold takeEdge at hstep
                    cases hra : readAll ρ1 (if taken then t else e).args with
                    | none => simp only [hra] at hstep; cases hstep
                    | some vals =>
                        simp only [hra] at hstep
                        cases htb : f.blocks[(if taken then t else e).target]? with
                        | none => simp only [htb] at hstep; cases hstep
                        | some tblk =>
                            simp only [htb] at hstep
                            cases hbp : Lir.bindParams ρ1 tblk.params vals with
                            | none => simp only [hbp] at hstep; cases hstep
                            | some ρ1' =>
                                simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                obtain ⟨rfl, htk⟩ := hstep
                                have hstep2 : Xv.step (optProgram q) s2 =
                                    .next { s2 with mem := m1',
                                                    stack := { fr1 with label := (if taken then t else e).target, pos := 0, env := ρ1' } :: rest2 } true := by
                                  unfold Xv.step
                                  simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hmem, hctx, hj, takeEdge, hra, htb, hbp, htk]
                                exact .charge hstep2 (ih hne ⟨hctx, hsz1, hsz2, hrest_rel, by simp [hqf, hop, hxm]⟩)
      | some plan =>
          simp only [hop] at htop
          obtain ⟨vp, hpr⟩ := htop
          cases hpr with
          | outside hnot hfn2 hdsts2 hlab2 hpos2 hrel hmem hxm =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              cases hblk : f.blocks[fr1.label]? with
              | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
              | some blk =>
              have hlt_blk : fr1.label < f.blocks.size := by
                cases Nat.lt_or_ge fr1.label f.blocks.size with
                | inl h => exact h
                | inr hge => rw [Array.getElem?_eq_none hge] at hblk; cases hblk
              obtain ⟨b0, hb0, hed_ext, _⟩ := vp.extBlocks fr1.label hlt_blk hnot
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                  some (rewriteOrigBlock plan fr1.label blk) := by
                rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
              have hbody_eq : (rewriteOrigBlock plan fr1.label blk).body = blk.body :=
                rewriteOrigBlock_body_out hnot
              have hno_dead : ∀ x ∈ blockAllUses blk, x ∉ deadParamsOf f plan := by
                intro x hx
                rw [deadParamsOf_valid vp]
                cases hg : plan.guarded with
                | false => simp
                | true =>
                    simp only [↓reduceIte]
                    intro hxp
                    exact (vp.guardedMode hg).2.2.2.2.2 fr1.label hlt_blk hnot blk hblk x hxp hx
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call g args rets =>
                    simp only [hi] at hstep
                    have him := Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
                    have hau : ∀ x ∈ args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by
                        unfold blockAllUses
                        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
                          (List.mem_flatMap.mpr ⟨_, him, by rw [hi]; exact hx⟩)))))
                    cases hra : readAll fr1.env args with
                    | none => simp only [hra] at hstep; simp at hstep
                    | some vals =>
                        simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                        cases hent : enter q g vals with
                        | none => simp only [hent] at hstep; cases hstep
                        | some callee =>
                            simp only [hent] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            obtain ⟨rfl, _⟩ := hstep
                            obtain ⟨hent', _, _, htop_c⟩ := enter_rel q hent
                            have hlt2 : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                              rw [hbody_eq, hpos2]; exact hlt
                            have hget2 : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt2 =
                                .call g args rets := by simp only [hbody_eq, hpos2]; exact hi
                            have hstep2 : Xv.step (optProgram q) s2 =
                                .next { s2 with xmms := X86.Xmms.empty,
                                                stack := callee :: { fr2 with pos := fr2.pos + 1, dsts := rets } :: rest2 } true := by
                              unfold Xv.step
                              simp only [hs2, hqf', hblk', hlt2, ↓reduceDIte, hget2,
                                readAll_envRel hrel hau, hra, Option.bind_eq_bind, Option.bind_some, hent']
                            have hcaller : CallerRel q { fr1 with pos := fr1.pos + 1, dsts := rets }
                                { fr2 with pos := fr2.pos + 1, dsts := rets } :=
                              ⟨hfn2, rfl, by dsimp; rw [hpos2], by simp [hqf, hop, hnot, hlab2, hrel]⟩
                            refine .charge hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty,
                              .cons hcaller hrest_rel, ?_⟩)
                            cases hcf : q.funcs[callee.fn]? with
                            | none => exact ⟨rfl, hmem, rfl⟩
                            | some cf =>
                                have htc := htop_c cf hcf
                                cases hcop : optPlan? cf with
                                | none => simp [hcop, hmem]
                                | some cplan =>
                                    simp only [hcop] at htc ⊢
                                    obtain ⟨cvp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hcop).1
                                    rw [hmem]; exact ⟨cvp, htc cvp s1.mem s1.ctx⟩
                | _ =>
                    simp only [hi] at hstep; split at hstep <;> cases hstep
              · have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [hbody_eq, hpos2]; exact hlt
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | fail _ | trap => simp only [ht] at hstep; cases hstep
                | ret _ =>
                    simp only [ht] at hstep; split at hstep <;> (try cases hstep); split at hstep <;> (try cases hstep); split at hstep <;> cases hstep
                | tail g args =>
                    simp only [ht] at hstep
                    have hau : ∀ x ∈ args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                    cases hra : readAll fr1.env args with
                    | none => simp only [hra] at hstep; simp at hstep
                    | some vals =>
                        simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                        cases hent : enter q g vals with
                        | none => simp only [hent] at hstep; cases hstep
                        | some callee =>
                            simp only [hent] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            obtain ⟨rfl, _⟩ := hstep
                            obtain ⟨hent', _, _, htop_c⟩ := enter_rel q hent
                            have hstep2 : Xv.step (optProgram q) s2 =
                                .next { s2 with xmms := X86.Xmms.empty, stack := callee :: rest2 } true := by
                              unfold Xv.step
                              simp only [hs2, hqf', hblk', hnlt2, ↓reduceDIte]
                              simp only [rewriteOrigBlock, rewriteTerm, ht,
                                readAll_envRel hrel hau, hra, Option.bind_eq_bind, Option.bind_some, hent']
                            refine .charge hstep2 (ih hne ⟨hctx, X86.Xmms.size_empty, X86.Xmms.size_empty,
                              hrest_rel, ?_⟩)
                            cases hcf : q.funcs[callee.fn]? with
                            | none => exact ⟨rfl, hmem, rfl⟩
                            | some cf =>
                                have htc := htop_c cf hcf
                                cases hcop : optPlan? cf with
                                | none => simp [hcop, hmem]
                                | some cplan =>
                                    simp only [hcop] at htc ⊢
                                    obtain ⟨cvp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hcop).1
                                    rw [hmem]; exact ⟨cvp, htc cvp s1.mem s1.ctx⟩
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_ext e (by simp [ht, Term.edges])
                    have he_u : ∀ x ∈ e.args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.edgeUses, Term.edges, hx])
                    have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                        fr1 rest1 fr1.env e = .next s1' true := by
                      cases s1; simp only at hs1; subst hs1; exact hstep
                    obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                      outside_takeEdge_step vp hqf hop hnot hfn2 hdsts2 hlab2 hrel hsz1 hsz2 hxm
                        hrest_rel he_v he_u hte hrest hne
                    have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid true := by
                      cases s2; simp only at hs2 hmem hctx; subst hs2 hmem hctx
                      unfold Xv.step; simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                      simp only [rewriteOrigBlock, rewriteTerm, ht]
                      exact hte2
                    exact .charge hstep2 ((ih hne hrel').star hstar)
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        have hpu : ∀ x ∈ xargsRegs pargs, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                        obtain ⟨ρ2', hj2, hrel'⟩ := execJcc_envRel hrel hpu hj
                        have he_v := hed_ext (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have he_u : ∀ x ∈ (if taken then t else e).args, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by
                            unfold blockAllUses
                            apply List.mem_append.mpr; right
                            rw [ht]; simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil,
                              List.append_nil, List.mem_append]
                            cases taken
                            · exact .inr hx
                            · exact .inl hx)
                        have hte : takeEdge f { mem := m1', ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                            fr1 rest1 ρ1' (if taken then t else e) = .next s1' true := by
                          cases s1; simp only at hs1; subst hs1; exact hstep
                        obtain ⟨s2', s2_mid, hte2, hstar, hrel''⟩ :=
                          outside_takeEdge_step vp hqf hop hnot hfn2 hdsts2 hlab2 hrel' hsz1 hsz2 hxm
                            hrest_rel he_v he_u hte hrest hne
                        have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid true := by
                          cases s2; simp only at hs2 hmem hctx; subst hs2 hmem hctx
                          unfold Xv.step
                          simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                          simp only [rewriteOrigBlock, rewriteTerm, ht, hj2]
                          cases taken <;> exact hte2
                        exact .charge hstep2 ((ih hne hrel'').star hstar)
          | atGuard hg hlab1 hpos1 _ _ _ _ _ _ _ _ _ =>
              -- Impossible: `atGuard` only branches forward (`header < exitTarget` and `header < entryBody`)!
              obtain ⟨hbe, _, _, hlt_eb, ⟨p, pargs, c, t, e, hterm, _, _, hbr⟩, _⟩ := vp.guardedMode hg
              have hblk : f.blocks[fr1.label]? = some vp.hdrBlk := by rw [hlab1]; exact vp.getHdr
              have hnlt1 : ¬ fr1.pos < vp.hdrBlk.body.size := by rw [Array.isEmpty_iff.mp hbe]; simp
              unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hnlt1, ↓reduceDIte, hterm] at hstep
              cases hj : execJcc p pargs [] c fr1.env s1.mem s1.ctx with
              | none => simp only [hj] at hstep; cases hstep
              | some tr =>
                  obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                  unfold takeEdge at hstep
                  cases h1 : readAll ρ1' (if taken then t else e).args with
                  | none => simp [h1] at hstep
                  | some vals =>
                      cases h2 : f.blocks[(if taken then t else e).target]? with
                      | none => simp [h1, h2] at hstep
                      | some tblk =>
                          cases h3 : Lir.bindParams ρ1' tblk.params vals with
                          | none => simp [h1, h2, h3] at hstep
                          | some _ =>
                              simp only [h1, h2, h3, Sem.Step.next.injEq, decide_eq_true_eq] at hstep
                              have hlt_tgt : plan.header < (if taken then t else e).target := by
                                rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases taken <;>
                                  simp [vp.hdrLtExit, hlt_eb]
                              have hle : (if taken then t else e).target ≤ fr1.label := hstep.2
                              rw [hlab1] at hle
                              exact absurd hlt_tgt (Nat.not_lt_of_ge hle)
          | inLoop baseVal blk hlab hblk hposle hfn2 hdsts2 hlab2 hpos2 henv hbv hmem hxm hrows hwrit =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              obtain ⟨b0, hb0, htsafe, hbi, hsafeAll, hed_loop⟩ := vp.loopBlocks fr1.label hlab
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call _ _ _ =>
                    have := hsafeAll _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
                    rw [hi] at this; simp [instSafeInLoop] at this
                | _ =>
                    simp only [hi] at hstep; split at hstep <;> cases hstep
              · have hpos_eq : fr1.pos = blk.body.size := by omega
                have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                    some (rewriteOrigBlock plan fr1.label blk) := by
                  rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
                have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [rewriteOrigBlock_body_in hlab, hpos2, hpos_eq, loopPosOff_size]; exact Nat.lt_irrefl _
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | ret _ | tail _ _ | fail _ | trap => rw [ht] at htsafe; simp [termSafeInLoop] at htsafe
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_loop e (by simp [ht, Term.edges])
                    have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                        fr1 rest1 fr1.env e = .next s1' true := by
                      cases s1; simp only at hs1; subst hs1; exact hstep
                    obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                      inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv hbv hmem
                        hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                    have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid true := by
                      cases s2; simp only at hs2 hctx; subst hs2 hctx
                      unfold Xv.step; simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                      simp only [rewriteOrigBlock, rewriteTerm, ht]
                      exact hte2
                    exact .charge hstep2 ((ih hne hrel').star hstar)
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep htsafe
                    simp only [termSafeInLoop, Bool.and_eq_true, beq_iff_eq] at htsafe
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        obtain ⟨hm1_eq, ρ2', hj2, henv'⟩ :=
                          execJcc_mem_indep (m2 := s2.mem) henv htsafe.1 htsafe.2 hj
                        subst hm1_eq
                        have hbv' : evalBase ρ1' s1.ctx plan.base = some baseVal := by
                          cases hbe : plan.base with
                          | ctx => rw [hbe] at hbv; exact hbv
                          | r v =>
                              rw [hbe] at hbv hbi
                              simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                                not_contains_iff, ht, Term.defs] at hbi
                              unfold execJcc at hj
                              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                                Option.some.injEq, Prod.mk.injEq] at hj
                              obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, _, _, rfl, _, _⟩ := hj
                              have := execBound_get_of_not_def (v := v) (fun q hq b hbm hxv => by
                                simp only [List.mem_singleton] at hq; subst hq
                                exact hbi.2 (bindRow_defs_subset hbs b hbm v hxv)) heb
                              simp only [evalBase, this]; exact hbv
                        have he_v := hed_loop (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                            fr1 rest1 ρ1' (if taken then t else e) = .next s1' true := by
                          cases s1; simp only at hs1; subst hs1; exact hstep
                        obtain ⟨s2', s2_mid, hte2, hstar, hrel'⟩ :=
                          inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv' hbv' hmem
                            hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                        have hstep2 : Xv.step (optProgram q) s2 = .next s2_mid true := by
                          cases s2; simp only at hs2 hctx; subst hs2 hctx
                          unfold Xv.step
                          simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                          simp only [rewriteOrigBlock, rewriteTerm, ht, hj2]
                          cases taken <;> exact hte2
                        exact .charge hstep2 ((ih hne hrel').star hstar)
  | @timeout s1 s1' hstep =>
      intro s2 hm
      -- Every `step q s1 = .next _ true` is matched by a single `step (optProgram q) s2 = .next _ true`!
      obtain ⟨hctx, hsz1, hsz2, hstk⟩ := hm
      cases hs1 : s1.stack with
      | nil => unfold Xv.step at hstep; simp [hs1] at hstep
      | cons fr1 rest1 =>
      rw [hs1] at hstk
      cases hs2 : s2.stack with
      | nil => rw [hs2] at hstk; exact False.elim hstk
      | cons fr2 rest2 =>
      rw [hs2] at hstk
      obtain ⟨hrest_rel, htop⟩ := hstk
      cases hqf : q.funcs[fr1.fn]? with
      | none => unfold Xv.step at hstep; simp [hs1, hqf] at hstep
      | some f =>
      simp only [hqf] at htop
      cases hop : optPlan? f with
      | none =>
          simp only [hop] at htop
          obtain ⟨hfr_eq, hmem, hxm⟩ := htop; subst fr2
          have hqf' : (optProgram q).funcs[fr1.fn]? = some f := by
            rw [optProgram_getFunc, hqf, Option.map_some, optFunc_eq_of_optPlan?_none hop]
          cases hblk : f.blocks[fr1.label]? with
          | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
          | some blk =>
          by_cases hlt : fr1.pos < blk.body.size
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases hi : blk.body[fr1.pos]'hlt with
            | call g args rets =>
                simp only [hi] at hstep
                cases hra : readAll fr1.env args with
                | none => simp only [hra] at hstep; simp at hstep
                | some vals =>
                    simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                    cases hent : enter q g vals with
                    | none => simp only [hent] at hstep; cases hstep
                    | some callee =>
                        obtain ⟨hent', _, _, _⟩ := enter_rel q hent
                        refine .timeout
                          (s' := { s2 with
                            xmms := X86.Xmms.empty,
                            stack := callee :: { fr1 with pos := fr1.pos + 1, dsts := rets } :: rest2 }) ?_
                        unfold Xv.step
                        simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, hi, hra, Option.bind_eq_bind,
                          Option.bind_some, hent']
            | _ => simp only [hi] at hstep; split at hstep <;> cases hstep
          · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
            cases ht : blk.term with
            | fail _ | trap => simp only [ht] at hstep; cases hstep
            | ret _ =>
                simp only [ht] at hstep; split at hstep <;> (try cases hstep); split at hstep <;> (try cases hstep); split at hstep <;> cases hstep
            | tail g args =>
                simp only [ht] at hstep
                cases hra : readAll fr1.env args with
                | none => simp only [hra] at hstep; simp at hstep
                | some vals =>
                    simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                    cases hent : enter q g vals with
                    | none => simp only [hent] at hstep; cases hstep
                    | some callee =>
                        obtain ⟨hent', _, _, _⟩ := enter_rel q hent
                        refine .timeout (s' := { s2 with xmms := X86.Xmms.empty, stack := callee :: rest2 }) ?_
                        unfold Xv.step
                        simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hra, Option.bind_eq_bind,
                          Option.bind_some, hent']
            | jmp e =>
                simp only [ht] at hstep; unfold takeEdge at hstep
                cases hra : readAll fr1.env e.args with
                | none => simp only [hra] at hstep; cases hstep
                | some vals =>
                    simp only [hra] at hstep; cases htb : f.blocks[e.target]? with
                    | none => simp only [htb] at hstep; cases hstep
                    | some tblk =>
                        simp only [htb] at hstep; cases hbp : Lir.bindParams fr1.env tblk.params vals with
                        | none => simp only [hbp] at hstep; cases hstep
                        | some ρ1' =>
                            simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                            refine .timeout (s' := { s2 with stack := { fr1 with label := e.target, pos := 0, env := ρ1' } :: rest2 }) ?_
                            unfold Xv.step; simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, takeEdge, hra, htb, hbp, hstep.2]
            | jcc p pargs defs c t e =>
                simp only [ht] at hstep
                cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                | none => simp only [hj] at hstep; cases hstep
                | some tr =>
                    obtain ⟨ρ1, m1', taken⟩ := tr; simp only [hj] at hstep; unfold takeEdge at hstep
                    cases hra : readAll ρ1 (if taken then t else e).args with
                    | none => simp only [hra] at hstep; cases hstep
                    | some vals =>
                        simp only [hra] at hstep; cases htb : f.blocks[(if taken then t else e).target]? with
                        | none => simp only [htb] at hstep; cases hstep
                        | some tblk =>
                            simp only [htb] at hstep; cases hbp : Lir.bindParams ρ1 tblk.params vals with
                            | none => simp only [hbp] at hstep; cases hstep
                            | some ρ1' =>
                                simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                refine .timeout
                                  (s' := { s2 with
                                    mem := m1',
                                    stack := { fr1 with label := (if taken then t else e).target, pos := 0, env := ρ1' } :: rest2 }) ?_
                                unfold Xv.step
                                simp only [hs2, hqf', hblk, hlt, ↓reduceDIte, ht, hmem, hctx, hj, takeEdge, hra, htb, hbp, hstep.2]
      | some plan =>
          simp only [hop] at htop
          obtain ⟨vp, hpr⟩ := htop
          cases hpr with
          | outside hnot hfn2 hdsts2 hlab2 hpos2 hrel hmem hxm =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              cases hblk : f.blocks[fr1.label]? with
              | none => unfold Xv.step at hstep; simp [hs1, hqf, hblk] at hstep
              | some blk =>
              have hlt_blk : fr1.label < f.blocks.size := by
                cases Nat.lt_or_ge fr1.label f.blocks.size with
                | inl h => exact h
                | inr hge => rw [Array.getElem?_eq_none hge] at hblk; cases hblk
              obtain ⟨b0, hb0, hed_ext, _⟩ := vp.extBlocks fr1.label hlt_blk hnot
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                  some (rewriteOrigBlock plan fr1.label blk) := by
                rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
              have hbody_eq : (rewriteOrigBlock plan fr1.label blk).body = blk.body :=
                rewriteOrigBlock_body_out hnot
              have hno_dead : ∀ x ∈ blockAllUses blk, x ∉ deadParamsOf f plan := by
                intro x hx
                rw [deadParamsOf_valid vp]
                cases hg : plan.guarded with
                | false => simp
                | true =>
                    simp only [↓reduceIte]
                    intro hxp
                    exact (vp.guardedMode hg).2.2.2.2.2 fr1.label hlt_blk hnot blk hblk x hxp hx
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call g args rets =>
                    simp only [hi] at hstep
                    have him := Array.mem_toList_iff.mpr (Array.getElem_mem hlt)
                    have hau : ∀ x ∈ args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by
                        unfold blockAllUses
                        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
                          (List.mem_flatMap.mpr ⟨_, him, by rw [hi]; exact hx⟩)))))
                    cases hra : readAll fr1.env args with
                    | none => simp only [hra] at hstep; simp at hstep
                    | some vals =>
                        simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                        cases hent : enter q g vals with
                        | none => simp only [hent] at hstep; cases hstep
                        | some callee =>
                            obtain ⟨hent', _, _, _⟩ := enter_rel q hent
                            have hlt2 : fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                              rw [hbody_eq, hpos2]; exact hlt
                            have hget2 : (rewriteOrigBlock plan fr1.label blk).body[fr2.pos]'hlt2 =
                                .call g args rets := by simp only [hbody_eq, hpos2]; exact hi
                            refine .timeout
                              (s' := { s2 with
                                xmms := X86.Xmms.empty,
                                stack := callee :: { fr2 with pos := fr2.pos + 1, dsts := rets } :: rest2 }) ?_
                            unfold Xv.step
                            simp only [hs2, hqf', hblk', hlt2, ↓reduceDIte, hget2,
                              readAll_envRel hrel hau, hra, Option.bind_eq_bind, Option.bind_some, hent']
                | _ => simp only [hi] at hstep; split at hstep <;> cases hstep
              · have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [hbody_eq, hpos2]; exact hlt
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | fail _ | trap => simp only [ht] at hstep; cases hstep
                | ret _ =>
                    simp only [ht] at hstep; split at hstep <;> (try cases hstep); split at hstep <;> (try cases hstep); split at hstep <;> cases hstep
                | tail g args =>
                    simp only [ht] at hstep
                    have hau : ∀ x ∈ args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                    cases hra : readAll fr1.env args with
                    | none => simp only [hra] at hstep; simp at hstep
                    | some vals =>
                        simp only [hra] at hstep; simp only [Option.bind_eq_bind, Option.bind_some] at hstep
                        cases hent : enter q g vals with
                        | none => simp only [hent] at hstep; cases hstep
                        | some callee =>
                            obtain ⟨hent', _, _, _⟩ := enter_rel q hent
                            refine .timeout (s' := { s2 with xmms := X86.Xmms.empty, stack := callee :: rest2 }) ?_
                            unfold Xv.step
                            simp only [hs2, hqf', hblk', hnlt2, ↓reduceDIte]
                            simp only [rewriteOrigBlock, rewriteTerm, ht,
                              readAll_envRel hrel hau, hra, Option.bind_eq_bind, Option.bind_some, hent']
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_ext e (by simp [ht, Term.edges])
                    have he_u : ∀ x ∈ e.args, x ∉ deadParamsOf f plan := fun x hx =>
                      hno_dead x (by simp [blockAllUses, ht, Term.edgeUses, Term.edges, hx])
                    -- Cannot be `entryPred → header` since `entryPred < header` is 0-tick!
                    unfold takeEdge at hstep
                    cases hra : readAll fr1.env e.args with
                    | none => simp only [hra] at hstep; cases hstep
                    | some vals =>
                        simp only [hra] at hstep; cases htb : f.blocks[e.target]? with
                        | none => simp only [htb] at hstep; cases hstep
                        | some tblk =>
                            simp only [htb] at hstep; cases hbp : Lir.bindParams fr1.env tblk.params vals with
                            | none => simp only [hbp] at hstep; cases hstep
                            | some ρ1' =>
                                simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                rcases he_v with htnot | ⟨hpred, hhdr, _⟩
                                · have hrew : rewriteEdge plan fr1.label e =
                                      { e with target := mapLabel plan.header plan.exitTarget plan.guarded e.target } :=
                                    rewriteEdge_out_normal hnot (fun heq => htnot (heq ▸ vp.hdrInBody))
                                  obtain ⟨ρ2', hbp2, _⟩ := bindParams_envRel hrel hbp
                                  have htick : decide (mapLabel plan.header plan.exitTarget plan.guarded e.target ≤ fr2.label) = true := by
                                    rw [hlab2, decide_eq_true_eq, mapLabel_le_iff vp.hdrLtExit]
                                    exact decide_eq_true_eq.mp hstep.2
                                  refine .timeout
                                    (s' := { s2 with
                                      stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded e.target,
                                                          pos := 0, env := ρ2' } :: rest2 }) ?_
                                  unfold Xv.step
                                  simp only [hs2, hqf', hblk', hnlt2, ↓reduceDIte]
                                  simp only [rewriteOrigBlock, rewriteTerm, ht,
                                    takeEdge, hrew, readAll_envRel hrel he_u, hra, applyPlan_get_mapLabel vp htb]
                                  simp only [hbp2, htick]
                                · have hle : e.target ≤ fr1.label := decide_eq_true_eq.mp hstep.2
                                  rw [hpred, hhdr] at hle; exact absurd vp.predLtHdr (Nat.not_lt_of_ge hle)
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        have hpu : ∀ x ∈ xargsRegs pargs, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by simp [blockAllUses, ht, Term.uses, hx])
                        obtain ⟨ρ2', hj2, hrel'⟩ := execJcc_envRel hrel hpu hj
                        have he_v := hed_ext (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have he_u : ∀ x ∈ (if taken then t else e).args, x ∉ deadParamsOf f plan := fun x hx =>
                          hno_dead x (by
                            unfold blockAllUses
                            apply List.mem_append.mpr; right
                            rw [ht]; simp only [Term.edgeUses, Term.edges, List.flatMap_cons, List.flatMap_nil,
                              List.append_nil, List.mem_append]
                            cases taken
                            · exact .inr hx
                            · exact .inl hx)
                        unfold takeEdge at hstep
                        cases hra : readAll ρ1' (if taken then t else e).args with
                        | none => simp only [hra] at hstep; cases hstep
                        | some vals =>
                            simp only [hra] at hstep; cases htb : f.blocks[(if taken then t else e).target]? with
                            | none => simp only [htb] at hstep; cases hstep
                            | some tblk =>
                                simp only [htb] at hstep; cases hbp : Lir.bindParams ρ1' tblk.params vals with
                                | none => simp only [hbp] at hstep; cases hstep
                                | some ρ1'' =>
                                    simp only [hbp] at hstep; simp only [Sem.Step.next.injEq] at hstep
                                    rcases he_v with htnot | ⟨hpred, hhdr, _⟩
                                    · have hrew : rewriteEdge plan fr1.label (if taken then t else e) =
                                          { (if taken then t else e) with target := mapLabel plan.header plan.exitTarget plan.guarded (if taken then t else e).target } :=
                                        rewriteEdge_out_normal hnot (fun heq => htnot (heq ▸ vp.hdrInBody))
                                      obtain ⟨ρ2'', hbp2, _⟩ := bindParams_envRel hrel' hbp
                                      have htick : decide (mapLabel plan.header plan.exitTarget plan.guarded (if taken then t else e).target ≤ fr2.label) = true := by
                                        rw [hlab2, decide_eq_true_eq, mapLabel_le_iff vp.hdrLtExit]
                                        exact decide_eq_true_eq.mp hstep.2
                                      refine .timeout
                                        (s' := { s2 with
                                          mem := m1',
                                          stack := { fr2 with label := mapLabel plan.header plan.exitTarget plan.guarded (if taken then t else e).target,
                                                              pos := 0, env := ρ2'' } :: rest2 }) ?_
                                      unfold Xv.step
                                      simp only [hs2, hqf', hblk', hnlt2, ↓reduceDIte]
                                      simp only [rewriteOrigBlock, rewriteTerm, ht,
                                        hmem, hctx, hj2]
                                      have hif_eq : (if taken then rewriteEdge plan fr1.label t else rewriteEdge plan fr1.label e) =
                                          rewriteEdge plan fr1.label (if taken then t else e) := by cases taken <;> rfl
                                      rw [hif_eq, hrew]; unfold takeEdge
                                      rw [readAll_envRel hrel' he_u, hra, applyPlan_get_mapLabel vp htb]
                                      have hpar : (rewriteOrigBlock plan (if taken then t else e).target tblk).params = tblk.params := rfl
                                      simp only [hpar, hbp2, htick]
                                    · have hle : (if taken then t else e).target ≤ fr1.label := decide_eq_true_eq.mp hstep.2
                                      rw [hpred, hhdr] at hle; exact absurd vp.predLtHdr (Nat.not_lt_of_ge hle)
          | atGuard hg hlab1 hpos1 _ _ _ _ _ _ _ _ _ =>
              obtain ⟨hbe, _, _, hlt_eb, ⟨p, pargs, c, t, e, hterm, _, _, hbr⟩, _⟩ := vp.guardedMode hg
              have hblk : f.blocks[fr1.label]? = some vp.hdrBlk := by rw [hlab1]; exact vp.getHdr
              have hnlt1 : ¬ fr1.pos < vp.hdrBlk.body.size := by rw [Array.isEmpty_iff.mp hbe]; simp
              unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hnlt1, ↓reduceDIte, hterm] at hstep
              cases hj : execJcc p pargs [] c fr1.env s1.mem s1.ctx with
              | none => simp only [hj] at hstep; cases hstep
              | some tr =>
                  obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                  unfold takeEdge at hstep
                  cases h1 : readAll ρ1' (if taken then t else e).args with
                  | none => simp [h1] at hstep
                  | some vals =>
                      cases h2 : f.blocks[(if taken then t else e).target]? with
                      | none => simp [h1, h2] at hstep
                      | some tblk =>
                          cases h3 : Lir.bindParams ρ1' tblk.params vals with
                          | none => simp [h1, h2, h3] at hstep
                          | some _ =>
                              simp only [h1, h2, h3, Sem.Step.next.injEq, decide_eq_true_eq] at hstep
                              have hlt_tgt : plan.header < (if taken then t else e).target := by
                                rcases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases taken <;>
                                  simp [vp.hdrLtExit, hlt_eb]
                              have hle : (if taken then t else e).target ≤ fr1.label := hstep.2
                              rw [hlab1] at hle
                              exact absurd hlt_tgt (Nat.not_lt_of_ge hle)
          | inLoop baseVal blk hlab hblk hposle hfn2 hdsts2 hlab2 hpos2 henv hbv hmem hxm hrows hwrit =>
              have hqf' : (optProgram q).funcs[fr2.fn]? = some (applyPlan f plan) := by
                rw [hfn2, optProgram_getFunc, hqf, Option.map_some, (optFunc_eq_of_optPlan?_some hop).2]
              obtain ⟨b0, hb0, htsafe, hbi, hsafeAll, hed_loop⟩ := vp.loopBlocks fr1.label hlab
              have hbeq : b0 = blk := Option.some.inj (hb0.symm.trans hblk); subst b0
              by_cases hlt : fr1.pos < blk.body.size
              · unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases hi : blk.body[fr1.pos]'hlt with
                | call _ _ _ =>
                    have := hsafeAll _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt))
                    rw [hi] at this; simp [instSafeInLoop] at this
                | _ => simp only [hi] at hstep; split at hstep <;> cases hstep
              · have hpos_eq : fr1.pos = blk.body.size := by omega
                have hblk' : (applyPlan f plan).blocks[fr2.label]? =
                    some (rewriteOrigBlock plan fr1.label blk) := by
                  rw [hlab2]; exact applyPlan_get_mapLabel vp hblk
                have hnlt2 : ¬ fr2.pos < (rewriteOrigBlock plan fr1.label blk).body.size := by
                  rw [rewriteOrigBlock_body_in hlab, hpos2, hpos_eq, loopPosOff_size]; exact Nat.lt_irrefl _
                unfold Xv.step at hstep; simp only [hs1, hqf, hblk, hlt, ↓reduceDIte] at hstep
                cases ht : blk.term with
                | ret _ | tail _ _ | fail _ | trap => rw [ht] at htsafe; simp [termSafeInLoop] at htsafe
                | jmp e =>
                    simp only [ht] at hstep
                    have he_v := hed_loop e (by simp [ht, Term.edges])
                    have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                        fr1 rest1 fr1.env e = .next s1' true := by
                      cases s1; simp only at hs1; subst hs1; exact hstep
                    obtain ⟨_, s2_mid, hte2, _, _⟩ :=
                      inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv hbv hmem
                        hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                    refine .timeout (s' := s2_mid) ?_
                    cases s2; simp only at hs2 hctx; subst hs2 hctx
                    unfold Xv.step; simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                    simp only [rewriteOrigBlock, rewriteTerm, ht]
                    exact hte2
                | jcc p pargs defs c t e =>
                    simp only [ht] at hstep htsafe
                    simp only [termSafeInLoop, Bool.and_eq_true, beq_iff_eq] at htsafe
                    cases hj : execJcc p pargs defs c fr1.env s1.mem s1.ctx with
                    | none => simp only [hj] at hstep; cases hstep
                    | some tr =>
                        obtain ⟨ρ1', m1', taken⟩ := tr; simp only [hj] at hstep
                        obtain ⟨hm1_eq, ρ2', hj2, henv'⟩ :=
                          execJcc_mem_indep (m2 := s2.mem) henv htsafe.1 htsafe.2 hj
                        subst hm1_eq
                        have hbv' : evalBase ρ1' s1.ctx plan.base = some baseVal := by
                          cases hbe : plan.base with
                          | ctx => rw [hbe] at hbv; exact hbv
                          | r v =>
                              rw [hbe] at hbv hbi
                              simp only [baseInvariantInBlock, Bool.and_eq_true, Bool.not_eq_true',
                                not_contains_iff, ht, Term.defs] at hbi
                              unfold execJcc at hj
                              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
                                Option.some.injEq, Prod.mk.injEq] at hj
                              obtain ⟨bs, hbs, ⟨ρa, mema, fl⟩, heb, _, _, rfl, _, _⟩ := hj
                              have := execBound_get_of_not_def (v := v) (fun q hq b hbm hxv => by
                                simp only [List.mem_singleton] at hq; subst hq
                                exact hbi.2 (bindRow_defs_subset hbs b hbm v hxv)) heb
                              simp only [evalBase, this]; exact hbv
                        have he_v := hed_loop (if taken then t else e) (by cases taken <;> simp [ht, Term.edges])
                        have hte : takeEdge f { mem := s1.mem, ctx := s1.ctx, xmms := s1.xmms, stack := fr1 :: rest1 }
                            fr1 rest1 ρ1' (if taken then t else e) = .next s1' true := by
                          cases s1; simp only at hs1; subst hs1; exact hstep
                        obtain ⟨_, s2_mid, hte2, _, _⟩ :=
                          inLoop_takeEdge_step vp hqf hop hlab hfn2 hdsts2 hlab2 henv' hbv' hmem
                            hsz1 hsz2 hxm hrows hwrit hrest_rel he_v hte
                        refine .timeout (s' := s2_mid) ?_
                        cases s2; simp only at hs2 hctx; subst hs2 hctx
                        unfold Xv.step
                        simp only [hqf', hblk', hnlt2, ↓reduceDIte]
                        simp only [rewriteOrigBlock, rewriteTerm, ht, hj2]
                        cases taken <;> exact hte2

/-! ## 7. Public Capstone Theorems -/

/-- `optFunc` preserves function signature and calling convention. -/
theorem optFunc_spec (f : Func VReg) :
    (optFunc f).params = f.params ∧
    (optFunc f).results = f.results ∧
    (optFunc f).conv = f.conv := by
  cases hop : optPlan? f with
  | none => rw [optFunc_eq_of_optPlan?_none hop]; exact ⟨rfl, rfl, rfl⟩
  | some plan => rw [(optFunc_eq_of_optPlan?_some hop).2]; exact ⟨rfl, rfl, rfl⟩

/-- Exact evaluation preservation for non-stuck `Xv` executions at every clock `k`. -/
theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      simp only [Xv.State.initial, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at hi
      obtain ⟨fr, he, rfl⟩ := hi
      obtain ⟨he', _, _, htop⟩ := enter_rel q he
      have hi' : Xv.State.initial (optProgram q) args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [show (optProgram q).main = q.main from rfl, he']; rfl
      have hstate : StateRel q { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] }
          { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        refine ⟨rfl, X86.Xmms.size_empty, X86.Xmms.size_empty, .nil, ?_⟩
        cases hqf : q.funcs[fr.fn]? with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some f =>
            have ht := htop f hqf
            cases hop : optPlan? f with
            | none => simp [hop]
            | some plan =>
                simp only [hop] at ht ⊢
                obtain ⟨vp⟩ := validPlan_of_validate (optFunc_eq_of_optPlan?_some hop).1
                exact ⟨vp, ht vp mem ctx⟩
      have hi1 : Xv.State.initial q args mem ctx =
          some { mem, ctx, xmms := X86.Xmms.empty, stack := [fr] } := by
        unfold Xv.State.initial; rw [he]; rfl
      have hruns1 := Xv.runs_eval hi1
      have hruns2 := Xv.runs_eval hi'
      exact hruns2.eq (reaches_sim q (hruns1 k) hk hstate)

/-- Exact identity-clock simulation (`Sem.Sim Eq id`) for `optProgram`. -/
theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) where
  forward k _ := by
    by_cases hs : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hs ▸ .stuck⟩
    · exact ⟨k, optProgram_eval_eq q hs ▸ .refl fun _ => rfl⟩
  timeout k hk := by
    have hk' : Xv.eval q k args mem ctx = .timeout := hk
    exact .inl ((optProgram_eval_eq q (by rw [hk']; simp)).trans hk')

/-- Exact identity-clock simulation (`Sem.Sim Eq id`) for a single function `optFunc f`. -/
theorem optFunc_sim (f : Func VReg) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id
      (fun k => Xv.eval { funcs := #[f], main := 0 } k args mem ctx)
      (fun k => Xv.eval { funcs := #[optFunc f], main := 0 } k args mem ctx) :=
  optProgram_sim { funcs := #[f], main := 0 } args mem ctx

end IxCC.Xv.Select.Proof.LoopXmm
