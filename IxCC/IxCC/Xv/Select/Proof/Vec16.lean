import IxCC.Xv.Select.Vec16
import IxCC.Xv.Select.Proof.SinkJump
import IxCC.Xv.Select.Proof.RegSimd
import IxCC.Xv.Select.Proof.RegSimdMulti
import IxCC.Xv.Select.Proof.RegSimdU8
import IxCC.Xv.Select.Proof.RegSimdU64
import IxCC.Xv.Select.Proof.LoopXmm
import IxCC.Xv.Select.Proof.CarryChain
import IxCC.Xv.Select.Proof.Schedule
import IxCC.Xv.Select.Proof.XvSteps
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.XvRow
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Correctness of post-selection portable `.base` SIMD, carry-chain, and scheduling pipeline (`Xv.Select.Proof.Vec16`)

Proves that `Vec16.optProgram` refines its input `Xv.VProgram` with the
identity clock map (`optProgram_eval_eq`, `optProgram_sim`):

1. **Byte-level 128-bit zero-write lemmas**: `Memory.write128 d 0` agrees
   byte-for-byte with contiguous scalar zero-immediate `write?` sequences across
   `.w64`×2, `.w32`×4, `.w16`×8, and `.w8`×16.
2. **Scalar zero-store inversion & window soundness (`tryZero16_sound`)**:
   every fused `zero16` window is non-empty, call-free, preserves the register
   environment identically, and produces the exact same final memory as
   `Inst.vec16 .zero16 dst0 none none`.
3. **Lock-step simulation (`optProgramLinear_lockstep`)**: non-fused
   instructions and terminators step 1-to-1; inside a fused window of length `K`,
   the target stutters (`Star.refl`, 0 steps) for the first `K - 1` source steps
   and fires the single `Inst.vec16` on the `K`-th source step.
4. **Composition (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim`)**:
   composes `optProgramLinear` with `SinkJump`, `RegSimd`, `RegSimdMulti`,
   `RegSimdU8`, `RegSimdU64`, `LoopXmm`, `CarryChain`, and `Schedule`. -/

namespace IxCC.Xv.Select.Proof.Vec16

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Vec16
open IxCC.X86 (Memory Vec128 Width Vec16Op)
open IxCC.X86.Table (vecByte)

/-! ## Section 1: Byte-level memory and 128-bit zero-write lemmas -/

/-- Byte `i` (0-indexed, little-endian) of a 64-bit word. -/
def byte64 (v : Word) (i : Nat) : UInt8 :=
  UInt8.ofNat (v.toNat / 2 ^ (8 * i))

private theorem uint64_add_ofNat_inj {a : Word} {i j : Nat}
    (hi : i < 16) (hj : j < 16) (h : a + UInt64.ofNat i = a + UInt64.ofNat j) : i = j := by
  have h1 : UInt64.ofNat i = UInt64.ofNat j := by
    have := congrArg (fun x => x - a) h
    simpa [UInt64.add_comm] using this
  have h2 := congrArg UInt64.toNat h1
  rw [UInt64.toNat_ofNat_of_lt' (by show i < 2 ^ 64; omega),
      UInt64.toNat_ofNat_of_lt' (by show j < 2 ^ 64; omega)] at h2
  exact h2

private theorem u8_eq {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u64_eq {a b : Word} (h : a.toNat = b.toNat) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem byte64_eq_shift (v : Word) {i : Nat} (hi : i < 8) :
    byte64 v i = (v >>> UInt64.ofNat (8 * i)).toUInt8 := by
  apply u8_eq
  show (UInt8.ofNat (v.toNat / 2 ^ (8 * i))).toNat = (v >>> UInt64.ofNat (8 * i)).toUInt8.toNat
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    UInt64.toNat_ofNat_of_lt' (by show 8 * i < 2 ^ 64; omega)]
  have h2 : 8 * i % 64 = 8 * i := Nat.mod_eq_of_lt (by omega)
  rw [h2, Nat.shiftRight_eq_div_pow]

theorem writeLittle_perms (mem : Memory) (a v : Word) (count : Nat) :
    (mem.writeLittle a v count).readable = mem.readable ∧
    (mem.writeLittle a v count).writable = mem.writable :=
  ⟨X86.MemWord.writeLittle_readable mem a v count, X86.MemWord.writeLittle_writable mem a v count⟩

theorem writeLittle_bytes_inside (mem : Memory) (a v : Word) :
    ∀ (count : Nat), count ≤ 8 → ∀ {i : Nat}, i < count →
      (mem.writeLittle a v count).bytes (a + UInt64.ofNat i) = byte64 v i
  | 0, _, _, hi => absurd hi (by omega)
  | n + 1, hle, i, hi => by
      simp only [Memory.writeLittle, Memory.writeByte]
      by_cases h : i = n
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (byte64_eq_shift v (by omega)).symm
      · have hne : (a + UInt64.ofNat i == a + UInt64.ofNat n) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          exact h (uint64_add_ofNat_inj (by omega) (by omega) heq)
        rw [hne]
        exact writeLittle_bytes_inside mem a v n (by omega) (by omega)

theorem writeLittle_bytes_outside' (mem : Memory) (a v x : Word) (count : Nat)
    (hout : ∀ i < count, x ≠ a + UInt64.ofNat i) :
    (mem.writeLittle a v count).bytes x = mem.bytes x :=
  Memory.writeLittle_bytes_outside mem a v x count hout

theorem mem_eq_of_fields {m₁ m₂ : Memory}
    (hb : ∀ x, m₁.bytes x = m₂.bytes x)
    (hr : m₁.readable = m₂.readable) (hw : m₁.writable = m₂.writable) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [Memory.mk.injEq]
  exact ⟨funext hb, hr, hw⟩

theorem write128_perms (mem : Memory) (a : Word) (v : Vec128) :
    (mem.write128 a v).readable = mem.readable ∧
    (mem.write128 a v).writable = mem.writable := by
  unfold Memory.write128 Memory.write64 Memory.write
  have h1 := writeLittle_perms mem a v.lo 8
  have h2 := writeLittle_perms (mem.writeLittle a v.lo 8) (a + 8) v.hi 8
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem vecByte_lo (v : Vec128) {i : Nat} (hi : i < 8) :
    byte64 v.lo i = vecByte v i := by
  apply u8_eq
  show (UInt8.ofNat (v.lo.toNat / 2 ^ (8 * i))).toNat = (UInt8.ofNat ((v >>> (8 * i)).toNat)).toNat
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Vec128.lo, UInt64.toNat_ofNat', BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (8 * i) * 2 ^ (64 - 8 * i) = 2 ^ 64 := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (v.toNat % 2 ^ 64) / 2 ^ (8 * i) = (v.toNat / 2 ^ (8 * i)) % 2 ^ (64 - 8 * i) := by
    rw [← hpow, Nat.mod_mul_right_div_self]
  rw [hdiv]
  have h8 : 256 ∣ 2 ^ (64 - 8 * i) := by
    show 2 ^ 8 ∣ 2 ^ (64 - 8 * i); exact Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd _ h8

theorem vecByte_hi (v : Vec128) {i : Nat} (_hi : i < 8) :
    byte64 v.hi i = vecByte v (8 + i) := by
  apply u8_eq
  show (UInt8.ofNat (v.hi.toNat / 2 ^ (8 * i))).toNat = (UInt8.ofNat ((v >>> (8 * (8 + i))).toNat)).toNat
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Vec128.hi, UInt64.toNat_ofNat', BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  have hvlt : v.toNat / 2 ^ 64 < 2 ^ 64 := by
    have := v.isLt; exact Nat.div_lt_of_lt_mul (by omega)
  rw [Nat.mod_eq_of_lt hvlt, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hmul : 64 + 8 * i = 8 * (8 + i) := by omega
  rw [hmul]

theorem write128_bytes_inside (mem : Memory) (a : Word) (v : Vec128) {i : Nat} (hi : i < 16) :
    (mem.write128 a v).bytes (a + UInt64.ofNat i) = vecByte v i := by
  unfold Memory.write128 Memory.write64 Memory.write
  change ((mem.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).bytes (a + UInt64.ofNat i) = vecByte v i
  by_cases h8 : i < 8
  · rw [writeLittle_bytes_outside']
    · rw [writeLittle_bytes_inside mem a v.lo 8 (by omega) h8]
      exact vecByte_lo v h8
    · intro j hj heq
      have heq' : a + UInt64.ofNat i = a + UInt64.ofNat (8 + j) := by
        rw [UInt64.ofNat_add, ← UInt64.add_assoc]; exact heq
      have := uint64_add_ofNat_inj hi (by omega) heq'
      omega
  · have hsub : a + UInt64.ofNat i = (a + 8) + UInt64.ofNat (i - 8) := by
      have : i = 8 + (i - 8) := by omega
      conv => lhs; rw [this]
      rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
    rw [hsub, writeLittle_bytes_inside _ (a + 8) v.hi 8 (by omega) (by omega), vecByte_hi v (by omega)]
    congr 1; omega

theorem write128_bytes_outside (mem : Memory) (a x : Word) (v : Vec128)
    (hout : ∀ i < 16, x ≠ a + UInt64.ofNat i) :
    (mem.write128 a v).bytes x = mem.bytes x := by
  unfold Memory.write128 Memory.write64 Memory.write
  change ((mem.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8).bytes x = mem.bytes x
  rw [writeLittle_bytes_outside', writeLittle_bytes_outside']
  · intro i hi; exact hout i (by omega)
  · intro j hj heq
    have : x = a + UInt64.ofNat (8 + j) := by
      rw [UInt64.ofNat_add, ← UInt64.add_assoc]; exact heq
    exact hout (8 + j) (by omega) this

private theorem nat_or_mul_two_pow {x y k : Nat} (hx : x < 2 ^ k) :
    x ||| (y * 2 ^ k) = x + y * 2 ^ k := by
  induction k generalizing x with
  | zero =>
      have hx0 : x = 0 := by omega
      subst hx0; simp
  | succ k ih =>
      have hx' : x / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
        omega
      have hy : y * 2 ^ (k + 1) = (y * 2 ^ k) * 2 := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have hdiv2 : ∀ n : Nat, n / 2 = n >>> 1 := fun n => by
        rw [Nat.shiftRight_eq_div_pow]
      have hdiv : (x ||| (y * 2 ^ (k + 1))) / 2 = (x / 2) ||| (y * 2 ^ k) := by
        rw [hdiv2, Nat.shiftRight_or_distrib, ← hdiv2, ← hdiv2, hy, Nat.mul_div_cancel _ (by omega)]
      have hmod : (x ||| (y * 2 ^ (k + 1))) % 2 = x % 2 := by
        rw [hy]
        have htb : (x ||| (y * 2 ^ k * 2)).testBit 0 = x.testBit 0 := by
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_left]
          simp
        have h1 : ∀ n : Nat, n % 2 = if n.testBit 0 then 1 else 0 := fun n => by
          rw [Nat.testBit_zero]
          by_cases hm : n % 2 = 1 <;> simp [hm] <;> omega
        rw [h1, htb, ← h1]
      have := ih hx'
      omega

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
  · exact Memory.rangeAllowed_of_forall P a n

theorem byte64_zero (i : Nat) : byte64 0 i = 0 := by
  simp [byte64]

theorem vecByte_zero (i : Nat) : vecByte 0 i = 0 := by
  apply u8_eq
  show (UInt8.ofNat (((0 : Vec128) >>> (8 * i)).toNat)).toNat = 0
  simp

private theorem laneCount_mul_bytes (w : Width) : laneCount w * w.bytes = 16 := by
  cases w <;> decide

private theorem width_bytes_le8 (w : Width) : w.bytes ≤ 8 := by
  cases w <;> decide

private theorem mem_eq_write128 {mem mem' : Memory} {d : Word} {vec : Vec128} {w : Width}
    (hrm : mem'.readable = mem.readable) (hwm : mem'.writable = mem.writable)
    (hins : ∀ i < laneCount w, ∀ j < w.bytes,
      mem'.bytes (d + UInt64.ofNat (i * w.bytes + j)) = vecByte vec (i * w.bytes + j))
    (hout : ∀ x, (∀ off, off < 16 → x ≠ d + UInt64.ofNat off) → mem'.bytes x = mem.bytes x) :
    mem' = mem.write128 d vec := by
  have hp := write128_perms mem d vec
  apply mem_eq_of_fields _ (hrm.trans hp.1.symm) (hwm.trans hp.2.symm)
  intro x
  by_cases h : ∃ off < 16, x = d + UInt64.ofNat off
  · obtain ⟨off, hoff, rfl⟩ := h
    rw [write128_bytes_inside mem d vec hoff]
    have hwb : 0 < w.bytes := by cases w <;> decide
    have hmul : w.bytes * laneCount w = 16 := by rw [Nat.mul_comm]; exact laneCount_mul_bytes w
    have hi : off / w.bytes < laneCount w := Nat.div_lt_of_lt_mul (by omega)
    have hj : off % w.bytes < w.bytes := Nat.mod_lt _ hwb
    have heq : off / w.bytes * w.bytes + off % w.bytes = off := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod off w.bytes
    have := hins (off / w.bytes) hi (off % w.bytes) hj
    rwa [heq] at this
  · have h' : ∀ off < 16, x ≠ d + UInt64.ofNat off := fun off hoff heq => h ⟨off, hoff, heq⟩
    rw [write128_bytes_outside mem d x vec h', hout x h']

/-! ## Section 2: `shiftAmode?` and zero-store inversion -/

theorem evalAmode_eq_evalV (ρ : Env) (ctx : Word) (a : Amode VReg) :
    evalAmode ρ ctx a = a.evalV ρ ctx := rfl

private theorem int_bmod_self {x : Int} {m : Nat} (hlo : -((m / 2 : Nat) : Int) ≤ x)
    (hhi : x < (((m + 1) / 2 : Nat) : Int)) : x.bmod m = x := by
  unfold Int.bmod
  by_cases hx : 0 ≤ x
  · have hmod : x % (m : Int) = x := Int.emod_eq_of_lt hx (by omega)
    rw [hmod]; dsimp only; split <;> omega
  · have hadd : x % (m : Int) = x + (m : Int) := by
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hadd]; dsimp only; split <;> omega

private theorem signExtend32_ofInt32 (d : Int32) :
    X86.signExtend32 d.toUInt32 = UInt64.ofBitVec (BitVec.signExtend 64 d.toBitVec) := by
  apply u64_eq
  unfold X86.signExtend32
  have hdn : d.toUInt32.toNat = d.toBitVec.toNat := rfl
  have hlt32 : d.toBitVec.toNat < 2 ^ 32 := d.toBitVec.isLt
  have h8 : (0x80000000 : UInt32).toNat = 2 ^ 31 := rfl
  by_cases h : d.toUInt32 < 0x80000000
  · simp only [h, ↓reduceIte]
    have hlt31 : d.toBitVec.toNat < 2 ^ 31 := by
      have h1 : d.toUInt32.toNat < (0x80000000 : UInt32).toNat := h
      rw [hdn, h8] at h1; exact h1
    have hmsb : d.toBitVec.msb = false := by
      rw [BitVec.msb_eq_decide]; simp [Nat.not_le.mpr hlt31]
    change d.toUInt32.toUInt64.toNat = (BitVec.signExtend 64 d.toBitVec).toNat
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_toUInt64, hdn, BitVec.toNat_setWidth, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (by show d.toBitVec.toNat < 2 ^ 64; omega)).symm
  · simp only [h, ↓reduceIte]
    have hge31 : 2 ^ 31 ≤ d.toBitVec.toNat := by
      have h1 : ¬ d.toUInt32.toNat < (0x80000000 : UInt32).toNat := h
      rw [hdn, h8] at h1; omega
    have hmsb : d.toBitVec.msb = true := by
      rw [BitVec.msb_eq_decide]; simp [hge31]
    change (d.toUInt32.toUInt64 ||| 0xffffffff00000000).toNat = (BitVec.signExtend 64 d.toBitVec).toNat
    rw [BitVec.toNat_signExtend, hmsb]
    simp only [↓reduceIte, UInt64.toNat_or, UInt32.toNat_toUInt64, hdn, BitVec.toNat_setWidth]
    have hhi : (0xffffffff00000000 : Word).toNat = (2 ^ 32 - 1) * 2 ^ 32 := by decide
    rw [hhi, nat_or_mul_two_pow hlt32]
    have hsub : 2 ^ 64 - 2 ^ 32 = (2 ^ 32 - 1) * 2 ^ 32 := by decide
    rw [hsub, Nat.mod_eq_of_lt (by show d.toBitVec.toNat < 2 ^ 64; omega)]

private theorem shiftDisp_eq (d : Int32) (off : Nat)
    (hbd : -2147483648 ≤ d.toInt + (off : Int) ∧ d.toInt + (off : Int) ≤ 2147483647) :
    X86.signExtend32 (Int32.ofInt (d.toInt + (off : Int))).toUInt32 =
      X86.signExtend32 d.toUInt32 + UInt64.ofNat off := by
  rw [signExtend32_ofInt32, signExtend32_ofInt32]
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toInt_eq
  rw [UInt64.toBitVec_ofBitVec, UInt64.toBitVec_add, UInt64.toBitVec_ofBitVec, UInt64.toBitVec_ofNat']
  rw [BitVec.toInt_signExtend_of_le (by omega), Int32.toBitVec_ofInt, BitVec.toInt_ofInt]
  have hd1 : d.toInt < 2 ^ 31 := BitVec.toInt_lt (x := d.toBitVec)
  have hd2 : -(2 ^ 31 : Int) ≤ d.toInt := BitVec.le_toInt (x := d.toBitVec)
  have hbmod : (d.toInt + (off : Int)).bmod (2 ^ 32) = d.toInt + (off : Int) :=
    int_bmod_self (by omega) (by omega)
  have hoffInt : (BitVec.ofNat 64 off).toInt = (off : Int) := by
    rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact int_bmod_self (by omega) (by omega)
  rw [hbmod, BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by omega), hoffInt]
  change d.toInt + (off : Int) = (d.toInt + (off : Int)).bmod (2 ^ 64)
  exact (int_bmod_self (by omega) (by omega)).symm

theorem shiftAmode_spec {a a' : Amode VReg} {off : Nat} (h : shiftAmode? a off = some a') :
    a'.regs = a.regs ∧
    ∀ ρ ctx, evalAmode ρ ctx a' = (· + UInt64.ofNat off) <$> evalAmode ρ ctx a := by
  unfold shiftAmode? at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  split at h
  · rename_i hbd
    cases h
    have hdisp := shiftDisp_eq a.disp off hbd
    refine ⟨by cases a; rfl, fun ρ ctx => ?_⟩
    rcases a with ⟨base, index, disp⟩
    dsimp only at hdisp
    rcases base with _ | (r | _) <;> rcases index with _ | ⟨x, s⟩
    · simp only [evalAmode, hdisp]; simp [UInt64.add_assoc]
    · cases hx : ρ[x]? <;> (simp only [evalAmode, hx, hdisp]; simp [UInt64.add_assoc])
    · cases hr : ρ[r]? <;> (simp only [evalAmode, hr, hdisp]; simp [UInt64.add_assoc])
    · cases hr : ρ[r]? <;> cases hx : ρ[x]? <;> (simp only [evalAmode, hr, hx, hdisp]; simp [UInt64.add_assoc])
    · simp only [evalAmode, hdisp]; simp [UInt64.add_assoc]
    · cases hx : ρ[x]? <;> (simp only [evalAmode, hx, hdisp]; simp [UInt64.add_assoc])
  · cases h

theorem evalAmode_of_defined {ρ : Env} {ctx : Word} {a : Amode VReg}
    (h : ∀ r ∈ a.regs, ∃ v, ρ[r]? = some v) : ∃ addr, a.evalV ρ ctx = some addr := by
  rcases a with ⟨base, index, disp⟩
  rcases base with _ | (r | _) <;> rcases index with _ | ⟨x, s⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨vx, hx⟩ := h x (by simp [Amode.regs])
    exact ⟨0 + vx * s.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hx]⟩
  · obtain ⟨vr, hr⟩ := h r (by simp [Amode.regs])
    exact ⟨vr + 0 + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hr]⟩
  · obtain ⟨vr, hr⟩ := h r (by simp [Amode.regs])
    obtain ⟨vx, hx⟩ := h x (by simp [Amode.regs])
    exact ⟨vr + vx * s.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hr, hx]⟩
  · exact ⟨_, rfl⟩
  · obtain ⟨vx, hx⟩ := h x (by simp [Amode.regs])
    exact ⟨ctx + vx * s.word + X86.signExtend32 disp.toUInt32, by simp [Amode.evalV, hx]⟩

private theorem placer_use_loads {p p' : Placer} {x : VReg} {g : X86.GPR}
    (h : p.use x = some (g, p')) :
    (∀ q ∈ p.loads, q ∈ p'.loads) ∧ (g, x) ∈ p'.loads := by
  unfold Placer.use Placer.take at h
  cases hfr : p.free with
  | nil => simp [hfr] at h
  | cons g0 fs =>
      simp [hfr] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨fun q hq => by simp [hq], by simp⟩

private theorem placer_amode_loads_cover {p p' : Placer} {a : Amode VReg} {m : X86.MemAddr}
    (h : p.amode a = some (m, p')) :
    (∀ q ∈ p.loads, q ∈ p'.loads) ∧ ∀ u ∈ a.regs, ∃ g, (g, u) ∈ p'.loads := by
  rcases a with ⟨ab, ai, ad⟩
  rcases ab with _ | (r | _) <;> rcases ai with _ | ⟨x, s⟩ <;>
    simp only [Placer.amode, Amode.regs, Option.bind_eq_bind, Option.bind_some, pure,
      Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · rcases h with ⟨_, rfl⟩; exact ⟨fun _ hq => hq, by simp⟩
  · rcases h with ⟨⟨g, p1⟩, hu, ir, _, _, rfl⟩
    obtain ⟨hs, hm⟩ := placer_use_loads hu
    exact ⟨hs, fun u hu' => by simp at hu'; subst hu'; exact ⟨g, hm⟩⟩
  · rcases h with ⟨⟨g, p1⟩, hu, _, rfl⟩
    obtain ⟨hs, hm⟩ := placer_use_loads hu
    exact ⟨hs, fun u hu' => by simp at hu'; subst hu'; exact ⟨g, hm⟩⟩
  · rcases h with ⟨⟨g1, p1⟩, hu1, ⟨g2, p2⟩, hu2, ir, _, _, rfl⟩
    obtain ⟨hs1, hm1⟩ := placer_use_loads hu1
    obtain ⟨hs2, hm2⟩ := placer_use_loads hu2
    exact ⟨fun q hq => hs2 q (hs1 q hq), fun u hu' => by
      simp at hu'; rcases hu' with rfl | rfl
      · exact ⟨g1, hs2 _ hm1⟩
      · exact ⟨g2, hm2⟩⟩
  · rcases h with ⟨_, rfl⟩; exact ⟨fun _ hq => hq, by simp⟩
  · rcases h with ⟨⟨g, p1⟩, hu, ir, _, _, rfl⟩
    obtain ⟨hs, hm⟩ := placer_use_loads hu
    exact ⟨hs, fun u hu' => by simp at hu'; subst hu'; exact ⟨g, hm⟩⟩

private theorem placer_bound_loads_cover {p p' : Placer} {b : Bound VReg} {arg : Option X86.Arg}
    (h : p.bound b = some (arg, p')) :
    (∀ q ∈ p.loads, q ∈ p'.loads) ∧ ∀ u ∈ b.uses, ∃ g, (g, u) ∈ p'.loads := by
  cases b with
  | input s a =>
      cases a with
      | r y =>
          cases hfr : p.free with
          | nil => simp [Placer.bound, Placer.use, Placer.take, hfr] at h
          | cons g fs =>
              simp [Placer.bound, Placer.use, Placer.take, hfr] at h; obtain ⟨_, rfl⟩ := h
              exact ⟨fun q hq => by simp [hq], fun u hu => by simp [Bound.uses, XArg.regs] at hu; subst hu; exact ⟨g, by simp⟩⟩
      | m am =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨m, p1⟩, hm, hret⟩ := h; cases hret
          simpa [Bound.uses, XArg.regs] using placer_amode_loads_cover hm
      | i _ => simp [Placer.bound] at h; obtain ⟨_, rfl⟩ := h; exact ⟨fun _ hq => hq, by simp [Bound.uses, XArg.regs]⟩
  | memory s am =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨m, p1⟩, hm, hret⟩ := h; cases hret
      simpa [Bound.uses] using placer_amode_loads_cover hm
  | output _ _ =>
      cases hfr : p.free with
      | nil => simp [Placer.bound, Placer.take, hfr] at h
      | cons g fs =>
          simp [Placer.bound, Placer.take, hfr] at h; obtain ⟨_, rfl⟩ := h
          exact ⟨fun q hq => hq, by simp [Bound.uses]⟩
  | tied _ a _ =>
      cases hfr : p.free with
      | nil => simp [Placer.bound, Placer.use, Placer.take, hfr] at h
      | cons g fs =>
          simp [Placer.bound, Placer.use, Placer.take, hfr] at h; obtain ⟨_, rfl⟩ := h
          exact ⟨fun q hq => by simp [hq], fun u hu => by simp [Bound.uses] at hu; subst hu; exact ⟨g, by simp⟩⟩
  | fixedUse imp a =>
      simp [Placer.bound] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨fun q hq => by simp [hq], fun u hu => by simp [Bound.uses] at hu; subst hu; exact ⟨imp.reg, by simp⟩⟩
  | fixedDef _ _ =>
      simp [Placer.bound] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨fun q hq => hq, by simp [Bound.uses]⟩
  | fixedTied imp a _ =>
      simp [Placer.bound] at h; obtain ⟨_, rfl⟩ := h
      exact ⟨fun q hq => by simp [hq], fun u hu => by simp [Bound.uses] at hu; subst hu; exact ⟨imp.reg, by simp⟩⟩

private theorem placer_bounds_loads_cover :
    ∀ {p p' : Placer} {bs : List (Bound VReg)} {args : List X86.Arg},
      p.bounds bs = some (args, p') →
      (∀ q ∈ p.loads, q ∈ p'.loads) ∧ ∀ u ∈ bs.flatMap Bound.uses, ∃ g, (g, u) ∈ p'.loads
  | _, _, [], _, h => by cases h; exact ⟨fun _ hq => hq, by simp⟩
  | p, p', b :: bs, _, h => by
      simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨arg, p1⟩, h1, ⟨args, p2⟩, h2, hret⟩ := h; cases hret
      obtain ⟨hsub1, hcov1⟩ := placer_bound_loads_cover h1
      obtain ⟨hsub2, hcov2⟩ := placer_bounds_loads_cover h2
      refine ⟨fun q hq => hsub2 q (hsub1 q hq), fun u hu => ?_⟩
      simp only [List.flatMap_cons, List.mem_append] at hu
      rcases hu with hu | hu
      · obtain ⟨g, hg⟩ := hcov1 u hu; exact ⟨g, hsub2 _ hg⟩
      · exact hcov2 u hu

private theorem mapM_loadValue_mem {ρ : Env} :
    ∀ {ls : List (X86.GPR × VReg)} {vals : List (X86.GPR × Word)},
      ls.mapM (loadValue ρ) = some vals → ∀ q ∈ ls, ∃ v, ρ[q.2]? = some v
  | [], _, _, _, hq => by simp at hq
  | q :: qs, _, h, q', hq' => by
      simp only [List.mapM_cons, loadValue, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, v⟩, ⟨v', hv', hret1⟩, vals', hrec, _⟩ := h
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact ⟨v', hv'⟩
      · exact mapM_loadValue_mem hrec q' hq'

private theorem execBound_uses_defined {o : X86.Op} {bs : List (Bound VReg)}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (h : execBound [(o, bs)] ρ mem ctx = some (ρ', mem', fl)) :
    ∀ u ∈ bs.flatMap Bound.uses, ∃ v, ρ[u]? = some v := by
  unfold execBound at h
  simp only [List.foldlM_cons, List.foldlM_nil, placePart, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, p⟩, ⟨⟨_, _⟩, ⟨⟨args, p1⟩, hb, hret1⟩, hret0⟩, vals, hvals, _⟩ := h
  cases hret1; cases hret0
  intro u hu
  obtain ⟨g, hg⟩ := (placer_bounds_loads_cover hb).2 u hu
  exact mapM_loadValue_mem hvals (g, u) hg

theorem exec_zeroStore_inv {w : Width} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w, form := .MI, src := w } [] [.m am, .i 0]) = some (ρ', mem')) :
    ∃ addr, am.evalV ρ ctx = some addr ∧ mem.write? w addr 0 = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow { mn := .mov, w, form := .MI, src := w } [] [.m am, .i 0] =
      some [.memory (X86.Table.rmSlot w .write) am,
        .input (X86.Table.immSlot (X86.Table.ImmKind.argKind (X86.Table.fullImm w)) w) (.i 0)] := rfl
  have hex : ∃ fl, execBound [({ mn := .mov, w, form := .MI, src := w },
      [.memory (X86.Table.rmSlot w .write) am,
        .input (X86.Table.immSlot (X86.Table.ImmKind.argKind (X86.Table.fullImm w)) w) (.i 0)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h
    cases h2
    exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨addr, hm⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, hr]))
  cases hw : mem.write? w addr 0 with
  | ok m1 =>
      have hrun := exec_storeI w (c := 0) hm hw
      rw [hrun] at h; cases h
      exact ⟨addr, hm, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, -, hi, hrun⟩ :=
        mem_store (o := { mn := .mov, w, form := .MI, src := w }) (ctx := ctx) (am := am) (b := .i 0)
          (s₁ := X86.Table.rmSlot w .write)
          (s₂ := X86.Table.immSlot (X86.Table.ImmKind.argKind (X86.Table.fullImm w)) w)
          rfl hm (by simp) (by simp [XArg.regs])
      rw [hi 0 rfl] at hrun
      have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w, form := .MI, src := w } [] [.m am, .i 0]) = none := by
        rw [hrun]; cases w <;> row_simp [hmem, hev, hw]
      rw [hnone] at h; cases h

private theorem exec_first_amode_zero {i0 : Inst VReg} {w : Width} {dst0 : Amode VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchZeroStore? i0 = some (w, dst0)) (h : Inst.exec ρ mem ctx i0 = some (ρ', mem')) :
    ∃ d, evalAmode ρ ctx dst0 = some d := by
  unfold matchZeroStore? at hm
  split at hm <;> try cases hm
  split at hm <;> try cases hm
  rename_i src1 hsrc
  simp only [beq_iff_eq] at hsrc; subst src1
  obtain ⟨addr, hev, _, _⟩ := exec_zeroStore_inv h
  exact ⟨addr, hev⟩

/-! ## Section 3: `takeZeroStores` and `tryZero16` window soundness -/

def _root_.IxCC.Xv.Inst.isCall {ρ : Type} : Inst ρ → Bool
  | .call .. => true
  | _ => false

private theorem takeZeroStores_spec (w : Width) (dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeZeroStores w dst0 k rem is = some rest →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = rem ∧
        (∀ i ∈ pfx, i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r) ∧
        ∀ ρ mem ctx ρ' mem' d, evalAmode ρ ctx dst0 = some d →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          ρ' = ρ ∧
          mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
          (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
            mem.writable (d + UInt64.ofNat off) = true ∧
            mem'.bytes (d + UInt64.ofNat off) = 0) ∧
          (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes → x ≠ d + UInt64.ofNat off) →
            mem'.bytes x = mem.bytes x)
  | k, 0, is, rest, _, h => by
      cases h
      refine ⟨[], rfl, rfl, by simp, fun ρ mem ctx ρ' mem' d _ hex => ?_⟩
      cases hex
      exact ⟨rfl, rfl, rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl⟩
  | k, rem + 1, [], rest, _, h => by simp [takeZeroStores] at h
  | k, rem + 1, i :: is, rest, hbd, h => by
      simp only [takeZeroStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w', dst'⟩, hm, _, hg1, exp, hsh, _, hg2, hrec⟩ := h
      simp only [guard, pure, beq_iff_eq] at hg1 hg2
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      rename_i hwEq hdstEq
      subst w'; subst dst'
      have hbd' : (k + 1 + rem) * w.bytes ≤ 16 := by
        have : k + 1 + rem = k + (rem + 1) := by omega
        rw [this]; exact hbd
      obtain ⟨pfx, rfl, hlen, hnc, hspec⟩ := takeZeroStores_spec w dst0 (k + 1) rem is rest hbd' hrec
      have hiForm : i = .op { mn := .mov, w, form := .MI, src := w } [] [.m exp, .i 0] := by
        unfold matchZeroStore? at hm
        split at hm <;> try cases hm
        split at hm <;> try cases hm
        rename_i src1 hsrc
        simp only [beq_iff_eq] at hsrc; subst src1; rfl
      have hiCall : i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r := by
        rw [hiForm]; exact ⟨rfl, fun _ _ _ h => by cases h⟩
      refine ⟨i :: pfx, rfl, by simp [hlen],
        fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hiCall; exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' d hd0 hex
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, hex1⟩ := hex
      rw [hiForm] at hi1
      obtain ⟨addr, hev, hw1, hρ1⟩ := exec_zeroStore_inv hi1
      subst ρ₁
      obtain ⟨_, hshEval⟩ := shiftAmode_spec hsh
      have haddr : addr = d + UInt64.ofNat (k * w.bytes) := by
        have he := hshEval ρ ctx
        rw [evalAmode_eq_evalV, hev, hd0] at he
        simpa using he
      subst haddr
      simp only [Memory.write?, Memory.write] at hw1
      split at hw1 <;> try cases hw1
      rename_i hall
      have hwr : ∀ j < w.bytes, mem.writable (d + UInt64.ofNat (k * w.bytes + j)) = true := by
        intro j hj
        have := rangeAllowed_iff.mp hall j hj
        simpa [UInt64.add_assoc, UInt64.ofNat_add] using this
      have hwPerm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) 0 w.bytes
      obtain ⟨rfl, hrm, hwm, hins, hout⟩ := hspec ρ _ ctx ρ' mem' d hd0 hex1
      refine ⟨rfl, hrm.trans hwPerm.1, hwm.trans hwPerm.2, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          refine ⟨by rw [hoff]; exact hwr _ hj, ?_⟩
          rw [hout (d + UInt64.ofNat off) (fun off' h1 h2 heq => by
            have := uint64_add_ofNat_inj (by omega) (by omega) heq
            omega)]
          have haddrOff : d + UInt64.ofNat off = (d + UInt64.ofNat (k * w.bytes)) + UInt64.ofNat (off - k * w.bytes) := by
            conv => lhs; rw [hoff]
            rw [UInt64.ofNat_add, UInt64.add_assoc]
          rw [haddrOff, writeLittle_bytes_inside mem _ 0 w.bytes (width_bytes_le8 w) hj, byte64_zero]
        · have hge : (k + 1) * w.bytes ≤ off := by omega
          have hlt' : off < (k + 1 + rem) * w.bytes := by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [this]; exact hhi
          obtain ⟨hw', hb'⟩ := hins off hge hlt'
          exact ⟨by rwa [hwPerm.2] at hw', hb'⟩
      · intro x hx
        rw [hout x (fun off h1 h2 => hx off (by
          have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega)
          omega) (by
          have : k + 1 + rem = k + (rem + 1) := by omega
          rw [← this]; exact h2))]
        apply writeLittle_bytes_outside'
        intro j hj heq
        have heq' : x = d + UInt64.ofNat (k * w.bytes + j) := by
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
        have hlt : k * w.bytes + j < (k + (rem + 1)) * w.bytes := by
          have : (k + (rem + 1)) * w.bytes = k * w.bytes + (rem + 1) * w.bytes := Nat.add_mul _ _ _
          have : w.bytes ≤ (rem + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega)
          omega
        exact hx (k * w.bytes + j) (by omega) hlt heq'

theorem tryZero16_sound {is tseg after : List (Inst VReg)}
    (h : tryZero16 is = some (tseg, after)) :
    ∃ pfx, is = pfx ++ after ∧ pfx ≠ [] ∧ tseg ≠ [] ∧
      (∀ i ∈ pfx, i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
      ∀ ρ mem ctx ρ' mem',
        execSeq ρ mem ctx pfx = some (ρ', mem') →
        execSeq ρ mem ctx tseg = some (ρ', mem') := by
  unfold tryZero16 at h
  cases is with
  | nil => simp at h
  | cons i0 rest0 =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w, dst0⟩, hm0, after', htk, hret⟩ := h
      cases hret
      have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
      obtain ⟨pfx, hsplit, hlen, hnc, hspec⟩ := takeZeroStores_spec w dst0 0 (laneCount w) (i0 :: rest0) after hbd htk
      have hne : pfx ≠ [] := by intro he; rw [he] at hlen; cases w <;> simp [laneCount] at hlen
      refine ⟨pfx, hsplit, hne, by simp, hnc, by simp [Inst.isCall], ?_⟩
      intro ρ mem ctx ρ' mem' hex
      have hhd : ∃ ps, pfx = i0 :: ps := by
        cases pfx with
        | nil => exact absurd rfl hne
        | cons p0 ps =>
            simp only [List.cons_append, List.cons.injEq] at hsplit
            obtain ⟨rfl, -⟩ := hsplit; exact ⟨ps, rfl⟩
      obtain ⟨_, hpfx⟩ := hhd
      have hex0 : ∃ ρ₁ mem₁, Inst.exec ρ mem ctx i0 = some (ρ₁, mem₁) := by
        rw [hpfx] at hex
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨r1, m1⟩, h1, _⟩ := hex; exact ⟨r1, m1, h1⟩
      obtain ⟨_, _, h0⟩ := hex0
      obtain ⟨d, hd⟩ := exec_first_amode_zero hm0 h0
      obtain ⟨rfl, hrm, hwm, hins, hout⟩ := hspec ρ mem ctx ρ' mem' d hd hex
      have hwr16 : Memory.rangeAllowed mem.writable d 16 = true := by
        apply rangeAllowed_iff.mpr; intro off hoff
        exact (hins off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
      have hmemEq : mem' = mem.write128 d 0 := by
        apply mem_eq_write128 (w := w) hrm hwm
        · intro i hi j hj
          have hlt : i * w.bytes + j < (0 + laneCount w) * w.bytes := by
            rw [Nat.zero_add, laneCount_mul_bytes]
            have hmul := laneCount_mul_bytes w
            have : (i + 1) * w.bytes ≤ laneCount w * w.bytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          rw [(hins (i * w.bytes + j) (by omega) hlt).2, vecByte_zero]
        · intro x hx
          exact hout x (fun off _ hoff => hx off (by simpa [laneCount_mul_bytes] using hoff))
      simp [execSeq, Inst.exec, hd, Vec16Op.eval, Memory.write128?, hwr16, hmemEq]

/-! ## Section 4: Segment decomposition, lock-step diagram, and `optProgramLinear_sim` -/

/-- A segment pair `(seg, tseg)` in Pass 1: either a single unchanged
instruction, or a non-empty call-free window refined by a non-empty call-free
target sequence preserving both register environment and memory identically. -/
def SegRel (seg tseg : List (Inst VReg)) : Prop :=
  (seg = tseg ∧ tseg.length = 1) ∨
  (seg ≠ [] ∧ tseg ≠ [] ∧ (∀ i ∈ seg, i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
    ∀ ρ mem ctx ρ' mem',
      execSeq ρ mem ctx seg = some (ρ', mem') →
      execSeq ρ mem ctx tseg = some (ρ', mem'))

private theorem flatten_map_singleton {α : Type} :
    ∀ (xs : List α), (xs.map (fun x => [x])).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem optBodyFuel_spec :
    ∀ (fuel : Nat) (is : List (Inst VReg)),
      ∃ segs : List (List (Inst VReg) × List (Inst VReg)),
        is = (segs.map Prod.fst).flatten ∧
        optBodyFuel fuel is = (segs.map Prod.snd).flatten ∧
        ∀ i (hi : i < segs.length), SegRel segs[i].1 segs[i].2
  | 0, is => by
      refine ⟨is.map (fun x => ([x], [x])), ?_, ?_, fun i hi => .inl ⟨by simp, by simp⟩⟩
      · simp [List.map_map, Function.comp_def, flatten_map_singleton]
      · simp [optBodyFuel, List.map_map, Function.comp_def, flatten_map_singleton]
  | _fuel + 1, [] => ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | fuel + 1, i :: rest => by
      simp only [optBodyFuel]
      cases hm : tryZero16 (i :: rest) with
      | none =>
          obtain ⟨segs, hsrc, htgt, hseg⟩ := optBodyFuel_spec fuel rest
          refine ⟨([i], [i]) :: segs, by simp [hsrc], by simp [htgt], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact .inl ⟨rfl, rfl⟩
          | succ idx => exact hseg idx (by simp at hidx; omega)
      | some r =>
          rcases r with ⟨tseg, after⟩
          obtain ⟨pfx, hsp, hne1, hne2, hnc1, hnc2, hsem⟩ := tryZero16_sound hm
          obtain ⟨segs, hsrc, htgt, hseg⟩ := optBodyFuel_spec fuel after
          refine ⟨(pfx, tseg) :: segs, by simp [hsp, hsrc], by simp [htgt], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact .inr ⟨hne1, hne2, hnc1, hnc2, hsem⟩
          | succ idx => exact hseg idx (by simp at hidx; omega)

/-- Position offset in a flattened list of segments for segment index `i`. -/
def segOff (segs : List (List (Inst VReg))) (i : Nat) : Nat :=
  (segs.take i).flatten.length

private theorem segOff_succ {segs : List (List (Inst VReg))} {i : Nat} (hi : i < segs.length) :
    segOff segs (i + 1) = segOff segs i + segs[i].length := by
  simp only [segOff, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

private theorem segOff_len {segs : List (List (Inst VReg))} :
    segOff segs segs.length = segs.flatten.length := by
  simp [segOff]

private theorem seg_getElem_eq {segs : List (List (Inst VReg))} {i j : Nat}
    (hi : i < segs.length) (hj : j < segs[i].length) :
    segOff segs i + j < segs.flatten.length ∧
    segs.flatten[segOff segs i + j]'(by
      have h1 : segs = segs.take i ++ segs[i] :: segs.drop (i + 1) := by
        conv => lhs; rw [← List.take_append_drop i segs]
        rw [List.drop_eq_getElem_cons hi]
      have hflat : segs.flatten = (segs.take i).flatten ++ segs[i] ++ (segs.drop (i + 1)).flatten := by
        rw [List.append_assoc, ← List.flatten_cons, ← List.flatten_append, ← h1]
      rw [hflat]; simp only [List.length_append, segOff]; omega) = segs[i][j] := by
  have h1 : segs = segs.take i ++ segs[i] :: segs.drop (i + 1) := by
    conv => lhs; rw [← List.take_append_drop i segs]
    rw [List.drop_eq_getElem_cons hi]
  have hflat : segs.flatten = (segs.take i).flatten ++ segs[i] ++ (segs.drop (i + 1)).flatten := by
    rw [List.append_assoc, ← List.flatten_cons, ← List.flatten_append, ← h1]
  have hlt : segOff segs i + j < segs.flatten.length := by
    rw [hflat]; simp only [List.length_append, segOff]; omega
  refine ⟨hlt, ?_⟩
  have heq : segs.flatten[segOff segs i + j]? = some segs[i][j] := by
    rw [hflat, List.getElem?_append_left (by simp [segOff]; omega),
      List.getElem?_append_right (by simp [segOff])]
    simp [segOff, hj]
  rw [List.getElem?_eq_getElem hlt] at heq
  exact Option.some.inj heq

private theorem segOff_add_le_flatten {segs : List (List (Inst VReg))} {i : Nat} (hi : i < segs.length) :
    segOff segs i + segs[i].length ≤ segs.flatten.length := by
  rw [← segOff_succ hi]
  have h1 : segs = segs.take (i + 1) ++ segs.drop (i + 1) := (List.take_append_drop (i + 1) segs).symm
  have hflat : segs.flatten = (segs.take (i + 1)).flatten ++ (segs.drop (i + 1)).flatten := by
    rw [← List.flatten_append, ← h1]
  simp only [segOff]
  rw [hflat, List.length_append]
  omega

/-- Block-level relation between an original block `b` and its Pass 1 block `b'`. -/
structure BlockOptLinear (hasVec : Bool) (b b' : Block VReg) where
  params : b'.params = b.params
  term : b'.term = b.term
  cold : b'.cold = b.cold
  segs : List (List (Inst VReg) × List (Inst VReg))
  srcFlat : b.body.toList = (segs.map Prod.fst).flatten
  tgtFlat : b'.body.toList = (segs.map Prod.snd).flatten
  rel : ∀ k (hk : k < segs.length),
    (segs[k].1 = segs[k].2 ∧ segs[k].2.length = 1) ∨
    (hasVec = false ∧ SegRel segs[k].1 segs[k].2)

/-- Function-level relation between `f` and `optFuncLinear f`. -/
structure FuncOptLinear (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv
  blocksLen : f'.blocks.size = f.blocks.size
  block : ∀ l (hl : l < f.blocks.size), BlockOptLinear (funcHasVec f) f.blocks[l] (f'.blocks[l]'(by omega))

private def funcOptLinear_refl (f : Func VReg) : FuncOptLinear f f :=
  ⟨rfl, rfl, rfl, rfl, fun l hl =>
    ⟨rfl, rfl, rfl,
      f.blocks[l].body.toList.map (fun x => ([x], [x])),
      by simp [List.map_map, Function.comp_def, flatten_map_singleton],
      by simp [List.map_map, Function.comp_def, flatten_map_singleton],
      fun k hk => .inl ⟨by simp, by simp⟩⟩⟩

noncomputable def optFuncLinear_spec (f : Func VReg) : FuncOptLinear f (optFuncLinear f) := by
  unfold optFuncLinear
  split
  · exact funcOptLinear_refl f
  · rename_i hcond
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond
      exact Bool.eq_false_iff.mpr (fun h => hcond.2 h)
    refine ⟨rfl, rfl, rfl, by simp, ?_⟩
    intro l hl
    have hb_eq : (f.blocks.toList.map optBlock).toArray[l]'(by simp; omega) = optBlock f.blocks[l] := by
      simp [List.getElem_map]
    rw [hb_eq]
    unfold optBlock
    have hsp := optBodyFuel_spec f.blocks[l].body.toList.length f.blocks[l].body.toList
    have hsegs := Classical.choose_spec hsp
    exact ⟨rfl, rfl, rfl, Classical.choose hsp, hsegs.1, by simpa using hsegs.2.1,
      fun k hk => .inr ⟨hnoVec, hsegs.2.2 k hk⟩⟩

private def xmmAfter (i : Inst VReg) (xmms : X86.Xmms) : X86.Xmms :=
  match i with
  | .vec16 .. => (xmms.clear .xmm0).clear .xmm1
  | .externCall .. => X86.Xmms.empty
  | _ => xmms

private theorem execXmm_of_exec' {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word} {i : Inst VReg}
    {ext : ExternSpec.ExternEnv} {ρ' : Env} {mem' : Memory} (h : i.exec ρ mem ctx ext = some (ρ', mem')) :
    i.execXmm ρ xmms mem ctx ext = some (ρ', xmmAfter i xmms, mem') := by
  have h0 := Inst.execXmm_of_exec (xmms := xmms) h
  cases i <;> exact h0

private theorem exec_of_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (h : i.exec ρ mem ctx = some (ρ', mem')) :
    i.exec ρ mem ctx ext = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => simp [Inst.exec, ExternSpec.ExternEnv.empty] at h
  | _ => exact h

private theorem exec_to_empty {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hne : ∀ id a r, i ≠ .externCall id a r)
    (h : i.exec ρ mem ctx ext = some (ρ', mem')) : i.exec ρ mem ctx = some (ρ', mem') := by
  cases i with
  | externCall _ _ _ => exact absurd rfl (hne _ _ _)
  | _ => exact h

private theorem funcHasVec_of_vec {f : Func VReg} {l : Label} {b : Block VReg} {pos : Nat} {vi : VecInst VReg}
    (hb : f.blocks[l]? = some b) (hlt : pos < b.body.size) (hvi : b.body[pos] = .vec vi) :
    funcHasVec f = true := by
  have hl : l < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hbe : f.blocks[l] = b := (Array.getElem?_eq_some_iff.mp hb).2
  unfold funcHasVec
  rw [List.any_eq_true]
  refine ⟨b, ?_, ?_⟩
  · rw [← hbe]; exact Array.mem_toList_iff.2 (Array.getElem_mem hl)
  · rw [List.any_eq_true]
    exact ⟨b.body[pos]'hlt, Array.mem_toList_iff.2 (Array.getElem_mem hlt), by simp [hvi]⟩

private theorem funcHasVec_false_ne_vec {f : Func VReg} (hno : funcHasVec f = false)
    {l : Label} {b : Block VReg} {pos : Nat} (hb : f.blocks[l]? = some b) (hlt : pos < b.body.size)
    (vi : VecInst VReg) : b.body[pos] ≠ .vec vi := fun heq => by
  have := funcHasVec_of_vec hb hlt heq
  rw [hno] at this; cases this

private theorem execXmm_to_exec {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} {ext : ExternSpec.ExternEnv} (hnv : ∀ vi, i ≠ .vec vi)
    (hx : Inst.execXmm ρ xmms mem ctx i ext = some (ρ', xmms', mem')) :
    Inst.exec ρ mem ctx i ext = some (ρ', mem') ∧ xmms' = xmmAfter i xmms := by
  cases h : Inst.exec ρ mem ctx i ext with
  | none =>
      rw [Inst.execXmm_none_of_exec_none hnv h] at hx; cases hx
  | some rm =>
      have hxm := execXmm_of_exec' (xmms := xmms) h
      rw [hxm] at hx; cases hx
      exact ⟨rfl, rfl⟩

private theorem optProgramLinear_externs (q : VProgram) : (optProgramLinear q).externs = q.externs := rfl

private theorem step_noncall {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) (hnc : b.body[fr.pos].isCall = false) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match Inst.execXmm fr.env xmms mem ctx b.body[fr.pos] (ExternSpec.defaultEnv q.externs) with
      | some (env, xmms', mem') => .next { mem := mem', ctx, xmms := xmms', stack := { fr with pos := fr.pos + 1, env } :: rest } false
      | none => .stuck := by
  unfold Xv.step; simp only [hfq, hb, hlt, ↓reduceDIte]
  cases hi : b.body[fr.pos] with
  | call _ _ _ => rw [hi] at hnc; simp [Inst.isCall] at hnc
  | op _ _ _ => rfl
  | fused _ _ _ _ _ => rfl
  | chain _ => rfl
  | move _ _ => rfl
  | zero _ => rfl
  | vec16 _ _ _ _ => rfl
  | vec _ => rfl
  | externCall _ _ _ => rfl

private theorem step_body_stuck_or_next {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .stuck ∨
    ∃ s b0, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .next s b0 := by
  unfold Xv.step; simp only [hfq, hb, hlt, ↓reduceDIte]
  cases b.body[fr.pos] with
  | call g args rets => cases h : readAll fr.env args >>= Xv.enter q g <;> simp [h]
  | op o d a => cases h : Inst.execXmm fr.env xmms mem ctx (.op o d a) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | fused p pa c d ca => cases h : Inst.execXmm fr.env xmms mem ctx (.fused p pa c d ca) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | chain parts => cases h : Inst.execXmm fr.env xmms mem ctx (.chain parts) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | move dst src => cases h : Inst.execXmm fr.env xmms mem ctx (.move dst src) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | zero x => cases h : Inst.execXmm fr.env xmms mem ctx (.zero x) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | vec16 vop dst s1 s2 => cases h : Inst.execXmm fr.env xmms mem ctx (.vec16 vop dst s1 s2) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | vec vi => cases h : Inst.execXmm fr.env xmms mem ctx (.vec vi) (ExternSpec.defaultEnv q.externs) <;> simp [h]
  | externCall k args rets => cases h : Inst.execXmm fr.env xmms mem ctx (.externCall k args rets) (ExternSpec.defaultEnv q.externs) <;> simp [h]

/-- Execute a contiguous call-free instruction slice inside a block body in `0` clock ticks. -/
private theorem xv_star_seq {q : VProgram} {f : Func VReg} {b : Block VReg}
    {fr : Frame} {rest : List Frame} {mem' : Memory} {ctx : Word} {env' : Env}
    (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b) :
    ∀ (tseg : List (Inst VReg)) (pos : Nat) (env : Env) (xmms0 : X86.Xmms) (mem0 : Memory)
      (hle : pos + tseg.length ≤ b.body.size),
      (∀ idx (hidx : idx < tseg.length), b.body[pos + idx]'(by omega) = tseg[idx]) →
      (∀ i ∈ tseg, i.isCall = false) →
      execSeq env mem0 ctx tseg = some (env', mem') →
      ∃ xmms', Sem.Star (Xv.step q)
        { mem := mem0, ctx, xmms := xmms0, stack := { fr with pos, env } :: rest }
        0
        { mem := mem', ctx, xmms := xmms', stack := { fr with pos := pos + tseg.length, env := env' } :: rest }
  | [], pos, env, xmms0, mem0, _, _, _, hex => by
      simp only [execSeq, Option.some.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact ⟨xmms0, by simpa using Sem.Star.refl _⟩
  | inst :: restSeg, pos, env, xmms0, mem0, hle, hget, hnc, hex => by
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨env1, mem1⟩, h1, hrest⟩ := hex
      have hlt : pos < b.body.size := by simp at hle; omega
      have hbi : b.body[pos]'hlt = inst := by
        have h0 := hget 0 (by simp)
        simpa [Nat.add_zero, List.getElem_cons_zero] using h0
      have hnc0 : (b.body[pos]'hlt).isCall = false := by rw [hbi]; exact hnc inst (by simp)
      have hxm1 := Inst.execXmm_of_exec (xmms := xmms0) (exec_of_empty (ext := ExternSpec.defaultEnv q.externs) h1)
      have hstep : ∃ xmms1, Xv.step q { mem := mem0, ctx, xmms := xmms0, stack := { fr with pos, env } :: rest } =
          .next { mem := mem1, ctx, xmms := xmms1, stack := { fr with pos := pos + 1, env := env1 } :: rest } false := by
        have hs := step_noncall (q := q) (mem := mem0) (ctx := ctx) (xmms := xmms0) (fr := { fr with pos, env }) (rest := rest) hfq hb hlt hnc0
        dsimp only at hs
        rw [hs, hbi, hxm1]
        exact ⟨_, rfl⟩
      obtain ⟨xmms1, hstep⟩ := hstep
      obtain ⟨xmms', hih⟩ := xv_star_seq (rest := rest) hfq hb restSeg (pos + 1) env1 xmms1 mem1 (by simp at hle ⊢; omega)
        (fun idx hidx => by
          have := hget (idx + 1) (by simp; omega)
          have hpos : pos + (idx + 1) = pos + 1 + idx := by omega
          simpa [hpos] using this)
        (fun i hi => hnc i (by simp [hi])) hrest
      have hposEnd : pos + 1 + restSeg.length = pos + (inst :: restSeg).length := by simp; omega
      rw [hposEnd] at hih
      exact ⟨xmms', Sem.Star.free hstep hih⟩

private theorem execSeq_take_succ {ρ₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : Memory} {ctx : Word}
    {seg : List (Inst VReg)} {j : Nat} (hj : j < seg.length)
    (h1 : execSeq ρ₀ mem₀ ctx (seg.take j) = some (ρ₁, mem₁))
    (h2 : Inst.exec ρ₁ mem₁ ctx seg[j] = some (ρ₂, mem₂)) :
    execSeq ρ₀ mem₀ ctx (seg.take (j + 1)) = some (ρ₂, mem₂) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, execSeq_append h1,
    execSeq_singleton, h2]

/-- Suspended frame relation for Pass 1: synced at segment boundary `k` with identical `env`. -/
def SyncFrameRelLin (q : VProgram) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧ fr'.env = fr.env ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramLinear q).funcs[fr'.fn]? = some f' ∧
    ∃ _hf : FuncOptLinear f f',
      ∀ b, f.blocks[fr.label]? = some b →
        ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOptLinear (funcHasVec f) b b',
          ∃ k, k ≤ hbo.segs.length ∧
            fr.pos = segOff (hbo.segs.map Prod.fst) k ∧
            fr'.pos = segOff (hbo.segs.map Prod.snd) k

/-- Running frame + memory relation for Pass 1: either synced at segment index `k`,
or mid-way (`1 ≤ j < seg.length`) inside fused segment `k` while target waits at
`segOff (segs.map Prod.snd) k`. -/
def TopRelLin (q : VProgram) (ctx : Word) (mem₁ mem₂ : Memory) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramLinear q).funcs[fr'.fn]? = some f' ∧
    ∃ _hf : FuncOptLinear f f',
      (mem₁ = mem₂ ∧ fr'.env = fr.env ∧
        ∀ b, f.blocks[fr.label]? = some b →
          ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOptLinear (funcHasVec f) b b',
            ∃ k, k ≤ hbo.segs.length ∧
              fr.pos = segOff (hbo.segs.map Prod.fst) k ∧
              fr'.pos = segOff (hbo.segs.map Prod.snd) k)
      ∨
      (funcHasVec f = false ∧
        ∃ b b', f.blocks[fr.label]? = some b ∧ f'.blocks[fr'.label]? = some b' ∧
        ∃ (hbo : BlockOptLinear (funcHasVec f) b b') (k : Nat) (hk : k < hbo.segs.length) (j : Nat),
        let seg := hbo.segs[k].1
        let tseg := hbo.segs[k].2
        1 ≤ j ∧ j < seg.length ∧
        fr.pos = segOff (hbo.segs.map Prod.fst) k + j ∧
        fr'.pos = segOff (hbo.segs.map Prod.snd) k ∧
        tseg ≠ [] ∧ (∀ i ∈ seg, i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
        (∀ ρ mem ctx ρ' mem',
          execSeq ρ mem ctx seg = some (ρ', mem') →
          execSeq ρ mem ctx tseg = some (ρ', mem')) ∧
        execSeq fr'.env mem₂ ctx (seg.take j) = some (fr.env, mem₁))

inductive StackRelLin (q : VProgram) : List Frame → List Frame → Prop where
  | nil : StackRelLin q [] []
  | cons {fr fr' rest rest'} : SyncFrameRelLin q fr fr' → StackRelLin q rest rest' → StackRelLin q (fr :: rest) (fr' :: rest')

def XmmSync (q : VProgram) (fn : FunId) (xmms₁ xmms₂ : X86.Xmms) : Prop :=
  ∀ f, q.funcs[fn]? = some f → funcHasVec f = true → xmms₂ = xmms₁

def StateRelLin (q : VProgram) (s₁ s₂ : State) : Prop :=
  s₂.ctx = s₁.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => s₁.mem = s₂.mem
  | fr :: rest, fr' :: rest' =>
      XmmSync q fr.fn s₁.xmms s₂.xmms ∧ TopRelLin q s₁.ctx s₁.mem s₂.mem fr fr' ∧ StackRelLin q rest rest'
  | _, _ => False

private theorem optProgramLinear_func_get (q : VProgram) {fn : FunId} {f : Func VReg}
    (hf : q.funcs[fn]? = some f) :
    (optProgramLinear q).funcs[fn]? = some (optFuncLinear f) := by
  have hlt : fn < q.funcs.size := (Array.getElem?_eq_some_iff.mp hf).1
  have hval : q.funcs[fn] = f := (Array.getElem?_eq_some_iff.mp hf).2
  have hlt' : fn < (optProgramLinear q).funcs.size := by simp [optProgramLinear, hlt]
  rw [Array.getElem?_eq_getElem hlt']
  simp [optProgramLinear, hval]

private theorem enter_optProgramLinear {q : VProgram} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) :
    Xv.enter (optProgramLinear q) g vals = some fr := by
  unfold Xv.enter at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  have hf' := optProgramLinear_func_get q hf
  have hp : (optFuncLinear f).params = f.params := (optFuncLinear_spec f).params
  simp [hf', hp, hbp]

private theorem topRelLin_enter {q : VProgram} {ctx : Word} {mem : Memory} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) : TopRelLin q ctx mem mem fr fr := by
  unfold Xv.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  let hfopt := optFuncLinear_spec f
  refine ⟨rfl, rfl, rfl, f, optFuncLinear f, hf, optProgramLinear_func_get q hf, hfopt, .inl ⟨rfl, rfl, ?_⟩⟩
  intro b hb
  have hlt : 0 < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hbe : f.blocks[0] = b := (Array.getElem?_eq_some_iff.mp hb).2
  have hlt' : 0 < (optFuncLinear f).blocks.size := by rw [hfopt.blocksLen]; exact hlt
  refine ⟨(optFuncLinear f).blocks[0]'hlt', Array.getElem?_eq_getElem hlt', hbe ▸ hfopt.block 0 hlt,
    0, Nat.zero_le _, by simp [segOff], by simp [segOff]⟩

private theorem takeEdge_step_rel_lin {q : VProgram} {f f' : Func VReg} {hf : FuncOptLinear f f'}
    {s₁ s₂ : State} {fr fr' : Frame} {rest rest' : List Frame} {ρ : Env} {e : Edge VReg}
    {s₁' : State} {b : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramLinear q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (hrest : StackRelLin q rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' ρ e = .next s₂' b ∧ StateRelLin q s₁' s₂' := by
  unfold Xv.takeEdge at hs ⊢
  cases hra : readAll ρ e.args with
  | none => simp [hra] at hs
  | some vals =>
      rw [hra] at hs
      cases htb : f.blocks[e.target]? with
      | none => simp [htb] at hs
      | some tb =>
          rw [htb] at hs
          cases hbp : Lir.bindParams ρ tb.params vals with
          | none => simp [hbp] at hs
          | some ρ₁ =>
              simp only [hbp, Sem.Step.next.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              have hlt : e.target < f.blocks.size := (Array.getElem?_eq_some_iff.mp htb).1
              have htbe : f.blocks[e.target] = tb := (Array.getElem?_eq_some_iff.mp htb).2
              let hbo := htbe ▸ hf.block e.target hlt
              have hlt' : e.target < f'.blocks.size := hf.blocksLen.symm ▸ hlt
              have htb' : f'.blocks[e.target]? = some (f'.blocks[e.target]'hlt') :=
                Array.getElem?_eq_getElem hlt'
              rw [htb']; dsimp only; rw [hbo.params, hbp, hl]
              refine ⟨_, rfl, hctx, hxm, ?_, hrest⟩
              refine ⟨hfn, rfl, hd, f, f', hfq, hfq', hf, .inl ⟨hmem, rfl, ?_⟩⟩
              intro b0 hb0
              rw [htb] at hb0; cases hb0
              exact ⟨_, htb', hbo, 0, Nat.zero_le _, by simp [segOff], by simp [segOff]⟩

private theorem tgt_seg_star {q : VProgram} {f' : Func VReg} {b b' : Block VReg} {hv : Bool}
    {fr' : Frame} {rest' : List Frame} {xmms₀ : X86.Xmms} {mem₀ mem' : Memory} {ctx : Word} {σ' : Env}
    (hfq' : (optProgramLinear q).funcs[fr'.fn]? = some f') (hb' : f'.blocks[fr'.label]? = some b')
    (hbo : BlockOptLinear hv b b') {k : Nat} (hk : k < hbo.segs.length)
    (hpos' : fr'.pos = segOff (hbo.segs.map Prod.snd) k)
    (hnc2 : ∀ i ∈ hbo.segs[k].2, i.isCall = false)
    (hexT : execSeq fr'.env mem₀ ctx hbo.segs[k].2 = some (σ', mem')) :
    ∃ xmms', Sem.Star (Xv.step (optProgramLinear q))
      { mem := mem₀, ctx, xmms := xmms₀, stack := fr' :: rest' }
      0
      { mem := mem', ctx, xmms := xmms', stack := { fr' with pos := segOff (hbo.segs.map Prod.snd) (k + 1), env := σ' } :: rest' } := by
  have hkm : k < (hbo.segs.map Prod.snd).length := by simp [hk]
  have hle : segOff (hbo.segs.map Prod.snd) k + hbo.segs[k].2.length ≤ b'.body.size := by
    have h1 := segOff_add_le_flatten hkm
    rw [← Array.length_toList, hbo.tgtFlat]; simpa using h1
  have hget : ∀ idx (hidx : idx < hbo.segs[k].2.length),
      b'.body[segOff (hbo.segs.map Prod.snd) k + idx]'(by omega) = hbo.segs[k].2[idx] := by
    intro idx hidx
    obtain ⟨_, heq⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.snd) (i := k) (j := idx) hkm (by simpa using hidx)
    have h1 : b'.body[segOff (hbo.segs.map Prod.snd) k + idx]'(by omega) =
        b'.body.toList[segOff (hbo.segs.map Prod.snd) k + idx]'(by simp; omega) := rfl
    rw [h1]; simp only [hbo.tgtFlat]; simpa using heq
  obtain ⟨xmms', hstar⟩ := xv_star_seq (fr := fr') (rest := rest') hfq' hb' hbo.segs[k].2
    (segOff (hbo.segs.map Prod.snd) k) fr'.env xmms₀ mem₀ hle hget hnc2 hexT
  have hfrEq : ({ fr' with pos := segOff (hbo.segs.map Prod.snd) k, env := fr'.env } : Frame) = fr' := by
    cases fr'; simp_all
  have hsucc : segOff (hbo.segs.map Prod.snd) k + hbo.segs[k].2.length = segOff (hbo.segs.map Prod.snd) (k + 1) := by
    simpa using (segOff_succ hkm).symm
  rw [hfrEq, hsucc] at hstar
  exact ⟨xmms', hstar⟩

theorem optProgramLinear_lockstep (q : VProgram) :
    Validate.LockStep (Xv.step q) (Xv.step (optProgramLinear q)) (StateRelLin q) where
  next := by
    intro s₁ s₁' s₂ ch hm hs
    obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
    obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
    obtain ⟨hctx, hst⟩ := hm
    dsimp only at hctx hst; subst ctx₂
    cases stack₁ with
    | nil => simp [Xv.step] at hs
    | cons fr rest =>
        cases stack₂ with
        | nil => exact False.elim hst
        | cons fr' rest' =>
            obtain ⟨hxm, htop, hrest⟩ := hst
            obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hf, hmode⟩ := htop
            rcases hmode with ⟨rfl, henv, hblk⟩ | ⟨hfvF, b, b', hb, hb', hbo, k, hk, j, hj1, hjlt, hpos, hpos', hne2, hnc1, hnc2, hsem, hexTake⟩
            · -- Synced at segment index `k`
              have hs0 := hs
              unfold Xv.step at hs
              simp only [hfq] at hs
              cases hb : f.blocks[fr.label]? with
              | none => simp [hb] at hs
              | some b =>
                  rw [hb] at hs
                  obtain ⟨b', hb', hbo, k, hkle, hpos, hpos'⟩ := hblk b hb
                  by_cases hk : k < hbo.segs.length
                  · -- Inside body at segment `k`
                    have hsegRel := hbo.rel k hk
                    have hkm1 : k < (hbo.segs.map Prod.fst).length := by simp [hk]
                    have hkm2 : k < (hbo.segs.map Prod.snd).length := by simp [hk]
                    have hsegRel' : (hbo.segs[k].1 = hbo.segs[k].2 ∧ hbo.segs[k].2.length = 1) ∨
                        (funcHasVec f = false ∧ hbo.segs[k].1 ≠ [] ∧ hbo.segs[k].2 ≠ [] ∧
                          (∀ i ∈ hbo.segs[k].1, i.isCall = false ∧ ∀ id a r, i ≠ .externCall id a r) ∧ (∀ i ∈ hbo.segs[k].2, i.isCall = false) ∧
                          (∀ ρ mem ctx ρ' mem',
                            execSeq ρ mem ctx hbo.segs[k].1 = some (ρ', mem') →
                            execSeq ρ mem ctx hbo.segs[k].2 = some (ρ', mem'))) := by
                      rcases hsegRel with h1 | ⟨hfvF, h2⟩
                      · exact .inl h1
                      · rcases h2 with h1 | h3
                        · exact .inl h1
                        · exact .inr ⟨hfvF, h3⟩
                    have hsegLen : 0 < hbo.segs[k].1.length := by
                      rcases hsegRel' with ⟨heqS, hlen⟩ | ⟨_, hne1, _, _, _, _⟩
                      · rw [heqS]; omega
                      · cases h : hbo.segs[k].1 with
                        | nil => exact absurd h hne1
                        | cons _ _ => simp
                    obtain ⟨hposLt, hinstEq⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.fst) (i := k) (j := 0) hkm1 (by simpa using hsegLen)
                    have hposLtB : fr.pos < b.body.size := by
                      rw [hpos, ← Array.length_toList, hbo.srcFlat]; omega
                    simp only [hposLtB, ↓reduceDIte] at hs
                    have hbi : b.body[fr.pos] = hbo.segs[k].1[0] := by
                      have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hposLtB]) := rfl
                      rw [this]; simp only [hbo.srcFlat, hpos]; simpa using hinstEq
                    rcases hsegRel' with ⟨heqS, hlen1⟩ | ⟨hfvF, hne1, hne2, hnc1, hnc2, hsem⟩
                    · -- Unchanged singleton instruction
                      have htgtLen : 0 < hbo.segs[k].2.length := by omega
                      obtain ⟨hposLt', hinstEq'⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.snd) (i := k) (j := 0) hkm2 (by simpa using htgtLen)
                      have hposLtB' : fr'.pos < b'.body.size := by
                        rw [hpos', ← Array.length_toList, hbo.tgtFlat]; omega
                      have hbi' : b'.body[fr'.pos] = hbo.segs[k].2[0] := by
                        have : b'.body[fr'.pos] = b'.body.toList[fr'.pos]'(by simp [hposLtB']) := rfl
                        rw [this]; simp only [hbo.tgtFlat, hpos']; simpa using hinstEq'
                      have hbEq : b.body[fr.pos] = b'.body[fr'.pos] := by rw [hbi, hbi']; simp [heqS]
                      rw [hbEq] at hs
                      have hposNext : fr.pos + 1 = segOff (hbo.segs.map Prod.fst) (k + 1) := by
                        rw [segOff_succ hkm1, hpos]; simp [heqS, hlen1]
                      have hposNext' : fr'.pos + 1 = segOff (hbo.segs.map Prod.snd) (k + 1) := by
                        rw [segOff_succ hkm2, hpos']; simp [hlen1]
                      by_cases hcall : b'.body[fr'.pos].isCall = true
                      · cases hinst : b'.body[fr'.pos] with
                        | call g args rets =>
                            rw [hinst] at hs
                            cases hread : readAll fr.env args with
                            | none => simp [hread] at hs
                            | some vals =>
                                cases hent : Xv.enter q g vals with
                                | none => simp [hread, hent] at hs
                                | some callee =>
                                    simp only [hread, Option.bind_eq_bind, Option.bind_some, hent, Sem.Step.next.injEq] at hs
                                    obtain ⟨rfl, rfl⟩ := hs
                                    have hent' := enter_optProgramLinear hent
                                    have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                        .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rets } :: rest' } true := by
                                      unfold Xv.step; simp [hfq', hb', hposLtB', hinst, henv, hread, hent']
                                    refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), topRelLin_enter hent, StackRelLin.cons ?_ hrest⟩
                                    refine ⟨hfn, hl, rfl, henv, f, f', hfq, hfq', hf, fun b0 hb0 => ?_⟩
                                    rw [hb] at hb0; cases hb0
                                    exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                        | op _ _ _ | fused _ _ _ _ _ | chain _ | move _ _ | zero _ | vec16 _ _ _ _ | vec _ | externCall _ _ _ =>
                            rw [hinst] at hcall; simp [Inst.isCall] at hcall
                      · have hnc' : b'.body[fr'.pos].isCall = false := Bool.eq_false_iff.mpr hcall
                        have hncS : b.body[fr.pos].isCall = false := by rw [hbEq]; exact hnc'
                        have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hncS
                        rw [hbEq] at hs1
                        have hs' := step_noncall (q := optProgramLinear q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₂) (rest := rest') hfq' hb' hposLtB' hnc'
                        cases hex : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ b'.body[fr'.pos] (ExternSpec.defaultEnv q.externs) with
                        | none =>
                            have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by rw [hs1, hex]
                            rw [this] at hs0; cases hs0
                        | some rm =>
                            rcases rm with ⟨ρ₁, xmms₁', mem₁'⟩
                            have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } =
                                .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr with pos := fr.pos + 1, env := ρ₁ } :: rest } false := by
                              rw [hs1, hex]
                            rw [this] at hs0; cases hs0
                            by_cases hfv : funcHasVec f = true
                            · have hxmEq : xmms₂ = xmms₁ := hxm f hfq hfv
                              subst hxmEq
                              have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                  .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr' with pos := fr'.pos + 1, env := ρ₁ } :: rest' } false := by
                                rw [hs', optProgramLinear_externs, henv, hex]
                              refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest⟩
                              refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, rfl, fun b0 hb0 => ?_⟩⟩
                              rw [hb] at hb0; cases hb0
                              exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                            · have hfvF : funcHasVec f = false := Bool.eq_false_iff.mpr hfv
                              have hnv : ∀ vi, b'.body[fr'.pos] ≠ .vec vi := fun vi h =>
                                funcHasVec_false_ne_vec hfvF hb hposLtB vi (hbEq.trans h)
                              obtain ⟨hex0, _⟩ := execXmm_to_exec hnv hex
                              have hxm' := execXmm_of_exec' (xmms := xmms₂) hex0
                              have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                  .next { mem := mem₁', ctx := ctx₁, xmms := xmmAfter b'.body[fr'.pos] xmms₂,
                                          stack := { fr' with pos := fr'.pos + 1, env := ρ₁ } :: rest' } false := by
                                rw [hs', optProgramLinear_externs, henv, hxm']
                              refine ⟨_, Sem.Star.single hstep', rfl,
                                (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                              refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, rfl, fun b0 hb0 => ?_⟩⟩
                              rw [hb] at hb0; cases hb0
                              exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                    · -- First step of a fused `zero16` window!
                      have hnv0 : ∀ vi, b.body[fr.pos] ≠ .vec vi := funcHasVec_false_ne_vec hfvF hb hposLtB
                      have hnotCall : b.body[fr.pos].isCall = false := by
                        rw [hbi]; exact (hnc1 _ (List.getElem_mem hsegLen)).1
                      have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hnotCall
                      cases hex0 : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] (ExternSpec.defaultEnv q.externs) with
                      | none =>
                          have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                            rw [hs1, Inst.execXmm_none_of_exec_none hnv0 hex0]
                          rw [this] at hs0; cases hs0
                      | some rm =>
                          have hxm0 := execXmm_of_exec' (xmms := xmms₁) hex0
                          have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } =
                              .next { mem := rm.2, ctx := ctx₁, xmms := xmmAfter b.body[fr.pos] xmms₁,
                                      stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                            rw [hs1, hxm0]
                          rw [this] at hs0; cases hs0
                          rw [hbi] at hex0
                          have hex0' := exec_to_empty (hnc1 _ (List.getElem_mem hsegLen)).2 hex0
                          have hexTake1 : execSeq fr'.env mem₁ ctx₁ (hbo.segs[k].1.take 1) = some (rm.1, rm.2) :=
                            henv ▸ execSeq_take_succ hsegLen rfl hex0'
                          by_cases hlen1 : 1 < hbo.segs[k].1.length
                          · -- Enter mid-window (`j = 1`), target stutters (`Star.refl`)!
                            refine ⟨_, Sem.Star.refl _, rfl,
                              (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                            exact ⟨hfvF, b, b', hb, hb', hbo, k, hk, 1, Nat.le_refl 1, hlen1, by simp [hpos],
                              hpos', hne2, hnc1, hnc2, hsem, hexTake1⟩
                          · -- Degenerate length-1 window
                            have hlenEq1 : hbo.segs[k].1.length = 1 := by omega
                            have htakeAll : hbo.segs[k].1.take 1 = hbo.segs[k].1 := List.take_of_length_le (by omega)
                            rw [htakeAll] at hexTake1
                            have hexT := hsem fr'.env mem₁ ctx₁ rm.1 rm.2 hexTake1
                            obtain ⟨xmms', hstar⟩ := tgt_seg_star (rest' := rest') (xmms₀ := xmms₂) hfq' hb' hbo hk hpos' hnc2 hexT
                            refine ⟨_, hstar, rfl,
                              (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, rfl, fun b0 hb0 => ?_⟩⟩
                            rw [hb] at hb0; cases hb0
                            refine ⟨b', hb', hbo, k + 1, by omega, ?_, rfl⟩
                            dsimp only; rw [segOff_succ hkm1, hpos]; simp [hlenEq1]
                  · -- At terminator (`k = hbo.segs.length`)
                    have hkEq : k = hbo.segs.length := by omega
                    have hpeq : fr.pos = b.body.size := by
                      rw [hpos, hkEq, ← Array.length_toList, hbo.srcFlat]
                      simpa using (segOff_len (segs := hbo.segs.map Prod.fst))
                    have hpeq' : fr'.pos = b'.body.size := by
                      rw [hpos', hkEq, ← Array.length_toList, hbo.tgtFlat]
                      simpa using (segOff_len (segs := hbo.segs.map Prod.snd))
                    have hnotLt : ¬ fr.pos < b.body.size := by omega
                    have hnotLt' : ¬ fr'.pos < b'.body.size := by omega
                    simp only [hnotLt, ↓reduceDIte] at hs
                    cases ht : b.term with
                    | jmp e =>
                        simp only [ht] at hs
                        obtain ⟨s₂', hte', hrel'⟩ := takeEdge_step_rel_lin (hf := hf) (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest }) (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' }) hfn hl hd hfq hfq' rfl rfl hxm hrest hs
                        refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                        unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, henv]; exact hte'
                    | jcc p pargs defs c t e =>
                        simp only [ht] at hs
                        cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                        | none => simp [hj] at hs
                        | some r =>
                            rcases r with ⟨ρ₁, mem₁', taken⟩
                            simp only [hj] at hs
                            obtain ⟨s₂', hte', hrel'⟩ :=
                              takeEdge_step_rel_lin (hf := hf) (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                                (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' })
                                hfn hl hd hfq hfq' rfl rfl hxm hrest hs
                            refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                            unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, henv, hj]; exact hte'
                    | ret vs =>
                        simp only [ht] at hs
                        cases hread : readAll fr.env vs with
                        | none => simp [hread] at hs
                        | some vals =>
                            simp only [hread] at hs
                            cases rest with
                            | nil => simp at hs
                            | cons caller rest1 =>
                                cases rest' with
                                | nil => cases hrest
                                | cons caller' rest1' =>
                                    cases hrest with
                                    | cons hcal hrest1 =>
                                        cases hbp : Lir.bindParams caller.env caller.dsts vals with
                                        | none => simp [hbp] at hs
                                        | some ρ₁ =>
                                            simp only [hbp, Sem.Step.next.injEq] at hs
                                            obtain ⟨rfl, rfl⟩ := hs
                                            obtain ⟨cfn, chl, chd, cenv, cf, cf', chfq, chfq', chf, chblk⟩ := hcal
                                            have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: caller' :: rest1' } =
                                                .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := { caller' with env := ρ₁, dsts := [] } :: rest1' } false := by
                                              unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, henv, hread, cenv, chd, hbp]
                                            refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest1⟩
                                            exact ⟨cfn, chl, rfl, cf, cf', chfq, chfq', chf, .inl ⟨rfl, rfl, chblk⟩⟩
                    | tail g args =>
                        simp only [ht] at hs
                        cases hread : readAll fr.env args with
                        | none => simp [hread] at hs
                        | some vals =>
                            cases hent : Xv.enter q g vals with
                            | none => simp [hread, hent] at hs
                            | some callee =>
                                simp only [hread, Option.bind_eq_bind, Option.bind_some, hent, Sem.Step.next.injEq] at hs
                                obtain ⟨rfl, rfl⟩ := hs
                                have hent' := enter_optProgramLinear hent
                                have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                    .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' } true := by
                                  unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, henv, hread, hent']
                                exact ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), topRelLin_enter hent, hrest⟩
                    | fail r => rw [ht] at hs; simp at hs
                    | trap => rw [ht] at hs; simp at hs
            · -- Mid-window (`1 ≤ j < seg.length`)
              have hkm1 : k < (hbo.segs.map Prod.fst).length := by simp [hk]
              obtain ⟨hposLt, hinstEq⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.fst) (i := k) (j := j) hkm1 (by simpa using hjlt)
              have hposLtB : fr.pos < b.body.size := by
                rw [hpos, ← Array.length_toList, hbo.srcFlat]; omega
              have hbi : b.body[fr.pos] = hbo.segs[k].1[j] := by
                have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hposLtB]) := rfl
                rw [this]; simp only [hbo.srcFlat, hpos]; simpa using hinstEq
              have hnvj : ∀ vi, b.body[fr.pos] ≠ .vec vi := funcHasVec_false_ne_vec hfvF hb hposLtB
              have hnotCall : b.body[fr.pos].isCall = false := by
                rw [hbi]; exact (hnc1 _ (List.getElem_mem hjlt)).1
              have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hnotCall
              cases hexj : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] (ExternSpec.defaultEnv q.externs) with
              | none =>
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                    rw [hs1, Inst.execXmm_none_of_exec_none hnvj hexj]
                  rw [this] at hs; cases hs
              | some rm =>
                  have hxmj := execXmm_of_exec' (xmms := xmms₁) hexj
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } =
                      .next { mem := rm.2, ctx := ctx₁, xmms := xmmAfter b.body[fr.pos] xmms₁,
                              stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                    rw [hs1, hxmj]
                  rw [this] at hs; cases hs
                  rw [hbi] at hexj
                  have hexj' := exec_to_empty (hnc1 _ (List.getElem_mem hjlt)).2 hexj
                  have hexNext := execSeq_take_succ hjlt hexTake hexj'
                  by_cases hmore : j + 1 < hbo.segs[k].1.length
                  · -- Still inside window: target stutters (`Star.refl`)
                    refine ⟨_, Sem.Star.refl _, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                    exact ⟨hfvF, b, b', hb, hb', hbo, k, hk, j + 1, by omega, hmore, by dsimp only; omega, hpos',
                      hne2, hnc1, hnc2, hsem, hexNext⟩
                  · -- Final instruction of window: execute `tseg` in 0 ticks and re-sync at `k + 1`!
                    have hlenEq : j + 1 = hbo.segs[k].1.length := by omega
                    have htakeAll : hbo.segs[k].1.take (j + 1) = hbo.segs[k].1 := List.take_of_length_le (by omega)
                    rw [htakeAll] at hexNext
                    have hexT := hsem fr'.env mem₂ ctx₁ rm.1 rm.2 hexNext
                    obtain ⟨xmms', hstar⟩ := tgt_seg_star (rest' := rest') (xmms₀ := xmms₂) hfq' hb' hbo hk hpos' hnc2 hexT
                    refine ⟨_, hstar, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, rfl, fun b0 hb0 => ?_⟩⟩
                    rw [hb] at hb0; cases hb0
                    refine ⟨b', hb', hbo, k + 1, by omega, ?_, rfl⟩
                    dsimp only; rw [segOff_succ hkm1, hpos]; simp [← hlenEq]; omega
  final := by
    intro s₁ s₂ r hm hf hr
    obtain ⟨mem₁, ctx₁, xmms₁, stack₁⟩ := s₁
    obtain ⟨mem₂, ctx₂, xmms₂, stack₂⟩ := s₂
    obtain ⟨hctx, hst⟩ := hm
    dsimp only at hctx hst; subst ctx₂
    cases stack₁ with
    | nil => cases hf <;> simp at hr ⊢
    | cons fr rest =>
        cases stack₂ with
        | nil => exact False.elim hst
        | cons fr' rest' =>
            obtain ⟨hxm, htop, hrest⟩ := hst
            obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hf', hmode⟩ := htop
            rcases hmode with ⟨rfl, henv, hblk⟩ | ⟨_, b, b', hb, hb', hbo, k, hk, j, hj1, hjlt, hpos, _, _, _, _, _, _⟩
            · -- Synced
              cases hb : f.blocks[fr.label]? with
              | none =>
                  have hs : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                    simp [Xv.step, hfq, hb]
                  rw [hs] at hf; cases hf; exact absurd rfl hr
              | some b =>
                  obtain ⟨b', hb', hbo, k, hkle, hpos, hpos'⟩ := hblk b hb
                  by_cases hk : k < hbo.segs.length
                  · have hsegRel := hbo.rel k hk
                    have hkm1 : k < (hbo.segs.map Prod.fst).length := by simp [hk]
                    have hsegLen : 0 < hbo.segs[k].1.length := by
                      rcases hsegRel with ⟨heqS, hlen⟩ | ⟨_, h2⟩
                      · rw [heqS]; omega
                      · rcases h2 with ⟨heqS, hlen⟩ | ⟨hne1, _, _, _, _⟩
                        · rw [heqS]; omega
                        · cases h : hbo.segs[k].1 with
                          | nil => exact absurd h hne1
                          | cons _ _ => simp
                    obtain ⟨hposLt, _⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.fst) (i := k) (j := 0) hkm1 (by simpa using hsegLen)
                    have hposLtB : fr.pos < b.body.size := by rw [hpos, ← Array.length_toList, hbo.srcFlat]; omega
                    have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB
                    rcases hst1 with hst1 | ⟨_, _, hst1⟩
                    · rw [hst1] at hf; cases hf; exact absurd rfl hr
                    · rw [hst1] at hf; cases hf
                  · -- Terminator!
                    have hkEq : k = hbo.segs.length := by omega
                    have hpeq : fr.pos = b.body.size := by
                      rw [hpos, hkEq, ← Array.length_toList, hbo.srcFlat]
                      simpa using (segOff_len (segs := hbo.segs.map Prod.fst))
                    have hpeq' : fr'.pos = b'.body.size := by
                      rw [hpos', hkEq, ← Array.length_toList, hbo.tgtFlat]
                      simpa using (segOff_len (segs := hbo.segs.map Prod.snd))
                    have hnotLt : ¬ fr.pos < b.body.size := by omega
                    have hnotLt' : ¬ fr'.pos < b'.body.size := by omega
                    refine ⟨_, Sem.Star.refl _, ?_⟩
                    cases ht : b.term with
                    | fail res =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .fail res := by
                          simp [Xv.step, hfq, hb, hnotLt, ht]
                        have h2 : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail res := by
                          simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht]
                        rw [h1] at hf; rw [h2]; exact hf
                    | trap =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .trap := by
                          simp [Xv.step, hfq, hb, hnotLt, ht]
                        have h2 : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                          simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht]
                        rw [h1] at hf; rw [h2]; exact hf
                    | ret vs =>
                        cases hread : readAll fr.env vs with
                        | none =>
                            have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                              simp [Xv.step, hfq, hb, hnotLt, ht, hread]
                            rw [h1] at hf; cases hf; exact absurd rfl hr
                        | some vals =>
                            cases rest with
                            | nil =>
                                cases rest' with
                                | cons _ _ => cases hrest
                                | nil =>
                                    have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := [fr] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq, hb, hnotLt, ht, hread]
                                    have h2 : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht, henv, hread]
                                    rw [h1] at hf; rw [h2]; exact hf
                            | cons caller rest1 =>
                                have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: caller :: rest1 } = .stuck ∨
                                    ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: caller :: rest1 } = .next s b0 := by
                                  unfold Xv.step; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht, hread]
                                  cases Lir.bindParams caller.env caller.dsts vals <;> simp
                                rcases h1 with h1 | ⟨_, _, h1⟩
                                · rw [h1] at hf; cases hf; exact absurd rfl hr
                                · rw [h1] at hf; cases hf
                    | jmp e =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s b0 := by
                          unfold Xv.step Xv.takeEdge; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht]
                          cases readAll fr.env e.args with
                          | none => exact .inl rfl
                          | some vals =>
                              cases f.blocks[e.target]? with
                              | none => exact .inl rfl
                              | some tb =>
                                  dsimp only
                                  cases Lir.bindParams fr.env tb.params vals with
                                  | none => exact .inl rfl
                                  | some _ => exact .inr ⟨_, _, rfl⟩
                        rcases h1 with h1 | ⟨_, _, h1⟩
                        · rw [h1] at hf; cases hf; exact absurd rfl hr
                        · rw [h1] at hf; cases hf
                    | jcc p pargs defs c t e =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s b0 := by
                          unfold Xv.step Xv.takeEdge; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht]
                          cases execJcc p pargs defs c fr.env mem₁ ctx₁ with
                          | none => exact .inl rfl
                          | some r =>
                              rcases r with ⟨ρ1, m1, tk⟩; simp only
                              cases readAll ρ1 (if tk then t else e).args with
                              | none => exact .inl rfl
                              | some vals =>
                                  cases f.blocks[(if tk then t else e).target]? with
                                  | none => exact .inl rfl
                                  | some tb =>
                                      dsimp only
                                      cases Lir.bindParams ρ1 tb.params vals with
                                      | none => exact .inl rfl
                                      | some _ => exact .inr ⟨_, _, rfl⟩
                        rcases h1 with h1 | ⟨_, _, h1⟩
                        · rw [h1] at hf; cases hf; exact absurd rfl hr
                        · rw [h1] at hf; cases hf
                    | tail g args =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s b0 := by
                          unfold Xv.step; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht]
                          cases readAll fr.env args >>= Xv.enter q g <;> simp
                        rcases h1 with h1 | ⟨_, _, h1⟩
                        · rw [h1] at hf; cases hf; exact absurd rfl hr
                        · rw [h1] at hf; cases hf
            · -- Mid-window: source is at a body instruction
              have hkm1 : k < (hbo.segs.map Prod.fst).length := by simp [hk]
              obtain ⟨hposLt, _⟩ := seg_getElem_eq (segs := hbo.segs.map Prod.fst) (i := k) (j := j) hkm1 (by simpa using hjlt)
              have hposLtB : fr.pos < b.body.size := by rw [hpos, ← Array.length_toList, hbo.srcFlat]; omega
              have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB
              rcases hst1 with hst1 | ⟨_, _, hst1⟩
              · rw [hst1] at hf; cases hf; exact absurd rfl hr
              · rw [hst1] at hf; cases hf

theorem optProgramLinear_initial {q : VProgram} {args : List Word} {mem : Memory} {ctx : Word} {s : State}
    (hi : Xv.State.initial q args mem ctx = some s) :
    Xv.State.initial (optProgramLinear q) args mem ctx = some s ∧ StateRelLin q s s := by
  unfold Xv.State.initial at hi ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
  obtain ⟨fr, hent, hret⟩ := hi; cases hret
  have hent' := enter_optProgramLinear hent
  have hmain : (optProgramLinear q).main = q.main := rfl
  refine ⟨?_, rfl, (fun _ _ _ => rfl), topRelLin_enter hent, StackRelLin.nil⟩
  rw [hmain, hent']; rfl

theorem optProgramLinear_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramLinear q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      obtain ⟨hi', hm⟩ := optProgramLinear_initial hi
      exact (optProgramLinear_lockstep q).eq hm (Xv.runs_eval hi) (Xv.runs_eval hi') hk

theorem optProgramLinear_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgramLinear q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      obtain ⟨hi', hm⟩ := optProgramLinear_initial hi
      exact (optProgramLinear_lockstep q).sim hm (Xv.runs_eval hi) (Xv.runs_eval hi')

/-! ## Section 5: Combined pipeline (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim`) -/

/-- Signature preservation witness for `optFunc` (used by `Backend/Proof/Funcs.lean`). -/
structure FuncOpt (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv

theorem optFunc_spec (f : Func VReg) : FuncOpt f (optFunc f) :=
  let f1 := optFuncLinear f
  let f2 := Select.SinkJump.optFunc f1
  let f3 := Select.RegSimd.optFunc f2
  let f4 := Select.RegSimdMulti.optFunc f3
  let f5 := Select.RegSimdU8.optFunc f4
  let f6 := Select.RegSimdU64.optFunc f5
  let f7 := Select.LoopXmm.optFunc f6
  let f8 := Select.CarryChain.optFunc f7
  let h1 := optFuncLinear_spec f
  let h2 := SinkJump.optFunc_spec f1
  let h3 := RegSimd.optFunc_spec f2
  let h4 := RegSimdMulti.optFunc_spec f3
  let h5 := RegSimdU8.optFunc_spec f4
  let h6 := RegSimdU64.optFunc_spec f5
  let h7 := LoopXmm.optFunc_spec f6
  let h8 := CarryChain.optFunc_spec f7
  let h9 := Schedule.optFunc_spec f8
  ⟨h9.1.trans (h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.params))))))),
   h9.2.1.trans (h8.2.1.trans (h7.2.1.trans (h6.2.1.trans (h5.2.1.trans (h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.results))))))),
   h9.2.2.trans (h8.2.2.trans (h7.2.2.trans (h6.2.2.trans (h5.2.2.trans (h4.2.2.trans (h3.2.2.trans (h2.2.2.trans h1.conv)))))))⟩

private theorem optProgram_eq_compose (q : VProgram) :
    optProgram q =
      Select.Schedule.optProgram
        (Select.CarryChain.optProgram
          (Select.LoopXmm.optProgram
            (Select.RegSimdU64.optProgram
              (Select.RegSimdU8.optProgram
                (Select.RegSimdMulti.optProgram
                  (Select.RegSimd.optProgram
                    (Select.SinkJump.optProgram
                      (optProgramLinear q)))))))) := by
  cases q with
  | mk funcs main externs =>
    simp only [optProgram, Select.Schedule.optProgram, Select.CarryChain.optProgram,
      Select.LoopXmm.optProgram, Select.RegSimdU64.optProgram, Select.RegSimdU8.optProgram,
      Select.RegSimdMulti.optProgram, Select.RegSimd.optProgram, Select.SinkJump.optProgram,
      optProgramLinear]
    refine congrArg (fun fs => ({ funcs := fs, main := main, externs := externs } : VProgram)) ?_
    apply Array.ext'
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun _ _ => rfl

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  rw [optProgram_eq_compose]
  let q1 := optProgramLinear q
  let q2 := Select.SinkJump.optProgram q1
  let q3 := Select.RegSimd.optProgram q2
  let q4 := Select.RegSimdMulti.optProgram q3
  let q5 := Select.RegSimdU8.optProgram q4
  let q6 := Select.RegSimdU64.optProgram q5
  let q7 := Select.LoopXmm.optProgram q6
  let q8 := Select.CarryChain.optProgram q7
  have h1 := optProgramLinear_eval_eq q hk
  have hk1 : Xv.eval q1 k args mem ctx ≠ .stuck := by rwa [h1]
  have h2 := (SinkJump.optProgram_eval_eq q1 hk1).trans h1
  have hk2 : Xv.eval q2 k args mem ctx ≠ .stuck := by rwa [h2]
  have h3 := (RegSimd.optProgram_eval_eq q2 hk2).trans h2
  have hk3 : Xv.eval q3 k args mem ctx ≠ .stuck := by rwa [h3]
  have h4 := (RegSimdMulti.optProgram_eval_eq q3 hk3).trans h3
  have hk4 : Xv.eval q4 k args mem ctx ≠ .stuck := by rwa [h4]
  have h5 := (RegSimdU8.optProgram_eval_eq q4 hk4).trans h4
  have hk5 : Xv.eval q5 k args mem ctx ≠ .stuck := by rwa [h5]
  have h6 := (RegSimdU64.optProgram_eval_eq q5 hk5).trans h5
  have hk6 : Xv.eval q6 k args mem ctx ≠ .stuck := by rwa [h6]
  have h7 := (LoopXmm.optProgram_eval_eq q6 hk6).trans h6
  have hk7 : Xv.eval q7 k args mem ctx ≠ .stuck := by rwa [h7]
  have h8 := (CarryChain.optProgram_eval_eq q7 hk7).trans h7
  have hk8 : Xv.eval q8 k args mem ctx ≠ .stuck := by rwa [h8]
  exact (Schedule.optProgram_eval_eq q8 hk8).trans h8

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgram_eval_eq q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk := .inl ((optProgram_eval_eq q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

theorem optFuncPreSchedWith_spec (isa : IsaTarget) (f : Func VReg) :
    FuncOpt f (optFuncPreSchedWith isa f) :=
  let f1 := optFuncLinear f
  let f2 := Select.SinkJump.optFunc f1
  let f3 := Select.RegSimd.optFuncWith isa f2
  let f4 := Select.RegSimdMulti.optFunc f3
  let f5 := Select.RegSimdU8.optFunc f4
  let f6 := Select.RegSimdU64.optFunc f5
  let f7 := Select.LoopXmm.optFunc f6
  let h1 := optFuncLinear_spec f
  let h2 := SinkJump.optFunc_spec f1
  let h3 := RegSimd.optFuncWith_spec isa f2
  let h4 := RegSimdMulti.optFunc_spec f3
  let h5 := RegSimdU8.optFunc_spec f4
  let h6 := RegSimdU64.optFunc_spec f5
  let h7 := LoopXmm.optFunc_spec f6
  let h8 := CarryChain.optFunc_spec f7
  ⟨h8.1.trans (h7.1.trans (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.params)))))),
   h8.2.1.trans (h7.2.1.trans (h6.2.1.trans (h5.2.1.trans (h4.2.1.trans (h3.2.1.trans (h2.2.1.trans h1.results)))))),
   h8.2.2.trans (h7.2.2.trans (h6.2.2.trans (h5.2.2.trans (h4.2.2.trans (h3.2.2.trans (h2.2.2.trans h1.conv))))))⟩

private theorem optProgramPreSchedWith_eq_compose (isa : IsaTarget) (q : VProgram) :
    optProgramPreSchedWith isa q =
      Select.CarryChain.optProgram
        (Select.LoopXmm.optProgram
          (Select.RegSimdU64.optProgram
            (Select.RegSimdU8.optProgram
              (Select.RegSimdMulti.optProgram
                (Select.RegSimd.optProgramWith isa
                  (Select.SinkJump.optProgram
                    (optProgramLinear q))))))) := by
  cases q with
  | mk funcs main externs =>
    simp only [optProgramPreSchedWith, Select.CarryChain.optProgram,
      Select.LoopXmm.optProgram, Select.RegSimdU64.optProgram, Select.RegSimdU8.optProgram,
      Select.RegSimdMulti.optProgram, Select.RegSimd.optProgramWith, Select.SinkJump.optProgram,
      optProgramLinear]
    refine congrArg (fun fs => ({ funcs := fs, main := main, externs := externs } : VProgram)) ?_
    apply Array.ext'
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun _ _ => rfl

theorem optProgramPreSchedWith_eval_eq (isa : IsaTarget) (q : VProgram) {k : Nat} {args : List Word}
    {mem : Memory} {ctx : Word} (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramPreSchedWith isa q) k args mem ctx = Xv.eval q k args mem ctx := by
  rw [optProgramPreSchedWith_eq_compose]
  let q1 := optProgramLinear q
  let q2 := Select.SinkJump.optProgram q1
  let q3 := Select.RegSimd.optProgramWith isa q2
  let q4 := Select.RegSimdMulti.optProgram q3
  let q5 := Select.RegSimdU8.optProgram q4
  let q6 := Select.RegSimdU64.optProgram q5
  let q7 := Select.LoopXmm.optProgram q6
  have h1 := optProgramLinear_eval_eq q hk
  have hk1 : Xv.eval q1 k args mem ctx ≠ .stuck := by rwa [h1]
  have h2 := (SinkJump.optProgram_eval_eq q1 hk1).trans h1
  have hk2 : Xv.eval q2 k args mem ctx ≠ .stuck := by rwa [h2]
  have h3 := (RegSimd.optProgramWith_eval_eq isa q2 hk2).trans h2
  have hk3 : Xv.eval q3 k args mem ctx ≠ .stuck := by rwa [h3]
  have h4 := (RegSimdMulti.optProgram_eval_eq q3 hk3).trans h3
  have hk4 : Xv.eval q4 k args mem ctx ≠ .stuck := by rwa [h4]
  have h5 := (RegSimdU8.optProgram_eval_eq q4 hk4).trans h4
  have hk5 : Xv.eval q5 k args mem ctx ≠ .stuck := by rwa [h5]
  have h6 := (RegSimdU64.optProgram_eval_eq q5 hk5).trans h5
  have hk6 : Xv.eval q6 k args mem ctx ≠ .stuck := by rwa [h6]
  have h7 := (LoopXmm.optProgram_eval_eq q6 hk6).trans h6
  have hk7 : Xv.eval q7 k args mem ctx ≠ .stuck := by rwa [h7]
  exact (CarryChain.optProgram_eval_eq q7 hk7).trans h7

theorem optProgramPreSchedWith_sim (isa : IsaTarget) (q : VProgram) (args : List Word)
    (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx)
      (fun k => Xv.eval (optProgramPreSchedWith isa q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgramPreSchedWith_eval_eq isa q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk :=
    .inl ((optProgramPreSchedWith_eval_eq isa q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

theorem optFuncWith_spec (isa : IsaTarget) (f : Func VReg) : FuncOpt f (optFuncWith isa f) :=
  let h8 := optFuncPreSchedWith_spec isa f
  let h9 := Schedule.optFunc_spec (optFuncPreSchedWith isa f)
  ⟨h9.1.trans h8.params, h9.2.1.trans h8.results, h9.2.2.trans h8.conv⟩

private theorem optProgramWith_eq_compose (isa : IsaTarget) (q : VProgram) :
    optProgramWith isa q = Select.Schedule.optProgram (optProgramPreSchedWith isa q) := by
  cases q with
  | mk funcs main externs =>
    simp only [optProgramWith, optProgramPreSchedWith, Select.Schedule.optProgram]
    refine congrArg (fun fs => ({ funcs := fs, main := main, externs := externs } : VProgram)) ?_
    apply Array.ext'
    simp only [List.map_map, Function.comp_def]
    exact List.map_congr_left fun _ _ => rfl

theorem optProgramWith_eval_eq (isa : IsaTarget) (q : VProgram) {k : Nat} {args : List Word}
    {mem : Memory} {ctx : Word} (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramWith isa q) k args mem ctx = Xv.eval q k args mem ctx := by
  rw [optProgramWith_eq_compose]
  let q8 := optProgramPreSchedWith isa q
  have h8 := optProgramPreSchedWith_eval_eq isa q hk
  have hk8 : Xv.eval q8 k args mem ctx ≠ .stuck := by rwa [h8]
  exact (Schedule.optProgram_eval_eq q8 hk8).trans h8

theorem optProgramWith_sim (isa : IsaTarget) (q : VProgram) (args : List Word)
    (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx)
      (fun k => Xv.eval (optProgramWith isa q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgramWith_eval_eq isa q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk :=
    .inl ((optProgramWith_eval_eq isa q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

end IxCC.Xv.Select.Proof.Vec16
