import IxCC.Xv.Select.Vec16
import IxCC.Xv.Select.Proof.SinkJump
import IxCC.Xv.Select.Proof.RegSimd
import IxCC.Xv.Select.Proof.XvSteps
import IxCC.Xv.Validate.Proof.Diagram
import IxCC.Xv.Validate.Proof.XvRow
import IxCC.Xv.Validate.Proof.Fuel

/-!
# Correctness of post-selection 16-byte SSE2 vectorization (`Xv.Select.Proof.Vec16`)

Proves that `Vec16.optProgram` refines its input `Xv.VProgram` with the
identity clock map (`optProgram_eval_eq`, `optProgram_sim`):

1. **Bitvector & 128-bit memory byte lemmas**: `write128`/`read128` and
   `Vec16Op.applyBin` agree byte-for-byte with contiguous scalar `write?`/`read?`
   sequences across `.w64`×2, `.w32`×4, `.w16`×8, and `.w8`×16.
2. **Scalar instruction inversion**: successful `Inst.exec` on matched scalar
   rows implies addressing modes, registers, and memory accesses succeed with
   their exact values.
3. **Window soundness (`matchWindow_sound`)**: every fused 16-byte window is
   non-empty, call-free, modifies only its eliminated temporary registers, and
   produces the exact same final memory as its replacement `Inst.vec16`.
4. **Environment congruence (`execBound_congr`, `Inst.exec_congr`,
   `execJcc_congr`)**: instructions and `jcc` terminators that avoid `dead`
   produce dead-equivalent environments and identical memory.
5. **Lock-step simulation (`optProgram_lockstep`)**: non-fused instructions and
   terminators step 1-to-1; inside a fused window of length `K`, the target
   stutters (`Star.refl`, 0 steps) for the first `K - 1` source steps and fires
   the single `Inst.vec16` on the `K`-th source step. -/

namespace IxCC.Xv.Select.Proof.Vec16

open IxCC.Lir (VReg Label FunId Word Env Frame)
open IxCC.Xv
open IxCC.Xv.Select
open IxCC.Xv.Select.Vec16
open IxCC.X86 (Memory Vec128 Width Vec16Op)
open IxCC.X86.Table (vecByte vecLane32 pack4U32 vecAdd8 vecAdd32)

/-! ## Section 1: Byte-level memory and 128-bit vector lemmas -/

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

private theorem u32_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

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
    (mem.writeLittle a v count).writable = mem.writable := by
  induction count with
  | zero => exact ⟨rfl, rfl⟩
  | succ n _ => simp [Memory.writeLittle, Memory.writeByte]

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

theorem readLittle_lt (mem : Memory) (a : Word) :
    ∀ (count : Nat), count ≤ 8 → (mem.readLittle a count).toNat < 2 ^ (8 * count)
  | 0, _ => by simp [Memory.readLittle]
  | n + 1, hle => by
      simp only [Memory.readLittle]
      have ih := readLittle_lt mem a n (by omega)
      have hb : (mem.bytes (a + UInt64.ofNat n)).toNat < 256 := (mem.bytes _).toBitVec.isLt
      have hshift : ((mem.bytes (a + UInt64.ofNat n)).toUInt64 <<< UInt64.ofNat (8 * n)).toNat =
          (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) := by
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by show 8 * n < 2 ^ 64; omega),
          UInt8.toNat_toUInt64]
        have hm2 : 8 * n % 64 = 8 * n := Nat.mod_eq_of_lt (by omega)
        rw [hm2, Nat.shiftLeft_eq]
        have hlt : (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) < 2 ^ 64 := by
          have hpow : 256 * 2 ^ (8 * n) ≤ 2 ^ 64 := by
            show 2 ^ 8 * 2 ^ (8 * n) ≤ 2 ^ 64; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))) hpow
        exact Nat.mod_eq_of_lt hlt
      rw [UInt64.toNat_or, hshift, nat_or_mul_two_pow ih]
      have hpow : 2 ^ (8 * (n + 1)) = 256 * 2 ^ (8 * n) := by
        show 2 ^ (8 * (n + 1)) = 2 ^ 8 * 2 ^ (8 * n)
        rw [← Nat.pow_add]; congr 1; omega
      have hmul : (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) + 2 ^ (8 * n) ≤ 256 * 2 ^ (8 * n) := by
        have : (mem.bytes (a + UInt64.ofNat n)).toNat + 1 ≤ 256 := by omega
        calc (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) + 2 ^ (8 * n)
            = ((mem.bytes (a + UInt64.ofNat n)).toNat + 1) * 2 ^ (8 * n) := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ 256 * 2 ^ (8 * n) := Nat.mul_le_mul_right _ this
      omega

theorem readLittle_byte64 (mem : Memory) (a : Word) :
    ∀ (count : Nat), count ≤ 8 → ∀ {i : Nat}, i < count →
      byte64 (mem.readLittle a count) i = mem.bytes (a + UInt64.ofNat i)
  | 0, _, _, hi => absurd hi (by omega)
  | n + 1, hle, i, hi => by
      have ih_lt := readLittle_lt mem a n (by omega)
      have hb : (mem.bytes (a + UInt64.ofNat n)).toNat < 256 := (mem.bytes _).toBitVec.isLt
      have hshift : ((mem.bytes (a + UInt64.ofNat n)).toUInt64 <<< UInt64.ofNat (8 * n)).toNat =
          (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) := by
        rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' (by show 8 * n < 2 ^ 64; omega),
          UInt8.toNat_toUInt64]
        have hm2 : 8 * n % 64 = 8 * n := Nat.mod_eq_of_lt (by omega)
        rw [hm2, Nat.shiftLeft_eq]
        have hlt : (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) < 2 ^ 64 := by
          have hpow : 256 * 2 ^ (8 * n) ≤ 2 ^ 64 := by
            show 2 ^ 8 * 2 ^ (8 * n) ≤ 2 ^ 64; rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
          exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos (by omega))) hpow
        exact Nat.mod_eq_of_lt hlt
      have hval : (mem.readLittle a (n + 1)).toNat =
          (mem.readLittle a n).toNat + (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * n) := by
        simp only [Memory.readLittle, UInt64.toNat_or, hshift]
        exact nat_or_mul_two_pow ih_lt
      apply u8_eq
      show (UInt8.ofNat ((mem.readLittle a (n + 1)).toNat / 2 ^ (8 * i))).toNat = (mem.bytes (a + UInt64.ofNat i)).toNat
      rw [hval, UInt8.toNat_ofNat']
      by_cases heq : i = n
      · subst heq
        rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt ih_lt, Nat.zero_add,
          Nat.mod_eq_of_lt hb]
      · have hilt : i < n := by omega
        have hpow : 2 ^ (8 * n) = 2 ^ (8 * (n - i)) * 2 ^ (8 * i) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
        have h8 : 256 ∣ 2 ^ (8 * (n - i)) := by
          show 2 ^ 8 ∣ 2 ^ (8 * (n - i)); exact Nat.pow_dvd_pow 2 (by omega)
        have hdvd : 256 ∣ (mem.bytes (a + UInt64.ofNat n)).toNat * 2 ^ (8 * (n - i)) :=
          Nat.dvd_trans h8 (Nat.dvd_mul_left _ _)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.add_zero, Nat.mod_mod]
        have ih := congrArg UInt8.toNat (readLittle_byte64 mem a n (by omega) hilt)
        simpa [byte64, UInt8.toNat_ofNat'] using ih

theorem read128_vecByte (mem : Memory) (a : Word) {i : Nat} (hi : i < 16) :
    vecByte (mem.read128 a) i = mem.bytes (a + UInt64.ofNat i) := by
  unfold Memory.read128
  by_cases h8 : i < 8
  · rw [← vecByte_lo _ h8, Vec128.lo_ofWords]
    exact readLittle_byte64 mem a 8 (by omega) h8
  · have hsub : i = 8 + (i - 8) := by omega
    conv => lhs; rw [hsub]
    rw [← vecByte_hi _ (by omega), Vec128.hi_ofWords]
    change byte64 (mem.readLittle (a + 8) 8) (i - 8) = _
    rw [readLittle_byte64 mem (a + 8) 8 (by omega) (by omega)]
    congr 1
    conv => rhs; rw [hsub]
    rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl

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

private theorem read?_ok_inv {mem : Memory} {w : Width} {a v : Word} (h : mem.read? w a = .ok v) :
    Memory.rangeAllowed mem.readable a w.bytes = true ∧ v = mem.read w a := by
  simp only [Memory.read?] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · simp at h

theorem byte64_zero (i : Nat) : byte64 0 i = 0 := by
  simp [byte64]

theorem vecByte_zero (i : Nat) : vecByte 0 i = 0 := by
  apply u8_eq
  show (UInt8.ofNat (((0 : Vec128) >>> (8 * i)).toNat)).toNat = 0
  simp

theorem byte64_truncate {w : Width} (v : Word) {i : Nat} (hi : i < w.bytes) :
    byte64 (w.truncate v) i = byte64 v i := by
  cases w with
  | w64 =>
      have : Width.w64.truncate v = v := by
        apply u64_eq
        simp [Width.truncate, Width.mask, UInt64.toNat_and]
        have : v.toNat &&& (2 ^ 64 - 1) = v.toNat % 2 ^ 64 := Nat.and_two_pow_sub_one_eq_mod _ 64
        change v.toNat &&& (2 ^ 64 - 1) = v.toNat
        rw [this]
        exact Nat.mod_eq_of_lt v.toBitVec.isLt
      rw [this]
  | w32 =>
      apply u8_eq
      show (UInt8.ofNat ((v &&& 0xffffffff).toNat / 2 ^ (8 * i))).toNat =
        (UInt8.ofNat (v.toNat / 2 ^ (8 * i))).toNat
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have hmask : (v &&& (0xffffffff : Word)).toNat = v.toNat % 2 ^ 32 := by
        rw [UInt64.toNat_and]; change v.toNat &&& (2 ^ 32 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod _ 32
      rw [hmask]
      have hpow : 2 ^ (8 * i) * 2 ^ (32 - 8 * i) = 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; simp [Width.bytes] at hi; omega
      rw [← hpow, Nat.mod_mul_right_div_self]
      have hdvd : 256 ∣ 2 ^ (32 - 8 * i) := by
        show 2 ^ 8 ∣ 2 ^ (32 - 8 * i); exact Nat.pow_dvd_pow 2 (by simp [Width.bytes] at hi; omega)
      exact Nat.mod_mod_of_dvd _ hdvd
  | w16 =>
      apply u8_eq
      show (UInt8.ofNat ((v &&& 0xffff).toNat / 2 ^ (8 * i))).toNat =
        (UInt8.ofNat (v.toNat / 2 ^ (8 * i))).toNat
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have hmask : (v &&& (0xffff : Word)).toNat = v.toNat % 2 ^ 16 := by
        rw [UInt64.toNat_and]; change v.toNat &&& (2 ^ 16 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod _ 16
      rw [hmask]
      have hpow : 2 ^ (8 * i) * 2 ^ (16 - 8 * i) = 2 ^ 16 := by rw [← Nat.pow_add]; congr 1; simp [Width.bytes] at hi; omega
      rw [← hpow, Nat.mod_mul_right_div_self]
      have hdvd : 256 ∣ 2 ^ (16 - 8 * i) := by
        show 2 ^ 8 ∣ 2 ^ (16 - 8 * i); exact Nat.pow_dvd_pow 2 (by simp [Width.bytes] at hi; omega)
      exact Nat.mod_mod_of_dvd _ hdvd
  | w8 =>
      have hi0 : i = 0 := by simp [Width.bytes] at hi; omega
      subst hi0
      apply u8_eq
      show (UInt8.ofNat ((v &&& 0xff).toNat / 1)).toNat = (UInt8.ofNat (v.toNat / 1)).toNat
      rw [Nat.div_one, Nat.div_one, UInt8.toNat_ofNat', UInt8.toNat_ofNat']
      have hmask : (v &&& (0xff : Word)).toNat = v.toNat % 256 := by
        rw [UInt64.toNat_and]; change v.toNat &&& (2 ^ 8 - 1) = _; exact Nat.and_two_pow_sub_one_eq_mod _ 8
      rw [hmask, Nat.mod_mod]

private theorem u8_testBit_ge8 (x : UInt8) {k : Nat} (hk : ¬ k < 8) :
    x.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem u32_testBit_ge32 (x : UInt32) {k : Nat} (hk : ¬ k < 32) :
    x.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem testBit_vecByte (v : Vec128) (i b : Nat) (hb : b < 8) :
    (vecByte v i).toNat.testBit b = v.toNat.testBit (8 * i + b) := by
  show (UInt8.ofNat ((v >>> (8 * i)).toNat)).toNat.testBit b = _
  rw [UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change ((v.toNat / 2 ^ (8 * i)) % 2 ^ 8).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hb, Nat.add_comm]

private theorem testBit_byte64 (v : Word) (i b : Nat) (hb : b < 8) :
    (byte64 v i).toNat.testBit b = v.toNat.testBit (8 * i + b) := by
  show (UInt8.ofNat (v.toNat / 2 ^ (8 * i))).toNat.testBit b = _
  rw [UInt8.toNat_ofNat']
  change ((v.toNat / 2 ^ (8 * i)) % 2 ^ 8).testBit b = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hb, Nat.add_comm]

theorem vecByte_xor (a b : Vec128) (i : Nat) :
    vecByte (a ^^^ b) i = vecByte a i ^^^ vecByte b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_xor, Nat.testBit_xor, testBit_vecByte _ _ _ hk, testBit_vecByte _ _ _ hk,
      testBit_vecByte _ _ _ hk, BitVec.toNat_xor, Nat.testBit_xor]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem vecByte_and (a b : Vec128) (i : Nat) :
    vecByte (a &&& b) i = vecByte a i &&& vecByte b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_and, Nat.testBit_and, testBit_vecByte _ _ _ hk, testBit_vecByte _ _ _ hk,
      testBit_vecByte _ _ _ hk, BitVec.toNat_and, Nat.testBit_and]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem vecByte_or (a b : Vec128) (i : Nat) :
    vecByte (a ||| b) i = vecByte a i ||| vecByte b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_or, Nat.testBit_or, testBit_vecByte _ _ _ hk, testBit_vecByte _ _ _ hk,
      testBit_vecByte _ _ _ hk, BitVec.toNat_or, Nat.testBit_or]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem byte64_xor (a b : Word) (i : Nat) : byte64 (a ^^^ b) i = byte64 a i ^^^ byte64 b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_xor, Nat.testBit_xor, testBit_byte64 _ _ _ hk, testBit_byte64 _ _ _ hk,
      testBit_byte64 _ _ _ hk, UInt64.toNat_xor, Nat.testBit_xor]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem byte64_and (a b : Word) (i : Nat) : byte64 (a &&& b) i = byte64 a i &&& byte64 b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_and, Nat.testBit_and, testBit_byte64 _ _ _ hk, testBit_byte64 _ _ _ hk,
      testBit_byte64 _ _ _ hk, UInt64.toNat_and, Nat.testBit_and]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem byte64_or (a b : Word) (i : Nat) : byte64 (a ||| b) i = byte64 a i ||| byte64 b i := by
  apply u8_eq; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [UInt8.toNat_or, Nat.testBit_or, testBit_byte64 _ _ _ hk, testBit_byte64 _ _ _ hk,
      testBit_byte64 _ _ _ hk, UInt64.toNat_or, Nat.testBit_or]
  · rw [u8_testBit_ge8 _ hk, u8_testBit_ge8 _ hk]

theorem byte64_add0 (a b : Word) : byte64 (a + b) 0 = byte64 a 0 + byte64 b 0 := by
  apply u8_eq
  show (UInt8.ofNat ((a + b).toNat / 1)).toNat = ((UInt8.ofNat (a.toNat / 1)) + (UInt8.ofNat (b.toNat / 1))).toNat
  rw [Nat.div_one, Nat.div_one, Nat.div_one, UInt8.toNat_add, UInt8.toNat_ofNat', UInt8.toNat_ofNat',
    UInt8.toNat_ofNat', UInt64.toNat_add]
  have hdvd : 256 ∣ 2 ^ 64 := by decide
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]

private theorem vecAdd8_go_spec (a b : Vec128) :
    ∀ (k acc : Nat),
      vecAdd8.go a b k acc < (acc + 1) * 256 ^ k ∧
      ∀ i < k, (vecAdd8.go a b k acc / 256 ^ i) % 256 = (vecByte a i + vecByte b i).toNat
  | 0, acc => ⟨by simp [vecAdd8.go], fun _ hi => absurd hi (by omega)⟩
  | k + 1, acc => by
      simp only [vecAdd8.go]
      have hbyte : (vecByte a k + vecByte b k).toNat < 256 := (vecByte a k + vecByte b k).toBitVec.isLt
      obtain ⟨hlt, hget⟩ := vecAdd8_go_spec a b k (acc * 256 + (vecByte a k + vecByte b k).toNat)
      refine ⟨?_, fun i hi => ?_⟩
      · have hle : acc * 256 + (vecByte a k + vecByte b k).toNat + 1 ≤ (acc + 1) * 256 := by omega
        calc vecAdd8.go a b k (acc * 256 + (vecByte a k + vecByte b k).toNat)
            < (acc * 256 + (vecByte a k + vecByte b k).toNat + 1) * 256 ^ k := hlt
          _ ≤ ((acc + 1) * 256) * 256 ^ k := Nat.mul_le_mul_right _ hle
          _ = (acc + 1) * 256 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 256 (256 ^ k)]
      · by_cases hik : i = k
        · subst hik
          have hlo : vecAdd8.go a b i 0 < 256 ^ i := by
            simpa using (vecAdd8_go_spec a b i 0).1
          have hlin : ∀ m x, vecAdd8.go a b m x = x * 256 ^ m + vecAdd8.go a b m 0 := by
            intro m
            induction m with
            | zero => intro x; simp [vecAdd8.go]
            | succ m ihm =>
                intro x
                simp only [vecAdd8.go]
                rw [ihm, ihm (0 * 256 + _), Nat.zero_mul, Nat.zero_add]
                rw [Nat.add_mul, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm (256 ^ m) 256,
                  ← Nat.mul_assoc, Nat.add_assoc]
          rw [hlin i (acc * 256 + (vecByte a i + vecByte b i).toNat)]
          rw [Nat.mul_comm _ (256 ^ i), Nat.mul_add_div (Nat.pow_pos (by omega)),
            Nat.div_eq_of_lt hlo, Nat.add_zero, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add,
            Nat.mod_mod, Nat.mod_eq_of_lt hbyte]
        · exact hget i (by omega)

theorem vecByte_vecAdd8 (a b : Vec128) {i : Nat} (hi : i < 16) :
    vecByte (vecAdd8 a b) i = vecByte a i + vecByte b i := by
  apply u8_eq
  show (UInt8.ofNat ((vecAdd8 a b >>> (8 * i)).toNat)).toNat = (vecByte a i + vecByte b i).toNat
  rw [vecAdd8, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  obtain ⟨hlt, hget⟩ := vecAdd8_go_spec a b 16 0
  have h128 : (0 + 1) * 256 ^ 16 = 2 ^ 128 := by decide
  have hlt128 : vecAdd8.go a b 16 0 < 2 ^ 128 := h128 ▸ hlt
  rw [Nat.mod_eq_of_lt hlt128]
  have hpow : 2 ^ (8 * i) = 256 ^ i := by
    show 2 ^ (8 * i) = (2 ^ 8) ^ i; rw [← Nat.pow_mul]
  change (vecAdd8.go a b 16 0 / 2 ^ (8 * i)) % 256 = _
  rw [hpow]
  exact hget i hi

theorem vecLane32_read128 (mem : Memory) (a : Word) {k : Nat} (hk : k < 4) :
    vecLane32 (mem.read128 a) k = (mem.read .w32 (a + UInt64.ofNat (4 * k))).toUInt32 := by
  apply u32_eq; apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < 32
  · have hq : b / 8 < 4 := by omega
    have hr : b % 8 < 8 := Nat.mod_lt _ (by omega)
    have h4k : 4 * k + b / 8 < 16 := by omega
    have hrb := read128_vecByte mem a h4k
    have hrl := readLittle_byte64 mem (a + UInt64.ofNat (4 * k)) 4 (by omega) hq
    have htb : (vecByte (mem.read128 a) (4 * k + b / 8)).toNat.testBit (b % 8) =
        (byte64 (mem.read .w32 (a + UInt64.ofNat (4 * k))) (b / 8)).toNat.testBit (b % 8) := by
      change (vecByte (mem.read128 a) (4 * k + b / 8)).toNat.testBit (b % 8) =
        (byte64 (mem.readLittle (a + UInt64.ofNat (4 * k)) 4) (b / 8)).toNat.testBit (b % 8)
      rw [hrb, hrl, UInt64.add_assoc, ← UInt64.ofNat_add]
    rw [testBit_vecByte _ _ _ hr, testBit_byte64 _ _ _ hr] at htb
    have hidx1 : 8 * (4 * k + b / 8) + b % 8 = 32 * k + b := by omega
    have hidx2 : 8 * (b / 8) + b % 8 = b := by omega
    rw [hidx1, hidx2] at htb
    show (UInt32.ofNat ((mem.read128 a >>> (32 * k)).toNat)).toNat.testBit b =
      (mem.read .w32 (a + UInt64.ofNat (4 * k))).toUInt32.toNat.testBit b
    rw [UInt32.toNat_ofNat', UInt64.toNat_toUInt32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (((mem.read128 a).toNat / 2 ^ (32 * k)) % 2 ^ 32).testBit b =
      ((mem.read .w32 (a + UInt64.ofNat (4 * k))).toNat % 2 ^ 32).testBit b
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp only [show b < 32 from hb, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    rw [Nat.add_comm]; exact htb
  · rw [u32_testBit_ge32 _ hb, u32_testBit_ge32 _ hb]

theorem vecByte_pack4U32 (l0 l1 l2 l3 : UInt32) {k j : Nat} (hk : k < 4) (hj : j < 4) :
    vecByte (pack4U32 l0 l1 l2 l3) (4 * k + j) =
      byte64 (match k with | 0 => l0.toUInt64 | 1 => l1.toUInt64 | 2 => l2.toUInt64 | _ => l3.toUInt64) j := by
  have h0 : l0.toNat < 2 ^ 32 := l0.toBitVec.isLt
  have h1 : l1.toNat < 2 ^ 32 := l1.toBitVec.isLt
  have h2 : l2.toNat < 2 ^ 32 := l2.toBitVec.isLt
  have h3 : l3.toNat < 2 ^ 32 := l3.toBitVec.isLt
  have hsum : l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96 < 2 ^ 128 := by omega
  apply u8_eq
  show (UInt8.ofNat ((pack4U32 l0 l1 l2 l3 >>> (8 * (4 * k + j))).toNat)).toNat = _
  simp only [pack4U32, byte64, UInt8.toNat_ofNat', BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hsum]
  rcases k with _ | _ | _ | _ | k
  · rcases j with _ | _ | _ | _ | j <;> simp [UInt32.toNat_toUInt64] <;> omega
  · rcases j with _ | _ | _ | _ | j <;> simp [UInt32.toNat_toUInt64] <;> omega
  · rcases j with _ | _ | _ | _ | j <;> simp [UInt32.toNat_toUInt64] <;> omega
  · rcases j with _ | _ | _ | _ | j <;> simp [UInt32.toNat_toUInt64] <;> omega
  · omega

theorem byte64_add32 (a b : Word) {j : Nat} (_hj : j < 4) :
    byte64 (Width.w32.truncate (a + b)) j = byte64 (a.toUInt32 + b.toUInt32).toUInt64 j := by
  have heq : Width.w32.truncate (a + b) = (a.toUInt32 + b.toUInt32).toUInt64 := by
    apply u64_eq
    simp only [Width.truncate, Width.mask, UInt64.toNat_and, UInt64.toNat_add,
      UInt32.toNat_toUInt64, UInt32.toNat_add, UInt64.toNat_toUInt32]
    change (a.toNat + b.toNat) % 2 ^ 64 &&& (2 ^ 32 - 1) = (a.toNat % 2 ^ 32 + b.toNat % 2 ^ 32) % 2 ^ 32
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide), Nat.add_mod]
  rw [heq]

/-! ## Section 2: `shiftAmode?` and scalar `Inst.exec` inversion -/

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

theorem evalAmode_congr {ρ₁ ρ₂ : Env} {ctx : Word} {a : Amode VReg}
    (h : ∀ r ∈ a.regs, ρ₁[r]? = ρ₂[r]?) : evalAmode ρ₁ ctx a = evalAmode ρ₂ ctx a := by
  rcases a with ⟨base, index, disp⟩
  rcases base with _ | (r | _) <;> rcases index with _ | ⟨x, s⟩ <;>
    simp [evalAmode, Amode.regs] at h ⊢
  · rw [h]
  · rw [h]
  · rw [h.1, h.2]
  · rw [h]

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

theorem exec_storeReg_inv {w : Width} {am : Amode VReg} {y : VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w, form := .MR, src := w } [] [.m am, .r y]) = some (ρ', mem')) :
    ∃ addr vy, am.evalV ρ ctx = some addr ∧ ρ[y]? = some vy ∧ mem.write? w addr vy = .ok mem' ∧ ρ' = ρ := by
  have hb : bindRow { mn := .mov, w, form := .MR, src := w } [] [.m am, .r y] =
      some [.memory (X86.Table.rmSlot w .write) am, .input (X86.Table.regSlot w .read) (.r y)] := rfl
  have hex : ∃ fl, execBound [({ mn := .mov, w, form := .MR, src := w },
      [.memory (X86.Table.rmSlot w .write) am, .input (X86.Table.regSlot w .read) (.r y)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h
    cases h2
    exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨addr, hm⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, hr]))
  obtain ⟨vy, hy⟩ := hdef y (by simp [Bound.uses, XArg.regs])
  cases hw : mem.write? w addr vy with
  | ok m1 =>
      have hrun := exec_storeR w hm hy hw
      rw [hrun] at h; cases h
      exact ⟨addr, vy, hm, hy, hw, rfl⟩
  | error e =>
      obtain ⟨m, arg, core, hmem, hev, hr, -, hrun⟩ :=
        mem_store (o := { mn := .mov, w, form := .MR, src := w }) (ctx := ctx) (am := am) (b := .r y)
          (s₁ := X86.Table.rmSlot w .write) (s₂ := X86.Table.regSlot w .read)
          rfl hm (by simp) (by simp [XArg.regs, hy])
      obtain ⟨ry, rfl, hry⟩ := hr y vy rfl hy
      have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w, form := .MR, src := w } [] [.m am, .r y]) = none := by
        rw [hrun]; cases w <;> row_simp [hmem, hev, hry, hw]
      rw [hnone] at h; cases h

theorem exec_load_inv {inst : Inst VReg} {w : Width} {x : VReg} {am : Amode VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchLoad? inst = some (w, x, am))
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ∃ addr v, am.evalV ρ ctx = some addr ∧ mem.read? w addr = .ok v ∧
      ρ' = ρ.insert x (w.truncate v) ∧ mem' = mem := by
  unfold matchLoad? at hm
  split at hm <;> try cases hm
  · -- .w64
    have hb : bindRow { mn := .mov, w := .w64, form := .RM, src := .w64 } [x] [.m am] =
        some [.output (X86.Table.regSlot .w64 .write) x, .input (X86.Table.rmSlot .w64 .read) (.m am)] := rfl
    have hex : ∃ fl, execBound [({ mn := .mov, w := .w64, form := .RM, src := .w64 },
        [.output (X86.Table.regSlot .w64 .write) x, .input (X86.Table.rmSlot .w64 .read) (.m am)])]
        ρ mem ctx = some (ρ', mem', fl) := by
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
    obtain ⟨_, hex'⟩ := hex
    have hdef := execBound_uses_defined hex'
    obtain ⟨addr, ha⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, XArg.regs, hr]))
    cases hr : mem.read? .w64 addr with
    | ok v =>
        have hrun := exec_movLoad (w := .w64) (x := x) (.inr rfl) ha hr
        rw [hrun] at h; cases h; exact ⟨addr, v, ha, hr, rfl, rfl⟩
    | error e =>
        obtain ⟨rx, m, core, hmem, hev, hrun⟩ := out_in_mem (o := { mn := .mov, w := .w64, form := .RM }) (ctx := ctx)
          (x := x) (s₁ := X86.Table.regSlot .w64 .write) (s₂ := X86.Table.rmSlot .w64 .read) rfl ha
        have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w64, form := .RM, src := .w64 } [x] [.m am]) = none := by
          rw [hrun]; row_simp [hmem, hev, hr]
        rw [hnone] at h; cases h
  · -- .w32
    have hb : bindRow { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m am] =
        some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w32 .read) (.m am)] := rfl
    have hex : ∃ fl, execBound [({ mn := .mov, w := .w32, form := .RM, src := .w32 },
        [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w32 .read) (.m am)])]
        ρ mem ctx = some (ρ', mem', fl) := by
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
    obtain ⟨_, hex'⟩ := hex
    have hdef := execBound_uses_defined hex'
    obtain ⟨addr, ha⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, XArg.regs, hr]))
    cases hr : mem.read? .w32 addr with
    | ok v =>
        have hrun := exec_movLoad (w := .w32) (x := x) (.inl rfl) ha hr
        rw [hrun] at h; cases h; exact ⟨addr, v, ha, hr, rfl, rfl⟩
    | error e =>
        obtain ⟨rx, m, core, hmem, hev, hrun⟩ := out_in_mem (o := { mn := .mov, w := .w32, form := .RM }) (ctx := ctx)
          (x := x) (s₁ := X86.Table.regSlot .w32 .write) (s₂ := X86.Table.rmSlot .w32 .read) rfl ha
        have hnone : Inst.exec ρ mem ctx (.op { mn := .mov, w := .w32, form := .RM, src := .w32 } [x] [.m am]) = none := by
          rw [hrun]; row_simp [hmem, hev, hr]
        rw [hnone] at h; cases h
  · -- .w8
    have hb : bindRow { mn := .movzx, w := .w32, form := .RM, src := .w8 } [x] [.m am] =
        some [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w8 .read) (.m am)] := rfl
    have hex : ∃ fl, execBound [({ mn := .movzx, w := .w32, form := .RM, src := .w8 },
        [.output (X86.Table.regSlot .w32 .write) x, .input (X86.Table.rmSlot .w8 .read) (.m am)])]
        ρ mem ctx = some (ρ', mem', fl) := by
      simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
      obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
    obtain ⟨_, hex'⟩ := hex
    have hdef := execBound_uses_defined hex'
    obtain ⟨addr, ha⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, XArg.regs, hr]))
    cases hr : mem.read? .w8 addr with
    | ok v =>
        have hrun := exec_movzxLoad (src := .w8) (x := x) (.inl rfl) ha hr
        rw [hrun] at h; cases h; exact ⟨addr, v, ha, hr, rfl, rfl⟩
    | error e =>
        obtain ⟨rx, m, core, hmem, hev, hrun⟩ := out_in_mem (o := { mn := .movzx, w := .w32, form := .RM, src := .w8 })
          (ctx := ctx) (x := x) (s₁ := X86.Table.regSlot .w32 .write) (s₂ := X86.Table.rmSlot .w8 .read) rfl ha
        have hnone : Inst.exec ρ mem ctx (.op { mn := .movzx, w := .w32, form := .RM, src := .w8 } [x] [.m am]) = none := by
          rw [hrun]; row_simp [hmem, hev, hr]
        rw [hnone] at h; cases h

/-- Scalar word operation corresponding to an ALU mnemonic. -/
def mnToAluOp? : X86.Mnemonic → Option X86.AluOp
  | .xor => some .xor
  | .and => some .and
  | .or => some .or
  | .add => some .add
  | _ => none

theorem exec_aluRM_inv {inst : Inst VReg} {mn : X86.Mnemonic} {w : Width} {dst a : VReg} {am : Amode VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchAluRM? inst = some (mn, w, dst, a, am))
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ∃ op addr va vb, mnToAluOp? mn = some op ∧ ρ[a]? = some va ∧ am.evalV ρ ctx = some addr ∧
      mem.read? w addr = .ok vb ∧ ρ' = ρ.insert dst (w.truncate (op.eval va vb)) ∧ mem' = mem := by
  unfold matchAluRM? at hm
  split at hm <;> try cases hm
  split at hm <;> try cases hm
  rename_i src0 hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨hsrc, hw⟩, hmn⟩ := hcond
  subst src0
  have ⟨op, hop, hmnEq⟩ : ∃ op : X86.AluOp, mnToAluOp? mn = some op ∧ mn = op.mnemonic := by
    rcases hmn with ((rfl | rfl) | rfl) | rfl
    · exact ⟨.xor, rfl, rfl⟩
    · exact ⟨.and, rfl, rfl⟩
    · exact ⟨.or, rfl, rfl⟩
    · exact ⟨.add, rfl, rfl⟩
  subst hmnEq
  have hb : bindRow { mn := op.mnemonic, w, form := .RM, src := w } [dst] [.r a, .m am] =
      some [.tied (X86.Table.regSlot w .readWrite) a dst, .input (X86.Table.rmSlot w .read) (.m am)] := by
    cases op <;> cases hw <;> rfl
  have hex : ∃ fl, execBound [({ mn := op.mnemonic, w, form := .RM, src := w },
      [.tied (X86.Table.regSlot w .readWrite) a dst, .input (X86.Table.rmSlot w .read) (.m am)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨va, hva⟩ := hdef a (by simp [Bound.uses])
  obtain ⟨addr, ha⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, XArg.regs, hr]))
  have hw' : w = .w32 ∨ w = .w64 := hw.symm
  cases hr : mem.read? w addr with
  | ok vb =>
      have hrun := exec_aluM op (x := dst) hw' hva ha hr
      rw [hrun] at h; cases h
      exact ⟨op, addr, va, vb, hop, hva, ha, hr, rfl, rfl⟩
  | error e =>
      obtain ⟨ra, m, core, hmem, hra, hev, hrun⟩ :=
        tied_in_mem (o := { mn := op.mnemonic, w, form := .RM, src := w }) (ctx := ctx)
          (x := dst) (a := a) (am := am) (s₁ := X86.Table.regSlot w .readWrite)
          (s₂ := X86.Table.rmSlot w .read) hb hva ha
      have hnone : Inst.exec ρ mem ctx (.op { mn := op.mnemonic, w, form := .RM, src := w } [dst] [.r a, .m am]) = none := by
        rw [hrun]; cases op <;> rcases hw' with rfl | rfl <;> row_simp [hmem, hra, hev, hr]
      rw [hnone] at h; cases h

theorem exec_aluRR_inv {inst : Inst VReg} {mn : X86.Mnemonic} {w : Width} {dst a b : VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchAluRR? inst = some (mn, w, dst, a, b))
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ∃ op va vb, mnToAluOp? mn = some op ∧ ρ[a]? = some va ∧ ρ[b]? = some vb ∧
      ρ' = ρ.insert dst (w.truncate (op.eval va vb)) ∧ mem' = mem := by
  unfold matchAluRR? at hm
  split at hm <;> try cases hm
  split at hm <;> try cases hm
  rename_i src0 hcond
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨hsrc, hw⟩, hmn⟩ := hcond
  subst src0
  have ⟨op, hop, hmnEq⟩ : ∃ op : X86.AluOp, mnToAluOp? mn = some op ∧ mn = op.mnemonic := by
    rcases hmn with ((rfl | rfl) | rfl) | rfl
    · exact ⟨.xor, rfl, rfl⟩
    · exact ⟨.and, rfl, rfl⟩
    · exact ⟨.or, rfl, rfl⟩
    · exact ⟨.add, rfl, rfl⟩
  subst hmnEq
  have hb : bindRow { mn := op.mnemonic, w, form := .MR, src := w } [dst] [.r a, .r b] =
      some [.tied (X86.Table.rmSlot w .readWrite) a dst, .input (X86.Table.regSlot w .read) (.r b)] := by
    cases op <;> cases hw <;> rfl
  have hex : ∃ fl, execBound [({ mn := op.mnemonic, w, form := .MR, src := w },
      [.tied (X86.Table.rmSlot w .readWrite) a dst, .input (X86.Table.regSlot w .read) (.r b)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨va, hva⟩ := hdef a (by simp [Bound.uses])
  obtain ⟨vb, hvb⟩ := hdef b (by simp [Bound.uses, XArg.regs])
  have hw' : w = .w32 ∨ w = .w64 := hw.symm
  have hrun := exec_aluR op (x := dst) hw' (mem := mem) (ctx := ctx) hva hvb
  rw [hrun] at h; cases h
  exact ⟨op, va, vb, hop, hva, hvb, rfl, rfl⟩

theorem exec_movzx8R_inv {inst : Inst VReg} {dst a : VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchMovzx8R? inst = some (dst, a))
    (h : Inst.exec ρ mem ctx inst = some (ρ', mem')) :
    ∃ va, ρ[a]? = some va ∧ ρ' = ρ.insert dst (Width.w8.truncate va) ∧ mem' = mem := by
  unfold matchMovzx8R? at hm
  split at hm <;> try cases hm
  have hb : bindRow { mn := .movzx, w := .w32, form := .RM, src := .w8 } [dst] [.r a] =
      some [.output (X86.Table.regSlot .w32 .write) dst, .input (X86.Table.rmSlot .w8 .read) (.r a)] := rfl
  have hex : ∃ fl, execBound [({ mn := .movzx, w := .w32, form := .RM, src := .w8 },
      [.output (X86.Table.regSlot .w32 .write) dst, .input (X86.Table.rmSlot .w8 .read) (.r a)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨va, hva⟩ := hdef a (by simp [Bound.uses, XArg.regs])
  have hrun := exec_movzxR (src := .w8) (x := dst) (.inl rfl) (mem := mem) (ctx := ctx) hva
  rw [hrun] at h; cases h
  exact ⟨va, hva, rfl, rfl⟩

/-! ## Section 3: Contiguous 16-byte window soundness -/

def _root_.IxCC.Xv.Inst.isCall {ρ : Type} : Inst ρ → Bool
  | .call .. => true
  | _ => false

theorem distinctRegs_spec : ∀ {xs : List VReg}, distinctRegs xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [distinctRegs, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        List.contains_iff_mem] at h
      exact List.nodup_cons.mpr ⟨h.1, distinctRegs_spec h.2⟩

private theorem execSeq_append_inv {ρ : Env} {mem : Memory} {ctx : Word} :
    ∀ {xs ys : List (Inst VReg)} {ρ' : Env} {mem' : Memory},
      execSeq ρ mem ctx (xs ++ ys) = some (ρ', mem') →
      ∃ ρ₁ mem₁, execSeq ρ mem ctx xs = some (ρ₁, mem₁) ∧ execSeq ρ₁ mem₁ ctx ys = some (ρ', mem')
  | [], _, _, _, h => ⟨_, _, rfl, h⟩
  | i :: xs, ys, ρ', mem', h => by
      simp only [List.cons_append, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ₁, mem₁⟩, hi, hrest⟩ := h
      obtain ⟨ρ₂, mem₂, hxs, hys⟩ := execSeq_append_inv hrest
      exact ⟨ρ₂, mem₂, by simp [execSeq, hi, hxs], hys⟩

private theorem laneCount_mul_bytes (w : Width) : laneCount w * w.bytes = 16 := by
  cases w <;> rfl

private theorem width_bytes_le8 (w : Width) : w.bytes ≤ 8 := by
  cases w <;> decide

def EnvEq (D : List VReg) (ρ σ : Env) : Prop :=
  ∀ u, u ∉ D → ρ[u]? = σ[u]?

theorem EnvEq.refl (D : List VReg) (ρ : Env) : EnvEq D ρ ρ := fun _ _ => rfl

theorem EnvEq.insert {D : List VReg} {ρ σ : Env} (h : EnvEq D ρ σ) (x : VReg) (v : Word) :
    EnvEq D (ρ.insert x v) (σ.insert x v) := by
  intro u hu
  by_cases hx : x = u
  · subst hx; simp
  · rw [insert_ne hx, insert_ne hx]; exact h u hu

theorem EnvEq.readBack {D : List VReg} {core : X86.Core} :
    ∀ (reads : List (VReg × X86.GPR)) {ρ σ : Env}, EnvEq D ρ σ →
      EnvEq D (readBack core ρ reads) (readBack core σ reads)
  | [], _, _, h => h
  | (x, r) :: rs, _, _, h => EnvEq.readBack rs (h.insert x (core.readReg r))

theorem EnvEq.bindParams {D : List VReg} :
    ∀ {xs : List VReg} {vals : List Word} {ρ σ ρ' : Env}, EnvEq D ρ σ →
      Lir.bindParams ρ xs vals = some ρ' →
      ∃ σ', Lir.bindParams σ xs vals = some σ' ∧ EnvEq D ρ' σ'
  | [], [], _, σ, _, h, hb => by cases hb; exact ⟨σ, rfl, h⟩
  | [], _ :: _, _, _, _, _, hb => by simp [Lir.bindParams] at hb
  | _ :: _, [], _, _, _, _, hb => by simp [Lir.bindParams] at hb
  | x :: xs, v :: vs, ρ, σ, ρ', h, hb =>
      EnvEq.bindParams (ρ := ρ.insert x v) (σ := σ.insert x v) (h.insert x v) hb

theorem readAll_congr {D : List VReg} {ρ σ : Env} (h : EnvEq D ρ σ) :
    ∀ {xs : List VReg}, (∀ x ∈ xs, x ∉ D) → readAll ρ xs = readAll σ xs
  | [], _ => rfl
  | x :: xs, hxs => by
      simp only [readAll, List.mapM_cons]
      have hrec : xs.mapM (fun r => ρ[r]?) = xs.mapM (fun r => σ[r]?) :=
        readAll_congr h (fun y hy => hxs y (by simp [hy]))
      rw [h x (hxs x (by simp)), hrec]

private theorem placer_take_loads {p p' : Placer} {g : X86.GPR} (h : p.take = some (g, p')) :
    p'.loads = p.loads := by
  unfold Placer.take at h
  cases hfr : p.free with
  | nil => simp [hfr] at h
  | cons g0 fs => simp [hfr] at h; obtain ⟨_, rfl⟩ := h; rfl

private theorem placer_use_loads_sub {p p' : Placer} {x : VReg} {g : X86.GPR}
    (h : p.use x = some (g, p')) :
    ∀ q ∈ p'.loads, q ∈ p.loads ∨ q = (g, x) := by
  unfold Placer.use Placer.take at h
  cases hfr : p.free with
  | nil => simp [hfr] at h
  | cons g0 fs =>
      simp [hfr] at h; obtain ⟨rfl, rfl⟩ := h
      intro q hq; simp at hq; exact hq.symm

private theorem placer_amode_loads {p p' : Placer} {a : Amode VReg} {m : X86.MemAddr}
    (h : p.amode a = some (m, p')) :
    ∀ q ∈ p'.loads, q ∈ p.loads ∨ q.2 ∈ a.regs := by
  rcases a with ⟨ab, ai, ad⟩
  rcases ab with _ | (r | _) <;> rcases ai with _ | ⟨x, s⟩ <;>
    simp only [Placer.amode, Amode.regs, Option.bind_eq_bind, Option.bind_some, pure,
      Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h ⊢
  · rcases h with ⟨_, rfl⟩; intro q hq; exact .inl hq
  · rcases h with ⟨⟨g, p1⟩, hu, ir, _, _, rfl⟩
    intro q hq
    rcases placer_use_loads_sub hu q hq with hqp | rfl
    · exact .inl hqp
    · exact .inr (by simp)
  · rcases h with ⟨⟨g, p1⟩, hu, _, rfl⟩
    intro q hq
    rcases placer_use_loads_sub hu q hq with hqp | rfl
    · exact .inl hqp
    · exact .inr (by simp)
  · rcases h with ⟨⟨g1, p1⟩, hu1, ⟨g2, p2⟩, hu2, ir, _, _, rfl⟩
    intro q hq
    rcases placer_use_loads_sub hu2 q hq with hq1 | rfl
    · rcases placer_use_loads_sub hu1 q hq1 with hqp | rfl
      · exact .inl hqp
      · exact .inr (by simp)
    · exact .inr (by simp)
  · rcases h with ⟨_, rfl⟩; intro q hq; exact .inl hq
  · rcases h with ⟨⟨g, p1⟩, hu, ir, _, _, rfl⟩
    intro q hq
    rcases placer_use_loads_sub hu q hq with hqp | rfl
    · exact .inl hqp
    · exact .inr (by simp)

private theorem placer_bound_loads {p p' : Placer} {b : Bound VReg} {arg : Option X86.Arg}
    (h : p.bound b = some (arg, p')) :
    ∀ q ∈ p'.loads, q ∈ p.loads ∨ q.2 ∈ b.uses := by
  cases b with
  | input s a =>
      cases a with
      | r y =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨g, p1⟩, hu, _, rfl⟩
          intro q hq
          rcases placer_use_loads_sub hu q hq with hqp | rfl
          · exact .inl hqp
          · exact .inr (by simp [Bound.uses, XArg.regs])
      | m am =>
          simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
            Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨⟨m, p1⟩, hm, _, rfl⟩
          intro q hq; simpa [Bound.uses, XArg.regs] using placer_amode_loads hm q hq
      | i _ => simp [Placer.bound] at h; rcases h with ⟨_, rfl⟩; intro q hq; exact .inl hq
  | memory s am =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨m, p1⟩, hm, _, rfl⟩
      intro q hq; simpa [Bound.uses] using placer_amode_loads hm q hq
  | output _ _ =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨g, p1⟩, ht, _, rfl⟩
      intro q hq; exact .inl (placer_take_loads ht ▸ hq)
  | tied _ a _ =>
      simp only [Placer.bound, Option.bind_eq_bind, Option.bind_eq_some_iff, pure,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨⟨g, p1⟩, hu, _, rfl⟩
      intro q hq
      rcases placer_use_loads_sub hu q hq with hqp | rfl
      · exact .inl hqp
      · exact .inr (by simp [Bound.uses])
  | fixedUse _ a =>
      simp [Placer.bound] at h; rcases h with ⟨_, rfl⟩
      intro q hq; simp [Bound.uses] at hq ⊢; rcases hq with rfl | hq
      · exact .inr rfl
      · exact .inl hq
  | fixedDef _ _ => simp [Placer.bound] at h; rcases h with ⟨_, rfl⟩; intro q hq; exact .inl hq
  | fixedTied _ a _ =>
      simp [Placer.bound] at h; rcases h with ⟨_, rfl⟩
      intro q hq; simp [Bound.uses] at hq ⊢; rcases hq with rfl | hq
      · exact .inr rfl
      · exact .inl hq

private theorem placer_bounds_loads :
    ∀ {p p' : Placer} {bs : List (Bound VReg)} {args : List X86.Arg},
      p.bounds bs = some (args, p') →
      ∀ q ∈ p'.loads, q ∈ p.loads ∨ q.2 ∈ bs.flatMap Bound.uses
  | _, _, [], _, h => by cases h; intro q hq; exact .inl hq
  | p, p', b :: bs, _, h => by
      simp only [Placer.bounds, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨arg, p1⟩, h1, ⟨args, p2⟩, h2, hret⟩ := h
      cases hret
      intro q hq
      rcases placer_bounds_loads h2 q hq with hq1 | hq2
      · rcases placer_bound_loads h1 q hq1 with hqp | hqb
        · exact .inl hqp
        · exact .inr (by simp [hqb])
      · exact .inr (by simp [hq2])

private theorem foldlM_placePart_loads :
    ∀ (parts : List (X86.Op × List (Bound VReg))) {acc acc' : List (X86.Op × List X86.Arg)} {p p' : Placer},
      parts.foldlM placePart (acc, p) = some (acc', p') →
      ∀ q ∈ p'.loads, q ∈ p.loads ∨ q.2 ∈ parts.flatMap fun part => part.2.flatMap Bound.uses
  | [], _, _, _, _, h => by cases h; intro q hq; exact .inl hq
  | part :: parts, acc, acc', p, p', h => by
      simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨acc1, p1⟩, h1, h2⟩ := h
      unfold placePart at h1
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h1
      obtain ⟨⟨args, p1'⟩, hb, hret⟩ := h1; cases hret
      intro q hq
      rcases foldlM_placePart_loads parts h2 q hq with hq1 | hq2
      · rcases placer_bounds_loads hb q hq1 with hqp | hqb
        · exact .inl hqp
        · exact .inr (by simp [hqb])
      · exact .inr (by simp [hq2])

theorem execBound_congr {D : List VReg} {parts : List (X86.Op × List (Bound VReg))}
    {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word} {fl : X86.ByteEval.Flags}
    (heq : EnvEq D ρ σ)
    (hav : ∀ u ∈ parts.flatMap (fun part => part.2.flatMap Bound.uses), u ∉ D)
    (h : execBound parts ρ mem ctx = some (ρ', mem', fl)) :
    ∃ σ', execBound parts σ mem ctx = some (σ', mem', fl) ∧ EnvEq D ρ' σ' := by
  unfold execBound at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨margs, p⟩, hfold, vals, hvals, _, hguard, ⟨core, flags⟩, hrows, hret⟩ := h
  cases hret
  have hloadsEq : p.loads.mapM (loadValue σ) = some vals := by
    have hsub : ∀ q ∈ p.loads, q.2 ∉ D := fun q hq => by
      rcases foldlM_placePart_loads parts hfold q hq with hnil | hmem
      · simp at hnil
      · exact hav q.2 hmem
    have hmap : ∀ (ls : List (X86.GPR × VReg)), (∀ q ∈ ls, q.2 ∉ D) →
        ls.mapM (loadValue σ) = ls.mapM (loadValue ρ) := by
      intro ls hls
      induction ls with
      | nil => rfl
      | cons q qs ih =>
          simp only [List.mapM_cons, loadValue, Option.bind_eq_bind]
          rw [(heq q.2 (hls q (by simp))).symm, ih (fun q' hq' => hls q' (by simp [hq']))]
    rw [hmap p.loads hsub, hvals]
  refine ⟨readBack core σ p.reads.reverse, ?_, EnvEq.readBack _ heq⟩
  simp only [Option.bind_eq_bind, hfold, Option.bind_some, hloadsEq, hguard, hrows]; rfl

private theorem bindSlots_uses :
    ∀ {ss : List X86.Slot} {defs defs' : List VReg} {args args' : List (XArg VReg)} {bs : List (Bound VReg)},
      bindSlots ss defs args = some (bs, defs', args') →
      bs.flatMap Bound.uses ++ xargsRegs args' = xargsRegs args
  | [], _, _, _, _, _, h => by cases h; simp
  | s :: ss, defs, defs', args, args', bs, h => by
      simp only [bindSlots] at h
      split at h <;> try cases h
      all_goals
        try (split at h <;> try cases h)
      all_goals
        try (split at h <;> try cases h)
      all_goals
        simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨⟨bs1, defs1, args1⟩, hrec, hret⟩ := h
        cases hret
        have ih := bindSlots_uses hrec
        simp only [xargsRegs] at ih
        simp [Bound.uses, xargsRegs, XArg.regs, List.append_assoc, ih]

private theorem bindImplicits_uses :
    ∀ {is : List X86.Implicit} {defs : List VReg} {args : List (XArg VReg)} {bs : List (Bound VReg)},
      bindImplicits is defs args = some bs →
      bs.flatMap Bound.uses = xargsRegs args
  | [], [], [], _, h => by cases h; rfl
  | [], _ :: _, _, _, h | [], _, _ :: _, _, h => by simp [bindImplicits] at h
  | i :: is, defs, args, bs, h => by
      simp only [bindImplicits] at h
      split at h <;> try cases h
      all_goals
        simp only [Option.map_eq_map, Option.map_eq_some_iff] at h
        obtain ⟨bs1, hrec, rfl⟩ := h
        have ih := bindImplicits_uses hrec
        simp [Bound.uses, xargsRegs, XArg.regs, ih]

private theorem bindRow_uses {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)} {bs : List (Bound VReg)}
    (hb : bindRow o defs args = some bs) :
    bs.flatMap Bound.uses = xargsRegs args := by
  unfold bindRow at hb
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
  obtain ⟨⟨bs1, defs1, args1⟩, hs, bs2, hi, rfl⟩ := hb
  rw [List.flatMap_append, bindImplicits_uses hi, bindSlots_uses hs]

private theorem inst_op_uses_eq {o : X86.Op} {defs : List VReg} {args : List (XArg VReg)} {bs : List (Bound VReg)}
    (hb : bindRow o defs args = some bs) :
    (Inst.op o defs args).uses = bs.flatMap Bound.uses :=
  (bindRow_uses hb).symm

private theorem inst_fused_uses_eq {p c : X86.Op} {pargs cargs : List (XArg VReg)} {defs : List VReg}
    {pb cb : List (Bound VReg)} (hp : bindRow p [] pargs = some pb) (hc : bindRow c defs cargs = some cb) :
    (Inst.fused p pargs c defs cargs).uses = (pb ++ cb).flatMap Bound.uses := by
  simp only [Inst.uses, List.flatMap_append, bindRow_uses hp, bindRow_uses hc]

private theorem bindParts_uses :
    ∀ {parts : List (X86.Op × List VReg × List (XArg VReg))} {bss : List (X86.Op × List (Bound VReg))},
      bindParts parts = some bss →
      bss.flatMap (fun part => part.2.flatMap Bound.uses) =
        parts.flatMap (fun part => xargsRegs part.2.2)
  | [], _, h => by cases h; rfl
  | (o, defs, args) :: parts, bss, h => by
      simp only [bindParts, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨⟨o', bs⟩, ⟨bs', hbr, hpair⟩, rest, hrest, rfl⟩ := h
      cases hpair
      have ih := bindParts_uses hrest
      simp only [List.flatMap_cons, bindRow_uses hbr, ih]

private theorem term_jcc_uses_eq {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg}
    {c : X86.Condition} {t e : Edge VReg} {pb : List (Bound VReg)} (hp : bindRow p defs pargs = some pb) :
    (Term.jcc p pargs defs c t e).uses = pb.flatMap Bound.uses :=
  (bindRow_uses hp).symm

theorem Inst.exec_congr {D : List VReg} {i : Inst VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ i.uses, u ∉ D)
    (h : Inst.exec ρ mem ctx i = some (ρ', mem')) :
    ∃ σ', Inst.exec σ mem ctx i = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  cases i with
  | vec _ => simp [Inst.exec] at h
  | op o defs args =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨bs, hb, ⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
      have hav' : ∀ u ∈ ([(o, bs)] : List _).flatMap (fun part => part.2.flatMap Bound.uses), u ∉ D := by
        intro u hu; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
        exact hav u (by rw [inst_op_uses_eq hb]; exact hu)
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq hav' hex
      exact ⟨σ', by simp [Inst.exec, hb, hex'], heq'⟩
  | fused p pargs c defs cargs =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨pb, hp, cb, hc, ⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
      have hav' : ∀ u ∈ ([(p, pb), (c, cb)] : List _).flatMap (fun part => part.2.flatMap Bound.uses), u ∉ D := by
        intro u hu
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
        exact hav u (by rw [inst_fused_uses_eq hp hc, List.flatMap_append]; exact hu)
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq hav' hex
      exact ⟨σ', by simp [Inst.exec, hp, hc, hex'], heq'⟩
  | chain parts =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨bss, hb, ⟨r1, m1, fl⟩, hex, hret⟩ := h; cases hret
      have hav' : ∀ u ∈ bss.flatMap (fun part => part.2.flatMap Bound.uses), u ∉ D := by
        intro u hu
        rw [bindParts_uses hb] at hu
        exact hav u (by simpa [Inst.uses] using hu)
      obtain ⟨σ', hex', heq'⟩ := execBound_congr heq hav' hex
      exact ⟨σ', by simp [Inst.exec, hb, hex'], heq'⟩
  | move dst src =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨v, hv, hret⟩ := h; cases hret
      have hv' : σ[src]? = some v := by rw [← heq src (hav src (by simp [Inst.uses]))]; exact hv
      exact ⟨σ.insert dst v, by simp [Inst.exec, hv'], heq.insert dst v⟩
  | zero x =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨core, fl⟩, hr, hret⟩ := h; cases hret
      exact ⟨σ.insert x (core.readReg .rax), by simp [Inst.exec, hr], heq.insert x _⟩
  | vec16 vop dst src1 src2 =>
      simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨d, hd, s1, hs1, s2, hs2, m', hm', hret⟩ := h; cases hret
      have hd' : evalAmode σ ctx dst = some d := by
        rw [← hd]; apply evalAmode_congr; intro r hr
        exact (heq r (hav r (by simp [Inst.uses, hr]))).symm
      have hs1' : src1.mapM (evalAmode σ ctx) = some s1 := by
        cases src1 with
        | none => exact hs1
        | some a =>
            simp only [Option.mapM_some] at hs1 ⊢
            cases hv : evalAmode ρ ctx a with
            | none => simp [hv] at hs1
            | some v =>
                simp [hv] at hs1; subst hs1
                have hv' : evalAmode σ ctx a = some v := by
                  rw [← hv]; apply evalAmode_congr; intro r hr
                  exact (heq r (hav r (by simp [Inst.uses, hr]))).symm
                simp [hv']
      have hs2' : src2.mapM (evalAmode σ ctx) = some s2 := by
        cases src2 with
        | none => exact hs2
        | some a =>
            simp only [Option.mapM_some] at hs2 ⊢
            cases hv : evalAmode ρ ctx a with
            | none => simp [hv] at hs2
            | some v =>
                simp [hv] at hs2; subst hs2
                have hv' : evalAmode σ ctx a = some v := by
                  rw [← hv]; apply evalAmode_congr; intro r hr
                  exact (heq r (hav r (by simp [Inst.uses, hr]))).symm
                simp [hv']
      exact ⟨σ, by simp [Inst.exec, hd', hs1', hs2', hm'], heq⟩
  | call _ _ _ => simp [Inst.exec] at h

theorem execJcc_congr {D : List VReg} {p : X86.Op} {pargs : List (XArg VReg)} {defs : List VReg}
    {c : X86.Condition} {t e : Edge VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word} {taken : Bool}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ (Term.jcc p pargs defs c t e).uses, u ∉ D)
    (h : execJcc p pargs defs c ρ mem ctx = some (ρ', mem', taken)) :
    ∃ σ', execJcc p pargs defs c σ mem ctx = some (σ', mem', taken) ∧ EnvEq D ρ' σ' := by
  unfold execJcc at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨pb, hp, ⟨r1, m1, fl⟩, hex, tk, htk, hret⟩ := h; cases hret
  have hav' : ∀ u ∈ ([(p, pb)] : List _).flatMap (fun part => part.2.flatMap Bound.uses), u ∉ D := by
    intro u hu; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hu
    exact hav u (by rw [term_jcc_uses_eq hp]; exact hu)
  obtain ⟨σ', hex', heq'⟩ := execBound_congr heq hav' hex
  exact ⟨σ', by simp [hp, hex', htk], heq'⟩


/-! ## Section 3b: Sequence congruence and read-only instruction soundness -/

theorem execSeq_congr {D : List VReg} :
    ∀ {is : List (Inst VReg)} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word},
      EnvEq D ρ σ →
      (∀ i ∈ is, ∀ u ∈ i.uses, u ∉ D) →
      execSeq ρ mem ctx is = some (ρ', mem') →
      ∃ σ', execSeq σ mem ctx is = some (σ', mem') ∧ EnvEq D ρ' σ'
  | [], _, σ, _, _, _, _, heq, _, h => by
      cases h; exact ⟨σ, rfl, heq⟩
  | i :: is, ρ, σ, ρ', mem, mem', ctx, heq, hav, h => by
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ρ₁, mem₁⟩, hi, hrest⟩ := h
      obtain ⟨σ₁, hi', heq₁⟩ := Inst.exec_congr heq (hav i (by simp)) hi
      obtain ⟨σ', hrest', heq'⟩ := execSeq_congr heq₁ (fun j hj => hav j (by simp [hj])) hrest
      exact ⟨σ', by simp [execSeq, hi', hrest'], heq'⟩

private theorem exec_lea_inv {x : VReg} {am : Amode VReg} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .lea, w := .w64, form := .RM, src := .w64 } [x] [.m am]) = some (ρ', mem')) :
    ∃ addr, am.evalV ρ ctx = some addr ∧ ρ' = ρ.insert x addr ∧ mem' = mem := by
  have hb : bindRow { mn := .lea, w := .w64, form := .RM, src := .w64 } [x] [.m am] =
      some [.output (X86.Table.regSlot .w64 .write) x, .input ⟨[.mem], .w64, .address, false⟩ (.m am)] := rfl
  have hex : ∃ fl, execBound [({ mn := .lea, w := .w64, form := .RM, src := .w64 },
      [.output (X86.Table.regSlot .w64 .write) x, .input ⟨[.mem], .w64, .address, false⟩ (.m am)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨addr, hm⟩ := evalAmode_of_defined (a := am) (ctx := ctx) (fun r hr => hdef r (by simp [Bound.uses, XArg.regs, hr]))
  have hrun := exec_lea (x := x) (mem := mem) hm
  rw [hrun] at h; cases h
  exact ⟨addr, hm, rfl, rfl⟩

private theorem exec_movImm_inv {w : Width} {form : X86.OpEn}
    (hwf : (w = .w32 ∧ form = .OI) ∨ (w = .w64 ∧ form = .OI) ∨ (w = .w64 ∧ form = .MI))
    {x : VReg} {c : Word} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn := .mov, w, form, src := w } [x] [.i c]) = some (ρ', mem')) :
    ρ' = ρ.insert x (w.truncate c) ∧ mem' = mem := by
  have hrun := exec_movImm hwf (ρ := ρ) (mem := mem) (ctx := ctx) x c
  rw [hrun] at h; cases h
  exact ⟨rfl, rfl⟩

private theorem exec_aluI_inv {mn : X86.Mnemonic} {w : Width} {form : X86.OpEn}
    (hw : w = .w32 ∨ w = .w64) (hf : form = .MI8 ∨ form = .MI)
    (hmn : mn = .add ∨ mn = .sub ∨ mn = .and ∨ mn = .or ∨ mn = .xor)
    {x a : VReg} {c : Word} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (h : Inst.exec ρ mem ctx (.op { mn, w, form, src := w } [x] [.r a, .i c]) = some (ρ', mem')) :
    ∃ (op : X86.AluOp) (va : Word), mn = op.mnemonic ∧ ρ[a]? = some va ∧
      ρ' = ρ.insert x (w.truncate (op.eval va c)) ∧ mem' = mem := by
  have ⟨op, hmnEq⟩ : ∃ op : X86.AluOp, mn = op.mnemonic := by
    rcases hmn with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.add, rfl⟩
    · exact ⟨.sub, rfl⟩
    · exact ⟨.and, rfl⟩
    · exact ⟨.or, rfl⟩
    · exact ⟨.xor, rfl⟩
  subst hmnEq
  have hb : ∃ s₂, bindRow { mn := op.mnemonic, w, form, src := w } [x] [.r a, .i c] =
      some [.tied (X86.Table.rmSlot w .readWrite) a x, .input s₂ (.i c)] := by
    rcases hf with rfl | rfl <;> rcases hw with rfl | rfl <;> cases op <;> exact ⟨_, rfl⟩
  obtain ⟨s₂, hb⟩ := hb
  have hex : ∃ fl, execBound [({ mn := op.mnemonic, w, form, src := w },
      [.tied (X86.Table.rmSlot w .readWrite) a x, .input s₂ (.i c)])]
      ρ mem ctx = some (ρ', mem', fl) := by
    simp only [Inst.exec, hb, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at h
    obtain ⟨⟨r1, m1, fl⟩, h1, h2⟩ := h; cases h2; exact ⟨fl, h1⟩
  obtain ⟨_, hex'⟩ := hex
  have hdef := execBound_uses_defined hex'
  obtain ⟨va, hva⟩ := hdef a (by simp [Bound.uses])
  have hrun := exec_aluI op hw hf (x := x) (mem := mem) (ctx := ctx) c hva
  rw [hrun] at h; cases h
  exact ⟨op, va, rfl, hva, rfl, rfl⟩

private theorem instReadOnly_sound {i : Inst VReg} (hro : instReadOnly i = true) :
    i.isCall = false ∧
    ∀ ρ mem ctx ρ' mem',
      Inst.exec ρ mem ctx i = some (ρ', mem') →
      mem' = mem ∧ ∀ u, u ∉ i.defs → ρ'[u]? = ρ[u]? := by
  have hfallback : ∀ (j : Inst VReg),
      ((matchLoad? j).isSome || (matchAluRM? j).isSome ||
       (matchAluRR? j).isSome || (matchMovzx8R? j).isSome) = true →
      j.isCall = false ∧
      ∀ ρ mem ctx ρ' mem', Inst.exec ρ mem ctx j = some (ρ', mem') →
        mem' = mem ∧ ∀ u, u ∉ j.defs → ρ'[u]? = ρ[u]? := by
    intro j hj
    simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hj
    rcases hj with (((⟨⟨w, x, am⟩, hm⟩ | ⟨⟨mn, w, dst, a, am⟩, hm⟩) | ⟨⟨mn, w, dst, a, b⟩, hm⟩) | ⟨⟨dst, a⟩, hm⟩)
    · have hjc : j.isCall = false := by unfold matchLoad? at hm; split at hm <;> first | rfl | cases hm
      have hjd : j.defs = [x] := by unfold matchLoad? at hm; split at hm <;> cases hm <;> rfl
      refine ⟨hjc, fun ρ mem ctx ρ' mem' hex => ?_⟩
      obtain ⟨_, _, _, _, rfl, rfl⟩ := exec_load_inv hm hex
      exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [hjd, he]))⟩
    · have hjc : j.isCall = false := by unfold matchAluRM? at hm; split at hm <;> first | rfl | cases hm
      have hjd : j.defs = [dst] := by
        unfold matchAluRM? at hm; split at hm <;> try cases hm
        split at hm <;> cases hm; rfl
      refine ⟨hjc, fun ρ mem ctx ρ' mem' hex => ?_⟩
      obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩ := exec_aluRM_inv hm hex
      exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [hjd, he]))⟩
    · have hjc : j.isCall = false := by unfold matchAluRR? at hm; split at hm <;> first | rfl | cases hm
      have hjd : j.defs = [dst] := by
        unfold matchAluRR? at hm; split at hm <;> try cases hm
        split at hm <;> cases hm; rfl
      refine ⟨hjc, fun ρ mem ctx ρ' mem' hex => ?_⟩
      obtain ⟨_, _, _, _, _, _, rfl, rfl⟩ := exec_aluRR_inv hm hex
      exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [hjd, he]))⟩
    · have hjc : j.isCall = false := by unfold matchMovzx8R? at hm; split at hm <;> first | rfl | cases hm
      have hjd : j.defs = [dst] := by unfold matchMovzx8R? at hm; split at hm <;> cases hm; rfl
      refine ⟨hjc, fun ρ mem ctx ρ' mem' hex => ?_⟩
      obtain ⟨_, _, rfl, rfl⟩ := exec_movzx8R_inv hm hex
      exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [hjd, he]))⟩
  unfold instReadOnly at hro
  split at hro
  · -- move
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
    obtain ⟨v, _, hret⟩ := hex; cases hret
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- zero
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    rw [exec_zero] at hex; cases hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- lea
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    obtain ⟨_, _, rfl, rfl⟩ := exec_lea_inv hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- mov w32 OI
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    obtain ⟨rfl, rfl⟩ := exec_movImm_inv (.inl ⟨rfl, rfl⟩) hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- mov w64 OI
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    obtain ⟨rfl, rfl⟩ := exec_movImm_inv (.inr (.inl ⟨rfl, rfl⟩)) hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- mov w64 MI
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    obtain ⟨rfl, rfl⟩ := exec_movImm_inv (.inr (.inr ⟨rfl, rfl⟩)) hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- aluI
    rename_i mn w form src x a c
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hro
    obtain ⟨⟨⟨hsrc, hw⟩, hf⟩, hmn⟩ := hro
    subst src
    have hmn' : mn = .add ∨ mn = .sub ∨ mn = .and ∨ mn = .or ∨ mn = .xor := by
      cases mn <;> simp at hmn ⊢
    refine ⟨rfl, fun ρ mem ctx ρ' mem' hex => ?_⟩
    obtain ⟨_, _, _, _, rfl, rfl⟩ := exec_aluI_inv hw hf hmn' hex
    exact ⟨rfl, fun u hu => insert_ne (fun he => hu (by simp [Inst.defs, he]))⟩
  · -- fallback (load / aluRM / aluRR / movzx8R)
    exact hfallback _ hro

private theorem execSeq_readOnly :
    ∀ {mid : List (Inst VReg)} {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word},
      (∀ m ∈ mid, instReadOnly m = true) →
      execSeq ρ mem ctx mid = some (ρ', mem') →
      mem' = mem ∧ ∀ u, (∀ m ∈ mid, u ∉ m.defs) → ρ'[u]? = ρ[u]?
  | [], _, _, _, _, _, _, hex => by cases hex; exact ⟨rfl, fun _ _ => rfl⟩
  | m :: ms, ρ, ρ', mem, mem', ctx, hro, hex => by
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hm, hrest⟩ := hex
      obtain ⟨rfl, hfr1⟩ := (instReadOnly_sound (hro m (by simp))).2 ρ mem ctx ρ₁ mem₁ hm
      obtain ⟨rfl, hfr2⟩ := execSeq_readOnly (fun x hx => hro x (by simp [hx])) hrest
      exact ⟨rfl, fun u hu => (hfr2 u (fun x hx => hu x (by simp [hx]))).trans (hfr1 u (hu m (by simp)))⟩

private theorem regsDisjoint_spec {xs ys : List VReg} (h : regsDisjoint xs ys = true) :
    ∀ x ∈ xs, x ∉ ys := by
  simp only [regsDisjoint, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.contains_iff_mem] at h
  exact h
private theorem takeZeroStores_spec (w : Width) (dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeZeroStores w dst0 k rem is = some rest →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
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
      have hiCall : i.isCall = false := by rw [hiForm]; rfl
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

private theorem takeLoads_spec (w : Width) (src0 : Amode VReg) :
    ∀ (k rem : Nat) (is : List (Inst VReg)) (xs : List VReg) (rest : List (Inst VReg)),
      takeLoads w src0 k rem is = some (xs, rest) →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = rem ∧ xs.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' s,
          evalAmode ρ ctx src0 = some s →
          xs.Nodup → (∀ x ∈ xs, x ∉ src0.regs) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          mem' = mem ∧
          (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
            mem.readable (s + UInt64.ofNat off) = true) ∧
          (∀ u, u ∉ xs → ρ'[u]? = ρ[u]?) ∧
          (∀ i (hi : i < xs.length),
            ρ'[xs[i]]? = some (w.truncate (mem.read w (s + UInt64.ofNat ((k + i) * w.bytes)))))
  | k, 0, is, xs, rest, h => by
      cases h
      refine ⟨[], rfl, rfl, rfl, by simp, fun ρ mem ctx ρ' mem' s _ _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | k, rem + 1, [], xs, rest, h => by simp [takeLoads] at h
  | k, rem + 1, i :: is, xs, rest, h => by
      simp only [takeLoads, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w', x, src'⟩, hm, _, hg1, exp, hsh, _, hg2, ⟨xs', rest'⟩, hrec, hret⟩ := h
      simp only [guard, pure, beq_iff_eq] at hg1 hg2
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      rename_i hwEq hsrcEq
      cases hret; subst w'; subst src'
      obtain ⟨pfx, rfl, hlen, hxlen, hnc, hspec⟩ := takeLoads_spec w src0 (k + 1) rem is xs' rest' hrec
      have hiCall : i.isCall = false := by
        unfold matchLoad? at hm; split at hm <;> first | rfl | cases hm
      refine ⟨i :: pfx, rfl, by simp [hlen], by simp [hxlen],
        fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hiCall; exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' s hs0 hnod hdisj hex
      simp only [List.nodup_cons] at hnod
      obtain ⟨hxnot, hnod'⟩ := hnod
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, hex1⟩ := hex
      obtain ⟨addr, v, hev, hr1, rfl, hmem1⟩ := exec_load_inv hm hi1
      subst mem₁
      obtain ⟨_, hshEval⟩ := shiftAmode_spec hsh
      have haddr : addr = s + UInt64.ofNat (k * w.bytes) := by
        have he := hshEval ρ ctx
        rw [evalAmode_eq_evalV, hev, hs0] at he
        simpa using he
      subst haddr
      simp only [Memory.read?] at hr1
      split at hr1 <;> try cases hr1
      rename_i hall
      have hre : ∀ j < w.bytes, mem.readable (s + UInt64.ofNat (k * w.bytes + j)) = true := by
        intro j hj
        have := rangeAllowed_iff.mp hall j hj
        simpa [UInt64.add_assoc, UInt64.ofNat_add] using this
      have hxNotSrc : x ∉ src0.regs := hdisj x (by simp)
      have hs1 : evalAmode (ρ.insert x (w.truncate (mem.read w (s + UInt64.ofNat (k * w.bytes))))) ctx src0 = some s := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := x) (fun h => hxNotSrc (by rw [h]; exact hr))), hs0]
      obtain ⟨rfl, hre', hframe', hvals'⟩ := hspec _ mem ctx ρ' mem' s hs1 hnod'
        (fun y hy => hdisj y (by simp [hy])) hex1
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          rw [hoff]; exact hre _ hj
        · have hlt' : off < (k + 1 + rem) * w.bytes := by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [this]; exact hhi
          exact hre' off (by omega) hlt'
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hframe' u hu.2, insert_ne (Ne.symm hu.1)]
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rw [hframe' x hxnot]
            simp
        | succ idx =>
            simp only [List.getElem_cons_succ]
            have hidx' : idx < xs'.length := by simp at hidx; omega
            have hadd : k + (idx + 1) = k + 1 + idx := by omega
            rw [hadd]
            exact hvals' idx hidx'

-- Clean concrete spec for `takeBinMemLanes`
private theorem takeBinMemLanes_ok (mn : X86.Mnemonic) (w : Width) (src1 src2 : Amode VReg) :
    ∀ (k rem : Nat) (is : List (Inst VReg)) (cs ts : List VReg) (rest : List (Inst VReg)),
      takeBinMemLanes mn w src1 src2 k rem is = some (cs, ts, rest) →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = 2 * rem ∧ cs.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' s1 s2 op,
          mnToAluOp? mn = some op →
          evalAmode ρ ctx src1 = some s1 →
          evalAmode ρ ctx src2 = some s2 →
          ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          mem' = mem ∧
          (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
            mem.readable (s1 + UInt64.ofNat off) = true ∧ mem.readable (s2 + UInt64.ofNat off) = true) ∧
          (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
          (∀ i (hi : i < cs.length),
            ρ'[cs[i]]? = some (w.truncate (op.eval
              (w.truncate (mem.read w (s1 + UInt64.ofNat ((k + i) * w.bytes))))
              (mem.read w (s2 + UInt64.ofNat ((k + i) * w.bytes))))))
  | k, 0, is, cs, ts, rest, h => by
      cases h
      refine ⟨[], rfl, rfl, rfl, by simp, fun ρ mem ctx ρ' mem' s1 s2 op _ _ _ _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | k, rem + 1, [], _, _, _, h => by simp [takeBinMemLanes] at h
  | k, rem + 1, [_], _, _, _, h => by simp [takeBinMemLanes] at h
  | k, rem + 1, i1 :: i2 :: is, cs, ts, rest, h => by
      simp only [takeBinMemLanes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w1, a, s1'⟩, hm1, _, hg1, exp1, hsh1, _, hg2,
        ⟨mn', w2, c, a', s2'⟩, hm2, _, hg3, exp2, hsh2, _, hg4,
        ⟨cs', ts', rest'⟩, hrec, hret⟩ := h
      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2 hg3 hg4
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      split at hg3 <;> try cases hg3
      split at hg4 <;> try cases hg4
      rename_i hw1Eq hs1Eq hg3' hs2Eq
      obtain ⟨⟨hmn', hw2'⟩, ha'⟩ := hg3'
      cases hret; subst w1; subst s1'; subst mn'; subst w2; subst a'; subst s2'
      obtain ⟨pfx, rfl, hlen, hclen, hnc, hspec⟩ := takeBinMemLanes_ok mn w src1 src2 (k + 1) rem is cs' ts' rest' hrec
      have hi1Call : i1.isCall = false := by
        unfold matchLoad? at hm1; split at hm1 <;> first | rfl | cases hm1
      have hi2Call : i2.isCall = false := by
        unfold matchAluRM? at hm2; split at hm2 <;> first | rfl | cases hm2
      refine ⟨i1 :: i2 :: pfx, rfl, by simp [hlen]; omega, by simp [hclen],
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' s1 s2 op hop hs1 hs2 hnod hdisj hex
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnod
      obtain ⟨⟨hac, hanot⟩, hcnot, hnod'⟩ := hnod
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, ⟨ρ₂, mem₂⟩, hi2, hex2⟩ := hex
      obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hi1
      subst mem₁
      obtain ⟨_, hsh1Eval⟩ := shiftAmode_spec hsh1
      have haddr1 : addr1 = s1 + UInt64.ofNat (k * w.bytes) := by
        have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
      subst haddr1
      obtain ⟨hall1, rfl⟩ := read?_ok_inv hr1
      obtain ⟨op', addr2, va, vb, hop', hva, hev2, hr2, rfl, hmem2⟩ := exec_aluRM_inv hm2 hi2
      subst mem₂
      rw [hop] at hop'; cases hop'
      simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hva
      subst hva
      have haNotS1 : a ∉ src1.regs := (hdisj a (by simp)).1
      have haNotS2 : a ∉ src2.regs := (hdisj a (by simp)).2
      have hcNotS1 : c ∉ src1.regs := (hdisj c (by simp)).1
      have hcNotS2 : c ∉ src2.regs := (hdisj c (by simp)).2
      obtain ⟨_, hsh2Eval⟩ := shiftAmode_spec hsh2
      have hs2_1 : evalAmode (ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))) ctx src2 = some s2 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun h => haNotS2 (by rw [h]; exact hr))), hs2]
      have haddr2 : addr2 = s2 + UInt64.ofNat (k * w.bytes) := by
        have he := hsh2Eval (ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))) ctx
        rw [evalAmode_eq_evalV, hev2, hs2_1] at he; simpa using he
      subst haddr2
      obtain ⟨hall2, rfl⟩ := read?_ok_inv hr2
      have hs1_2 : evalAmode ((ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))).insert c
          (w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes)))) (mem.read w (s2 + UInt64.ofNat (k * w.bytes)))))) ctx src1 = some s1 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
          rw [insert_ne (t := c) (fun h => hcNotS1 (by rw [h]; exact hr)),
              insert_ne (t := a) (fun h => haNotS1 (by rw [h]; exact hr))]), hs1]
      have hs2_2 : evalAmode ((ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))).insert c
          (w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes)))) (mem.read w (s2 + UInt64.ofNat (k * w.bytes)))))) ctx src2 = some s2 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
          rw [insert_ne (t := c) (fun h => hcNotS2 (by rw [h]; exact hr)),
              insert_ne (t := a) (fun h => haNotS2 (by rw [h]; exact hr))]), hs2]
      obtain ⟨rfl, hre', hframe', hvals'⟩ := hspec _ mem ctx ρ' mem' s1 s2 op hop hs1_2 hs2_2 hnod'
        (fun t ht => hdisj t (by simp [ht])) hex2
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          rw [hoff]
          exact ⟨by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall1 _ hj,
                 by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall2 _ hj⟩
        · have hlt' : off < (k + 1 + rem) * w.bytes := by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [this]; exact hhi
          exact hre' off (by omega) hlt'
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hframe' u hu.2.2, insert_ne (Ne.symm hu.2.1), insert_ne (Ne.symm hu.1)]
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rw [hframe' c hcnot]; simp
        | succ idx =>
            simp only [List.getElem_cons_succ]
            have hidx' : idx < cs'.length := by simp at hidx; omega
            have hadd : k + (idx + 1) = k + 1 + idx := by omega
            rw [hadd]; exact hvals' idx hidx'

private theorem takeBinRegLanesWide_ok (mn : X86.Mnemonic) (w : Width) (src1 src2 : Amode VReg) :
    ∀ (k rem : Nat) (is : List (Inst VReg)) (cs ts : List VReg) (rest : List (Inst VReg)),
      takeBinRegLanesWide mn w src1 src2 k rem is = some (cs, ts, rest) →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = 3 * rem ∧ cs.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' s1 s2 op,
          mnToAluOp? mn = some op →
          evalAmode ρ ctx src1 = some s1 →
          evalAmode ρ ctx src2 = some s2 →
          ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          mem' = mem ∧
          (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
            mem.readable (s1 + UInt64.ofNat off) = true ∧ mem.readable (s2 + UInt64.ofNat off) = true) ∧
          (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
          (∀ i (hi : i < cs.length),
            ρ'[cs[i]]? = some (w.truncate (op.eval
              (w.truncate (mem.read w (s1 + UInt64.ofNat ((k + i) * w.bytes))))
              (w.truncate (mem.read w (s2 + UInt64.ofNat ((k + i) * w.bytes)))))))
  | k, 0, is, cs, ts, rest, h => by
      cases h
      refine ⟨[], rfl, rfl, rfl, by simp, fun ρ mem ctx ρ' mem' s1 s2 op _ _ _ _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | k, rem + 1, [], _, _, _, h => by simp [takeBinRegLanesWide] at h
  | k, rem + 1, [_], _, _, _, h => by simp [takeBinRegLanesWide] at h
  | k, rem + 1, [_, _], _, _, _, h => by simp [takeBinRegLanesWide] at h
  | k, rem + 1, i1 :: i2 :: i3 :: is, cs, ts, rest, h => by
      simp only [takeBinRegLanesWide, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w1, a, s1'⟩, hm1, _, hg1, exp1, hsh1, _, hg2,
        ⟨w2, b, s2'⟩, hm2, _, hg3, exp2, hsh2, _, hg4,
        ⟨mn', w3, c, a', b'⟩, hm3, _, hg5,
        ⟨cs', ts', rest'⟩, hrec, hret⟩ := h
      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2 hg3 hg4 hg5
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      split at hg3 <;> try cases hg3
      split at hg4 <;> try cases hg4
      split at hg5 <;> try cases hg5
      rename_i hw1Eq hs1Eq hw2Eq hs2Eq hg5'
      obtain ⟨⟨⟨hmn', hw3'⟩, ha'⟩, hb'⟩ := hg5'
      cases hret; subst w1; subst s1'; subst w2; subst s2'; subst mn'; subst w3; subst a'; subst b'
      obtain ⟨pfx, rfl, hlen, hclen, hnc, hspec⟩ := takeBinRegLanesWide_ok mn w src1 src2 (k + 1) rem is cs' ts' rest' hrec
      have hi1Call : i1.isCall = false := by
        unfold matchLoad? at hm1; split at hm1 <;> first | rfl | cases hm1
      have hi2Call : i2.isCall = false := by
        unfold matchLoad? at hm2; split at hm2 <;> first | rfl | cases hm2
      have hi3Call : i3.isCall = false := by
        unfold matchAluRR? at hm3; split at hm3 <;> first | rfl | cases hm3
      refine ⟨i1 :: i2 :: i3 :: pfx, rfl, by simp [hlen]; omega, by simp [hclen],
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact hi3Call
              · exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' s1 s2 op hop hs1 hs2 hnod hdisj hex
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnod
      obtain ⟨⟨hab, hac, hanot⟩, ⟨hbc, hbnot⟩, hcnot, hnod'⟩ := hnod
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, ⟨ρ₂, mem₂⟩, hi2, ⟨ρ₃, mem₃⟩, hi3, hex3⟩ := hex
      obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hi1
      subst mem₁
      obtain ⟨_, hsh1Eval⟩ := shiftAmode_spec hsh1
      have haddr1 : addr1 = s1 + UInt64.ofNat (k * w.bytes) := by
        have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
      subst haddr1
      obtain ⟨hall1, rfl⟩ := read?_ok_inv hr1
      have haS1 := (hdisj a (by simp)).1; have haS2 := (hdisj a (by simp)).2
      have hbS1 := (hdisj b (by simp)).1; have hbS2 := (hdisj b (by simp)).2
      have hcS1 := (hdisj c (by simp)).1; have hcS2 := (hdisj c (by simp)).2
      obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hi2
      subst mem₂
      obtain ⟨_, hsh2Eval⟩ := shiftAmode_spec hsh2
      have hs2_1 : evalAmode (ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))) ctx src2 = some s2 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun h => haS2 (by rw [h]; exact hr))), hs2]
      have haddr2 : addr2 = s2 + UInt64.ofNat (k * w.bytes) := by
        have he := hsh2Eval (ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))) ctx
        rw [evalAmode_eq_evalV, hev2, hs2_1] at he; simpa using he
      subst haddr2
      obtain ⟨hall2, rfl⟩ := read?_ok_inv hr2
      obtain ⟨op', va, vb, hop', hva, hvb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hi3
      subst mem₃
      rw [hop] at hop'; cases hop'
      rw [insert_ne (Ne.symm hab)] at hva
      simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hva hvb
      subst hva; subst hvb
      have hs1_3 : evalAmode (((ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))).insert b
          (w.truncate (mem.read w (s2 + UInt64.ofNat (k * w.bytes))))).insert c
          (w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))
            (w.truncate (mem.read w (s2 + UInt64.ofNat (k * w.bytes))))))) ctx src1 = some s1 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
          rw [insert_ne (t := c) (fun h => hcS1 (by rw [h]; exact hr)),
              insert_ne (t := b) (fun h => hbS1 (by rw [h]; exact hr)),
              insert_ne (t := a) (fun h => haS1 (by rw [h]; exact hr))]), hs1]
      have hs2_3 : evalAmode (((ρ.insert a (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))).insert b
          (w.truncate (mem.read w (s2 + UInt64.ofNat (k * w.bytes))))).insert c
          (w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes))))
            (w.truncate (mem.read w (s2 + UInt64.ofNat (k * w.bytes))))))) ctx src2 = some s2 := by
        rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
          rw [insert_ne (t := c) (fun h => hcS2 (by rw [h]; exact hr)),
              insert_ne (t := b) (fun h => hbS2 (by rw [h]; exact hr)),
              insert_ne (t := a) (fun h => haS2 (by rw [h]; exact hr))]), hs2]
      obtain ⟨rfl, hre', hframe', hvals'⟩ := hspec _ mem ctx ρ' mem' s1 s2 op hop hs1_3 hs2_3 hnod'
        (fun t ht => hdisj t (by simp [ht])) hex3
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          rw [hoff]
          exact ⟨by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall1 _ hj,
                 by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall2 _ hj⟩
        · have hlt' : off < (k + 1 + rem) * w.bytes := by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [this]; exact hhi
          exact hre' off (by omega) hlt'
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hframe' u hu.2.2.2, insert_ne (Ne.symm hu.2.2.1), insert_ne (Ne.symm hu.2.1),
          insert_ne (Ne.symm hu.1)]
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rw [hframe' c hcnot]; simp
        | succ idx =>
            simp only [List.getElem_cons_succ]
            have hidx' : idx < cs'.length := by simp at hidx; omega
            have hadd : k + (idx + 1) = k + 1 + idx := by omega
            rw [hadd]; exact hvals' idx hidx'

private theorem exec_binRegLaneByte {mn : X86.Mnemonic} {src1 src2 exp1 exp2 : Amode VReg}
    {k : Nat} {i1 i2 i3 i4 : Inst VReg} {a b t c : VReg}
    {ρ ρ₄ : Env} {mem mem₄ : Memory} {ctx s1 s2 : Word} {op : X86.AluOp}
    (hm1 : matchLoad? i1 = some (.w8, a, exp1))
    (hsh1 : shiftAmode? src1 k = some exp1)
    (hm2 : matchLoad? i2 = some (.w8, b, exp2))
    (hsh2 : shiftAmode? src2 k = some exp2)
    (hm3 : matchAluRR? i3 = some (mn, .w32, t, a, b))
    (hm4 : matchMovzx8R? i4 = some (c, t))
    (hop : mnToAluOp? mn = some op)
    (hs1 : evalAmode ρ ctx src1 = some s1) (hs2 : evalAmode ρ ctx src2 = some s2)
    (hab : a ≠ b) (haS1 : a ∉ src1.regs) (haS2 : a ∉ src2.regs)
    (hbS1 : b ∉ src1.regs) (hbS2 : b ∉ src2.regs)
    (htS1 : t ∉ src1.regs) (htS2 : t ∉ src2.regs)
    (hcS1 : c ∉ src1.regs) (hcS2 : c ∉ src2.regs)
    (hex : execSeq ρ mem ctx [i1, i2, i3, i4] = some (ρ₄, mem₄)) :
    mem₄ = mem ∧
    mem.readable (s1 + UInt64.ofNat k) = true ∧
    mem.readable (s2 + UInt64.ofNat k) = true ∧
    evalAmode ρ₄ ctx src1 = some s1 ∧
    evalAmode ρ₄ ctx src2 = some s2 ∧
    ρ₄[c]? = some (Width.w8.truncate (Width.w32.truncate (op.eval
      (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))
      (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat k)))))) ∧
    (∀ u, u ≠ a → u ≠ b → u ≠ t → u ≠ c → ρ₄[u]? = ρ[u]?) := by
  simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨⟨ρ₁, mem₁⟩, hi1, ⟨ρ₂, mem₂⟩, hi2, ⟨ρ₃, mem₃⟩, hi3, ⟨ρ₄', mem₄'⟩, hi4, hret⟩ := hex
  cases hret
  obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hi1
  subst mem₁
  obtain ⟨_, hsh1Eval⟩ := shiftAmode_spec hsh1
  have haddr1 : addr1 = s1 + UInt64.ofNat k := by
    have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
  subst haddr1
  obtain ⟨hall1, rfl⟩ := read?_ok_inv hr1
  obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hi2
  subst mem₂
  obtain ⟨_, hsh2Eval⟩ := shiftAmode_spec hsh2
  have hs2_1 : evalAmode (ρ.insert a (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))) ctx src2 = some s2 := by
    rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun h => haS2 (by rw [h]; exact hr))), hs2]
  have haddr2 : addr2 = s2 + UInt64.ofNat k := by
    have he := hsh2Eval (ρ.insert a (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))) ctx
    rw [evalAmode_eq_evalV, hev2, hs2_1] at he; simpa using he
  subst haddr2
  obtain ⟨hall2, rfl⟩ := read?_ok_inv hr2
  obtain ⟨op', va, vb, hop', hva, hvb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hi3
  subst mem₃
  rw [hop] at hop'; cases hop'
  rw [insert_ne (Ne.symm hab)] at hva
  simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hva hvb
  subst hva; subst hvb
  obtain ⟨vt, hvt, rfl, hmem4⟩ := exec_movzx8R_inv hm4 hi4
  subst mem₄'
  simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hvt
  subst hvt
  have hframe : ∀ u, u ≠ a → u ≠ b → u ≠ t → u ≠ c →
      ((((ρ.insert a (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))).insert b
        (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat k)))).insert t
        (Width.w32.truncate (op.eval (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))
          (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat k)))))).insert c
        (Width.w8.truncate (Width.w32.truncate (op.eval (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat k)))
          (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat k)))))))[u]? = ρ[u]? := by
    intro u hua hub hut huc
    rw [insert_ne (Ne.symm huc), insert_ne (Ne.symm hut), insert_ne (Ne.symm hub), insert_ne (Ne.symm hua)]
  refine ⟨rfl,
    by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall1 0 (by decide),
    by simpa [UInt64.add_assoc, UInt64.ofNat_add] using rangeAllowed_iff.mp hall2 0 (by decide),
    by rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => hframe r (fun h => haS1 (h ▸ hr))
         (fun h => hbS1 (h ▸ hr)) (fun h => htS1 (h ▸ hr)) (fun h => hcS1 (h ▸ hr))), hs1],
    by rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => hframe r (fun h => haS2 (h ▸ hr))
         (fun h => hbS2 (h ▸ hr)) (fun h => htS2 (h ▸ hr)) (fun h => hcS2 (h ▸ hr))), hs2],
    by simp, hframe⟩

private theorem takeBinRegLanesByte_step_inv {mn : X86.Mnemonic} {src1 src2 : Amode VReg}
    {k rem : Nat} {i1 i2 i3 i4 : Inst VReg} {is : List (Inst VReg)}
    {cs ts : List VReg} {rest : List (Inst VReg)}
    (h : takeBinRegLanesByte mn src1 src2 k (rem + 1) (i1 :: i2 :: i3 :: i4 :: is) = some (cs, ts, rest)) :
    ∃ a b t c exp1 exp2 cs' ts',
      cs = c :: cs' ∧ ts = a :: b :: t :: c :: ts' ∧
      matchLoad? i1 = some (.w8, a, exp1) ∧ shiftAmode? src1 k = some exp1 ∧
      matchLoad? i2 = some (.w8, b, exp2) ∧ shiftAmode? src2 k = some exp2 ∧
      matchAluRR? i3 = some (mn, .w32, t, a, b) ∧ matchMovzx8R? i4 = some (c, t) ∧
      takeBinRegLanesByte mn src1 src2 (k + 1) rem is = some (cs', ts', rest) := by
  simp only [takeBinRegLanesByte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w1, a, s1'⟩, hm1, _, hg1, exp1, hsh1, _, hg2,
    ⟨w2, b, s2'⟩, hm2, _, hg3, exp2, hsh2, _, hg4,
    ⟨mn', w3, t, a', b'⟩, hm3, _, hg5,
    ⟨c, t'⟩, hm4, _, hg6,
    ⟨cs', ts', rest'⟩, hrec, hret⟩ := h
  simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2 hg3 hg4 hg5 hg6
  split at hg1 <;> try cases hg1
  split at hg2 <;> try cases hg2
  split at hg3 <;> try cases hg3
  split at hg4 <;> try cases hg4
  split at hg5 <;> try cases hg5
  split at hg6 <;> try cases hg6
  rename_i hw1Eq hs1Eq hw2Eq hs2Eq hg5' ht'
  obtain ⟨⟨⟨hmn', hw3'⟩, ha'⟩, hb'⟩ := hg5'
  cases hret; subst w1; subst s1'; subst w2; subst s2'; subst mn'; subst w3; subst a'; subst b'; subst t'
  exact ⟨a, b, t, c, exp1, exp2, cs', ts', rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hm4, hrec⟩

private theorem takeBinRegLanesByte_ok (mn : X86.Mnemonic) (src1 src2 : Amode VReg) :
    ∀ (k rem : Nat) (is : List (Inst VReg)) (cs ts : List VReg) (rest : List (Inst VReg)),
      takeBinRegLanesByte mn src1 src2 k rem is = some (cs, ts, rest) →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = 4 * rem ∧ cs.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' s1 s2 op,
          mnToAluOp? mn = some op →
          evalAmode ρ ctx src1 = some s1 →
          evalAmode ρ ctx src2 = some s2 →
          ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          mem' = mem ∧
          (∀ off, k ≤ off → off < k + rem →
            mem.readable (s1 + UInt64.ofNat off) = true ∧ mem.readable (s2 + UInt64.ofNat off) = true) ∧
          (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
          (∀ i (hi : i < cs.length),
            ρ'[cs[i]]? = some (Width.w8.truncate (Width.w32.truncate (op.eval
              (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat (k + i))))
              (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat (k + i))))))))
  | k, 0, is, cs, ts, rest, h => by
      cases h
      refine ⟨[], rfl, rfl, rfl, by simp, fun ρ mem ctx ρ' mem' s1 s2 op _ _ _ _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl, fun _ hi => by simp at hi⟩
  | k, rem + 1, [], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | k, rem + 1, [_], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | k, rem + 1, [_, _], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | k, rem + 1, [_, _, _], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | k, rem + 1, i1 :: i2 :: i3 :: i4 :: is, cs, ts, rest, h => by
      obtain ⟨a, b, t, c, exp1, exp2, cs', ts', rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hm4, hrec⟩ :=
        takeBinRegLanesByte_step_inv h
      obtain ⟨pfx, rfl, hlen, hclen, hnc, hspec⟩ :=
        takeBinRegLanesByte_ok mn src1 src2 (k + 1) rem is cs' ts' rest hrec
      have hi1Call : i1.isCall = false := by
        unfold matchLoad? at hm1; split at hm1 <;> first | rfl | cases hm1
      have hi2Call : i2.isCall = false := by
        unfold matchLoad? at hm2; split at hm2 <;> first | rfl | cases hm2
      have hi3Call : i3.isCall = false := by
        unfold matchAluRR? at hm3; split at hm3 <;> first | rfl | cases hm3
      have hi4Call : i4.isCall = false := by
        unfold matchMovzx8R? at hm4; split at hm4 <;> first | rfl | cases hm4
      refine ⟨i1 :: i2 :: i3 :: i4 :: pfx, rfl, by simp [hlen]; omega, by simp [hclen],
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact hi3Call
              · rcases List.mem_cons.mp hj with rfl | hj
                · exact hi4Call
                · exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' s1 s2 op hop hs1 hs2 hnod hdisj hex
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnod
      obtain ⟨⟨hab, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _⟩, hcnot, hnod'⟩ := hnod
      have hexSplit : ∃ ρ₄ mem₄, execSeq ρ mem ctx [i1, i2, i3, i4] = some (ρ₄, mem₄) ∧
          execSeq ρ₄ mem₄ ctx pfx = some (ρ', mem') := by
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex ⊢
        obtain ⟨⟨ρ₁, m1⟩, e1, ⟨ρ₂, m2⟩, e2, ⟨ρ₃, m3⟩, e3, ⟨ρ₄, m4⟩, e4, epfx⟩ := hex
        exact ⟨ρ₄, m4, ⟨⟨ρ₁, m1⟩, e1, ⟨ρ₂, m2⟩, e2, ⟨ρ₃, m3⟩, e3, ⟨ρ₄, m4⟩, e4, rfl⟩, epfx⟩
      obtain ⟨ρ₄, mem₄, hexLane, hexPfx⟩ := hexSplit
      obtain ⟨hmem4, hr1, hr2, hs1_4, hs2_4, hrc, hframe4⟩ :=
        exec_binRegLaneByte hm1 hsh1 hm2 hsh2 hm3 hm4 hop hs1 hs2 hab
          (hdisj a (by simp)).1 (hdisj a (by simp)).2
          (hdisj b (by simp)).1 (hdisj b (by simp)).2
          (hdisj t (by simp)).1 (hdisj t (by simp)).2
          (hdisj c (by simp)).1 (hdisj c (by simp)).2 hexLane
      subst mem₄
      obtain ⟨rfl, hre', hframe', hvals'⟩ := hspec ρ₄ mem ctx ρ' mem' s1 s2 op hop
        hs1_4 hs2_4 hnod' (fun z hz => hdisj z (by simp [hz])) hexPfx
      refine ⟨rfl, ?_, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off = k
        · subst hcur; exact ⟨hr1, hr2⟩
        · exact hre' off (by omega) (by omega)
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [hframe' u hu.2.2.2.2, hframe4 u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1]
      · intro idx hidx
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero, Nat.add_zero]
            rw [hframe' c hcnot]; exact hrc
        | succ idx =>
            simp only [List.getElem_cons_succ]
            have hidx' : idx < cs'.length := by simp at hidx; omega
            have hadd : k + (idx + 1) = k + 1 + idx := by omega
            rw [hadd]; exact hvals' idx hidx'

/-- Byte equivalence between `Vec16Op.applyBin` and scalar lane ALU op at width `w`
(`w ∈ {.w64, .w32}` for `.xor`/`.and`/`.or`, `w = .w32` for `.add`). -/
private theorem laneBin_byte_eq_wide {w : Width} {mn : X86.Mnemonic} {op : X86.AluOp} {vop : Vec16Op}
    (hw : w = .w64 ∨ w = .w32) (hop : mnToAluOp? mn = some op) (hvop : binVecOp? w mn = some vop)
    (mem : Memory) (s1 s2 : Word) {i j : Nat} (hi : i < laneCount w) (hj : j < w.bytes) :
    byte64 (w.truncate (op.eval
      (w.truncate (mem.read w (s1 + UInt64.ofNat (i * w.bytes))))
      (mem.read w (s2 + UInt64.ofNat (i * w.bytes))))) j =
    vecByte (vop.applyBin (mem.read128 s1) (mem.read128 s2)) (i * w.bytes + j) := by
  have hlt16 : i * w.bytes + j < 16 := by
    have hmul := laneCount_mul_bytes w
    have : (i + 1) * w.bytes ≤ laneCount w * w.bytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hb1 : byte64 (mem.read w (s1 + UInt64.ofNat (i * w.bytes))) j =
      vecByte (mem.read128 s1) (i * w.bytes + j) := by
    rw [read128_vecByte mem s1 hlt16, Memory.read, readLittle_byte64 mem _ w.bytes (width_bytes_le8 w) hj,
      UInt64.add_assoc, ← UInt64.ofNat_add]
  have hb2 : byte64 (mem.read w (s2 + UInt64.ofNat (i * w.bytes))) j =
      vecByte (mem.read128 s2) (i * w.bytes + j) := by
    rw [read128_vecByte mem s2 hlt16, Memory.read, readLittle_byte64 mem _ w.bytes (width_bytes_le8 w) hj,
      UInt64.add_assoc, ← UInt64.ofNat_add]
  cases mn <;> simp [mnToAluOp?] at hop <;> subst hop
  · -- add
    rcases hw with rfl | rfl
    · simp [binVecOp?] at hvop
    · simp [binVecOp?] at hvop; subst hvop
      simp only [X86.AluOp.eval, Vec16Op.applyBin, vecAdd32, Width.bytes, laneCount] at hi hj ⊢
      rw [byte64_add32 _ _ hj]
      have hcomm : i * 4 + j = 4 * i + j := by omega
      rw [hcomm, vecByte_pack4U32 _ _ _ _ hi hj]
      have ht : (Width.w32.truncate (mem.read .w32 (s1 + UInt64.ofNat (i * 4)))).toUInt32 =
          (mem.read .w32 (s1 + UInt64.ofNat (i * 4))).toUInt32 := by
        apply u32_eq
        simp only [Width.truncate, Width.mask, UInt64.toNat_toUInt32, UInt64.toNat_and]
        change ((mem.read .w32 _).toNat &&& (2 ^ 32 - 1)) % 2 ^ 32 = _
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
      rw [ht]
      rcases i with _ | _ | _ | _ | i <;> try omega
      all_goals
        simp only [vecLane32_read128 mem s1 (by omega), vecLane32_read128 mem s2 (by omega)]
  · -- or
    simp [binVecOp?] at hvop; subst hvop
    rw [byte64_truncate _ hj, X86.AluOp.eval, byte64_or, byte64_truncate _ hj, hb1, hb2,
      Vec16Op.applyBin, vecByte_or]
  · -- and
    simp [binVecOp?] at hvop; subst hvop
    rw [byte64_truncate _ hj, X86.AluOp.eval, byte64_and, byte64_truncate _ hj, hb1, hb2,
      Vec16Op.applyBin, vecByte_and]
  · -- xor
    simp [binVecOp?] at hvop; subst hvop
    rw [byte64_truncate _ hj, X86.AluOp.eval, byte64_xor, byte64_truncate _ hj, hb1, hb2,
      Vec16Op.applyBin, vecByte_xor]

private theorem laneBin_byte_eq_byte {mn : X86.Mnemonic} {op : X86.AluOp} {vop : Vec16Op}
    (hop : mnToAluOp? mn = some op) (hvop : binVecOp? .w8 mn = some vop)
    (mem : Memory) (s1 s2 : Word) {i : Nat} (hi : i < 16) :
    byte64 (Width.w8.truncate (Width.w32.truncate (op.eval
      (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat i)))
      (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat i)))))) 0 =
    vecByte (vop.applyBin (mem.read128 s1) (mem.read128 s2)) i := by
  have hb1 : byte64 (mem.read .w8 (s1 + UInt64.ofNat i)) 0 = vecByte (mem.read128 s1) i := by
    rw [read128_vecByte mem s1 hi, Memory.read, readLittle_byte64 mem _ Width.w8.bytes (by decide) (by decide)]
    simp
  have hb2 : byte64 (mem.read .w8 (s2 + UInt64.ofNat i)) 0 = vecByte (mem.read128 s2) i := by
    rw [read128_vecByte mem s2 hi, Memory.read, readLittle_byte64 mem _ Width.w8.bytes (by decide) (by decide)]
    simp
  rw [byte64_truncate (w := .w8) _ (by decide), byte64_truncate (w := .w32) _ (by decide)]
  cases mn <;> simp [mnToAluOp?] at hop <;> subst hop
  · -- add
    simp [binVecOp?] at hvop; subst hvop
    rw [X86.AluOp.eval, byte64_add0, byte64_truncate (w := .w8) _ (by decide),
      byte64_truncate (w := .w8) _ (by decide), hb1, hb2, Vec16Op.applyBin, vecByte_vecAdd8 _ _ hi]
  · -- or
    simp [binVecOp?] at hvop; subst hvop
    rw [X86.AluOp.eval, byte64_or, byte64_truncate (w := .w8) _ (by decide),
      byte64_truncate (w := .w8) _ (by decide), hb1, hb2, Vec16Op.applyBin, vecByte_or]
  · -- and
    simp [binVecOp?] at hvop; subst hvop
    rw [X86.AluOp.eval, byte64_and, byte64_truncate (w := .w8) _ (by decide),
      byte64_truncate (w := .w8) _ (by decide), hb1, hb2, Vec16Op.applyBin, vecByte_and]
  · -- xor
    simp [binVecOp?] at hvop; subst hvop
    rw [X86.AluOp.eval, byte64_xor, byte64_truncate (w := .w8) _ (by decide),
      byte64_truncate (w := .w8) _ (by decide), hb1, hb2, Vec16Op.applyBin, vecByte_xor]

private theorem tempsOk_spec {uses : NatMap Nat} {live ts : List VReg} (h : tempsOk uses live ts = true) :
    ts.Nodup ∧ ∀ t ∈ ts, t ∉ live := by
  simp only [tempsOk, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at h
  exact ⟨distinctRegs_spec h.1, fun t ht => (h.2 t ht).1⟩

/-- Helper: memory equality between a scalar lane-store result and `mem.write128 d vec`. -/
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

/-- Helper: first instruction's `evalAmode` from `matchLoad?` or `matchZeroStore?` or `matchStoreReg?`. -/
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

private theorem exec_first_amode_load {i0 : Inst VReg} {w : Width} {x : VReg} {src0 : Amode VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchLoad? i0 = some (w, x, src0)) (h : Inst.exec ρ mem ctx i0 = some (ρ', mem')) :
    ∃ s, evalAmode ρ ctx src0 = some s := by
  obtain ⟨addr, _, hev, _, _, _⟩ := exec_load_inv hm h
  exact ⟨addr, hev⟩

private theorem exec_first_amode_store {i0 : Inst VReg} {w : Width} {dst0 : Amode VReg} {y : VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchStoreReg? i0 = some (w, dst0, y)) (h : Inst.exec ρ mem ctx i0 = some (ρ', mem')) :
    ∃ d, evalAmode ρ ctx dst0 = some d := by
  unfold matchStoreReg? at hm
  split at hm <;> try cases hm
  split at hm <;> try cases hm
  rename_i src1 hcond
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨hsrc, -⟩ := hcond; subst src1
  obtain ⟨addr, _, hev, _, _, _⟩ := exec_storeReg_inv h
  exact ⟨addr, hev⟩

private theorem exec_first_amode_aluRM {i1 : Inst VReg} {mn : X86.Mnemonic} {w : Width} {dst a : VReg} {src2 : Amode VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm : matchAluRM? i1 = some (mn, w, dst, a, src2)) (h : Inst.exec ρ mem ctx i1 = some (ρ', mem')) :
    ∃ s2, evalAmode ρ ctx src2 = some s2 := by
  obtain ⟨_, addr, _, _, _, _, hev, _, _, _⟩ := exec_aluRM_inv hm h
  exact ⟨addr, hev⟩


/-! ## Section 4b: Pass 1 window soundness (`tryZeroReg16`, `move`-bridged stores, deferred producers) -/

private theorem takeZeroRegStores_spec (w : Width) (dst0 : Amode VReg) (z : VReg) :
    ∀ (k rem : Nat) (is rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeZeroRegStores w dst0 z k rem is = some rest →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = rem ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' d,
          evalAmode ρ ctx dst0 = some d →
          ρ[z]? = some 0 →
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
      refine ⟨[], rfl, rfl, by simp, fun ρ mem ctx ρ' mem' d _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, rfl, rfl, fun _ h1 h2 => by simp at h2; omega, fun _ _ => rfl⟩
  | k, rem + 1, [], rest, _, h => by simp [takeZeroRegStores] at h
  | k, rem + 1, i :: is, rest, hbd, h => by
      simp only [takeZeroRegStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, hrec⟩ := h
      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      rename_i hwy hdstEq
      obtain ⟨hwEq, hyEq⟩ := hwy
      subst w'; subst y; subst dst'
      have hbd' : (k + 1 + rem) * w.bytes ≤ 16 := by
        have : k + 1 + rem = k + (rem + 1) := by omega
        simpa [this] using hbd
      obtain ⟨pfx, rfl, hlen, hnc, hspec⟩ := takeZeroRegStores_spec w dst0 z (k + 1) rem is rest hbd' hrec
      have hiForm : i = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r z] := by
        unfold matchStoreReg? at hm
        split at hm <;> try cases hm
        split at hm <;> try cases hm
        rename_i src1 hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hsrc, -⟩ := hcond; subst src1; rfl
      have hiCall : i.isCall = false := by rw [hiForm]; rfl
      refine ⟨i :: pfx, rfl, by simp [hlen],
        fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hiCall; exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' d hd0 hz0 hex
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, hex1⟩ := hex
      rw [hiForm] at hi1
      obtain ⟨addr, vy, hev, hrz, hw1, hρ1⟩ := exec_storeReg_inv hi1
      subst ρ₁
      rw [hz0] at hrz; cases hrz
      obtain ⟨_, hshEval⟩ := shiftAmode_spec hsh
      have haddr : addr = d + UInt64.ofNat (k * w.bytes) := by
        have he := hshEval ρ ctx; rw [evalAmode_eq_evalV, hev, hd0] at he; simpa using he
      subst haddr
      simp only [Memory.write?, Memory.write] at hw1
      split at hw1 <;> try cases hw1
      rename_i hall
      have hwr : ∀ j < w.bytes, mem.writable (d + UInt64.ofNat (k * w.bytes + j)) = true := by
        intro j hj; have := rangeAllowed_iff.mp hall j hj
        simpa [UInt64.add_assoc, UInt64.ofNat_add] using this
      have hwPerm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) 0 w.bytes
      obtain ⟨rfl, hrm, hwm, hins, hout⟩ := hspec ρ _ ctx ρ' mem' d hd0 hz0 hex1
      refine ⟨rfl, hrm.trans hwPerm.1, hwm.trans hwPerm.2, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          refine ⟨by rw [hoff]; exact hwr _ hj, ?_⟩
          rw [hout (d + UInt64.ofNat off) (fun off' h1 h2 heq => by
            have := uint64_add_ofNat_inj (by omega) (by omega) heq; omega)]
          have haddrOff : d + UInt64.ofNat off = (d + UInt64.ofNat (k * w.bytes)) + UInt64.ofNat (off - k * w.bytes) := by
            conv => lhs; rw [hoff]
            rw [UInt64.ofNat_add, UInt64.add_assoc]
          rw [haddrOff, writeLittle_bytes_inside mem _ 0 w.bytes (width_bytes_le8 w) hj, byte64_zero]
        · have hlt' : off < (k + 1 + rem) * w.bytes := by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [this]; exact hhi
          obtain ⟨hw', hb'⟩ := hins off (by omega) hlt'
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

private theorem takeStores_head_inv {w : Width} {dst0 : Amode VReg} {k : Nat} {x : VReg} {xs : List VReg}
    {is : List (Inst VReg)} {ms : List VReg} {rest : List (Inst VReg)}
    (h : takeStores w dst0 k (x :: xs) is = some (ms, rest)) :
    (∃ m st is' exp ms', is = .move m x :: st :: is' ∧ ms = m :: ms' ∧
      matchStoreReg? st = some (w, exp, m) ∧ shiftAmode? dst0 (k * w.bytes) = some exp ∧
      takeStores w dst0 (k + 1) xs is' = some (ms', rest)) ∨
    (∃ st is' exp, is = st :: is' ∧
      matchStoreReg? st = some (w, exp, x) ∧ shiftAmode? dst0 (k * w.bytes) = some exp ∧
      takeStores w dst0 (k + 1) xs is' = some (ms, rest)) := by
  cases is with
  | nil => simp [takeStores] at h
  | cons i rest0 =>
      cases i with
      | move m src =>
          cases rest0 with
          | nil => dsimp only [takeStores, matchStoreReg?] at h; cases h
          | cons st rest1 =>
              simp only [takeStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨_, hg0, ⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, ⟨ms', rest'⟩, hrec, hret⟩ := h
              simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg0 hg1 hg2
              split at hg0 <;> try cases hg0
              split at hg1 <;> try cases hg1
              split at hg2 <;> try cases hg2
              rename_i hsrc hwy hdst; obtain ⟨hwEq, hyEq⟩ := hwy
              cases hret; subst src; subst w'; subst y; subst dst'
              exact .inl ⟨m, st, rest1, exp, ms', rfl, rfl, hm, hsh, hrec⟩
      | _ =>
          simp only [takeStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, hrec⟩ := h
          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
          split at hg1 <;> try cases hg1
          split at hg2 <;> try cases hg2
          rename_i hwy hdst; obtain ⟨hwEq, hyEq⟩ := hwy
          subst w'; subst y; subst dst'
          exact .inr ⟨_, rest0, exp, rfl, hm, hsh, hrec⟩

private theorem takeStores_spec (w : Width) (dst0 : Amode VReg) :
    ∀ (k : Nat) (xs : List VReg) (is : List (Inst VReg)) (ms : List VReg) (rest : List (Inst VReg)),
      (k + xs.length) * w.bytes ≤ 16 →
      takeStores w dst0 k xs is = some (ms, rest) →
      ∃ pfx, is = pfx ++ rest ∧ (xs ≠ [] → pfx ≠ []) ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' d (vals : Nat → Word),
          evalAmode ρ ctx dst0 = some d →
          ms.Nodup → (∀ m ∈ ms, m ∉ dst0.regs ∧ m ∉ xs) →
          (∀ i (hi : i < xs.length), ρ[xs[i]]? = some (vals (k + i))) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          (∀ u, u ∉ ms → ρ'[u]? = ρ[u]?) ∧
          mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
          (∀ off, k * w.bytes ≤ off → off < (k + xs.length) * w.bytes →
            mem.writable (d + UInt64.ofNat off) = true) ∧
          (∀ i, i < xs.length → ∀ j < w.bytes,
            mem'.bytes (d + UInt64.ofNat ((k + i) * w.bytes + j)) = byte64 (vals (k + i)) j) ∧
          (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + xs.length) * w.bytes → x ≠ d + UInt64.ofNat off) →
            mem'.bytes x = mem.bytes x)
  | k, [], is, ms, rest, _, h => by
      cases h
      refine ⟨[], rfl, fun hne => absurd rfl hne, by simp, fun ρ mem ctx ρ' mem' d _ _ _ _ _ hex => ?_⟩
      cases hex
      exact ⟨fun _ _ => rfl, rfl, rfl, fun _ h1 h2 => by simp at h2; omega, fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | k, x :: xs, is, ms, rest, hbd, h => by
      have hbd' : (k + 1 + xs.length) * w.bytes ≤ 16 := by
        have : k + 1 + xs.length = k + (xs.length + 1) := by omega
        simpa [List.length_cons, this] using hbd
      rcases takeStores_head_inv h with
        ⟨m, st, is', exp, ms', rfl, rfl, hm, hsh, hrec⟩ | ⟨st, is', exp, rfl, hm, hsh, hrec⟩
      · obtain ⟨pfx, rfl, _, hnc, hspec⟩ := takeStores_spec w dst0 (k + 1) xs is' ms' rest hbd' hrec
        have hstForm : st = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r m] := by
          unfold matchStoreReg? at hm
          split at hm <;> try cases hm
          split at hm <;> try cases hm
          rename_i src1 hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hsrc, -⟩ := hcond; subst src1; rfl
        have hstCall : st.isCall = false := by rw [hstForm]; rfl
        refine ⟨.move m x :: st :: pfx, rfl, fun _ => by simp,
          fun j hj => by
            rcases List.mem_cons.mp hj with rfl | hj
            · rfl
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact hstCall
              · exact hnc j hj, ?_⟩
        intro ρ mem ctx ρ' mem' d vals hd0 hnod hmdisj hvals hex
        simp only [List.nodup_cons] at hnod
        obtain ⟨hmnot, hnod'⟩ := hnod
        have hmD : m ∉ dst0.regs := (hmdisj m (by simp)).1
        have hmXs : m ∉ x :: xs := (hmdisj m (by simp)).2
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hmv, ⟨ρ₂, mem₂⟩, hst1, hex1⟩ := hex
        simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hmv
        obtain ⟨vx, hrx, hmvRet⟩ := hmv; cases hmvRet
        have hvx : vx = vals k := by
          have := hvals 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
          rw [hrx] at this; exact Option.some.inj this
        subst hvx
        rw [hstForm] at hst1
        obtain ⟨addr, vy, hev, hrm1, hw1, hρ2⟩ := exec_storeReg_inv hst1
        subst ρ₂
        simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hrm1
        subst vy
        have hd1 : evalAmode (ρ.insert m (vals k)) ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := m) (fun he => hmD (he ▸ hr))), hd0]
        obtain ⟨_, hshEval⟩ := shiftAmode_spec hsh
        have haddr : addr = d + UInt64.ofNat (k * w.bytes) := by
          have he := hshEval (ρ.insert m (vals k)) ctx; rw [evalAmode_eq_evalV, hev, hd1] at he; simpa using he
        subst haddr
        simp only [Memory.write?, Memory.write] at hw1
        split at hw1 <;> try cases hw1
        rename_i hall
        have hwr : ∀ j < w.bytes, mem.writable (d + UInt64.ofNat (k * w.bytes + j)) = true := by
          intro j hj; have := rangeAllowed_iff.mp hall j hj
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using this
        have hwPerm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) (vals k) w.bytes
        have hvals' : ∀ i (hi : i < xs.length), (ρ.insert m (vals k))[xs[i]]? = some (vals (k + 1 + i)) := fun i hi => by
          have hne : m ≠ xs[i] := fun he => hmXs (by simp [he])
          rw [insert_ne hne]
          have := hvals (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
          have hidx : k + (i + 1) = k + 1 + i := by omega
          rwa [hidx] at this
        obtain ⟨hfr', hrm, hwm, hwr', hins', hout'⟩ := hspec (ρ.insert m (vals k)) _ ctx ρ' mem' d vals hd1 hnod'
          (fun z hz => ⟨(hmdisj z (by simp [hz])).1, fun hzx => (hmdisj z (by simp [hz])).2 (by simp [hzx])⟩) hvals' hex1
        refine ⟨fun u hu => ?_, hrm.trans hwPerm.1, hwm.trans hwPerm.2, ?_, ?_, ?_⟩
        · simp only [List.mem_cons, not_or] at hu
          rw [hfr' u hu.2, insert_ne (Ne.symm hu.1)]
        · intro off hlo hhi
          by_cases hcur : off < (k + 1) * w.bytes
          · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have hj : off - k * w.bytes < w.bytes := by omega
            have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
            rw [hoff]; exact hwr _ hj
          · have hlt' : off < (k + 1 + xs.length) * w.bytes := by
              have : k + 1 + xs.length = k + (xs.length + 1) := by omega
              simpa [List.length_cons, this] using hhi
            have := hwr' off (by omega) hlt'; rwa [hwPerm.2] at this
        · intro i hi j hj
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              have hlt16 : k * w.bytes + j < 16 := by
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                have : (k + 1) * w.bytes ≤ (k + (xs.length + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega)
                simp only [List.length_cons] at hbd; omega
              rw [hout' (d + UInt64.ofNat (k * w.bytes + j)) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj hlt16 (by omega) heq
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                omega)]
              rw [UInt64.ofNat_add, ← UInt64.add_assoc]
              exact writeLittle_bytes_inside mem _ (vals k) w.bytes (width_bytes_le8 w) hj
          | succ i =>
              have hi' : i < xs.length := by simp at hi; omega
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i hi' j hj
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega)
            omega) (by
            have : k + 1 + xs.length = k + (xs.length + 1) := by omega
            simpa [List.length_cons, ← this] using h2))]
          apply writeLittle_bytes_outside'
          intro j hj heq
          have heq' : z = d + UInt64.ofNat (k * w.bytes + j) := by
            simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
          have hlt : k * w.bytes + j < (k + (x :: xs).length) * w.bytes := by
            have : (k + (xs.length + 1)) * w.bytes = k * w.bytes + (xs.length + 1) * w.bytes := Nat.add_mul _ _ _
            have : w.bytes ≤ (xs.length + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_cons]; omega
          exact hz (k * w.bytes + j) (by omega) hlt heq'
      · obtain ⟨pfx, rfl, _, hnc, hspec⟩ := takeStores_spec w dst0 (k + 1) xs is' ms rest hbd' hrec
        have hiForm : st = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r x] := by
          unfold matchStoreReg? at hm
          split at hm <;> try cases hm
          split at hm <;> try cases hm
          rename_i src1 hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨hsrc, -⟩ := hcond; subst src1; rfl
        have hiCall : st.isCall = false := by rw [hiForm]; rfl
        refine ⟨st :: pfx, rfl, fun _ => by simp,
          fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hiCall; exact hnc j hj, ?_⟩
        intro ρ mem ctx ρ' mem' d vals hd0 hnod hmdisj hvals hex
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hi1, hex1⟩ := hex
        rw [hiForm] at hi1
        obtain ⟨addr, vy, hev, hrx, hw1, hρ1⟩ := exec_storeReg_inv hi1
        subst ρ₁
        have hvy : vy = vals k := by
          have := hvals 0 (by simp); simp only [List.getElem_cons_zero, Nat.add_zero] at this
          rw [hrx] at this; exact Option.some.inj this
        subst hvy
        obtain ⟨_, hshEval⟩ := shiftAmode_spec hsh
        have haddr : addr = d + UInt64.ofNat (k * w.bytes) := by
          have he := hshEval ρ ctx; rw [evalAmode_eq_evalV, hev, hd0] at he; simpa using he
        subst haddr
        simp only [Memory.write?, Memory.write] at hw1
        split at hw1 <;> try cases hw1
        rename_i hall
        have hwr : ∀ j < w.bytes, mem.writable (d + UInt64.ofNat (k * w.bytes + j)) = true := by
          intro j hj; have := rangeAllowed_iff.mp hall j hj
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using this
        have hwPerm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) (vals k) w.bytes
        have hvals' : ∀ i (hi : i < xs.length), ρ[xs[i]]? = some (vals (k + 1 + i)) := fun i hi => by
          have := hvals (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this
          have hidx : k + (i + 1) = k + 1 + i := by omega
          rwa [hidx] at this
        obtain ⟨hfr', hrm, hwm, hwr', hins', hout'⟩ := hspec ρ _ ctx ρ' mem' d vals hd0 hnod
          (fun z hz => ⟨(hmdisj z hz).1, fun hzx => (hmdisj z hz).2 (by simp [hzx])⟩) hvals' hex1
        refine ⟨hfr', hrm.trans hwPerm.1, hwm.trans hwPerm.2, ?_, ?_, ?_⟩
        · intro off hlo hhi
          by_cases hcur : off < (k + 1) * w.bytes
          · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have hj : off - k * w.bytes < w.bytes := by omega
            have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
            rw [hoff]; exact hwr _ hj
          · have hlt' : off < (k + 1 + xs.length) * w.bytes := by
              have : k + 1 + xs.length = k + (xs.length + 1) := by omega
              simpa [List.length_cons, this] using hhi
            have := hwr' off (by omega) hlt'; rwa [hwPerm.2] at this
        · intro i hi j hj
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              have hlt16 : k * w.bytes + j < 16 := by
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                have : (k + 1) * w.bytes ≤ (k + (xs.length + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega)
                simp only [List.length_cons] at hbd; omega
              rw [hout' (d + UInt64.ofNat (k * w.bytes + j)) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj hlt16 (by omega) heq
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                omega)]
              rw [UInt64.ofNat_add, ← UInt64.add_assoc]
              exact writeLittle_bytes_inside mem _ (vals k) w.bytes (width_bytes_le8 w) hj
          | succ i =>
              have hi' : i < xs.length := by simp at hi; omega
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i hi' j hj
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega)
            omega) (by
            have : k + 1 + xs.length = k + (xs.length + 1) := by omega
            simpa [List.length_cons, ← this] using h2))]
          apply writeLittle_bytes_outside'
          intro j hj heq
          have heq' : z = d + UInt64.ofNat (k * w.bytes + j) := by
            simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
          have hlt : k * w.bytes + j < (k + (x :: xs).length) * w.bytes := by
            have : (k + (xs.length + 1)) * w.bytes = k * w.bytes + (xs.length + 1) * w.bytes := Nat.add_mul _ _ _
            have : w.bytes ≤ (xs.length + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega)
            simp only [List.length_cons]; omega
          exact hz (k * w.bytes + j) (by omega) hlt heq'

private theorem takeStores_first_amode {w : Width} {dst0 : Amode VReg} {x : VReg} {xs : List VReg}
    {is pfxS rest : List (Inst VReg)} {ms : List VReg}
    {ρ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hbd : (0 + (x :: xs).length) * w.bytes ≤ 16)
    (htk : takeStores w dst0 0 (x :: xs) is = some (ms, rest))
    (hsp : is = pfxS ++ rest)
    (hmdisj : ∀ m ∈ ms, m ∉ dst0.regs)
    (hex : execSeq ρ mem ctx pfxS = some (ρ', mem')) :
    ∃ d, evalAmode ρ ctx dst0 = some d := by
  have hbd' : (1 + xs.length) * w.bytes ≤ 16 := by
    have : 1 + xs.length = 0 + (x :: xs).length := by simp; omega
    rwa [this]
  have hshift0 : ∀ a, shiftAmode? a (0 * w.bytes) = some a := by
    intro a; unfold shiftAmode?
    have h1 : -(2147483648 : Int) ≤ a.disp.toInt := BitVec.le_toInt (x := a.disp.toBitVec)
    have h2 : a.disp.toInt ≤ 2147483647 := by
      have hlt := BitVec.toInt_lt (x := a.disp.toBitVec)
      change a.disp.toBitVec.toInt ≤ 2147483647
      omega
    have hcond : (-2147483648 ≤ a.disp.toInt && a.disp.toInt ≤ 2147483647) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h1, h2⟩
    simp only [Nat.zero_mul, Int.natCast_zero, Int.add_zero, hcond, ↓reduceIte]
    congr 1; cases a; simp [Int32.ofInt_toInt]
  cases is with
  | nil => simp [takeStores] at htk
  | cons i0 rest0 =>
      cases i0 with
      | move m s =>
          cases rest0 with
          | nil => simp [takeStores, matchStoreReg?] at htk
          | cons st rest1 =>
              simp only [takeStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
              obtain ⟨_, _, ⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, ⟨ms', rest'⟩, hrec, hret⟩ := htk
              simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
              split at hg1 <;> try cases hg1
              split at hg2 <;> try cases hg2
              cases hret
              rw [hshift0] at hsh; cases hsh
              rename_i hwy hdstEq; obtain ⟨hwEq, hyEq⟩ := hwy; subst dst'; subst w'
              have hmlen : 2 ≤ pfxS.length := by
                obtain ⟨p1, hp1, _, _, _⟩ := takeStores_spec w dst0 1 xs rest1 ms' rest' hbd' hrec
                have hlen1 := congrArg List.length hp1
                have hlenAll := congrArg List.length hsp
                simp at hlen1 hlenAll; omega
              rcases pfxS with _ | ⟨a, _ | ⟨b, bs⟩⟩
              · simp at hmlen
              · simp at hmlen
              · simp only [List.cons_append, List.cons.injEq] at hsp
                obtain ⟨rfl, rfl, -⟩ := hsp
                simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
                obtain ⟨⟨ρ₁, m1⟩, hmv, ⟨ρ₂, m2⟩, hst, _⟩ := hex
                simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hmv
                obtain ⟨v, _, hmvRet⟩ := hmv; cases hmvRet
                obtain ⟨d, hd1⟩ := exec_first_amode_store hm hst
                have hmD : m ∉ dst0.regs := hmdisj m (by simp)
                refine ⟨d, ?_⟩
                rw [← hd1]; apply evalAmode_congr; intro r hr
                exact (insert_ne (t := m) (fun he => hmD (he ▸ hr))).symm
      | _ =>
          simp only [takeStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
          obtain ⟨⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, hrec⟩ := htk
          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
          split at hg1 <;> try cases hg1
          split at hg2 <;> try cases hg2
          rw [hshift0] at hsh; cases hsh
          rename_i hwy hdstEq; obtain ⟨hwEq, hyEq⟩ := hwy; subst dst'; subst w'
          cases pfxS with
          | nil =>
              simp only [List.nil_append] at hsp
              obtain ⟨p1, hp1, _, _, _⟩ := takeStores_spec w dst0 1 xs rest0 ms rest hbd' hrec
              have := congrArg List.length hp1
              rw [← hsp] at this; simp at this; omega
          | cons a as =>
              simp only [List.cons_append, List.cons.injEq] at hsp
              obtain ⟨rfl, -⟩ := hsp
              simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
              obtain ⟨⟨r1, m1⟩, hst, _⟩ := hex
              exact exec_first_amode_store hm hst

private theorem findDeferredStores_spec (uses : NatMap Nat) (w : Width) (srcRegs cs ts : List VReg) :
    ∀ (fuel : Nat) (cur mid : List (Inst VReg)) (dst0 : Amode VReg) (ms : List VReg) (rest : List (Inst VReg)),
      findDeferredStores uses w srcRegs cs ts fuel cur = some (mid, dst0, ms, rest) →
      ∃ afterMid, cur = mid ++ afterMid ∧
        (∀ m ∈ mid, instReadOnly m = true ∧ (∀ u ∈ m.uses, u ∉ ts ++ ms) ∧
          (∀ u ∈ m.defs, u ∉ ts ++ ms ++ srcRegs ++ dst0.regs)) ∧
        takeStores w dst0 0 cs afterMid = some (ms, rest) ∧
        tempsOk uses (srcRegs ++ dst0.regs) (ts ++ ms) = true := by
  intro fuel
  induction fuel with
  | zero =>
      intro cur mid dst0 ms rest h
      unfold findDeferredStores at h
      dsimp only at h
      split at h
      · rename_i r hr
        cases h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨⟨ws, d0⟩, _, _, hg1, ⟨ms', rest'⟩, htk, _, hg2, hret⟩ := hr
        simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
        split at hg1 <;> try cases hg1
        split at hg2 <;> try cases hg2
        cases hret
        rename_i hws htok
        exact ⟨cur, rfl, by simp, hws.1 ▸ htk, htok⟩
      · cases h
  | succ fuel ih =>
      intro cur mid dst0 ms rest h
      unfold findDeferredStores at h
      dsimp only at h
      split at h
      · rename_i r hr
        cases h
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
        obtain ⟨⟨ws, d0⟩, _, _, hg1, ⟨ms', rest'⟩, htk, _, hg2, hret⟩ := hr
        simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
        split at hg1 <;> try cases hg1
        split at hg2 <;> try cases hg2
        cases hret
        rename_i hws htok
        exact ⟨cur, rfl, by simp, hws.1 ▸ htk, htok⟩
      · cases cur with
        | nil => cases h
        | cons m restCur =>
            dsimp only at h
            split at h <;> try cases h
            rename_i hcond1
            simp only [Bool.and_eq_true] at hcond1
            obtain ⟨⟨hroM, huseTs⟩, hdefTs⟩ := hcond1
            cases hrec : findDeferredStores uses w srcRegs cs ts fuel restCur with
            | none => rw [hrec] at h; cases h
            | some r =>
                rcases r with ⟨mid', dst0', ms', rest'⟩
                rw [hrec] at h; dsimp only at h
                split at h <;> try cases h
                rename_i hcond2
                simp only [Bool.and_eq_true] at hcond2
                obtain ⟨huseMs, hdefMs⟩ := hcond2
                obtain ⟨afterMid, hsp, hmid, htk, htok⟩ := ih restCur mid' dst0 ms rest hrec
                refine ⟨afterMid, by simp [hsp], ?_, htk, htok⟩
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · refine ⟨hroM, fun u hu => ?_, fun u hu => ?_⟩
                  · simp only [List.mem_append, not_or]
                    exact ⟨regsDisjoint_spec huseTs u hu, regsDisjoint_spec huseMs u hu⟩
                  · simp only [List.mem_append, not_or]
                    have h1 := regsDisjoint_spec hdefTs u hu
                    have h2 := regsDisjoint_spec hdefMs u hu
                    simp only [List.mem_append, not_or] at h1 h2
                    exact ⟨⟨⟨h1.1, h2.1⟩, h1.2⟩, h2.2⟩
                · exact hmid x hx

/-- Unified soundness for any Pass 1 producer + optional store-free `mid` + `move`-bridged
contiguous 16-byte stores: `prod ++ mid ++ pfxS` refines to `mid ++ [.vec16 ...]`. -/
private theorem deferred_window_sound {vop : Vec16Op} {dst0 : Amode VReg}
    {src1Opt src2Opt : Option (Amode VReg)}
    {D srcRegs ts ms : List VReg} {prod mid pfxS : List (Inst VReg)}
    {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hsub : ∀ x ∈ ts ++ ms, x ∈ D)
    (hroMid : ∀ m ∈ mid, instReadOnly m = true ∧ (∀ u ∈ m.uses, u ∉ ts ++ ms) ∧
      (∀ u ∈ m.defs, u ∉ ts ++ ms ++ srcRegs ++ dst0.regs))
    (hvUses : ∀ u ∈ (Inst.vec16 vop dst0 src1Opt src2Opt).uses, u ∈ srcRegs ++ dst0.regs)
    (hav : ∀ i ∈ mid ++ [.vec16 vop dst0 src1Opt src2Opt], ∀ u ∈ i.uses, u ∉ D)
    (heq : EnvEq D ρ σ)
    (hexAll : execSeq ρ mem ctx (prod ++ mid ++ pfxS) = some (ρ', mem'))
    (hprod : ∀ ρ₁ mem₁, execSeq ρ mem ctx prod = some (ρ₁, mem₁) →
      mem₁ = mem ∧ (∀ u, u ∉ ts → ρ₁[u]? = ρ[u]?))
    (hstores : ∀ ρ₁ ρ₂, execSeq ρ mem ctx prod = some (ρ₁, mem) →
      (∀ u ∈ ts ++ dst0.regs, ρ₂[u]? = ρ₁[u]?) →
      execSeq ρ₂ mem ctx pfxS = some (ρ', mem') →
      Inst.exec ρ mem ctx (.vec16 vop dst0 src1Opt src2Opt) = some (ρ, mem') ∧
      ∀ u, u ∉ ms → ρ'[u]? = ρ₂[u]?) :
    ∃ σ', execSeq σ mem ctx (mid ++ [.vec16 vop dst0 src1Opt src2Opt]) = some (σ', mem') ∧
      EnvEq D ρ' σ' := by
  obtain ⟨ρ₁, mem₁, hexProd, hexRest⟩ := execSeq_append_inv (by simpa [List.append_assoc] using hexAll)
  obtain ⟨hmem1, hframeProd⟩ := hprod ρ₁ mem₁ hexProd
  subst mem₁
  obtain ⟨ρ₂, mem₂, hexMid, hexS⟩ := execSeq_append_inv hexRest
  obtain ⟨hmem2, hframeMid⟩ := execSeq_readOnly (fun m hm => (hroMid m hm).1) hexMid
  subst mem₂
  have heq1 : EnvEq D ρ₁ σ := fun u hu => by
    have hu1 : u ∉ ts := fun ht => hu (hsub u (List.mem_append_left _ ht))
    rw [hframeProd u hu1]; exact heq u hu
  obtain ⟨σ₁, hexMid', heqMid⟩ := execSeq_congr heq1 (fun m hm => hav m (List.mem_append_left _ hm)) hexMid
  have hagreeMid : ∀ u ∈ ts ++ dst0.regs, ρ₂[u]? = ρ₁[u]? := fun u hu =>
    hframeMid u (fun m hm hdef => by
      have hnd := (hroMid m hm).2.2 u hdef
      simp only [List.mem_append, not_or] at hnd
      rcases List.mem_append.mp hu with ht | hd
      · exact hnd.1.1.1 ht
      · exact hnd.2 hd)
  obtain ⟨hvρ, hframeS⟩ := hstores ρ₁ ρ₂ hexProd hagreeMid hexS
  have heqV : ∀ u ∈ (Inst.vec16 vop dst0 src1Opt src2Opt).uses, ρ[u]? = σ₁[u]? := fun u hu => by
    have hsrcD := hvUses u hu
    have huNotDead : u ∉ D := hav _ (by simp) u hu
    have hnotDefMid : ∀ m ∈ mid, u ∉ m.defs := fun m hm hdef => by
      have hnd := (hroMid m hm).2.2 u hdef
      simp only [List.mem_append, not_or] at hnd
      rcases List.mem_append.mp hsrcD with hs | hd
      · exact hnd.1.2 hs
      · exact hnd.2 hd
    have h1 : ρ₂[u]? = ρ₁[u]? := hframeMid u hnotDefMid
    have h2 : ρ₁[u]? = ρ[u]? := hframeProd u (fun ht => huNotDead (hsub u (List.mem_append_left _ ht)))
    rw [← h2, ← h1]; exact heqMid u huNotDead
  have hvσ : Inst.exec σ₁ mem ctx (.vec16 vop dst0 src1Opt src2Opt) = some (σ₁, mem') := by
    simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hvρ ⊢
    obtain ⟨d, hd, os1, hs1, os2, hs2, m', hm', hret⟩ := hvρ; cases hret
    have hd' : evalAmode σ₁ ctx dst0 = some d := by
      rw [← hd]; apply evalAmode_congr; intro r hr; exact (heqV r (by simp [Inst.uses, hr])).symm
    have hs1' : src1Opt.mapM (evalAmode σ₁ ctx) = some os1 := by
      cases src1Opt with
      | none => exact hs1
      | some a =>
          simp only [Option.mapM_some] at hs1 ⊢
          cases hv : evalAmode ρ ctx a with
          | none => simp [hv] at hs1
          | some v =>
              simp [hv] at hs1; subst hs1
              have hv' : evalAmode σ₁ ctx a = some v := by
                rw [← hv]; apply evalAmode_congr; intro r hr; exact (heqV r (by simp [Inst.uses, hr])).symm
              simp [hv']
    have hs2' : src2Opt.mapM (evalAmode σ₁ ctx) = some os2 := by
      cases src2Opt with
      | none => exact hs2
      | some a =>
          simp only [Option.mapM_some] at hs2 ⊢
          cases hv : evalAmode ρ ctx a with
          | none => simp [hv] at hs2
          | some v =>
              simp [hv] at hs2; subst hs2
              have hv' : evalAmode σ₁ ctx a = some v := by
                rw [← hv]; apply evalAmode_congr; intro r hr; exact (heqV r (by simp [Inst.uses, hr])).symm
              simp [hv']
    exact ⟨d, hd', os1, hs1', os2, hs2', mem', hm', rfl⟩
  refine ⟨σ₁, ?_, fun u hu => ?_⟩
  · rw [execSeq_append hexMid', execSeq_singleton, hvσ]
  · have huMs : u ∉ ms := fun hm => hu (hsub u (List.mem_append_right _ hm))
    rw [hframeS u huMs]; exact heqMid u hu

/-- Helper: `ts` subset check for `takeBinMemLanes` / `takeBinRegLanes*` (`cs ⊆ ts`). -/
private theorem takeBinMemLanes_cs_sub (mn : X86.Mnemonic) (w : Width) (src1 src2 : Amode VReg) :
    ∀ k rem is cs ts rest, takeBinMemLanes mn w src1 src2 k rem is = some (cs, ts, rest) →
      ∀ c ∈ cs, c ∈ ts
  | _, 0, _, _, _, _, h => by cases h; simp
  | k, rem + 1, i1 :: i2 :: is, cs, ts, rest, h => by
      simp only [takeBinMemLanes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨cs', ts', rest'⟩, hrec, hret⟩ := h
      cases hret
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (takeBinMemLanes_cs_sub mn w src1 src2 _ _ _ _ _ _ hrec c hc))
  | _, _ + 1, [], _, _, _, h => by simp [takeBinMemLanes] at h
  | _, _ + 1, [_], _, _, _, h => by simp [takeBinMemLanes] at h

private theorem takeBinRegLanesWide_cs_sub (mn : X86.Mnemonic) (w : Width) (src1 src2 : Amode VReg) :
    ∀ k rem is cs ts rest, takeBinRegLanesWide mn w src1 src2 k rem is = some (cs, ts, rest) →
      ∀ c ∈ cs, c ∈ ts
  | _, 0, _, _, _, _, h => by cases h; simp
  | k, rem + 1, i1 :: i2 :: i3 :: is, cs, ts, rest, h => by
      simp only [takeBinRegLanesWide, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨cs', ts', rest'⟩, hrec, hret⟩ := h
      cases hret
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (takeBinRegLanesWide_cs_sub mn w src1 src2 _ _ _ _ _ _ hrec c hc)))
  | _, _ + 1, [], _, _, _, h => by simp [takeBinRegLanesWide] at h
  | _, _ + 1, [_], _, _, _, h => by simp [takeBinRegLanesWide] at h
  | _, _ + 1, [_, _], _, _, _, h => by simp [takeBinRegLanesWide] at h

private theorem takeBinRegLanesByte_cs_sub (mn : X86.Mnemonic) (src1 src2 : Amode VReg) :
    ∀ k rem is cs ts rest, takeBinRegLanesByte mn src1 src2 k rem is = some (cs, ts, rest) →
      ∀ c ∈ cs, c ∈ ts
  | _, 0, _, _, _, _, h => by cases h; simp
  | k, rem + 1, i1 :: i2 :: i3 :: i4 :: is, cs, ts, rest, h => by
      obtain ⟨_, _, _, _, _, _, _, _, rfl, rfl, _, _, _, _, _, _, hrec⟩ := takeBinRegLanesByte_step_inv h
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (takeBinRegLanesByte_cs_sub mn src1 src2 _ _ _ _ _ _ hrec c hc))))
  | _, _ + 1, [], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | _, _ + 1, [_], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | _, _ + 1, [_, _], _, _, _, h => by simp [takeBinRegLanesByte] at h
  | _, _ + 1, [_, _, _], _, _, _, h => by simp [takeBinRegLanesByte] at h

/-- Master soundness theorem for Pass 1 (`matchWindow?`): every matched window
`pfx` is non-empty and call-free, its replacement `tseg` is non-empty and
call-free, and executing `pfx` from `ρ` refines to executing `tseg` from `σ`
preserving `EnvEq dead` and producing identical memory. -/
theorem matchWindow_sound {uses : NatMap Nat} {is : List (Inst VReg)}
    {tseg : List (Inst VReg)} {dead : List VReg} {after : List (Inst VReg)}
    (h : matchWindow? uses is = some (tseg, dead, after)) :
    ∃ pfx, is = pfx ++ after ∧ pfx ≠ [] ∧ tseg ≠ [] ∧
      (∀ i ∈ pfx, i.isCall = false) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
      ∀ (D : List VReg), (∀ x ∈ dead, x ∈ D) →
      ∀ ρ σ mem ctx ρ' mem',
        EnvEq D ρ σ →
        (∀ i ∈ tseg, ∀ u ∈ i.uses, u ∉ D) →
        execSeq ρ mem ctx pfx = some (ρ', mem') →
        ∃ σ', execSeq σ mem ctx tseg = some (σ', mem') ∧ EnvEq D ρ' σ' := by
  unfold matchWindow? at h
  -- 1. tryZero16
  cases hz : tryZero16 is with
  | some r =>
      rw [hz] at h; cases h
      unfold tryZero16 at hz
      cases is with
      | nil => simp at hz
      | cons i0 rest0 =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hz
          obtain ⟨⟨w, dst0⟩, hm0, _, hg0, after', htk, hret⟩ := hz
          cases hret
          have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
          obtain ⟨pfx, hsplit, hlen, hnc, hspec⟩ := takeZeroStores_spec w dst0 0 (laneCount w) (i0 :: rest0) after hbd htk
          have hne : pfx ≠ [] := by intro he; rw [he] at hlen; cases w <;> simp [laneCount] at hlen
          refine ⟨pfx, hsplit, hne, by simp, hnc, by simp [Inst.isCall], ?_⟩
          intro D _ ρ σ mem ctx ρ' mem' heq hav hex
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
          have hds : evalAmode σ ctx dst0 = some d := by
            rw [← hd]; apply evalAmode_congr; intro r hr
            exact (heq r (hav (.vec16 .zero16 dst0 none none) (by simp) r (by simp [Inst.uses, hr]))).symm
          exact ⟨σ, by simp [execSeq, Inst.exec, hds, Vec16Op.eval, Memory.write128?, hwr16, hmemEq], heq⟩
  | none =>
      rw [hz] at h
      -- 2. tryZeroReg16
      cases hzr : tryZeroReg16 uses is with
      | some r =>
          rw [hzr] at h; cases h
          unfold tryZeroReg16 at hzr
          cases is with
          | nil => simp at hzr
          | cons i0 rest0 =>
              cases i0 with
              | zero z =>
                  cases rest0 with
                  | nil => simp at hzr
                  | cons st0 rest1 =>
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hzr
                      obtain ⟨⟨w, dst0, y⟩, hmst0, _, hg1, _, hg2, after', htk, hret⟩ := hzr
                      simp only [guard, pure, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
                        ne_eq, beq_iff_eq, List.contains_iff_mem] at hg1 hg2
                      split at hg1 <;> try cases hg1
                      split at hg2 <;> try cases hg2
                      rename_i hcond1 _
                      obtain ⟨⟨hyEq, _⟩, hzNotDst⟩ := hcond1
                      cases hret; subst y
                      have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
                      obtain ⟨pfxS, hspS, hlenS, hncS, hspecS⟩ :=
                        takeZeroRegStores_spec w dst0 z 0 (laneCount w) (st0 :: rest1) after hbd htk
                      have hneS : pfxS ≠ [] := by intro he; rw [he] at hlenS; cases w <;> simp [laneCount] at hlenS
                      refine ⟨.zero z :: pfxS, by simp [hspS], by simp, by simp,
                        fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; rfl; exact hncS j hj,
                        by simp [Inst.isCall], ?_⟩
                      intro D hsub ρ σ mem ctx ρ' mem' heq hav hex
                      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
                      obtain ⟨⟨ρ₁, mem₁⟩, hzExec, hexS⟩ := hex
                      rw [exec_zero] at hzExec; cases hzExec
                      have hhdS : ∃ ps, pfxS = st0 :: ps := by
                        cases pfxS with
                        | nil => exact absurd rfl hneS
                        | cons p0 ps =>
                            simp only [List.cons_append, List.cons.injEq] at hspS
                            obtain ⟨rfl, -⟩ := hspS; exact ⟨ps, rfl⟩
                      obtain ⟨_, hpS⟩ := hhdS
                      have hexS0 : ∃ r1 m1, Inst.exec (ρ.insert z 0) mem ctx st0 = some (r1, m1) := by
                        rw [hpS] at hexS
                        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexS
                        obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexS; exact ⟨r1, m1, h1⟩
                      obtain ⟨_, _, h0S⟩ := hexS0
                      obtain ⟨d, hd1⟩ := exec_first_amode_store hmst0 h0S
                      have hd : evalAmode ρ ctx dst0 = some d := by
                        rw [← hd1]; apply evalAmode_congr; intro r hr
                        exact (insert_ne (t := z) (fun he => hzNotDst (he ▸ hr))).symm
                      obtain ⟨rfl, hrm, hwm, hins, hout⟩ := hspecS (ρ.insert z 0) mem ctx ρ' mem' d hd1 (by simp) hexS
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
                      have hds : evalAmode σ ctx dst0 = some d := by
                        rw [← hd]; apply evalAmode_congr; intro r hr
                        exact (heq r (hav (.vec16 .zero16 dst0 none none) (by simp) r (by simp [Inst.uses, hr]))).symm
                      refine ⟨σ, by simp [execSeq, Inst.exec, hds, Vec16Op.eval, Memory.write128?, hwr16, hmemEq], ?_⟩
                      intro u hu
                      have huz : u ≠ z := fun he => hu (hsub u (by simp [he]))
                      rw [insert_ne (Ne.symm huz)]; exact heq u hu
              | _ => simp at hzr
      | none =>
          rw [hzr] at h
          -- 3. tryCopy16
          cases hc : tryCopy16 uses is with
          | some r =>
              rw [hc] at h; cases h
              unfold tryCopy16 at hc
              cases is with
              | nil => simp at hc
              | cons i0 rest0 =>
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
                  obtain ⟨⟨w, x0, src0⟩, hm0, ⟨ts, afterLoads⟩, hloads, ⟨mid, dst0, ms, rest'⟩, hdef, hret⟩ := hc
                  cases hret
                  obtain ⟨afterMid, hspMid, hroMid, hstores, htok⟩ :=
                    findDeferredStores_spec uses w src0.regs ts ts maxDeferredMid afterLoads mid dst0 ms rest' hdef
                  obtain ⟨hnodAll, hdisjAll⟩ := tempsOk_spec htok
                  have hnodTs : ts.Nodup := (List.nodup_append.mp hnodAll).1
                  have hnodMs : ms.Nodup := (List.nodup_append.mp hnodAll).2.1
                  have htsMsDisj : ∀ a ∈ ts, ∀ b ∈ ms, a ≠ b := (List.nodup_append.mp hnodAll).2.2
                  obtain ⟨pfxL, hspL, hlenL, htslen, hncL, hspecL⟩ :=
                    takeLoads_spec w src0 0 (laneCount w) (i0 :: rest0) ts afterLoads hloads
                  have hbdS : (0 + ts.length) * w.bytes ≤ 16 := by simp [htslen, laneCount_mul_bytes]
                  obtain ⟨pfxS, hspS, _, hncS, hspecS⟩ :=
                    takeStores_spec w dst0 0 ts afterMid ms rest' hbdS hstores
                  have hneL : pfxL ≠ [] := by intro he; rw [he] at hlenL; cases w <;> simp [laneCount] at hlenL
                  have hneTs : ts ≠ [] := by intro he; rw [he] at htslen; cases w <;> simp [laneCount] at htslen
                  have hroCalls : ∀ m ∈ mid, m.isCall = false := fun m hm => (instReadOnly_sound (hroMid m hm).1).1
                  refine ⟨pfxL ++ mid ++ pfxS, by rw [hspL, hspMid, hspS]; simp [List.append_assoc],
                    by simp [hneL], by simp,
                    fun j hj => by
                      simp only [List.mem_append] at hj
                      rcases hj with (hj | hj) | hj
                      · exact hncL j hj
                      · exact hroCalls j hj
                      · exact hncS j hj,
                    fun j hj => by
                      rcases List.mem_append.mp hj with hj | hj
                      · exact hroCalls j hj
                      · simp at hj; subst hj; rfl, ?_⟩
                  intro D hsub ρ σ mem ctx ρ' mem' heq hav hexAll
                  have hhdL : ∃ ps, pfxL = i0 :: ps := by
                    cases pfxL with
                    | nil => exact absurd rfl hneL
                    | cons p0 ps =>
                        simp only [List.cons_append, List.cons.injEq] at hspL
                        obtain ⟨rfl, -⟩ := hspL; exact ⟨ps, rfl⟩
                  obtain ⟨_, hpL⟩ := hhdL
                  have htsDisjSrc : ∀ t ∈ ts, t ∉ src0.regs := fun t ht hm =>
                    hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ hm)
                  apply deferred_window_sound hsub hroMid (by intro u hu; simp only [Inst.uses, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, List.append_nil, List.mem_append] at hu ⊢; rcases hu with hu | hu; exact .inr hu; exact .inl hu)
                    hav heq hexAll
                  · intro ρ₁ mem₁ hexL
                    have hexL0 : ∃ r1 m1, Inst.exec ρ mem ctx i0 = some (r1, m1) := by
                      rw [hpL] at hexL; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexL
                      obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexL; exact ⟨r1, m1, h1⟩
                    obtain ⟨_, _, h0L⟩ := hexL0
                    obtain ⟨s, hs⟩ := exec_first_amode_load hm0 h0L
                    obtain ⟨hmem1, _, hframeL, _⟩ := hspecL ρ mem ctx ρ₁ mem₁ s hs hnodTs htsDisjSrc hexL
                    exact ⟨hmem1, hframeL⟩
                  · intro ρ₁ ρ₂ hexL hagreeMid hexS
                    have hexL0 : ∃ r1 m1, Inst.exec ρ mem ctx i0 = some (r1, m1) := by
                      rw [hpL] at hexL; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexL
                      obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexL; exact ⟨r1, m1, h1⟩
                    obtain ⟨_, _, h0L⟩ := hexL0
                    obtain ⟨s, hs⟩ := exec_first_amode_load hm0 h0L
                    obtain ⟨_, hre, hframeL, hvalsL⟩ := hspecL ρ mem ctx ρ₁ mem s hs hnodTs htsDisjSrc hexL
                    cases htsCons : ts with
                    | nil => exact absurd htsCons hneTs
                    | cons t0 tsRest =>
                        rw [htsCons] at hstores hbdS
                        obtain ⟨d, hd2⟩ := takeStores_first_amode hbdS hstores hspS
                          (fun m hm hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD)) hexS
                        have hd : evalAmode ρ ctx dst0 = some d := by
                          rw [← hd2]; apply evalAmode_congr; intro r hr
                          rw [hagreeMid r (List.mem_append_right _ hr)]
                          exact (hframeL r (fun hm => hdisjAll r (List.mem_append_left _ hm) (List.mem_append_right _ hr))).symm
                        rw [← htsCons] at hstores hbdS
                        have hvals2 : ∀ i (hi : i < ts.length), ρ₂[ts[i]]? = some (w.truncate (mem.read w (s + UInt64.ofNat ((0 + i) * w.bytes)))) := by
                          intro i hi
                          rw [hagreeMid ts[i] (List.mem_append_left _ (List.getElem_mem hi))]
                          exact hvalsL i hi
                        obtain ⟨hframeS, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₂ mem ctx ρ' mem' d
                          (fun i => w.truncate (mem.read w (s + UInt64.ofNat (i * w.bytes)))) hd2 hnodMs
                          (fun m hm => ⟨fun hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD),
                            fun hmT => (htsMsDisj m hmT m hm) rfl⟩)
                          hvals2 hexS
                        have hrd16 : Memory.rangeAllowed mem.readable s 16 = true :=
                          rangeAllowed_iff.mpr fun off hoff => hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)
                        have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                          rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [htslen, laneCount_mul_bytes] using hoff)
                        have hmemEq : mem' = mem.write128 d (mem.read128 s) := by
                          apply mem_eq_write128 (w := w) hrm hwm
                          · intro i hi j hj
                            have hlt16 : i * w.bytes + j < 16 := by
                              have hmul := laneCount_mul_bytes w
                              have : (i + 1) * w.bytes ≤ laneCount w * w.bytes := Nat.mul_le_mul_right _ (by omega)
                              rw [Nat.add_mul, Nat.one_mul] at this; omega
                            have h1 := hinsS i (by omega) j hj
                            simp only [Nat.zero_add] at h1
                            rw [h1, byte64_truncate _ hj, read128_vecByte mem s hlt16, Memory.read,
                              readLittle_byte64 mem _ w.bytes (width_bytes_le8 w) hj, UInt64.add_assoc, ← UInt64.ofNat_add]
                          · intro x hx
                            exact houtS x (fun off _ hoff => hx off (by simpa [htslen, laneCount_mul_bytes] using hoff))
                        exact ⟨by simp [Inst.exec, hd, hs, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd16, hwr16, hmemEq], hframeS⟩
          | none =>
              rw [hc] at h
              -- 4. tryBinMem16
              cases hm : tryBinMem16 uses is with
              | some r =>
                  rw [hm] at h; cases h
                  unfold tryBinMem16 at hm
                  cases is with
                  | nil => simp at hm
                  | cons i0 rest0 =>
                      cases rest0 with
                      | nil => simp at hm
                      | cons i1 rest1 =>
                          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
                          obtain ⟨⟨w, x0, src1⟩, hm0, _, hgW, ⟨mn, w2, c0, a0, src2⟩, hm1, _, hgW2,
                            vop, hvop, ⟨cs, ts, afterCalc⟩, hcalc, ⟨mid, dst0, ms, rest'⟩, hdef, hret⟩ := hm
                          simp only [guard, pure, Bool.or_eq_true, beq_iff_eq] at hgW hgW2
                          split at hgW <;> try cases hgW
                          split at hgW2 <;> try cases hgW2
                          rename_i hw6432 hwEq; subst w2; cases hret
                          obtain ⟨afterMid, hspMid, hroMid, hstores, htok⟩ :=
                            findDeferredStores_spec uses w (src1.regs ++ src2.regs) cs ts maxDeferredMid afterCalc mid dst0 ms rest' hdef
                          obtain ⟨hnodAll, hdisjAll⟩ := tempsOk_spec htok
                          have hnodTs : ts.Nodup := (List.nodup_append.mp hnodAll).1
                          have hnodMs : ms.Nodup := (List.nodup_append.mp hnodAll).2.1
                          have htsMsDisj : ∀ a ∈ ts, ∀ b ∈ ms, a ≠ b := (List.nodup_append.mp hnodAll).2.2
                          have hcsSub : ∀ c ∈ cs, c ∈ ts := takeBinMemLanes_cs_sub mn w src1 src2 _ _ _ _ _ _ hcalc
                          obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                            takeBinMemLanes_ok mn w src1 src2 0 (laneCount w) (i0 :: i1 :: rest1) cs ts afterCalc hcalc
                          have hbdS : (0 + cs.length) * w.bytes ≤ 16 := by simp [hcslen, laneCount_mul_bytes]
                          obtain ⟨pfxS, hspS, _, hncS, hspecS⟩ :=
                            takeStores_spec w dst0 0 cs afterMid ms rest' hbdS hstores
                          have hlenGe2 : 2 ≤ pfxC.length := by rw [hlenC]; rcases hw6432 with rfl | rfl <;> decide
                          have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe2; simp at hlenGe2
                          have hneCs : cs ≠ [] := by intro he; rw [he] at hcslen; cases w <;> simp [laneCount] at hcslen
                          have hroCalls : ∀ m ∈ mid, m.isCall = false := fun m hm => (instReadOnly_sound (hroMid m hm).1).1
                          refine ⟨pfxC ++ mid ++ pfxS, by rw [hspC, hspMid, hspS]; simp [List.append_assoc],
                            by simp [hneC], by simp,
                            fun j hj => by
                              simp only [List.mem_append] at hj
                              rcases hj with (hj | hj) | hj
                              · exact hncC j hj
                              · exact hroCalls j hj
                              · exact hncS j hj,
                            fun j hj => by
                              rcases List.mem_append.mp hj with hj | hj
                              · exact hroCalls j hj
                              · simp at hj; subst hj; rfl, ?_⟩
                          intro D hsub ρ σ mem ctx ρ' mem' heq hav hexAll
                          have hhd2 : ∃ ps, pfxC = i0 :: i1 :: ps := by
                            rcases pfxC with _ | ⟨p0, _ | ⟨p1, ps⟩⟩
                            · simp at hlenGe2
                            · simp at hlenGe2
                            · simp only [List.cons_append, List.cons.injEq] at hspC
                              obtain ⟨rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                          obtain ⟨_, hpC⟩ := hhd2
                          have hx0InTs : x0 ∈ ts := by
                            rcases hw6432 with rfl | rfl <;>
                              · unfold takeBinMemLanes at hcalc
                                simp only [laneCount, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcalc
                                obtain ⟨⟨_, a_, _⟩, hm0', _, _, _, _, _, _, ⟨_, _, c_, _, _⟩, _, _, _, _, _, _, _, ⟨_, ts', _⟩, _, hret'⟩ := hcalc
                                rw [hm0] at hm0'; cases hm0'; cases hret'; simp
                          have htsDisjSrcs : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs := fun t ht =>
                            ⟨fun h1 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_left _ h1)),
                             fun h2 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_right _ h2))⟩
                          apply deferred_window_sound hsub hroMid
                            (by intro u hu; simp only [Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu ⊢; rcases hu with (h1 | h2) | h3; exact .inr h1; exact .inl (.inl h2); exact .inl (.inr h3))
                            hav heq hexAll
                          · intro ρ₁ mem₁ hexC
                            have hexC01 : ∃ r1 m1 r2 m2, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧ Inst.exec r1 m1 ctx i1 = some (r2, m2) := by
                              rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                              obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, _⟩ := hexC; exact ⟨r1, m1, r2, m2, h1, h2⟩
                            obtain ⟨_, _, _, _, h0C, h1C⟩ := hexC01
                            obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                            obtain ⟨op, s2, _, _, hop, _, hev2, _, _, _⟩ := exec_aluRM_inv hm1 h1C
                            have hs2 : evalAmode ρ ctx src2 = some s2 := by
                              rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                              exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                            obtain ⟨hmem1, _, hframeC, _⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                            exact ⟨hmem1, hframeC⟩
                          · intro ρ₁ ρ₂ hexC hagreeMid hexS
                            have hexC01 : ∃ r1 m1 r2 m2, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧ Inst.exec r1 m1 ctx i1 = some (r2, m2) := by
                              rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                              obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, _⟩ := hexC; exact ⟨r1, m1, r2, m2, h1, h2⟩
                            obtain ⟨_, _, _, _, h0C, h1C⟩ := hexC01
                            obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                            obtain ⟨op, s2, _, _, hop, _, hev2, _, _, _⟩ := exec_aluRM_inv hm1 h1C
                            have hs2 : evalAmode ρ ctx src2 = some s2 := by
                              rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                              exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                            obtain ⟨_, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                            cases hcsCons : cs with
                            | nil => exact absurd hcsCons hneCs
                            | cons c0 csRest =>
                                rw [hcsCons] at hstores hbdS
                                obtain ⟨d, hd2⟩ := takeStores_first_amode hbdS hstores hspS
                                  (fun m hm hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD)) hexS
                                have hd : evalAmode ρ ctx dst0 = some d := by
                                  rw [← hd2]; apply evalAmode_congr; intro r hr
                                  rw [hagreeMid r (List.mem_append_right _ hr)]
                                  exact (hframeC r (fun hm => hdisjAll r (List.mem_append_left _ hm) (List.mem_append_right _ hr))).symm
                                rw [← hcsCons] at hstores hbdS
                                have hvals2 : ∀ i (hi : i < cs.length), ρ₂[cs[i]]? = some (w.truncate (op.eval
                                    (w.truncate (mem.read w (s1 + UInt64.ofNat ((0 + i) * w.bytes))))
                                    (mem.read w (s2 + UInt64.ofNat ((0 + i) * w.bytes))))) := by
                                  intro i hi
                                  rw [hagreeMid cs[i] (List.mem_append_left _ (hcsSub _ (List.getElem_mem hi)))]
                                  exact hvalsC i hi
                                obtain ⟨hframeS, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₂ mem ctx ρ' mem' d
                                  (fun i => w.truncate (op.eval
                                    (w.truncate (mem.read w (s1 + UInt64.ofNat (i * w.bytes))))
                                    (mem.read w (s2 + UInt64.ofNat (i * w.bytes))))) hd2 hnodMs
                                  (fun m hm => ⟨fun hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD),
                                    fun hmC => (htsMsDisj m (hcsSub m hmC) m hm) rfl⟩)
                                  hvals2 hexS
                                have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                                have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2
                                have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [hcslen, laneCount_mul_bytes] using hoff)
                                have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                                  apply mem_eq_write128 (w := w) hrm hwm
                                  · intro i hi j hj
                                    have h1 := hinsS i (by omega) j hj; simp only [Nat.zero_add] at h1
                                    rw [h1]; exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                                  · intro x hx
                                    exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, laneCount_mul_bytes] using hoff))
                                have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                                  cases w <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                                refine ⟨?_, hframeS⟩
                                have hs1Ev : evalAmode ρ ctx src1 = some s1 := by rwa [evalAmode_eq_evalV]
                                rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                                  simp [Inst.exec, hd, hs1Ev, hs2, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
              | none =>
                  rw [hm] at h
                  -- 5. tryBinReg16
                  unfold tryBinReg16 at h
                  cases is with
                  | nil => simp at h
                  | cons i0 rest0 =>
                      cases rest0 with
                      | nil => simp at h
                      | cons i1 rest1 =>
                          cases rest1 with
                          | nil => simp at h
                          | cons i2 rest2 =>
                              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
                              obtain ⟨⟨w, x0, src1⟩, hm0, ⟨w2, y0, src2⟩, hm1, _, hgW2,
                                ⟨mn, w3, c0, a0, b0⟩, hm2, vop, hvop, hif⟩ := h
                              simp only [guard, pure, beq_iff_eq] at hgW2
                              split at hgW2 <;> try cases hgW2
                              subst w2
                              have hwCases : w = .w8 ∨ w = .w64 ∨ w = .w32 := by
                                unfold matchLoad? at hm0; split at hm0 <;> try cases hm0
                                · exact .inr (.inl rfl)
                                · exact .inr (.inr rfl)
                                · exact .inl rfl
                              rcases hwCases with rfl | hw6432
                              · -- Byte case (`.w8` × 16)
                                simp only [beq_self_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hif
                                obtain ⟨⟨cs, ts, afterCalc⟩, hcalc, ⟨mid, dst0, ms, rest'⟩, hdef, hret⟩ := hif
                                cases hret
                                obtain ⟨afterMid, hspMid, hroMid, hstores, htok⟩ :=
                                  findDeferredStores_spec uses .w8 (src1.regs ++ src2.regs) cs ts maxDeferredMid afterCalc mid dst0 ms rest' hdef
                                obtain ⟨hnodAll, hdisjAll⟩ := tempsOk_spec htok
                                have hnodTs : ts.Nodup := (List.nodup_append.mp hnodAll).1
                                have hnodMs : ms.Nodup := (List.nodup_append.mp hnodAll).2.1
                                have htsMsDisj : ∀ a ∈ ts, ∀ b ∈ ms, a ≠ b := (List.nodup_append.mp hnodAll).2.2
                                have hcsSub : ∀ c ∈ cs, c ∈ ts := takeBinRegLanesByte_cs_sub mn src1 src2 _ _ _ _ _ _ hcalc
                                obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                                  takeBinRegLanesByte_ok mn src1 src2 0 16 (i0 :: i1 :: i2 :: rest2) cs ts afterCalc hcalc
                                have hbdS : (0 + cs.length) * Width.w8.bytes ≤ 16 := by simp [hcslen, Width.bytes]
                                obtain ⟨pfxS, hspS, _, hncS, hspecS⟩ :=
                                  takeStores_spec .w8 dst0 0 cs afterMid ms rest' hbdS hstores
                                have hlenGe3 : 3 ≤ pfxC.length := by rw [hlenC]; decide
                                have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe3; simp at hlenGe3
                                have hneCs : cs ≠ [] := by intro he; rw [he] at hcslen; simp at hcslen
                                have hroCalls : ∀ m ∈ mid, m.isCall = false := fun m hm => (instReadOnly_sound (hroMid m hm).1).1
                                refine ⟨pfxC ++ mid ++ pfxS, by rw [hspC, hspMid, hspS]; simp [List.append_assoc],
                                  by simp [hneC], by simp,
                                  fun j hj => by
                                    simp only [List.mem_append] at hj
                                    rcases hj with (hj | hj) | hj
                                    · exact hncC j hj
                                    · exact hroCalls j hj
                                    · exact hncS j hj,
                                  fun j hj => by
                                    rcases List.mem_append.mp hj with hj | hj
                                    · exact hroCalls j hj
                                    · simp at hj; subst hj; rfl, ?_⟩
                                intro D hsub ρ σ mem ctx ρ' mem' heq hav hexAll
                                have hhd3 : ∃ ps, pfxC = i0 :: i1 :: i2 :: ps := by
                                  rcases pfxC with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, ps⟩⟩⟩
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp only [List.cons_append, List.cons.injEq] at hspC
                                    obtain ⟨rfl, rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                                obtain ⟨_, hpC⟩ := hhd3
                                have hx0InTs : x0 ∈ ts := by
                                  have hlen4 : 4 ≤ pfxC.length := by rw [hlenC]; decide
                                  rcases rest2 with _ | ⟨i3, rest3⟩
                                  · rcases pfxC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hlen4
                                    simp at hspC
                                  · obtain ⟨a_, _, _, _, _, _, _, _, _, rfl, hm0', _, _, _, _, _, _⟩ := takeBinRegLanesByte_step_inv hcalc
                                    rw [hm0] at hm0'; cases hm0'; simp
                                have htsDisjSrcs : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs := fun t ht =>
                                  ⟨fun h1 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_left _ h1)),
                                   fun h2 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_right _ h2))⟩
                                apply deferred_window_sound hsub hroMid
                                  (by intro u hu; simp only [Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu ⊢; rcases hu with (h1 | h2) | h3; exact .inr h1; exact .inl (.inl h2); exact .inl (.inr h3))
                                  hav heq hexAll
                                · intro ρ₁ mem₁ hexC
                                  have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                      Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                    rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                    obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                    exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                  obtain ⟨_, _, _, _, _, _, h0C, h1C, h2C⟩ := hexC012
                                  obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                  obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                  obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                  have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                    rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                    exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                                  obtain ⟨hmem1, _, hframeC, _⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                                  exact ⟨hmem1, hframeC⟩
                                · intro ρ₁ ρ₂ hexC hagreeMid hexS
                                  have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                      Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                    rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                    obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                    exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                  obtain ⟨_, _, _, _, _, _, h0C, h1C, h2C⟩ := hexC012
                                  obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                  obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                  obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                  have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                    rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                    exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                                  obtain ⟨_, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                                  cases hcsCons : cs with
                                  | nil => exact absurd hcsCons hneCs
                                  | cons c0 csRest =>
                                      rw [hcsCons] at hstores hbdS
                                      obtain ⟨d, hd2⟩ := takeStores_first_amode hbdS hstores hspS
                                        (fun m hm hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD)) hexS
                                      have hd : evalAmode ρ ctx dst0 = some d := by
                                        rw [← hd2]; apply evalAmode_congr; intro r hr
                                        rw [hagreeMid r (List.mem_append_right _ hr)]
                                        exact (hframeC r (fun hm => hdisjAll r (List.mem_append_left _ hm) (List.mem_append_right _ hr))).symm
                                      rw [← hcsCons] at hstores hbdS
                                      have hvals2 : ∀ i (hi : i < cs.length), ρ₂[cs[i]]? = some (Width.w8.truncate (Width.w32.truncate (op.eval
                                          (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat (0 + i))))
                                          (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat (0 + i))))))) := by
                                        intro i hi
                                        rw [hagreeMid cs[i] (List.mem_append_left _ (hcsSub _ (List.getElem_mem hi)))]
                                        exact hvalsC i hi
                                      obtain ⟨hframeS, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₂ mem ctx ρ' mem' d
                                        (fun i => Width.w8.truncate (Width.w32.truncate (op.eval
                                          (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat i)))
                                          (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat i)))))) hd2 hnodMs
                                        (fun m hm => ⟨fun hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD),
                                          fun hmC => (htsMsDisj m (hcsSub m hmC) m hm) rfl⟩)
                                        hvals2 hexS
                                      have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by omega)).1
                                      have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by omega)).2
                                      have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [hcslen, Width.bytes] using hoff)
                                      have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                                        apply mem_eq_write128 (w := .w8) hrm hwm
                                        · intro i hi j hj
                                          have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
                                          subst hj0
                                          have h1 := hinsS i (by simp [laneCount] at hi; omega) 0 (by decide)
                                          simp only [Nat.zero_add, Width.bytes, Nat.mul_one, Nat.add_zero] at h1 ⊢
                                          rw [h1]; exact laneBin_byte_eq_byte hop hvop mem s1 s2 (by simp [laneCount] at hi; exact hi)
                                        · intro x hx
                                          exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, Width.bytes] using hoff))
                                      have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                                        cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                                      refine ⟨?_, hframeS⟩
                                      have hs1Ev : evalAmode ρ ctx src1 = some s1 := by rwa [evalAmode_eq_evalV]
                                      rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                                        simp [Inst.exec, hd, hs1Ev, hs2, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
                              · -- Wide case (`.w64` × 2 or `.w32` × 4)
                                have hne8 : (w == .w8) = false := by rcases hw6432 with rfl | rfl <;> rfl
                                simp only [hne8, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hif
                                obtain ⟨⟨cs, ts, afterCalc⟩, hcalc, ⟨mid, dst0, ms, rest'⟩, hdef, hret⟩ := hif
                                cases hret
                                obtain ⟨afterMid, hspMid, hroMid, hstores, htok⟩ :=
                                  findDeferredStores_spec uses w (src1.regs ++ src2.regs) cs ts maxDeferredMid afterCalc mid dst0 ms rest' hdef
                                obtain ⟨hnodAll, hdisjAll⟩ := tempsOk_spec htok
                                have hnodTs : ts.Nodup := (List.nodup_append.mp hnodAll).1
                                have hnodMs : ms.Nodup := (List.nodup_append.mp hnodAll).2.1
                                have htsMsDisj : ∀ a ∈ ts, ∀ b ∈ ms, a ≠ b := (List.nodup_append.mp hnodAll).2.2
                                have hcsSub : ∀ c ∈ cs, c ∈ ts := takeBinRegLanesWide_cs_sub mn w src1 src2 _ _ _ _ _ _ hcalc
                                obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                                  takeBinRegLanesWide_ok mn w src1 src2 0 (laneCount w) (i0 :: i1 :: i2 :: rest2) cs ts afterCalc hcalc
                                have hbdS : (0 + cs.length) * w.bytes ≤ 16 := by simp [hcslen, laneCount_mul_bytes]
                                obtain ⟨pfxS, hspS, _, hncS, hspecS⟩ :=
                                  takeStores_spec w dst0 0 cs afterMid ms rest' hbdS hstores
                                have hlenGe3 : 3 ≤ pfxC.length := by rw [hlenC]; rcases hw6432 with rfl | rfl <;> decide
                                have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe3; simp at hlenGe3
                                have hneCs : cs ≠ [] := by intro he; rw [he] at hcslen; cases w <;> simp [laneCount] at hcslen
                                have hroCalls : ∀ m ∈ mid, m.isCall = false := fun m hm => (instReadOnly_sound (hroMid m hm).1).1
                                refine ⟨pfxC ++ mid ++ pfxS, by rw [hspC, hspMid, hspS]; simp [List.append_assoc],
                                  by simp [hneC], by simp,
                                  fun j hj => by
                                    simp only [List.mem_append] at hj
                                    rcases hj with (hj | hj) | hj
                                    · exact hncC j hj
                                    · exact hroCalls j hj
                                    · exact hncS j hj,
                                  fun j hj => by
                                    rcases List.mem_append.mp hj with hj | hj
                                    · exact hroCalls j hj
                                    · simp at hj; subst hj; rfl, ?_⟩
                                intro D hsub ρ σ mem ctx ρ' mem' heq hav hexAll
                                have hhd3 : ∃ ps, pfxC = i0 :: i1 :: i2 :: ps := by
                                  rcases pfxC with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, ps⟩⟩⟩
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp only [List.cons_append, List.cons.injEq] at hspC
                                    obtain ⟨rfl, rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                                obtain ⟨_, hpC⟩ := hhd3
                                have hx0InTs : x0 ∈ ts := by
                                  rcases hw6432 with rfl | rfl <;>
                                    · unfold takeBinRegLanesWide at hcalc
                                      simp only [laneCount, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcalc
                                      obtain ⟨⟨_, a_, _⟩, hm0', _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _,
                                        ⟨_, _, _, _, _⟩, _, _, _, ⟨_, _, _⟩, _, hret'⟩ := hcalc
                                      rw [hm0] at hm0'; cases hm0'; cases hret'; simp
                                have htsDisjSrcs : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs := fun t ht =>
                                  ⟨fun h1 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_left _ h1)),
                                   fun h2 => hdisjAll t (List.mem_append_left _ ht) (List.mem_append_left _ (List.mem_append_right _ h2))⟩
                                apply deferred_window_sound hsub hroMid
                                  (by intro u hu; simp only [Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu ⊢; rcases hu with (h1 | h2) | h3; exact .inr h1; exact .inl (.inl h2); exact .inl (.inr h3))
                                  hav heq hexAll
                                · intro ρ₁ mem₁ hexC
                                  have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                      Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                    rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                    obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                    exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                  obtain ⟨_, _, _, _, _, _, h0C, h1C, h2C⟩ := hexC012
                                  obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                  obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                  obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                  have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                    rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                    exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                                  obtain ⟨hmem1, _, hframeC, _⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                                  exact ⟨hmem1, hframeC⟩
                                · intro ρ₁ ρ₂ hexC hagreeMid hexS
                                  have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                      Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                    rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                    obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                    exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                  obtain ⟨_, _, _, _, _, _, h0C, h1C, h2C⟩ := hexC012
                                  obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                  obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                  obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                  have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                    rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                    exact (insert_ne (t := x0) (fun he => (htsDisjSrcs x0 hx0InTs).2 (he ▸ hr))).symm
                                  obtain ⟨_, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem s1 s2 op hop hev1 hs2 hnodTs htsDisjSrcs hexC
                                  cases hcsCons : cs with
                                  | nil => exact absurd hcsCons hneCs
                                  | cons c0 csRest =>
                                      rw [hcsCons] at hstores hbdS
                                      obtain ⟨d, hd2⟩ := takeStores_first_amode hbdS hstores hspS
                                        (fun m hm hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD)) hexS
                                      have hd : evalAmode ρ ctx dst0 = some d := by
                                        rw [← hd2]; apply evalAmode_congr; intro r hr
                                        rw [hagreeMid r (List.mem_append_right _ hr)]
                                        exact (hframeC r (fun hm => hdisjAll r (List.mem_append_left _ hm) (List.mem_append_right _ hr))).symm
                                      rw [← hcsCons] at hstores hbdS
                                      have hvals2 : ∀ i (hi : i < cs.length), ρ₂[cs[i]]? = some (w.truncate (op.eval
                                          (w.truncate (mem.read w (s1 + UInt64.ofNat ((0 + i) * w.bytes))))
                                          (w.truncate (mem.read w (s2 + UInt64.ofNat ((0 + i) * w.bytes)))))) := by
                                        intro i hi
                                        rw [hagreeMid cs[i] (List.mem_append_left _ (hcsSub _ (List.getElem_mem hi)))]
                                        exact hvalsC i hi
                                      obtain ⟨hframeS, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₂ mem ctx ρ' mem' d
                                        (fun i => w.truncate (op.eval
                                          (w.truncate (mem.read w (s1 + UInt64.ofNat (i * w.bytes))))
                                          (w.truncate (mem.read w (s2 + UInt64.ofNat (i * w.bytes)))))) hd2 hnodMs
                                        (fun m hm => ⟨fun hmD => hdisjAll m (List.mem_append_right _ hm) (List.mem_append_right _ hmD),
                                          fun hmC => (htsMsDisj m (hcsSub m hmC) m hm) rfl⟩)
                                        hvals2 hexS
                                      have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                                      have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2
                                      have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                                        rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [hcslen, laneCount_mul_bytes] using hoff)
                                      have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                                        apply mem_eq_write128 (w := w) hrm hwm
                                        · intro i hi j hj
                                          have h1 := hinsS i (by omega) j hj; simp only [Nat.zero_add] at h1
                                          rw [h1]
                                          have hreadTrunc : w.truncate (mem.read w (s2 + UInt64.ofNat (i * w.bytes))) =
                                              mem.read w (s2 + UInt64.ofNat (i * w.bytes)) := by
                                            rcases hw6432 with rfl | rfl
                                            · apply u64_eq
                                              simp only [Width.truncate, Width.mask, UInt64.toNat_and]
                                              change (mem.read .w64 _).toNat &&& (2 ^ 64 - 1) = (mem.read .w64 _).toNat
                                              rw [Nat.and_two_pow_sub_one_eq_mod]
                                              exact Nat.mod_eq_of_lt (mem.read .w64 _).toBitVec.isLt
                                            · apply u64_eq
                                              simp only [Width.truncate, Width.mask, UInt64.toNat_and]
                                              change (mem.read .w32 _).toNat &&& (2 ^ 32 - 1) = (mem.read .w32 _).toNat
                                              rw [Nat.and_two_pow_sub_one_eq_mod]
                                              exact Nat.mod_eq_of_lt (readLittle_lt mem _ 4 (by omega))
                                          rw [hreadTrunc]
                                          exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                                        · intro x hx
                                          exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, laneCount_mul_bytes] using hoff))
                                      have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                                        cases w <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                                      refine ⟨?_, hframeS⟩
                                      have hs1Ev : evalAmode ρ ctx src1 = some s1 := by rwa [evalAmode_eq_evalV]
                                      rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                                        simp [Inst.exec, hd, hs1Ev, hs2, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]

/-! ## Section 5: Pass 1 segment decomposition, lock-step diagram, and `optProgramLinear_sim` -/

/-- A segment pair `(seg, tseg)` in Pass 1: either a single unchanged
instruction, or a non-empty call-free window refined by a non-empty call-free
target sequence preserving `EnvEq D`. -/
def SegRel (D : List VReg) (seg tseg : List (Inst VReg)) : Prop :=
  (seg = tseg ∧ tseg.length = 1) ∨
  (seg ≠ [] ∧ tseg ≠ [] ∧ (∀ i ∈ seg, i.isCall = false) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
    ∀ ρ σ mem ctx ρ' mem',
      EnvEq D ρ σ →
      (∀ i ∈ tseg, ∀ u ∈ i.uses, u ∉ D) →
      execSeq ρ mem ctx seg = some (ρ', mem') →
      ∃ σ', execSeq σ mem ctx tseg = some (σ', mem') ∧ EnvEq D ρ' σ')

private theorem flatten_map_singleton {α : Type} :
    ∀ (xs : List α), (xs.map (fun x => [x])).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem optBodyFuel_spec (uses : NatMap Nat) :
    ∀ (fuel : Nat) (is out : List (Inst VReg)) (dead : List VReg),
      optBodyFuel uses fuel is = (out, dead) →
      ∀ (D : List VReg), (∀ x ∈ dead, x ∈ D) →
        ∃ segs : List (List (Inst VReg) × List (Inst VReg)),
          is = (segs.map Prod.fst).flatten ∧
          out = (segs.map Prod.snd).flatten ∧
          ∀ i (hi : i < segs.length), SegRel D segs[i].1 segs[i].2
  | 0, is, out, dead, hopt, D, _ => by
      simp only [optBodyFuel, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      refine ⟨is.map (fun x => ([x], [x])), ?_, ?_, fun i hi => .inl ⟨by simp, by simp⟩⟩
      · simp [List.map_map, Function.comp_def, flatten_map_singleton]
      · simp [List.map_map, Function.comp_def, flatten_map_singleton]
  | fuel + 1, [], out, dead, hopt, D, _ => by
      simp only [optBodyFuel, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      exact ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | fuel + 1, i :: rest, out, dead, hopt, D, hsub => by
      simp only [optBodyFuel] at hopt
      cases hm : matchWindow? uses (i :: rest) with
      | none =>
          rw [hm] at hopt; dsimp only at hopt
          rcases hrec : optBodyFuel uses fuel rest with ⟨out', dead'⟩
          rw [hrec] at hopt; cases hopt
          obtain ⟨segs, hsrc, htgt, hseg⟩ := optBodyFuel_spec uses fuel rest out' dead' hrec D hsub
          refine ⟨([i], [i]) :: segs, by simp [hsrc], by simp [htgt], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact .inl ⟨rfl, rfl⟩
          | succ idx => exact hseg idx (by simp at hidx; omega)
      | some r =>
          rcases r with ⟨tseg, dead0, after⟩
          rw [hm] at hopt; dsimp only at hopt
          rcases hrec : optBodyFuel uses fuel after with ⟨out', dead'⟩
          rw [hrec] at hopt; cases hopt
          obtain ⟨pfx, hsp, hne1, hne2, hnc1, hnc2, hsem⟩ := matchWindow_sound hm
          have hsub0 : ∀ x ∈ dead0, x ∈ D := fun x hx => hsub x (List.mem_append_left _ hx)
          have hsub' : ∀ x ∈ dead', x ∈ D := fun x hx => hsub x (List.mem_append_right _ hx)
          obtain ⟨segs, hsrc, htgt, hseg⟩ := optBodyFuel_spec uses fuel after out' dead' hrec D hsub'
          refine ⟨(pfx, tseg) :: segs, by simp [hsp, hsrc], by simp [htgt], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact .inr ⟨hne1, hne2, hnc1, hnc2, hsem D hsub0⟩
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
structure BlockOptLinear (hasVec : Bool) (D : List VReg) (b b' : Block VReg) where
  params : b'.params = b.params
  term : b'.term = b.term
  cold : b'.cold = b.cold
  avoids : blockAvoids D b' = true
  segs : List (List (Inst VReg) × List (Inst VReg))
  srcFlat : b.body.toList = (segs.map Prod.fst).flatten
  tgtFlat : b'.body.toList = (segs.map Prod.snd).flatten
  rel : ∀ k (hk : k < segs.length),
    (segs[k].1 = segs[k].2 ∧ segs[k].2.length = 1) ∨
    (hasVec = false ∧ SegRel D segs[k].1 segs[k].2)

/-- Function-level relation between `f` and `optFuncLinear f`. -/
structure FuncOptLinear (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv
  dead : List VReg
  blocksLen : f'.blocks.size = f.blocks.size
  block : ∀ l (hl : l < f.blocks.size), BlockOptLinear (funcHasVec f) dead f.blocks[l] (f'.blocks[l]'(by omega))

private def funcOptLinear_refl (f : Func VReg) : FuncOptLinear f f :=
  ⟨rfl, rfl, rfl, [], rfl, fun l hl =>
    ⟨rfl, rfl, rfl, by simp [blockAvoids, instsAvoid, termAvoids],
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
    dsimp only
    split
    · rename_i hav
      simp only [List.all_eq_true, List.mem_map] at hav
      let D := (f.blocks.toList.map (optBlock (xvUseCounts f))).flatMap (·.2)
      refine ⟨rfl, rfl, rfl, D, by simp, ?_⟩
      intro l hl
      have hb_eq : ((f.blocks.toList.map (optBlock (xvUseCounts f))).map (·.1)).toArray[l]'(by simp; omega) =
          (optBlock (xvUseCounts f) f.blocks[l]).1 := by
        simp [List.getElem_map]
      rw [hb_eq]
      have hmemL : f.blocks[l] ∈ f.blocks.toList := Array.getElem_mem_toList hl
      have havB : blockAvoids D (optBlock (xvUseCounts f) f.blocks[l]).1 = true :=
        hav _ ⟨optBlock (xvUseCounts f) f.blocks[l], ⟨f.blocks[l], hmemL, rfl⟩, rfl⟩
      unfold optBlock
      rcases hopt : optBodyFuel (xvUseCounts f) f.blocks[l].body.toList.length f.blocks[l].body.toList with ⟨out, deadB⟩
      have hsub : ∀ x ∈ deadB, x ∈ D := by
        intro x hx
        refine List.mem_flatMap.mpr ⟨(optBlock (xvUseCounts f) f.blocks[l]),
          List.mem_map.mpr ⟨f.blocks[l], hmemL, rfl⟩, ?_⟩
        unfold optBlock; rw [hopt]; exact hx
      have hsp := optBodyFuel_spec (xvUseCounts f) f.blocks[l].body.toList.length f.blocks[l].body.toList out deadB hopt D hsub
      have hsegs := Classical.choose_spec hsp
      let segs := Classical.choose hsp
      have havB' : blockAvoids D
          { params := f.blocks[l].params, body := out.toArray, term := f.blocks[l].term, cold := f.blocks[l].cold } = true := by
        have h1 : (optBlock (xvUseCounts f) f.blocks[l]).1 =
            { params := f.blocks[l].params, body := out.toArray, term := f.blocks[l].term, cold := f.blocks[l].cold } := by
          unfold optBlock; rw [hopt]
        rwa [← h1]
      exact ⟨rfl, rfl, rfl, havB', segs, hsegs.1, by simpa using hsegs.2.1, fun k hk => .inr ⟨hnoVec, hsegs.2.2 k hk⟩⟩
    · exact funcOptLinear_refl f

private theorem instsAvoid_mem {D : List VReg} {is : List (Inst VReg)} (hav : instsAvoid D is = true) :
    ∀ i ∈ is, ∀ u ∈ i.uses, u ∉ D := by
  simp only [instsAvoid, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem] at hav
  exact hav

private theorem avoids_inst {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true)
    {i : Nat} (hi : i < b'.body.size) : ∀ u ∈ b'.body[i].uses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true] at hav
  exact instsAvoid_mem hav.1 b'.body[i] (Array.getElem_mem_toList hi)

private theorem avoids_seg {hv : Bool} {D : List VReg} {b b' : Block VReg} (hbo : BlockOptLinear hv D b b')
    {k : Nat} (hk : k < hbo.segs.length) : ∀ x ∈ hbo.segs[k].2, ∀ u ∈ x.uses, u ∉ D := by
  have hav := hbo.avoids
  simp only [blockAvoids, Bool.and_eq_true] at hav
  intro x hx
  apply instsAvoid_mem hav.1 x
  rw [hbo.tgtFlat]
  exact List.mem_flatten.mpr ⟨hbo.segs[k].2, List.mem_map.mpr ⟨hbo.segs[k], List.getElem_mem hk, rfl⟩, hx⟩

private theorem termAvoids_uses {D : List VReg} {t : Term VReg} (hav : termAvoids D t = true) :
    ∀ u ∈ t.uses, u ∉ D := by
  simp only [termAvoids, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem] at hav
  intro u hu; exact hav u (List.mem_append_left _ hu)

private theorem termAvoids_edges {D : List VReg} {t : Term VReg} (hav : termAvoids D t = true) :
    ∀ u ∈ t.edgeUses, u ∉ D := by
  simp only [termAvoids, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem] at hav
  intro u hu; exact hav u (List.mem_append_right _ hu)

private theorem avoids_term_uses {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true) :
    ∀ u ∈ b'.term.uses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true] at hav
  exact termAvoids_uses hav.2

private theorem avoids_term_edges {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true) :
    ∀ u ∈ b'.term.edgeUses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true] at hav
  exact termAvoids_edges hav.2

private def xmmAfter (i : Inst VReg) (xmms : X86.Xmms) : X86.Xmms :=
  match i with
  | .vec16 .. => (xmms.clear .xmm0).clear .xmm1
  | _ => xmms

private theorem execXmm_of_exec' {ρ : Env} {xmms : X86.Xmms} {mem : Memory} {ctx : Word} {i : Inst VReg}
    {ρ' : Env} {mem' : Memory} (h : i.exec ρ mem ctx = some (ρ', mem')) :
    i.execXmm ρ xmms mem ctx = some (ρ', xmmAfter i xmms, mem') := by
  have h0 := Inst.execXmm_of_exec (xmms := xmms) h
  cases i <;> exact h0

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

private theorem vecInst_exec_congr {D : List VReg} {ρ σ ρ' : Env} {xmms xmms' : X86.Xmms}
    {mem mem' : Memory} {ctx : Word} {vi : VecInst VReg}
    (heq : EnvEq D ρ σ) (hav : ∀ u ∈ (Inst.vec vi).uses, u ∉ D)
    (hx : vi.exec ρ xmms mem ctx = some (ρ', xmms', mem')) :
    ∃ σ', vi.exec σ xmms mem ctx = some (σ', xmms', mem') ∧ EnvEq D ρ' σ' := by
  cases vi with
  | vload128 d src =>
      have havA : ∀ u ∈ src.regs, u ∉ D := fun u hu => hav u (by simp [Inst.uses, VecInst.uses, hu])
      have hsrc : evalAmode σ ctx src = evalAmode ρ ctx src :=
        (evalAmode_congr (fun u hu => heq u (havA u hu))).symm
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨a, ha, hr⟩ := hx
      exact ⟨σ, ⟨a, hsrc ▸ ha, by cases hm : mem.read128? a <;> simp_all⟩, by cases hm : mem.read128? a <;> simp_all⟩
  | vstore128 dst s =>
      have havA : ∀ u ∈ dst.regs, u ∉ D := fun u hu => hav u (by simp [Inst.uses, VecInst.uses, hu])
      have hdst : evalAmode σ ctx dst = evalAmode ρ ctx dst :=
        (evalAmode_congr (fun u hu => heq u (havA u hu))).symm
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx ⊢
      obtain ⟨a, ha, v, hv, hw⟩ := hx
      exact ⟨σ, ⟨a, hdst ▸ ha, v, hv, by cases hm : mem.write128? a v <;> simp_all⟩, by cases hm : mem.write128? a v <;> simp_all⟩
  | vmov d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
  | vzero d =>
      simp only [VecInst.exec, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨rfl, rfl, rfl⟩, heq⟩
  | vbin op d s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨v1, hv1, v2, hv2, rfl, rfl, rfl⟩, heq⟩
  | vshift op d imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
  | vpshufd d s imm =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨v, hv, rfl, rfl, rfl⟩, heq⟩
  | vmovdFromGpr d src =>
      have hsrc : σ[src]? = ρ[src]? := (heq src (hav src (by simp [Inst.uses, VecInst.uses]))).symm
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨w, hsrc ▸ hw, rfl, rfl, rfl⟩, heq⟩
  | vmovdToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨_, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
  | vmovqFromGpr d src =>
      have hsrc : σ[src]? = ρ[src]? := (heq src (hav src (by simp [Inst.uses, VecInst.uses]))).symm
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨w, hw, rfl, rfl, rfl⟩ := hx
      exact ⟨σ, ⟨w, hsrc ▸ hw, rfl, rfl, rfl⟩, heq⟩
  | vmovqToGpr dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨_, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩
  | vpmovmskb dst s =>
      simp only [VecInst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hx ⊢
      obtain ⟨v, hv, rfl, rfl, rfl⟩ := hx
      exact ⟨_, ⟨v, hv, rfl, rfl, rfl⟩, heq.insert dst _⟩

private theorem execXmm_to_exec {ρ ρ' : Env} {xmms xmms' : X86.Xmms} {mem mem' : Memory} {ctx : Word}
    {i : Inst VReg} (hnv : ∀ vi, i ≠ .vec vi)
    (hx : Inst.execXmm ρ xmms mem ctx i = some (ρ', xmms', mem')) :
    Inst.exec ρ mem ctx i = some (ρ', mem') ∧ xmms' = xmmAfter i xmms := by
  cases h : Inst.exec ρ mem ctx i with
  | none =>
      rw [Inst.execXmm_none_of_exec_none hnv h] at hx; cases hx
  | some rm =>
      have hxm := execXmm_of_exec' (xmms := xmms) h
      rw [hxm] at hx; cases hx
      exact ⟨rfl, rfl⟩

private theorem step_noncall {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) (hnc : b.body[fr.pos].isCall = false) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } =
      match Inst.execXmm fr.env xmms mem ctx b.body[fr.pos] with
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

private theorem step_body_stuck_or_next {q : VProgram} {mem : Memory} {ctx : Word} {xmms : X86.Xmms} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) :
    Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .stuck ∨
    ∃ s b0, Xv.step q { mem, ctx, xmms, stack := fr :: rest } = .next s b0 := by
  unfold Xv.step; simp only [hfq, hb, hlt, ↓reduceDIte]
  cases b.body[fr.pos] with
  | call g args rets => cases h : readAll fr.env args >>= Xv.enter q g <;> simp [h]
  | op o d a => cases h : Inst.execXmm fr.env xmms mem ctx (.op o d a) <;> simp [h]
  | fused p pa c d ca => cases h : Inst.execXmm fr.env xmms mem ctx (.fused p pa c d ca) <;> simp [h]
  | chain parts => cases h : Inst.execXmm fr.env xmms mem ctx (.chain parts) <;> simp [h]
  | move dst src => cases h : Inst.execXmm fr.env xmms mem ctx (.move dst src) <;> simp [h]
  | zero x => cases h : Inst.execXmm fr.env xmms mem ctx (.zero x) <;> simp [h]
  | vec16 vop dst s1 s2 => cases h : Inst.execXmm fr.env xmms mem ctx (.vec16 vop dst s1 s2) <;> simp [h]
  | vec vi => cases h : Inst.execXmm fr.env xmms mem ctx (.vec vi) <;> simp [h]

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
      have hxm1 := Inst.execXmm_of_exec (xmms := xmms0) h1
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

/-- Suspended frame relation for Pass 1: always synced at a segment boundary `k`. -/
def SyncFrameRelLin (q : VProgram) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramLinear q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOptLinear f f',
      EnvEq hf.dead fr.env fr'.env ∧
      ∀ b, f.blocks[fr.label]? = some b →
        ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOptLinear (funcHasVec f) hf.dead b b',
          ∃ k, k ≤ hbo.segs.length ∧
            fr.pos = segOff (hbo.segs.map Prod.fst) k ∧
            fr'.pos = segOff (hbo.segs.map Prod.snd) k

/-- Running frame + memory relation for Pass 1: either synced at segment index `k`,
or mid-way (`1 ≤ j < seg.length`) inside fused segment `k` while target waits at
`segOff (segs.map Prod.snd) k`. -/
def TopRelLin (q : VProgram) (ctx : Word) (mem₁ mem₂ : Memory) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramLinear q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOptLinear f f',
      (mem₁ = mem₂ ∧ EnvEq hf.dead fr.env fr'.env ∧
        ∀ b, f.blocks[fr.label]? = some b →
          ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOptLinear (funcHasVec f) hf.dead b b',
            ∃ k, k ≤ hbo.segs.length ∧
              fr.pos = segOff (hbo.segs.map Prod.fst) k ∧
              fr'.pos = segOff (hbo.segs.map Prod.snd) k)
      ∨
      (funcHasVec f = false ∧
        ∃ b b', f.blocks[fr.label]? = some b ∧ f'.blocks[fr'.label]? = some b' ∧
        ∃ (hbo : BlockOptLinear (funcHasVec f) hf.dead b b') (k : Nat) (hk : k < hbo.segs.length) (j : Nat) (ρ₀ : Env),
        let seg := hbo.segs[k].1
        let tseg := hbo.segs[k].2
        1 ≤ j ∧ j < seg.length ∧
        fr.pos = segOff (hbo.segs.map Prod.fst) k + j ∧
        fr'.pos = segOff (hbo.segs.map Prod.snd) k ∧
        tseg ≠ [] ∧ (∀ i ∈ seg, i.isCall = false) ∧ (∀ i ∈ tseg, i.isCall = false) ∧
        (∀ ρ σ mem ctx ρ' mem',
          EnvEq hf.dead ρ σ →
          (∀ i ∈ tseg, ∀ u ∈ i.uses, u ∉ hf.dead) →
          execSeq ρ mem ctx seg = some (ρ', mem') →
          ∃ σ', execSeq σ mem ctx tseg = some (σ', mem') ∧ EnvEq hf.dead ρ' σ') ∧
        EnvEq hf.dead ρ₀ fr'.env ∧
        execSeq ρ₀ mem₂ ctx (seg.take j) = some (fr.env, mem₁))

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
  refine ⟨rfl, rfl, rfl, f, optFuncLinear f, hf, optProgramLinear_func_get q hf, hfopt, .inl ⟨rfl, EnvEq.refl _ _, ?_⟩⟩
  intro b hb
  have hlt : 0 < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hbe : f.blocks[0] = b := (Array.getElem?_eq_some_iff.mp hb).2
  have hlt' : 0 < (optFuncLinear f).blocks.size := by rw [hfopt.blocksLen]; exact hlt
  refine ⟨(optFuncLinear f).blocks[0]'hlt', Array.getElem?_eq_getElem hlt', hbe ▸ hfopt.block 0 hlt,
    0, Nat.zero_le _, by simp [segOff], by simp [segOff]⟩

private theorem takeEdge_step_rel_lin {q : VProgram} {f f' : Func VReg} {hf : FuncOptLinear f f'}
    {s₁ s₂ : State} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env} {e : Edge VReg}
    {s₁' : State} {b : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramLinear q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (heq : EnvEq hf.dead ρ σ) (he : ∀ u ∈ e.args, u ∉ hf.dead)
    (hrest : StackRelLin q rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' σ e = .next s₂' b ∧ StateRelLin q s₁' s₂' := by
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
              have hra' : readAll σ e.args = some vals := by rw [← readAll_congr heq he, hra]
              have hlt : e.target < f.blocks.size := (Array.getElem?_eq_some_iff.mp htb).1
              have htbe : f.blocks[e.target] = tb := (Array.getElem?_eq_some_iff.mp htb).2
              let hbo := htbe ▸ hf.block e.target hlt
              have hlt' : e.target < f'.blocks.size := hf.blocksLen.symm ▸ hlt
              have htb' : f'.blocks[e.target]? = some (f'.blocks[e.target]'hlt') :=
                Array.getElem?_eq_getElem hlt'
              obtain ⟨σ₁, hbp', heq₁⟩ := heq.bindParams hbp
              rw [hra', htb']; dsimp only; rw [hbo.params, hbp', hl]
              refine ⟨_, rfl, hctx, hxm, ?_, hrest⟩
              refine ⟨hfn, rfl, hd, f, f', hfq, hfq', hf, .inl ⟨hmem, heq₁, ?_⟩⟩
              intro b0 hb0
              rw [htb] at hb0; cases hb0
              exact ⟨_, htb', hbo, 0, Nat.zero_le _, by simp [segOff], by simp [segOff]⟩

private theorem tgt_seg_star {q : VProgram} {f' : Func VReg} {b b' : Block VReg} {hv : Bool} {D : List VReg}
    {fr' : Frame} {rest' : List Frame} {xmms₀ : X86.Xmms} {mem₀ mem' : Memory} {ctx : Word} {σ' : Env}
    (hfq' : (optProgramLinear q).funcs[fr'.fn]? = some f') (hb' : f'.blocks[fr'.label]? = some b')
    (hbo : BlockOptLinear hv D b b') {k : Nat} (hk : k < hbo.segs.length)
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
            rcases hmode with ⟨rfl, heq, hblk⟩ | ⟨hfvF, b, b', hb, hb', hbo, k, hk, j, ρ₀, hj1, hjlt, hpos, hpos', hne2, hnc1, hnc2, hsem, heq0, hexTake⟩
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
                          (∀ i ∈ hbo.segs[k].1, i.isCall = false) ∧ (∀ i ∈ hbo.segs[k].2, i.isCall = false) ∧
                          (∀ ρ σ mem ctx ρ' mem', EnvEq hf.dead ρ σ →
                            (∀ i ∈ hbo.segs[k].2, ∀ u ∈ i.uses, u ∉ hf.dead) →
                            execSeq ρ mem ctx hbo.segs[k].1 = some (ρ', mem') →
                            ∃ σ', execSeq σ mem ctx hbo.segs[k].2 = some (σ', mem') ∧ EnvEq hf.dead ρ' σ')) := by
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
                                    have havA : ∀ u ∈ args, u ∉ hf.dead := fun u hu =>
                                      avoids_inst hbo.avoids hposLtB' u (by simp [hinst, Inst.uses, hu])
                                    have hread' : readAll fr'.env args = some vals := by rw [← readAll_congr heq havA, hread]
                                    have hent' := enter_optProgramLinear hent
                                    have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                        .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rets } :: rest' } true := by
                                      unfold Xv.step; simp [hfq', hb', hposLtB', hinst, hread', hent']
                                    refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), topRelLin_enter hent, StackRelLin.cons ?_ hrest⟩
                                    refine ⟨hfn, hl, rfl, f, f', hfq, hfq', hf, heq, fun b0 hb0 => ?_⟩
                                    rw [hb] at hb0; cases hb0
                                    exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                        | op _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | fused _ _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | chain _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | move _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | zero _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | vec16 _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | vec _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                      · have hnc' : b'.body[fr'.pos].isCall = false := Bool.eq_false_iff.mpr hcall
                        have hncS : b.body[fr.pos].isCall = false := by rw [hbEq]; exact hnc'
                        have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hncS
                        rw [hbEq] at hs1
                        have hs' := step_noncall (q := optProgramLinear q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₂) (rest := rest') hfq' hb' hposLtB' hnc'
                        cases hex : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ b'.body[fr'.pos] with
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
                              cases hinst : b'.body[fr'.pos] with
                              | vec vi =>
                                  rw [hinst] at hex
                                  obtain ⟨σ', hex', heq'⟩ := vecInst_exec_congr heq (by rw [← hinst]; exact avoids_inst hbo.avoids hposLtB') hex
                                  have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                      .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                                    rw [hs', hinst]; exact congrArg _ rfl |>.trans (by simp [Inst.execXmm, hex'])
                                  refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest⟩
                                  refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
                                  rw [hb] at hb0; cases hb0
                                  exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                              | _ =>
                                  have hnv : ∀ vi, b'.body[fr'.pos] ≠ .vec vi := fun vi h => by rw [hinst] at h; cases h
                                  obtain ⟨hex0, hxmOut⟩ := execXmm_to_exec hnv hex
                                  obtain ⟨σ', hex', heq'⟩ := Inst.exec_congr heq (avoids_inst hbo.avoids hposLtB') hex0
                                  have hxm' := execXmm_of_exec' (xmms := xmms₂) hex'
                                  rw [← hxmOut] at hxm'
                                  have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                      .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                                    rw [hs', hxm']
                                  refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest⟩
                                  refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
                                  rw [hb] at hb0; cases hb0
                                  exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                            · have hfvF : funcHasVec f = false := Bool.eq_false_iff.mpr hfv
                              have hnv : ∀ vi, b'.body[fr'.pos] ≠ .vec vi := fun vi h =>
                                funcHasVec_false_ne_vec hfvF hb hposLtB vi (hbEq.trans h)
                              obtain ⟨hex0, _⟩ := execXmm_to_exec hnv hex
                              obtain ⟨σ', hex', heq'⟩ := Inst.exec_congr heq (avoids_inst hbo.avoids hposLtB') hex0
                              have hxm' := execXmm_of_exec' (xmms := xmms₂) hex'
                              have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                  .next { mem := mem₁', ctx := ctx₁, xmms := xmmAfter b'.body[fr'.pos] xmms₂,
                                          stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                                rw [hs', hxm']
                              refine ⟨_, Sem.Star.single hstep', rfl,
                                (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                              refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
                              rw [hb] at hb0; cases hb0
                              exact ⟨b', hb', hbo, k + 1, by omega, hposNext, hposNext'⟩
                    · -- First step of a fused window!
                      have hnv0 : ∀ vi, b.body[fr.pos] ≠ .vec vi := funcHasVec_false_ne_vec hfvF hb hposLtB
                      have hnotCall : b.body[fr.pos].isCall = false := by
                        rw [hbi]; exact hnc1 _ (List.getElem_mem hsegLen)
                      have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hnotCall
                      cases hex0 : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] with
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
                          have hexTake1 : execSeq fr.env mem₁ ctx₁ (hbo.segs[k].1.take 1) = some (rm.1, rm.2) :=
                            execSeq_take_succ hsegLen rfl hex0
                          by_cases hlen1 : 1 < hbo.segs[k].1.length
                          · -- Enter mid-window (`j = 1`), target stutters (`Star.refl`)!
                            refine ⟨_, Sem.Star.refl _, rfl,
                              (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                            exact ⟨hfvF, b, b', hb, hb', hbo, k, hk, 1, fr.env, Nat.le_refl 1, hlen1, by simp [hpos],
                              hpos', hne2, hnc1, hnc2, hsem, heq, hexTake1⟩
                          · -- Degenerate length-1 fused window: execute `tseg` in 0 ticks and re-sync!
                            have hlenEq1 : hbo.segs[k].1.length = 1 := by omega
                            have htakeAll : hbo.segs[k].1.take 1 = hbo.segs[k].1 := List.take_of_length_le (by omega)
                            rw [htakeAll] at hexTake1
                            obtain ⟨σ', hexT, heq'⟩ := hsem fr.env fr'.env mem₁ ctx₁ rm.1 rm.2 heq (avoids_seg hbo hk) hexTake1
                            obtain ⟨xmms', hstar⟩ := tgt_seg_star (rest' := rest') (xmms₀ := xmms₂) hfq' hb' hbo hk hpos' hnc2 hexT
                            refine ⟨_, hstar, rfl,
                              (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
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
                        have he : ∀ u ∈ e.args, u ∉ hf.dead := fun u hu =>
                          avoids_term_edges hbo.avoids u (by simp [hbo.term, ht, Term.edgeUses, Term.edges, hu])
                        obtain ⟨s₂', hte', hrel'⟩ := takeEdge_step_rel_lin (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest }) (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' }) hfn hl hd hfq hfq' rfl rfl hxm heq he hrest hs
                        refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                        unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht]; exact hte'
                    | jcc p pargs defs c t e =>
                        simp only [ht] at hs
                        cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                        | none => simp [hj] at hs
                        | some r =>
                            rcases r with ⟨ρ₁, mem₁', taken⟩
                            simp only [hj] at hs
                            have havJ : ∀ u ∈ (Term.jcc p pargs defs c t e).uses, u ∉ hf.dead := fun u hu =>
                              avoids_term_uses hbo.avoids u (by rw [hbo.term, ht]; exact hu)
                            obtain ⟨σ₁, hj', heq₁⟩ := execJcc_congr heq havJ hj
                            have he : ∀ u ∈ (if taken then t else e).args, u ∉ hf.dead := fun u hu => by
                              apply avoids_term_edges hbo.avoids u
                              rw [hbo.term, ht]; simp [Term.edgeUses, Term.edges]
                              cases taken <;> simp_all
                            obtain ⟨s₂', hte', hrel'⟩ :=
                              takeEdge_step_rel_lin (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                                (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' })
                                hfn hl hd hfq hfq' rfl rfl hxm heq₁ he hrest hs
                            refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                            unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hj']; exact hte'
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
                                            have havR : ∀ u ∈ vs, u ∉ hf.dead := fun u hu =>
                                              avoids_term_uses hbo.avoids u (by simp [hbo.term, ht, Term.uses, hu])
                                            have hread' : readAll fr'.env vs = some vals := by rw [← readAll_congr heq havR, hread]
                                            obtain ⟨cfn, chl, chd, cf, cf', chfq, chfq', chf, cheq, chblk⟩ := hcal
                                            obtain ⟨σ₁, hbp', cheq'⟩ := cheq.bindParams hbp
                                            have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: caller' :: rest1' } =
                                                .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := { caller' with env := σ₁, dsts := [] } :: rest1' } false := by
                                              unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hread', chd, hbp']
                                            refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest1⟩
                                            exact ⟨cfn, chl, rfl, cf, cf', chfq, chfq', chf, .inl ⟨rfl, cheq', chblk⟩⟩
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
                                have havT : ∀ u ∈ args, u ∉ hf.dead := fun u hu =>
                                  avoids_term_uses hbo.avoids u (by simp [hbo.term, ht, Term.uses, hu])
                                have hread' : readAll fr'.env args = some vals := by rw [← readAll_congr heq havT, hread]
                                have hent' := enter_optProgramLinear hent
                                have hstep' : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                    .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' } true := by
                                  unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hread', hent']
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
                rw [hbi]; exact hnc1 _ (List.getElem_mem hjlt)
              have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hnotCall
              cases hexj : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] with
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
                  have hexNext := execSeq_take_succ hjlt hexTake hexj
                  by_cases hmore : j + 1 < hbo.segs[k].1.length
                  · -- Still inside window: target stutters (`Star.refl`)
                    refine ⟨_, Sem.Star.refl _, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                    exact ⟨hfvF, b, b', hb, hb', hbo, k, hk, j + 1, ρ₀, by omega, hmore, by dsimp only; omega, hpos',
                      hne2, hnc1, hnc2, hsem, heq0, hexNext⟩
                  · -- Final instruction of window: execute `tseg` in 0 ticks and re-sync at `k + 1`!
                    have hlenEq : j + 1 = hbo.segs[k].1.length := by omega
                    have htakeAll : hbo.segs[k].1.take (j + 1) = hbo.segs[k].1 := List.take_of_length_le (by omega)
                    rw [htakeAll] at hexNext
                    obtain ⟨σ', hexT, heq'⟩ := hsem ρ₀ fr'.env mem₂ ctx₁ rm.1 rm.2 heq0 (avoids_seg hbo hk) hexNext
                    obtain ⟨xmms', hstar⟩ := tgt_seg_star (rest' := rest') (xmms₀ := xmms₂) hfq' hb' hbo hk hpos' hnc2 hexT
                    refine ⟨_, hstar, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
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
            rcases hmode with ⟨rfl, heq, hblk⟩ | ⟨_, b, b', hb, hb', hbo, k, hk, j, ρ₀, hj1, hjlt, hpos, _, _, _, _, _, _, _⟩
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
                                    have havR : ∀ u ∈ vs, u ∉ hf'.dead := fun u hu =>
                                      avoids_term_uses hbo.avoids u (by simp [hbo.term, ht, Term.uses, hu])
                                    have hread' : readAll fr'.env vs = some vals := by rw [← readAll_congr heq havR, hread]
                                    have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := [fr] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq, hb, hnotLt, ht, hread]
                                    have h2 : Xv.step (optProgramLinear q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht, hread']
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

/-! ## Section 6a: Pass 2 non-overlap guard math, guard instruction semantics, and interleaved window soundness -/

/-- Either exact in-place aliasing (`d = s`) or disjoint 16-byte ranges modulo `2^64`. -/
def SafeAlias16 (d s : Word) : Prop :=
  d = s ∨ ∀ i < 16, ∀ j < 16, d + UInt64.ofNat j ≠ s + UInt64.ofNat i

private theorem safeAlias16_later {d s : Word} (h : SafeAlias16 d s)
    {off lo : Nat} (hlo : lo < off) (hoff : off < 16) :
    s + UInt64.ofNat off ≠ d + UInt64.ofNat lo := by
  rcases h with rfl | hdisj
  · intro heq; have := uint64_add_ofNat_inj hoff (by omega) heq; omega
  · intro heq; exact hdisj off hoff lo (by omega) heq.symm

/-- Soundness of the unsigned 64-bit runtime non-overlap check:
if `31 ≤ ((d - s) + 15).toNat`, then `[d, d+16)` and `[s, s+16)` are completely
disjoint modulo `2^64` (including across wraparound). -/
theorem u64_disjoint16_of_guard {d s : Word} (h : 31 ≤ ((d - s) + 15).toNat) :
    ∀ i < 16, ∀ j < 16, d + UInt64.ofNat j ≠ s + UInt64.ofNat i := by
  intro i hi j hj heq
  have hdLt : d.toNat < 2 ^ 64 := d.toBitVec.isLt
  have hsLt : s.toNat < 2 ^ 64 := s.toBitVec.isLt
  have hjLt : (UInt64.ofNat j).toNat < 2 ^ 64 := (UInt64.ofNat j).toBitVec.isLt
  have hiLt : (UInt64.ofNat i).toNat < 2 ^ 64 := (UInt64.ofNat i).toBitVec.isLt
  have h1 : ((d - s) + 15) + UInt64.ofNat j = UInt64.ofNat (15 + i - j) + UInt64.ofNat j := by
    have hsub : (d - s) + UInt64.ofNat j = UInt64.ofNat i := by
      have : (d + UInt64.ofNat j) - s = (s + UInt64.ofNat i) - s := congrArg (· - s) heq
      have hl : (d + UInt64.ofNat j) - s = (d - s) + UInt64.ofNat j := by
        apply u64_eq
        simp only [UInt64.toNat_add, UInt64.toNat_sub]
        omega
      have hr : (s + UInt64.ofNat i) - s = UInt64.ofNat i := by
        apply u64_eq
        simp only [UInt64.toNat_add, UInt64.toNat_sub]
        omega
      rw [← hl, this, hr]
    have hcomm : ((d - s) + 15) + UInt64.ofNat j = ((d - s) + UInt64.ofNat j) + 15 := by
      rw [UInt64.add_assoc, UInt64.add_comm 15, ← UInt64.add_assoc]
    rw [hcomm, hsub]
    have h15 : (15 : Word) = UInt64.ofNat 15 := rfl
    rw [h15]
    apply u64_eq
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
    omega
  have h2 : (d - s) + 15 = UInt64.ofNat (15 + i - j) := by
    have hsub := congrArg (· - UInt64.ofNat j) h1
    have hcancel : ∀ a b : Word, (a + b) - b = a := fun a b => by
      apply u64_eq
      simp only [UInt64.toNat_add, UInt64.toNat_sub]
      have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
      omega
    rwa [hcancel, hcancel] at hsub
  have hlt : ((d - s) + 15).toNat < 31 := by
    rw [h2, UInt64.toNat_ofNat']
    omega
  omega

/-- Execute the 4-instruction guard sequence `guardInsts dst src rD rS rDiff rOff`,
computing `(d - s) + 15` into `rOff` without touching memory or any register outside
`[rD, rS, rDiff, rOff]`. -/
private theorem execSeq_cons {ρ ρ₁ : Env} {mem mem₁ : Memory} {ctx : Word}
    {i : Inst VReg} {is : List (Inst VReg)}
    (h1 : Inst.exec ρ mem ctx i = some (ρ₁, mem₁)) :
    execSeq ρ mem ctx (i :: is) = execSeq ρ₁ mem₁ ctx is := by
  simp [execSeq, h1]

private theorem exec_guardInsts {ρ : Env} {mem : Memory} {ctx : Word}
    {dst src : Amode VReg} {rD rS rDiff rOff : VReg} {d s : Word}
    (hd : evalAmode ρ ctx dst = some d) (hs : evalAmode ρ ctx src = some s)
    (h1 : rD ∉ src.regs)
    (h2 : rS ≠ rD) :
    ∃ ρ', execSeq ρ mem ctx (guardInsts dst src rD rS rDiff rOff) = some (ρ', mem) ∧
      ρ'[rOff]? = some ((d - s) + 15) ∧
      (∀ u, u ≠ rD → u ≠ rS → u ≠ rDiff → u ≠ rOff → ρ'[u]? = ρ[u]?) := by
  have hdV : dst.evalV ρ ctx = some d := by rwa [← evalAmode_eq_evalV]
  have hsV : src.evalV (ρ.insert rD d) ctx = some s := by
    rw [← evalAmode_eq_evalV, evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := rD) (fun he => h1 (he ▸ hr))), hs]
  have hstep1 := exec_lea (ρ := ρ) (mem := mem) (ctx := ctx) (x := rD) hdV
  have hstep2 := exec_lea (ρ := ρ.insert rD d) (mem := mem) (ctx := ctx) (x := rS) hsV
  have hrD2 : ((ρ.insert rD d).insert rS s)[rD]? = some d := by rw [insert_ne h2]; simp
  have hrS2 : ((ρ.insert rD d).insert rS s)[rS]? = some s := by simp
  have hstep3 := exec_aluR .sub (w := .w64) (.inr rfl) (x := rDiff) (mem := mem) (ctx := ctx) hrD2 hrS2
  have htruncSub : Width.w64.truncate (X86.AluOp.sub.eval d s) = d - s := by
    apply u64_eq
    simp only [Width.truncate, Width.mask, X86.AluOp.eval, UInt64.toNat_and]
    change (d - s).toNat &&& (2 ^ 64 - 1) = (d - s).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (d - s).toBitVec.isLt
  rw [htruncSub] at hstep3
  have hrDiff3 : (((ρ.insert rD d).insert rS s).insert rDiff (d - s))[rDiff]? = some (d - s) := by simp
  have hstep4 := exec_aluI .add (w := .w64) (.inr rfl) (form := .MI8) (.inl rfl)
    (x := rOff) (mem := mem) (ctx := ctx) 15 hrDiff3
  have htruncAdd : Width.w64.truncate (X86.AluOp.add.eval (d - s) 15) = (d - s) + 15 := by
    apply u64_eq
    simp only [Width.truncate, Width.mask, X86.AluOp.eval, UInt64.toNat_and]
    change ((d - s) + 15).toNat &&& (2 ^ 64 - 1) = ((d - s) + 15).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt ((d - s) + 15).toBitVec.isLt
  rw [htruncAdd] at hstep4
  refine ⟨(((ρ.insert rD d).insert rS s).insert rDiff (d - s)).insert rOff ((d - s) + 15), ?_, by simp, fun u hu1 hu2 hu3 hu4 => ?_⟩
  · unfold guardInsts
    change Inst.exec _ _ _ (.op { mn := .sub, w := .w64, form := .MR } [rDiff] [.r rD, .r rS]) = _ at hstep3
    change Inst.exec _ _ _ (.op { mn := .add, w := .w64, form := .MI8 } [rOff] [.r rDiff, .i 15]) = _ at hstep4
    rw [execSeq_cons hstep1, execSeq_cons hstep2, execSeq_cons hstep3, execSeq_singleton, hstep4]
  · rw [insert_ne (Ne.symm hu4), insert_ne (Ne.symm hu3), insert_ne (Ne.symm hu2), insert_ne (Ne.symm hu1)]

private theorem guardInsts_isCall (dst src : Amode VReg) (rD rS rDiff rOff : VReg) :
    ∀ i ∈ guardInsts dst src rD rS rDiff rOff, i.isCall = false := by
  intro i hi
  simp only [guardInsts, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl <;> rfl

/-- Semantics of the guard terminator `cmp.64.MI8 rOff, 31; jae fast, slow`. -/
private theorem execJcc_guardTerm {ρ : Env} {mem : Memory} {ctx : Word} {rOff : VReg} {v : Word}
    (hv : ρ[rOff]? = some v) :
    execJcc { mn := .cmp, w := .w64, form := .MI8 } [.r rOff, .i 31] [] .unsignedGe ρ mem ctx =
      some (ρ, mem, decide (31 ≤ v.toNat)) := by
  have hflags : (Prod.cmp.flags .w64 v 31).test .unsignedGe = some (decide (31 ≤ v.toNat)) := by
    have h1 := X86.ByteEval.compare_flags .unsignedGe .w64 v 31
    have h2 : X86.Condition.holds .unsignedGe .w64 v 31 = decide (31 ≤ v.toNat) := by
      rw [← X86.ByteEval.condition_agrees]
      simp only [X86.ByteEval.conditionBits, Width.bits, BitVec.toNat_setWidth]
      have hvLt : v.toBitVec.toNat < 2 ^ 64 := v.toBitVec.isLt
      have h31 : ((31 : Word).toBitVec.toNat) % 2 ^ 64 = 31 := rfl
      rw [h31, Nat.mod_eq_of_lt hvLt]
      rfl
    rw [h2] at h1
    exact h1
  exact execJcc_prod .cmp (w := .w64) (form := .MI8) (.inr (.inl rfl))
    (a₁ := .r rOff) (a₂ := .i 31) (v₁ := v) (v₂ := 31) hv rfl hflags

/-! ### Forward execution wrappers for matched scalar lane instructions -/

private theorem exec_load_fwd {inst : Inst VReg} {w : Width} {x : VReg} {am : Amode VReg}
    {σ : Env} {mem : Memory} {ctx addr v : Word}
    (hm : matchLoad? inst = some (w, x, am))
    (hev : am.evalV σ ctx = some addr) (hr : mem.read? w addr = .ok v) :
    Inst.exec σ mem ctx inst = some (σ.insert x (w.truncate v), mem) := by
  unfold matchLoad? at hm
  split at hm <;> try cases hm
  · exact exec_movLoad (w := .w64) (.inr rfl) hev hr
  · exact exec_movLoad (w := .w32) (.inl rfl) hev hr
  · exact exec_movzxLoad (src := .w8) (.inl rfl) hev hr

private theorem exec_aluRM_fwd {inst : Inst VReg} {mn : X86.Mnemonic} {w : Width} {dst a : VReg}
    {am : Amode VReg} {op : X86.AluOp} {σ : Env} {mem : Memory} {ctx va addr vb : Word}
    (hm : matchAluRM? inst = some (mn, w, dst, a, am)) (hop : mnToAluOp? mn = some op)
    (ha : σ[a]? = some va) (hev : am.evalV σ ctx = some addr) (hr : mem.read? w addr = .ok vb) :
    Inst.exec σ mem ctx inst = some (σ.insert dst (w.truncate (op.eval va vb)), mem) := by
  have hmnEq : mn = op.mnemonic := by cases mn <;> simp [mnToAluOp?] at hop <;> subst hop <;> rfl
  subst hmnEq
  unfold matchAluRM? at hm
  split at hm
  · split at hm
    · rename_i hcond
      cases hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hsrc, hw⟩, _⟩ := hcond
      subst hsrc
      rcases hw with rfl | rfl
      · exact exec_aluM op (.inr rfl) ha hev hr
      · exact exec_aluM op (.inl rfl) ha hev hr
    · cases hm
  · cases hm

private theorem exec_aluRR_fwd {inst : Inst VReg} {mn : X86.Mnemonic} {w : Width} {dst a b : VReg}
    {op : X86.AluOp} {σ : Env} {mem : Memory} {ctx va vb : Word}
    (hm : matchAluRR? inst = some (mn, w, dst, a, b)) (hop : mnToAluOp? mn = some op)
    (ha : σ[a]? = some va) (hb : σ[b]? = some vb) :
    Inst.exec σ mem ctx inst = some (σ.insert dst (w.truncate (op.eval va vb)), mem) := by
  have hmnEq : mn = op.mnemonic := by cases mn <;> simp [mnToAluOp?] at hop <;> subst hop <;> rfl
  subst hmnEq
  unfold matchAluRR? at hm
  split at hm
  · split at hm
    · rename_i hcond
      cases hm
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hsrc, hw⟩, _⟩ := hcond
      subst hsrc
      rcases hw with rfl | rfl
      · exact exec_aluR op (.inr rfl) ha hb
      · exact exec_aluR op (.inl rfl) ha hb
    · cases hm
  · cases hm

private theorem exec_movzx8R_fwd {inst : Inst VReg} {dst a : VReg} {σ : Env} {mem : Memory} {ctx va : Word}
    (hm : matchMovzx8R? inst = some (dst, a)) (ha : σ[a]? = some va) :
    Inst.exec σ mem ctx inst = some (σ.insert dst (Width.w8.truncate va), mem) := by
  unfold matchMovzx8R? at hm
  split at hm <;> try cases hm
  exact exec_movzxR (src := .w8) (.inl rfl) ha

private theorem exec_storeReg_fwd {inst : Inst VReg} {w : Width} {am : Amode VReg} {y : VReg}
    {σ : Env} {mem mem' : Memory} {ctx addr vy : Word}
    (hm : matchStoreReg? inst = some (w, am, y))
    (hev : am.evalV σ ctx = some addr) (hy : σ[y]? = some vy) (hw : mem.write? w addr vy = .ok mem') :
    Inst.exec σ mem ctx inst = some (σ, mem') := by
  unfold matchStoreReg? at hm
  split at hm
  · split at hm
    · rename_i hcond
      cases hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨hsrc, -⟩ := hcond
      subst hsrc
      exact exec_storeR _ hev hy hw
    · cases hm
  · cases hm

private theorem mem_read?_ok {mem : Memory} {w : Width} {addr v : Word}
    (h : mem.read? w addr = .ok v) :
    Memory.rangeAllowed mem.readable addr w.bytes = true ∧ v = mem.read w addr := by
  simp only [Memory.read?] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

private theorem mem_write?_ok {mem mem' : Memory} {w : Width} {addr v : Word}
    (h : mem.write? w addr v = .ok mem') :
    Memory.rangeAllowed mem.writable addr w.bytes = true ∧ mem' = mem.writeLittle addr v w.bytes := by
  simp only [Memory.write?, Memory.write] at h
  split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

private theorem mem_read_congr_range {mem₁ mem₂ : Memory} {w : Width} {addr : Word}
    (hbytes : ∀ j < w.bytes, mem₁.bytes (addr + UInt64.ofNat j) = mem₂.bytes (addr + UInt64.ofNat j)) :
    mem₁.read w addr = mem₂.read w addr := by
  have haux : ∀ n, n ≤ w.bytes → mem₁.readLittle addr n = mem₂.readLittle addr n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
        intro hn
        simp only [Memory.readLittle, ih (by omega), hbytes n (by omega)]
  exact haux w.bytes (Nat.le_refl _)

private theorem takeOneStore_inv {w : Width} {exp : Amode VReg} {x : VReg}
    {is stInsts rest : List (Inst VReg)} {mTmp : List VReg}
    (h : takeOneStore w exp x is = some (stInsts, mTmp, rest)) :
    (∃ m st, is = .move m x :: st :: rest ∧ stInsts = [.move m x, st] ∧ mTmp = [m] ∧
      matchStoreReg? st = some (w, exp, m)) ∨
    (∃ st, is = st :: rest ∧ stInsts = [st] ∧ mTmp = [] ∧
      matchStoreReg? st = some (w, exp, x)) := by
  cases is with
  | nil => simp [takeOneStore] at h
  | cons i rest0 =>
      cases i with
      | move m src =>
          cases rest0 with
          | nil => dsimp only [takeOneStore, matchStoreReg?] at h; cases h
          | cons st rest1 =>
              simp only [takeOneStore, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
              obtain ⟨_, hg0, ⟨w', dst', y⟩, hm, _, hg1, hret⟩ := h
              simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg0 hg1
              split at hg0 <;> try cases hg0
              split at hg1 <;> try cases hg1
              rename_i hsrc hcond; obtain ⟨⟨hwEq, hyEq⟩, hdstEq⟩ := hcond
              cases hret; subst src; subst w'; subst y; subst dst'
              exact .inl ⟨m, st, rfl, rfl, rfl, hm⟩
      | _ =>
          simp only [takeOneStore, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
          obtain ⟨⟨w', dst', y⟩, hm, _, hg1, hret⟩ := h
          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1
          split at hg1 <;> try cases hg1
          rename_i hcond; obtain ⟨⟨hwEq, hyEq⟩, hdstEq⟩ := hcond
          cases hret; subst w'; subst y; subst dst'
          exact .inr ⟨_, rfl, rfl, rfl, hm⟩

/-- Soundness and slow-path congruence of a single interleaved lane store (`takeOneStore`). -/
private theorem takeOneStore_spec {w : Width} {exp : Amode VReg} {x : VReg}
    {is stInsts rest : List (Inst VReg)} {mTmp : List VReg}
    (h : takeOneStore w exp x is = some (stInsts, mTmp, rest)) :
    is = stInsts ++ rest ∧ stInsts ≠ [] ∧ (∀ i ∈ stInsts, i.isCall = false) ∧
    (∀ ρ mem ctx ρ' mem' vx,
      ρ[x]? = some vx → (∀ m ∈ mTmp, m ∉ exp.regs) →
      execSeq ρ mem ctx stInsts = some (ρ', mem') →
      (∃ addr, evalAmode ρ ctx exp = some addr ∧ mem.write? w addr vx = .ok mem') ∧
      (∀ u, u ∉ mTmp → ρ'[u]? = ρ[u]?) ∧
      (∀ σ, σ[x]? = some vx → (∀ r ∈ exp.regs, ρ[r]? = σ[r]?) →
        ∃ σ', execSeq σ mem ctx stInsts = some (σ', mem') ∧ ∀ u, u ∉ mTmp → σ'[u]? = σ[u]?)) := by
  rcases takeOneStore_inv h with ⟨m, st, rfl, rfl, rfl, hm⟩ | ⟨st, rfl, rfl, rfl, hm⟩
  · have hstForm : st = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r m] := by
      unfold matchStoreReg? at hm
      split at hm <;> try cases hm
      split at hm <;> try cases hm
      rename_i src1 hcond2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
      obtain ⟨hsrc, -⟩ := hcond2; subst src1; rfl
    refine ⟨rfl, by simp, fun j hj => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rfl
      · rw [hstForm]; rfl, ?_⟩
    intro ρ mem ctx ρ' mem' vx hrx hmd hex
    have hmNotE : m ∉ exp.regs := hmd m (by simp)
    simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
    obtain ⟨⟨ρ₁, mem₁⟩, hmv, ⟨ρ₂, mem₂⟩, hst, hret2⟩ := hex
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret2)
    simp only [Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hmv
    obtain ⟨vx', hrx', hmvR⟩ := hmv; cases hmvR
    rw [hrx] at hrx'; cases hrx'
    rw [hstForm] at hst
    obtain ⟨addr, vy, hev1, hrm1, hw1, hρ2⟩ := exec_storeReg_inv hst
    subst ρ₂
    simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hrm1
    subst vy
    have hev0 : evalAmode ρ ctx exp = some addr := by
      rw [← evalAmode_eq_evalV] at hev1
      rw [← hev1]; apply evalAmode_congr; intro r hr
      exact (insert_ne (t := m) (fun he => hmNotE (he ▸ hr))).symm
    refine ⟨⟨addr, hev0, hw1⟩, fun u hu => ?_, fun σ hσx hσe => ?_⟩
    · simp only [List.mem_singleton] at hu
      exact insert_ne (Ne.symm hu)
    · have hevσ : exp.evalV (σ.insert m vx) ctx = some addr := by
        rw [← evalAmode_eq_evalV, evalAmode_congr (ρ₂ := σ) (fun r hr => insert_ne (t := m) (fun he => hmNotE (he ▸ hr))),
          ← evalAmode_congr (fun r hr => hσe r hr), hev0]
      have hmvσ : Inst.exec σ mem ctx (.move m x) = some (σ.insert m vx, mem) := by
        simp [Inst.exec, hσx]
      have hstσ : Inst.exec (σ.insert m vx) mem ctx st = some (σ.insert m vx, mem₂) :=
        exec_storeReg_fwd hm hevσ (by simp) hw1
      exact ⟨σ.insert m vx, by rw [execSeq_cons hmvσ, execSeq_singleton, hstσ], fun u hu => by
        simp only [List.mem_singleton] at hu; exact insert_ne (Ne.symm hu)⟩
  · have hstForm : st = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r x] := by
      unfold matchStoreReg? at hm
      split at hm <;> try cases hm
      split at hm <;> try cases hm
      rename_i src1 hcond2
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond2
      obtain ⟨hsrc, -⟩ := hcond2; subst src1; rfl
    refine ⟨rfl, by simp, fun j hj => by simp at hj; subst hj; rw [hstForm]; rfl, ?_⟩
    intro ρ mem ctx ρ' mem' vx hrx _ hex
    simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
    obtain ⟨⟨ρ₁, mem₁⟩, hst, hret2⟩ := hex
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hret2)
    rw [hstForm] at hst
    obtain ⟨addr, vy, hev0, hrx', hw1, hρ1⟩ := exec_storeReg_inv hst
    subst ρ₁
    rw [hrx] at hrx'; cases hrx'
    rw [← evalAmode_eq_evalV] at hev0
    refine ⟨⟨addr, hev0, hw1⟩, fun _ _ => rfl, fun σ hσx hσe => ?_⟩
    have hevσ : exp.evalV σ ctx = some addr := by
      rw [← evalAmode_eq_evalV, ← evalAmode_congr (fun r hr => hσe r hr), hev0]
    have hstσ : Inst.exec σ mem ctx st = some (σ, mem₁) := exec_storeReg_fwd hm hevσ hσx hw1
    exact ⟨σ, by rw [execSeq_singleton, hstσ], fun _ _ => rfl⟩

/-! ### Interleaved window inductive specifications (copy, binMem, binRegWide, binRegByte) -/

private theorem takeInterleavedCopy_ok (w : Width) (src0 dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is seg : List (Inst VReg)) (ts : List VReg) (rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeInterleavedCopy w src0 dst0 k rem is = some (seg, ts, rest) →
      is = seg ++ rest ∧ (rem > 0 → seg ≠ []) ∧ (∀ i ∈ seg, i.isCall = false) ∧
      -- (1) Unconditional frame + slow-path congruence (works for arbitrary aliasing!)
      (∀ ρ σ mem ctx ρ' mem',
        (∀ t ∈ ts, t ∉ src0.regs ∧ t ∉ dst0.regs) →
        (∀ r ∈ src0.regs ++ dst0.regs, ρ[r]? = σ[r]?) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
        (∃ σ', execSeq σ mem ctx seg = some (σ', mem') ∧ ∀ u, u ∉ ts → σ'[u]? = σ[u]?)) ∧
      -- (2) Under `SafeAlias16 d s`, `seg` reads original `mem0` bytes and writes them to `dst0`
      (∀ (ρ : Env) (mem0 mem : Memory) (ctx : Word) (ρ' : Env) (mem' : Memory) (s d : Word),
        evalAmode ρ ctx src0 = some s → evalAmode ρ ctx dst0 = some d →
        SafeAlias16 d s →
        (∀ t ∈ ts, t ∉ src0.regs ∧ t ∉ dst0.regs) →
        mem.readable = mem0.readable → mem.writable = mem0.writable →
        (∀ off, k * w.bytes ≤ off → off < 16 → mem.bytes (s + UInt64.ofNat off) = mem0.bytes (s + UInt64.ofNat off)) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        mem'.readable = mem0.readable ∧ mem'.writable = mem0.writable ∧
        (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
          mem0.readable (s + UInt64.ofNat off) = true ∧ mem0.writable (d + UInt64.ofNat off) = true) ∧
        (∀ i, i < rem → ∀ j < w.bytes,
          mem'.bytes (d + UInt64.ofNat ((k + i) * w.bytes + j)) =
            mem0.bytes (s + UInt64.ofNat ((k + i) * w.bytes + j))) ∧
        (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes → x ≠ d + UInt64.ofNat off) →
          mem'.bytes x = mem.bytes x))
  | k, 0, is, seg, ts, rest, _, h => by
      cases h
      refine ⟨rfl, fun h0 => by omega, by simp, ?_, ?_⟩
      · intro ρ σ mem ctx ρ' mem' _ _ hex; cases hex
        exact ⟨fun _ _ => rfl, ⟨σ, rfl, fun _ _ => rfl⟩⟩
      · intro ρ mem0 mem ctx ρ' mem' s d _ _ _ _ hrm hwm _ hex; cases hex
        exact ⟨hrm, hwm, fun _ h1 h2 => by simp at h2; omega, fun _ hi => by omega, fun _ _ => rfl⟩
  | k, rem + 1, [], seg, ts, rest, _, h => by simp [takeInterleavedCopy] at h
  | k, rem + 1, i1 :: is1, seg, ts, rest, hbd, h => by
      simp only [takeInterleavedCopy, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w1, x, s1⟩, hm1, _, hg1, expS, hshS, _, hgS, expD, hshD,
        ⟨stInsts, mTmp, rest2⟩, hst, ⟨seg', ts', rest'⟩, hrec, hret⟩ := h
      simp only [guard, pure, beq_iff_eq] at hg1 hgS
      split at hg1 <;> try cases hg1
      split at hgS <;> try cases hgS
      cases hret; subst w1; subst s1
      simp only [List.cons_append]
      have hbd' : (k + 1 + rem) * w.bytes ≤ 16 := by
        have : k + 1 + rem = k + (rem + 1) := by omega
        simpa [this] using hbd
      obtain ⟨hspSt, _, hncSt, hspecSt⟩ := takeOneStore_spec hst
      obtain ⟨hspR, _, hncR, hcongrR, hsafeR⟩ :=
        takeInterleavedCopy_ok w src0 dst0 (k + 1) rem rest2 seg' ts' rest' hbd' hrec
      have hi1Call : i1.isCall = false := by
        unfold matchLoad? at hm1; split at hm1 <;> try cases hm1 <;> rfl
      obtain ⟨hexpSRegs, hshSEval⟩ := shiftAmode_spec hshS
      obtain ⟨hexpDRegs, hshDEval⟩ := shiftAmode_spec hshD
      refine ⟨by rw [hspSt, hspR]; simp [List.append_assoc], fun _ => by simp,
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_append.mp hj with hj | hj
            · exact hncSt j hj
            · exact hncR j hj, ?_, ?_⟩
      · -- (1) Frame + slow-path congruence
        intro ρ σ mem ctx ρ' mem' hdisj hag hex
        have hxDisj : x ∉ src0.regs ∧ x ∉ dst0.regs := hdisj x (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src0.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
        have hts'Disj : ∀ t ∈ ts', t ∉ src0.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, hexRest⟩ := hex
        obtain ⟨addrS, v, hevS, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨ρ₂, mem₂, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, hcongrSt⟩ :=
          hspecSt (ρ.insert x (w.truncate v)) mem ctx ρ₂ mem₂ (w.truncate v) (by simp)
            (fun m hm => by rw [hexpDRegs]; exact (hmDisj m hm).2) hexSt
        have hevSσ : expS.evalV σ ctx = some addrS := by
          rw [← evalAmode_eq_evalV] at hevS ⊢
          rw [← evalAmode_congr (fun r hr => hag r (List.mem_append_left _ (hexpSRegs ▸ hr))), hevS]
        have hex1σ : Inst.exec σ mem ctx i1 = some (σ.insert x (w.truncate v), mem) :=
          exec_load_fwd hm1 hevSσ hr1
        obtain ⟨σ₂, hexStσ, hfrStσ⟩ := hcongrSt (σ.insert x (w.truncate v)) (by simp)
          (fun r hr => by
            have hrD : r ∈ dst0.regs := hexpDRegs ▸ hr
            rw [insert_ne (t := x) (fun he => hxDisj.2 (he ▸ hrD)), insert_ne (t := x) (fun he => hxDisj.2 (he ▸ hrD))]
            exact hag r (List.mem_append_right _ hrD))
        have hag2 : ∀ r ∈ src0.regs ++ dst0.regs, ρ₂[r]? = σ₂[r]? := fun r hr => by
          have hrM : r ∉ mTmp := fun hm => by
            rcases List.mem_append.mp hr with h1 | h2
            · exact (hmDisj r hm).1 h1
            · exact (hmDisj r hm).2 h2
          have hrX : x ≠ r := fun he => by
            rcases List.mem_append.mp hr with h1 | h2
            · exact hxDisj.1 (he ▸ h1)
            · exact hxDisj.2 (he ▸ h2)
          rw [hfrSt r hrM, hfrStσ r hrM, insert_ne hrX, insert_ne hrX]
          exact hag r hr
        obtain ⟨hfrTail, σ', hexTailσ, hfrTailσ⟩ := hcongrR ρ₂ σ₂ mem₂ ctx ρ' mem' hts'Disj hag2 hexTail
        refine ⟨fun u hu => ?_, σ', ?_, fun u hu => ?_⟩
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTail u hu.2.2, hfrSt u hu.2.1, insert_ne (Ne.symm hu.1)]
        · rw [execSeq_cons hex1σ, execSeq_append hexStσ, hexTailσ]
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTailσ u hu.2.2, hfrStσ u hu.2.1, insert_ne (Ne.symm hu.1)]
      · -- (2) SafeAlias16 memory equivalence
        intro ρ mem0 mem ctx ρ' mem' s d hs0 hd0 hsafe hdisj hrm0 hwm0 hbytes0 hex
        have hxDisj : x ∉ src0.regs ∧ x ∉ dst0.regs := hdisj x (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src0.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
        have hts'Disj : ∀ t ∈ ts', t ∉ src0.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_append_right _ ht))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, hexRest⟩ := hex
        obtain ⟨addrS, v, hevS, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨ρ₂, mem₂, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, _⟩ :=
          hspecSt (ρ.insert x (w.truncate v)) mem ctx ρ₂ mem₂ (w.truncate v) (by simp)
            (fun m hm => by rw [hexpDRegs]; exact (hmDisj m hm).2) hexSt
        have haddrS : addrS = s + UInt64.ofNat (k * w.bytes) := by
          have he := hshSEval ρ ctx; rw [evalAmode_eq_evalV, hevS, hs0] at he; simpa using he
        subst haddrS
        have hd1 : evalAmode (ρ.insert x (w.truncate v)) ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := x) (fun he => hxDisj.2 (he ▸ hr))), hd0]
        have haddrD : addrD = d + UInt64.ofNat (k * w.bytes) := by
          have he := hshDEval (ρ.insert x (w.truncate v)) ctx
          rw [hevD, hd1] at he; simpa using he
        subst haddrD
        obtain ⟨hral, rfl⟩ := mem_read?_ok hr1
        obtain ⟨hwal, rfl⟩ := mem_write?_ok hw1
        have hmem2Perm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) (w.truncate (mem.read w (s + UInt64.ofNat (k * w.bytes)))) w.bytes
        have hreadEq : mem.read w (s + UInt64.ofNat (k * w.bytes)) = mem0.read w (s + UInt64.ofNat (k * w.bytes)) := by
          apply mem_read_congr_range; intro j hj
          have hlt16 : k * w.bytes + j < 16 := by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega)
            omega
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using hbytes0 (k * w.bytes + j) (by omega) hlt16
        have hs2 : evalAmode ρ₂ ctx src0 = some s := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).1 hr), insert_ne (t := x) (fun he => hxDisj.1 (he ▸ hr))]), hs0]
        have hd2 : evalAmode ρ₂ ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).2 hr), insert_ne (t := x) (fun he => hxDisj.2 (he ▸ hr))]), hd0]
        have hbytesNext : ∀ off, (k + 1) * w.bytes ≤ off → off < 16 →
            (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) (w.truncate (mem.read w (s + UInt64.ofNat (k * w.bytes)))) w.bytes).bytes
              (s + UInt64.ofNat off) = mem0.bytes (s + UInt64.ofNat off) := by
          intro off hlo hhi
          have hout : (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) (w.truncate (mem.read w (s + UInt64.ofNat (k * w.bytes)))) w.bytes).bytes (s + UInt64.ofNat off) =
              mem.bytes (s + UInt64.ofNat off) := by
            apply writeLittle_bytes_outside'; intro j hj heq
            have hltOff : k * w.bytes + j < off := by
              have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
              omega
            have heq' : s + UInt64.ofNat off = d + UInt64.ofNat (k * w.bytes + j) := by
              simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
            exact safeAlias16_later hsafe hltOff hhi heq'
          rw [hout]
          have hge : k * w.bytes ≤ off := by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          exact hbytes0 off hge hhi
        obtain ⟨hrm', hwm', hrw', hins', hout'⟩ :=
          hsafeR ρ₂ mem0 _ ctx ρ' mem' s d hs2 hd2 hsafe hts'Disj
            (hmem2Perm.1.trans hrm0) (hmem2Perm.2.trans hwm0) hbytesNext hexTail
        refine ⟨hrm', hwm', ?_, ?_, ?_⟩
        · intro off hlo hhi
          by_cases hcur : off < (k + 1) * w.bytes
          · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have hj : off - k * w.bytes < w.bytes := by omega
            have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
            have hr0 := rangeAllowed_iff.mp hral (off - k * w.bytes) hj
            have hw0 := rangeAllowed_iff.mp hwal (off - k * w.bytes) hj
            rw [hrm0] at hr0; rw [hwm0] at hw0
            rw [hoff]
            exact ⟨by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hr0,
                   by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hw0⟩
          · have hlt' : off < (k + 1 + rem) * w.bytes := by
              have : k + 1 + rem = k + (rem + 1) := by omega
              rw [this]; exact hhi
            exact hrw' off (by omega) hlt'
        · intro i hi j hj
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              have hlt16 : k * w.bytes + j < 16 := by
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega)
                omega
              rw [hout' (d + UInt64.ofNat (k * w.bytes + j)) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj hlt16 (by omega) heq
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                omega)]
              rw [UInt64.ofNat_add, ← UInt64.add_assoc, writeLittle_bytes_inside mem _ _ w.bytes (width_bytes_le8 w) hj,
                byte64_truncate _ hj, hreadEq, Memory.read,
                readLittle_byte64 mem0 _ w.bytes (width_bytes_le8 w) hj, UInt64.add_assoc, ← UInt64.ofNat_add]
          | succ i =>
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i (by omega) j hj
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega) (by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [← this]; exact h2))]
          apply writeLittle_bytes_outside'; intro j hj heq
          have heq' : z = d + UInt64.ofNat (k * w.bytes + j) := by
            simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
          have hlt : k * w.bytes + j < (k + (rem + 1)) * w.bytes := by
            have : (k + (rem + 1)) * w.bytes = k * w.bytes + (rem + 1) * w.bytes := Nat.add_mul _ _ _
            have : w.bytes ≤ (rem + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega)
            omega
          exact hz (k * w.bytes + j) (by omega) hlt heq'

private theorem takeInterleavedBinMem_ok (mn : X86.Mnemonic) (w : Width) (src1 src2 dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is seg : List (Inst VReg)) (ts : List VReg) (rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeInterleavedBinMem mn w src1 src2 dst0 k rem is = some (seg, ts, rest) →
      is = seg ++ rest ∧ (rem > 0 → 2 ≤ seg.length) ∧ (∀ i ∈ seg, i.isCall = false) ∧
      (∀ ρ σ mem ctx ρ' mem',
        (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        (∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]?) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
        (∃ σ', execSeq σ mem ctx seg = some (σ', mem') ∧ ∀ u, u ∉ ts → σ'[u]? = σ[u]?)) ∧
      (∀ (ρ : Env) (mem0 mem : Memory) (ctx : Word) (ρ' : Env) (mem' : Memory) (s1 s2 d : Word) (op : X86.AluOp),
        mnToAluOp? mn = some op →
        evalAmode ρ ctx src1 = some s1 → evalAmode ρ ctx src2 = some s2 → evalAmode ρ ctx dst0 = some d →
        SafeAlias16 d s1 → SafeAlias16 d s2 →
        (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        mem.readable = mem0.readable → mem.writable = mem0.writable →
        (∀ off, k * w.bytes ≤ off → off < 16 →
          mem.bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
          mem.bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off)) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        mem'.readable = mem0.readable ∧ mem'.writable = mem0.writable ∧
        (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
          mem0.readable (s1 + UInt64.ofNat off) = true ∧
          mem0.readable (s2 + UInt64.ofNat off) = true ∧
          mem0.writable (d + UInt64.ofNat off) = true) ∧
        (∀ i, i < rem → ∀ j < w.bytes,
          mem'.bytes (d + UInt64.ofNat ((k + i) * w.bytes + j)) =
            byte64 (w.truncate (op.eval
              (w.truncate (mem0.read w (s1 + UInt64.ofNat ((k + i) * w.bytes))))
              (mem0.read w (s2 + UInt64.ofNat ((k + i) * w.bytes))))) j) ∧
        (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes → x ≠ d + UInt64.ofNat off) →
          mem'.bytes x = mem.bytes x))
  | k, 0, is, seg, ts, rest, _, h => by
      cases h
      refine ⟨rfl, fun h0 => by omega, by simp, ?_, ?_⟩
      · intro ρ σ mem ctx ρ' mem' _ _ hex; cases hex
        exact ⟨fun _ _ => rfl, ⟨σ, rfl, fun _ _ => rfl⟩⟩
      · intro ρ mem0 mem ctx ρ' mem' s1 s2 d op _ _ _ _ _ _ _ hrm hwm _ hex; cases hex
        exact ⟨hrm, hwm, fun _ h1 h2 => by simp at h2; omega, fun _ hi => by omega, fun _ _ => rfl⟩
  | k, rem + 1, i1 :: i2 :: is1, seg, ts, rest, hbd, h => by
      simp only [takeInterleavedBinMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w1, a, s1a⟩, hm1, _, hg1, exp1, hsh1, _, hgS1,
        ⟨mn', w2, c, a', s2a⟩, hm2, _, hg2, exp2, hsh2, _, hgS2,
        expD, hshD, ⟨stInsts, mTmp, rest2⟩, hst, ⟨seg', ts', rest'⟩, hrec, hret⟩ := h
      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hgS1 hg2 hgS2
      split at hg1 <;> try cases hg1
      split at hgS1 <;> try cases hgS1
      split at hg2 <;> try cases hg2
      split at hgS2 <;> try cases hgS2
      rename_i hw1 hs1e h2cond hs2e
      obtain ⟨⟨hmnEq, hw2Eq⟩, haEq⟩ := h2cond
      cases hret; subst w1; subst s1a; subst mn'; subst w2; subst a'; subst s2a
      simp only [List.cons_append]
      have hbd' : (k + 1 + rem) * w.bytes ≤ 16 := by
        have : k + 1 + rem = k + (rem + 1) := by omega
        simpa [this] using hbd
      obtain ⟨hspSt, _, hncSt, hspecSt⟩ := takeOneStore_spec hst
      obtain ⟨hspR, _, hncR, hcongrR, hsafeR⟩ :=
        takeInterleavedBinMem_ok mn w src1 src2 dst0 (k + 1) rem rest2 seg' ts' rest' hbd' hrec
      have hi1Call : i1.isCall = false := by unfold matchLoad? at hm1; split at hm1 <;> try cases hm1 <;> rfl
      have hi2Call : i2.isCall = false := by unfold matchAluRM? at hm2; split at hm2 <;> first | rfl | cases hm2
      obtain ⟨hexp1Regs, hsh1Eval⟩ := shiftAmode_spec hsh1
      obtain ⟨hexp2Regs, hsh2Eval⟩ := shiftAmode_spec hsh2
      obtain ⟨hexpDRegs, hshDEval⟩ := shiftAmode_spec hshD
      refine ⟨by rw [hspSt, hspR]; simp [List.append_assoc], fun _ => by simp,
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · rcases List.mem_append.mp hj with hj | hj
              · exact hncSt j hj
              · exact hncR j hj, ?_, ?_⟩
      · -- (1) Frame + slow-path congruence
        intro ρ σ mem ctx ρ' mem' hdisj hag hex
        have haDisj := hdisj a (by simp)
        have hcDisj := hdisj c (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
        have hts'Disj : ∀ t ∈ ts', t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht)))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, hexRest⟩ := hex
        obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨op, addr2, va, v2, hop, hra, hev2, hr2, rfl, hmem2⟩ := exec_aluRM_inv hm2 hex2; subst mem₂
        dsimp only at hra hev2 hexRest ⊢
        simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra; subst va
        obtain ⟨ρ₃, mem₃, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, hcongrSt⟩ :=
          hspecSt _ mem ctx ρ₃ mem₃ (w.truncate (op.eval (w.truncate v1) v2)) (by simp)
            (fun m hm => by rw [hexpDRegs]; exact (hmDisj m hm).2.2) hexSt
        have hev1σ : exp1.evalV σ ctx = some addr1 := by
          rw [← evalAmode_eq_evalV] at hev1 ⊢
          rw [← evalAmode_congr (fun r hr => hag r (List.mem_append_left _ (List.mem_append_left _ (hexp1Regs ▸ hr)))), hev1]
        have hex1σ : Inst.exec σ mem ctx i1 = some (σ.insert a (w.truncate v1), mem) :=
          exec_load_fwd hm1 hev1σ hr1
        have hev2σ : exp2.evalV (σ.insert a (w.truncate v1)) ctx = some addr2 := by
          rw [← evalAmode_eq_evalV] at hev2 ⊢
          rw [← evalAmode_congr (ρ₁ := ρ.insert a (w.truncate v1)) (ρ₂ := σ.insert a (w.truncate v1)) (fun r hr => by
            have hr2' : r ∈ src2.regs := hexp2Regs ▸ hr
            rw [insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr2')),
                insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr2'))]
            exact hag r (List.mem_append_left _ (List.mem_append_right _ hr2'))), hev2]
        have hex2σ : Inst.exec (σ.insert a (w.truncate v1)) mem ctx i2 =
            some ((σ.insert a (w.truncate v1)).insert c (w.truncate (op.eval (w.truncate v1) v2)), mem) :=
          exec_aluRM_fwd hm2 hop (by simp) hev2σ hr2
        obtain ⟨σ₃, hexStσ, hfrStσ⟩ := hcongrSt ((σ.insert a (w.truncate v1)).insert c (w.truncate (op.eval (w.truncate v1) v2)))
          (by simp) (fun r hr => by
            have hrD : r ∈ dst0.regs := hexpDRegs ▸ hr
            rw [insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hrD)),
                insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hrD)),
                insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hrD)),
                insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hrD))]
            exact hag r (List.mem_append_right _ hrD))
        have hag3 : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ₃[r]? = σ₃[r]? := fun r hr => by
          have hrM : r ∉ mTmp := fun hm => by
            simp only [List.mem_append] at hr
            rcases hr with (h1 | h2) | h3
            · exact (hmDisj r hm).1 h1
            · exact (hmDisj r hm).2.1 h2
            · exact (hmDisj r hm).2.2 h3
          have hrA : a ≠ r := fun he => by
            simp only [List.mem_append] at hr
            rcases hr with (h1 | h2) | h3
            · exact haDisj.1 (he ▸ h1)
            · exact haDisj.2.1 (he ▸ h2)
            · exact haDisj.2.2 (he ▸ h3)
          have hrC : c ≠ r := fun he => by
            simp only [List.mem_append] at hr
            rcases hr with (h1 | h2) | h3
            · exact hcDisj.1 (he ▸ h1)
            · exact hcDisj.2.1 (he ▸ h2)
            · exact hcDisj.2.2 (he ▸ h3)
          rw [hfrSt r hrM, hfrStσ r hrM, insert_ne hrC, insert_ne hrC, insert_ne hrA, insert_ne hrA]
          exact hag r hr
        obtain ⟨hfrTail, σ', hexTailσ, hfrTailσ⟩ := hcongrR ρ₃ σ₃ mem₃ ctx ρ' mem' hts'Disj hag3 hexTail
        refine ⟨fun u hu => ?_, σ', ?_, fun u hu => ?_⟩
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTail u hu.2.2.2, hfrSt u hu.2.2.1, insert_ne (Ne.symm hu.2.1), insert_ne (Ne.symm hu.1)]
        · rw [execSeq_cons hex1σ, execSeq_cons hex2σ, execSeq_append hexStσ, hexTailσ]
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTailσ u hu.2.2.2, hfrStσ u hu.2.2.1, insert_ne (Ne.symm hu.2.1), insert_ne (Ne.symm hu.1)]
      · -- (2) SafeAlias16 memory equivalence
        intro ρ mem0 mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd0 hsafe1 hsafe2 hdisj hrm0 hwm0 hbytes0 hex
        have haDisj := hdisj a (by simp)
        have hcDisj := hdisj c (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
        have hts'Disj : ∀ t ∈ ts', t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht)))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, hexRest⟩ := hex
        obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨op', addr2, va, v2, hop', hra, hev2, hr2, rfl, hmem2⟩ := exec_aluRM_inv hm2 hex2; subst mem₂
        rw [hop] at hop'; cases hop'
        simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra; subst va
        obtain ⟨ρ₃, mem₃, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, _⟩ :=
          hspecSt _ mem ctx ρ₃ mem₃ (w.truncate (op.eval (w.truncate v1) v2)) (by simp)
            (fun m hm => by rw [hexpDRegs]; exact (hmDisj m hm).2.2) hexSt
        have haddr1 : addr1 = s1 + UInt64.ofNat (k * w.bytes) := by
          have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
        subst haddr1
        have hs2' : evalAmode (ρ.insert a (w.truncate v1)) ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr))), hs2]
        have haddr2 : addr2 = s2 + UInt64.ofNat (k * w.bytes) := by
          have he := hsh2Eval (ρ.insert a (w.truncate v1)) ctx; rw [evalAmode_eq_evalV, hev2, hs2'] at he; simpa using he
        subst haddr2
        have hd2 : evalAmode ((ρ.insert a (w.truncate v1)).insert c (w.truncate (op.eval (w.truncate v1) v2))) ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hr)), insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hr))]), hd0]
        have haddrD : addrD = d + UInt64.ofNat (k * w.bytes) := by
          have he := hshDEval ((ρ.insert a (w.truncate v1)).insert c (w.truncate (op.eval (w.truncate v1) v2))) ctx
          rw [hevD, hd2] at he; simpa using he
        subst haddrD
        obtain ⟨hral1, rfl⟩ := mem_read?_ok hr1
        obtain ⟨hral2, rfl⟩ := mem_read?_ok hr2
        obtain ⟨hwal, rfl⟩ := mem_write?_ok hw1
        have hread1Eq : mem.read w (s1 + UInt64.ofNat (k * w.bytes)) = mem0.read w (s1 + UInt64.ofNat (k * w.bytes)) := by
          apply mem_read_congr_range; intro j hj
          have hlt16 : k * w.bytes + j < 16 := by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using (hbytes0 (k * w.bytes + j) (by omega) hlt16).1
        have hread2Eq : mem.read w (s2 + UInt64.ofNat (k * w.bytes)) = mem0.read w (s2 + UInt64.ofNat (k * w.bytes)) := by
          apply mem_read_congr_range; intro j hj
          have hlt16 : k * w.bytes + j < 16 := by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using (hbytes0 (k * w.bytes + j) (by omega) hlt16).2
        let vWrite := w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes)))) (mem.read w (s2 + UInt64.ofNat (k * w.bytes))))
        have hmem3Perm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes
        have hs1_3 : evalAmode ρ₃ ctx src1 = some s1 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).1 hr), insert_ne (t := c) (fun he => hcDisj.1 (he ▸ hr)),
                insert_ne (t := a) (fun he => haDisj.1 (he ▸ hr))]), hs1]
        have hs2_3 : evalAmode ρ₃ ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).2.1 hr), insert_ne (t := c) (fun he => hcDisj.2.1 (he ▸ hr)),
                insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr))]), hs2]
        have hd_3 : evalAmode ρ₃ ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).2.2 hr), insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hr)),
                insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hr))]), hd0]
        have hbytesNext : ∀ off, (k + 1) * w.bytes ≤ off → off < 16 →
            (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes).bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
            (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes).bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off) := by
          intro off hlo hhi
          have hge : k * w.bytes ≤ off := by have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          have hltOff : ∀ j < w.bytes, k * w.bytes + j < off := fun j hj => by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            omega
          constructor
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat (k * w.bytes)) vWrite (s1 + UInt64.ofNat off) w.bytes (fun j hj heq => safeAlias16_later hsafe1 (hltOff j hj) hhi (by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq))]
            exact (hbytes0 off hge hhi).1
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat (k * w.bytes)) vWrite (s2 + UInt64.ofNat off) w.bytes (fun j hj heq => safeAlias16_later hsafe2 (hltOff j hj) hhi (by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq))]
            exact (hbytes0 off hge hhi).2
        obtain ⟨hrm', hwm', hrw', hins', hout'⟩ :=
          hsafeR ρ₃ mem0 _ ctx ρ' mem' s1 s2 d op hop hs1_3 hs2_3 hd_3 hsafe1 hsafe2 hts'Disj
            (hmem3Perm.1.trans hrm0) (hmem3Perm.2.trans hwm0) hbytesNext hexTail
        refine ⟨hrm', hwm', ?_, ?_, ?_⟩
        · intro off hlo hhi
          by_cases hcur : off < (k + 1) * w.bytes
          · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have hj : off - k * w.bytes < w.bytes := by omega
            have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
            have hr01 := rangeAllowed_iff.mp hral1 (off - k * w.bytes) hj
            have hr02 := rangeAllowed_iff.mp hral2 (off - k * w.bytes) hj
            have hw0 := rangeAllowed_iff.mp hwal (off - k * w.bytes) hj
            rw [hrm0] at hr01 hr02; rw [hwm0] at hw0; rw [hoff]
            exact ⟨by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hr01,
                   by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hr02,
                   by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hw0⟩
          · have hlt' : off < (k + 1 + rem) * w.bytes := by
              have : k + 1 + rem = k + (rem + 1) := by omega
              rw [this]; exact hhi
            exact hrw' off (by omega) hlt'
        · intro i hi j hj
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              have hlt16 : k * w.bytes + j < 16 := by
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
              rw [hout' (d + UInt64.ofNat (k * w.bytes + j)) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj hlt16 (by omega) heq
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                omega)]
              rw [UInt64.ofNat_add, ← UInt64.add_assoc, writeLittle_bytes_inside mem _ _ w.bytes (width_bytes_le8 w) hj]
              simp only [vWrite, hread1Eq, hread2Eq]
          | succ i =>
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i (by omega) j hj
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega) (by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [← this]; exact h2))]
          apply writeLittle_bytes_outside'; intro j hj heq
          have heq' : z = d + UInt64.ofNat (k * w.bytes + j) := by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
          have hlt : k * w.bytes + j < (k + (rem + 1)) * w.bytes := by
            have : (k + (rem + 1)) * w.bytes = k * w.bytes + (rem + 1) * w.bytes := Nat.add_mul _ _ _
            have : w.bytes ≤ (rem + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega); omega
          exact hz (k * w.bytes + j) (by omega) hlt heq'
  | _, _ + 1, [], _, _, _, _, h => by simp [takeInterleavedBinMem] at h
  | _, _ + 1, [_], _, _, _, _, h => by simp [takeInterleavedBinMem] at h

private theorem takeInterleavedBinRegWide_step_inv {mn : X86.Mnemonic} {w : Width}
    {src1 src2 dst0 : Amode VReg} {k rem : Nat}
    {i1 i2 i3 : Inst VReg} {is1 seg : List (Inst VReg)} {ts : List VReg}
    {restInsts : List (Inst VReg)}
    (h : takeInterleavedBinRegWide mn w src1 src2 dst0 k (rem + 1) (i1 :: i2 :: i3 :: is1) = some (seg, ts, restInsts)) :
    ∃ a b c exp1 exp2 expD stInsts mTmp rest2 seg' ts',
      seg = i1 :: i2 :: i3 :: stInsts ++ seg' ∧
      ts = a :: b :: c :: mTmp ++ ts' ∧
      matchLoad? i1 = some (w, a, exp1) ∧ shiftAmode? src1 (k * w.bytes) = some exp1 ∧
      matchLoad? i2 = some (w, b, exp2) ∧ shiftAmode? src2 (k * w.bytes) = some exp2 ∧
      matchAluRR? i3 = some (mn, w, c, a, b) ∧
      shiftAmode? dst0 (k * w.bytes) = some expD ∧
      takeOneStore w expD c is1 = some (stInsts, mTmp, rest2) ∧
      takeInterleavedBinRegWide mn w src1 src2 dst0 (k + 1) rem rest2 = some (seg', ts', restInsts) := by
  simp only [takeInterleavedBinRegWide, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w1, a, s1a⟩, hm1, _, hg1, exp1, hsh1, _, hgS1,
    ⟨w2, b, s2a⟩, hm2, _, hg2, exp2, hsh2, _, hgS2,
    ⟨mn', w3, c, a', b'⟩, hm3, _, hg3,
    expD, hshD, ⟨stInsts, mTmp, rest2⟩, hst, ⟨seg', ts', rest'⟩, hrec, hret⟩ := h
  simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hgS1 hg2 hgS2 hg3
  split at hg1 <;> try cases hg1
  split at hgS1 <;> try cases hgS1
  split at hg2 <;> try cases hg2
  split at hgS2 <;> try cases hgS2
  split at hg3 <;> try cases hg3
  rename_i hw1 hs1e hw2 hs2e h3cond
  obtain ⟨⟨⟨hmnEq, hw3Eq⟩, haEq⟩, hbEq⟩ := h3cond
  cases hret; subst w1; subst s1a; subst w2; subst s2a; subst mn'; subst w3; subst a'; subst b'
  exact ⟨a, b, c, exp1, exp2, expD, stInsts, mTmp, rest2, seg', ts',
    rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hshD, hst, hrec⟩

private theorem exec_interleavedWideLane_congr {i1 i2 i3 : Inst VReg} {mn : X86.Mnemonic} {w : Width}
    {a b c : VReg} {exp1 exp2 expD : Amode VReg} {stInsts : List (Inst VReg)} {mTmp : List VReg}
    {src1 src2 dst0 : Amode VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm1 : matchLoad? i1 = some (w, a, exp1)) (hr1Regs : exp1.regs = src1.regs)
    (hm2 : matchLoad? i2 = some (w, b, exp2)) (hr2Regs : exp2.regs = src2.regs)
    (hm3 : matchAluRR? i3 = some (mn, w, c, a, b))
    (hrDRegs : expD.regs = dst0.regs)
    (hspecSt : ∀ ρ mem ctx ρ' mem' vx,
      ρ[c]? = some vx → (∀ m ∈ mTmp, m ∉ expD.regs) →
      execSeq ρ mem ctx stInsts = some (ρ', mem') →
      (∃ addr, evalAmode ρ ctx expD = some addr ∧ mem.write? w addr vx = .ok mem') ∧
      (∀ u, u ∉ mTmp → ρ'[u]? = ρ[u]?) ∧
      (∀ σ, σ[c]? = some vx → (∀ r ∈ expD.regs, ρ[r]? = σ[r]?) →
        ∃ σ', execSeq σ mem ctx stInsts = some (σ', mem') ∧ ∀ u, u ∉ mTmp → σ'[u]? = σ[u]?))
    (hba : a ≠ b)
    (haD : a ∉ src1.regs ∧ a ∉ src2.regs ∧ a ∉ dst0.regs)
    (hbD : b ∉ src1.regs ∧ b ∉ src2.regs ∧ b ∉ dst0.regs)
    (hcD : c ∉ src1.regs ∧ c ∉ src2.regs ∧ c ∉ dst0.regs)
    (hmD : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs)
    (hag : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]?)
    (hex : execSeq ρ mem ctx (i1 :: i2 :: i3 :: stInsts) = some (ρ', mem')) :
    (∀ u, u ≠ a → u ≠ b → u ≠ c → u ∉ mTmp → ρ'[u]? = ρ[u]?) ∧
    (∃ σ', execSeq σ mem ctx (i1 :: i2 :: i3 :: stInsts) = some (σ', mem') ∧
      ∀ u, u ≠ a → u ≠ b → u ≠ c → u ∉ mTmp → σ'[u]? = σ[u]?) := by
  simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, hexSt⟩ := hex
  obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
  obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hex2; subst mem₂
  obtain ⟨op, va, vb, hop, hra, hrb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hex3; subst mem₃
  dsimp only at hev2 hra hrb hexSt ⊢
  rw [insert_ne (Ne.symm hba)] at hra; simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra hrb
  subst va; subst vb
  obtain ⟨_, hfrSt, hcongrSt⟩ := hspecSt _ mem ctx ρ' mem' (w.truncate (op.eval (w.truncate v1) (w.truncate v2))) (by simp)
    (fun m hm => by rw [hrDRegs]; exact (hmD m hm).2.2) hexSt
  have hev1σ : exp1.evalV σ ctx = some addr1 := by
    rw [← evalAmode_eq_evalV] at hev1 ⊢
    rw [← evalAmode_congr (fun r hr => hag r (List.mem_append_left _ (List.mem_append_left _ (hr1Regs ▸ hr)))), hev1]
  have hex1σ := exec_load_fwd hm1 hev1σ hr1
  have hev2σ : exp2.evalV (σ.insert a (w.truncate v1)) ctx = some addr2 := by
    rw [← evalAmode_eq_evalV] at hev2 ⊢
    rw [← evalAmode_congr (ρ₁ := ρ.insert a (w.truncate v1)) (ρ₂ := σ.insert a (w.truncate v1)) (fun r hr => by
      have hr2' : r ∈ src2.regs := hr2Regs ▸ hr
      rw [insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr2')),
          insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr2'))]
      exact hag r (List.mem_append_left _ (List.mem_append_right _ hr2'))), hev2]
  have hex2σ := exec_load_fwd hm2 hev2σ hr2
  have hex3σ := exec_aluRR_fwd hm3 hop (σ := (σ.insert a (w.truncate v1)).insert b (w.truncate v2))
    (mem := mem) (ctx := ctx) (va := w.truncate v1) (vb := w.truncate v2)
    (by rw [insert_ne (Ne.symm hba)]; simp) (by simp)
  obtain ⟨σ', hexStσ, hfrStσ⟩ := hcongrSt
    (((σ.insert a (w.truncate v1)).insert b (w.truncate v2)).insert c (w.truncate (op.eval (w.truncate v1) (w.truncate v2))))
    (by simp) (fun r hr => by
    have hrD : r ∈ dst0.regs := hrDRegs ▸ hr
    rw [insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hrD)),
        insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hrD)),
        insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hrD)),
        insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hrD)),
        insert_ne (t := a) (fun he => haD.2.2 (he ▸ hrD)),
        insert_ne (t := a) (fun he => haD.2.2 (he ▸ hrD))]
    exact hag r (List.mem_append_right _ hrD))
  refine ⟨fun u hua hub huc hum => ?_, σ', ?_, fun u hua hub huc hum => ?_⟩
  · rw [hfrSt u hum, insert_ne (Ne.symm huc), insert_ne (Ne.symm hub), insert_ne (Ne.symm hua)]
  · rw [execSeq_cons hex1σ, execSeq_cons hex2σ, execSeq_cons hex3σ, hexStσ]
  · rw [hfrStσ u hum, insert_ne (Ne.symm huc), insert_ne (Ne.symm hub), insert_ne (Ne.symm hua)]

private theorem takeInterleavedBinRegWide_ok (mn : X86.Mnemonic) (w : Width) (src1 src2 dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is seg : List (Inst VReg)) (ts : List VReg) (rest : List (Inst VReg)),
      (k + rem) * w.bytes ≤ 16 →
      takeInterleavedBinRegWide mn w src1 src2 dst0 k rem is = some (seg, ts, rest) →
      is = seg ++ rest ∧ (rem > 0 → 3 ≤ seg.length) ∧ (∀ i ∈ seg, i.isCall = false) ∧
      (∀ ρ σ mem ctx ρ' mem',
        ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        (∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]?) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
        (∃ σ', execSeq σ mem ctx seg = some (σ', mem') ∧ ∀ u, u ∉ ts → σ'[u]? = σ[u]?)) ∧
      (∀ (ρ : Env) (mem0 mem : Memory) (ctx : Word) (ρ' : Env) (mem' : Memory) (s1 s2 d : Word) (op : X86.AluOp),
        mnToAluOp? mn = some op →
        evalAmode ρ ctx src1 = some s1 → evalAmode ρ ctx src2 = some s2 → evalAmode ρ ctx dst0 = some d →
        SafeAlias16 d s1 → SafeAlias16 d s2 →
        ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        mem.readable = mem0.readable → mem.writable = mem0.writable →
        (∀ off, k * w.bytes ≤ off → off < 16 →
          mem.bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
          mem.bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off)) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        mem'.readable = mem0.readable ∧ mem'.writable = mem0.writable ∧
        (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes →
          mem0.readable (s1 + UInt64.ofNat off) = true ∧
          mem0.readable (s2 + UInt64.ofNat off) = true ∧
          mem0.writable (d + UInt64.ofNat off) = true) ∧
        (∀ i, i < rem → ∀ j < w.bytes,
          mem'.bytes (d + UInt64.ofNat ((k + i) * w.bytes + j)) =
            byte64 (w.truncate (op.eval
              (w.truncate (mem0.read w (s1 + UInt64.ofNat ((k + i) * w.bytes))))
              (w.truncate (mem0.read w (s2 + UInt64.ofNat ((k + i) * w.bytes)))))) j) ∧
        (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + rem) * w.bytes → x ≠ d + UInt64.ofNat off) →
          mem'.bytes x = mem.bytes x))
  | k, 0, is, seg, ts, rest, _, h => by
      cases h
      refine ⟨rfl, fun h0 => by omega, by simp, ?_, ?_⟩
      · intro ρ σ mem ctx ρ' mem' _ _ _ hex; cases hex
        exact ⟨fun _ _ => rfl, ⟨σ, rfl, fun _ _ => rfl⟩⟩
      · intro ρ mem0 mem ctx ρ' mem' s1 s2 d op _ _ _ _ _ _ _ _ hrm hwm _ hex; cases hex
        exact ⟨hrm, hwm, fun _ h1 h2 => by simp at h2; omega, fun _ hi => by omega, fun _ _ => rfl⟩
  | k, rem + 1, i1 :: i2 :: i3 :: is1, seg, ts, rest, hbd, h => by
      obtain ⟨a, b, c, exp1, exp2, expD, stInsts, mTmp, rest2, seg', ts',
        rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hshD, hst, hrec⟩ := takeInterleavedBinRegWide_step_inv h
      simp only [List.cons_append]
      have hbd' : (k + 1 + rem) * w.bytes ≤ 16 := by
        have : k + 1 + rem = k + (rem + 1) := by omega
        simpa [this] using hbd
      obtain ⟨hspSt, _, hncSt, hspecSt⟩ := takeOneStore_spec hst
      obtain ⟨hspR, _, hncR, hcongrR, hsafeR⟩ :=
        takeInterleavedBinRegWide_ok mn w src1 src2 dst0 (k + 1) rem rest2 seg' ts' rest hbd' hrec
      have hi1Call : i1.isCall = false := by unfold matchLoad? at hm1; split at hm1 <;> try cases hm1 <;> rfl
      have hi2Call : i2.isCall = false := by unfold matchLoad? at hm2; split at hm2 <;> try cases hm2 <;> rfl
      have hi3Call : i3.isCall = false := by unfold matchAluRR? at hm3; split at hm3 <;> first | rfl | cases hm3
      obtain ⟨hexp1Regs, hsh1Eval⟩ := shiftAmode_spec hsh1
      obtain ⟨hexp2Regs, hsh2Eval⟩ := shiftAmode_spec hsh2
      obtain ⟨hexpDRegs, hshDEval⟩ := shiftAmode_spec hshD
      refine ⟨by rw [hspSt, hspR]; simp [List.append_assoc], fun _ => by simp,
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact hi3Call
              · rcases List.mem_append.mp hj with hj | hj
                · exact hncSt j hj
                · exact hncR j hj, ?_, ?_⟩
      · -- (1) Frame + slow-path congruence
        intro ρ σ mem ctx ρ' mem' hnod hdisj hag hex
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnod
        obtain ⟨⟨hba, _, _, _⟩, _, _, hnodMt⟩ := hnod
        have hnodTs' : ts'.Nodup := (List.nodup_append.mp hnodMt).2.1
        have haDisj := hdisj a (by simp)
        have hbDisj := hdisj b (by simp)
        have hcDisj := hdisj c (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))))
        have hts'Disj : ∀ t ∈ ts', t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht))))
        have hsplitLane : i1 :: i2 :: i3 :: (stInsts ++ seg') = (i1 :: i2 :: i3 :: stInsts) ++ seg' := rfl
        rw [hsplitLane] at hex
        obtain ⟨ρL, memL, hexLane, hexTail⟩ := execSeq_append_inv hex
        obtain ⟨hfrL, σL, hexLaneσ, hfrLσ⟩ :=
          exec_interleavedWideLane_congr hm1 hexp1Regs hm2 hexp2Regs hm3 hexpDRegs hspecSt
            hba haDisj hbDisj hcDisj hmDisj hag hexLane
        have hagL : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρL[r]? = σL[r]? := fun r hr => by
          have hr1 : r ≠ a ∧ r ≠ b ∧ r ≠ c ∧ r ∉ mTmp := by
            simp only [List.mem_append] at hr
            rcases hr with (h1 | h2) | h3
            · exact ⟨fun e => haDisj.1 (e ▸ h1), fun e => hbDisj.1 (e ▸ h1), fun e => hcDisj.1 (e ▸ h1), fun hm => (hmDisj r hm).1 h1⟩
            · exact ⟨fun e => haDisj.2.1 (e ▸ h2), fun e => hbDisj.2.1 (e ▸ h2), fun e => hcDisj.2.1 (e ▸ h2), fun hm => (hmDisj r hm).2.1 h2⟩
            · exact ⟨fun e => haDisj.2.2 (e ▸ h3), fun e => hbDisj.2.2 (e ▸ h3), fun e => hcDisj.2.2 (e ▸ h3), fun hm => (hmDisj r hm).2.2 h3⟩
          rw [hfrL r hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2,
              hfrLσ r hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2]
          exact hag r hr
        obtain ⟨hfrTail, σ', hexTailσ, hfrTailσ⟩ := hcongrR ρL σL memL ctx ρ' mem' hnodTs' hts'Disj hagL hexTail
        refine ⟨fun u hu => ?_, σ', ?_, fun u hu => ?_⟩
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTail u hu.2.2.2.2, hfrL u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1]
        · rw [hsplitLane, execSeq_append hexLaneσ, hexTailσ]
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTailσ u hu.2.2.2.2, hfrLσ u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1]
      · -- (2) SafeAlias16 memory equivalence
        intro ρ mem0 mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd0 hsafe1 hsafe2 hnod hdisj hrm0 hwm0 hbytes0 hex
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnod
        obtain ⟨⟨hba, _, _, _⟩, _, _, hnodMt⟩ := hnod
        have hnodTs' : ts'.Nodup := (List.nodup_append.mp hnodMt).2.1
        have haDisj := hdisj a (by simp)
        have hbDisj := hdisj b (by simp)
        have hcDisj := hdisj c (by simp)
        have hmDisj : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))))
        have hts'Disj : ∀ t ∈ ts', t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
          hdisj t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ht))))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, hexRest⟩ := hex
        obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hex2; subst mem₂
        obtain ⟨op', va, vb, hop', hra, hrb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hex3; subst mem₃
        rw [hop] at hop'; cases hop'
        rw [insert_ne (Ne.symm hba)] at hra; simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra hrb
        subst va; subst vb
        obtain ⟨ρ₄, mem₄, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, _⟩ :=
          hspecSt _ mem ctx ρ₄ mem₄ (w.truncate (op.eval (w.truncate v1) (w.truncate v2))) (by simp)
            (fun m hm => by rw [hexpDRegs]; exact (hmDisj m hm).2.2) hexSt
        have haddr1 : addr1 = s1 + UInt64.ofNat (k * w.bytes) := by
          have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
        subst haddr1
        have hs2' : evalAmode (ρ.insert a (w.truncate v1)) ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr))), hs2]
        have haddr2 : addr2 = s2 + UInt64.ofNat (k * w.bytes) := by
          have he := hsh2Eval (ρ.insert a (w.truncate v1)) ctx; rw [evalAmode_eq_evalV, hev2, hs2'] at he; simpa using he
        subst haddr2
        have hd3 : evalAmode (((ρ.insert a (w.truncate v1)).insert b (w.truncate v2)).insert c (w.truncate (op.eval (w.truncate v1) (w.truncate v2)))) ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hr)), insert_ne (t := b) (fun he => hbDisj.2.2 (he ▸ hr)),
                insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hr))]), hd0]
        have haddrD : addrD = d + UInt64.ofNat (k * w.bytes) := by
          have he := hshDEval (((ρ.insert a (w.truncate v1)).insert b (w.truncate v2)).insert c (w.truncate (op.eval (w.truncate v1) (w.truncate v2)))) ctx
          rw [hevD, hd3] at he; simpa using he
        subst haddrD
        obtain ⟨hral1, rfl⟩ := mem_read?_ok hr1
        obtain ⟨hral2, rfl⟩ := mem_read?_ok hr2
        obtain ⟨hwal, rfl⟩ := mem_write?_ok hw1
        have hread1Eq : mem.read w (s1 + UInt64.ofNat (k * w.bytes)) = mem0.read w (s1 + UInt64.ofNat (k * w.bytes)) := by
          apply mem_read_congr_range; intro j hj
          have hlt16 : k * w.bytes + j < 16 := by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using (hbytes0 (k * w.bytes + j) (by omega) hlt16).1
        have hread2Eq : mem.read w (s2 + UInt64.ofNat (k * w.bytes)) = mem0.read w (s2 + UInt64.ofNat (k * w.bytes)) := by
          apply mem_read_congr_range; intro j hj
          have hlt16 : k * w.bytes + j < 16 := by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          simpa [UInt64.add_assoc, UInt64.ofNat_add] using (hbytes0 (k * w.bytes + j) (by omega) hlt16).2
        let vWrite := w.truncate (op.eval (w.truncate (mem.read w (s1 + UInt64.ofNat (k * w.bytes)))) (w.truncate (mem.read w (s2 + UInt64.ofNat (k * w.bytes)))))
        have hmem4Perm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes
        have hs1_4 : evalAmode ρ₄ ctx src1 = some s1 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).1 hr), insert_ne (t := c) (fun he => hcDisj.1 (he ▸ hr)),
                insert_ne (t := b) (fun he => hbDisj.1 (he ▸ hr)), insert_ne (t := a) (fun he => haDisj.1 (he ▸ hr))]), hs1]
        have hs2_4 : evalAmode ρ₄ ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).2.1 hr), insert_ne (t := c) (fun he => hcDisj.2.1 (he ▸ hr)),
                insert_ne (t := b) (fun he => hbDisj.2.1 (he ▸ hr)), insert_ne (t := a) (fun he => haDisj.2.1 (he ▸ hr))]), hs2]
        have hd_4 : evalAmode ρ₄ ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmDisj r hm).2.2 hr), insert_ne (t := c) (fun he => hcDisj.2.2 (he ▸ hr)),
                insert_ne (t := b) (fun he => hbDisj.2.2 (he ▸ hr)), insert_ne (t := a) (fun he => haDisj.2.2 (he ▸ hr))]), hd0]
        have hbytesNext : ∀ off, (k + 1) * w.bytes ≤ off → off < 16 →
            (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes).bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
            (mem.writeLittle (d + UInt64.ofNat (k * w.bytes)) vWrite w.bytes).bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off) := by
          intro off hlo hhi
          have hge : k * w.bytes ≤ off := by have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
          have hltOff : ∀ j < w.bytes, k * w.bytes + j < off := fun j hj => by
            have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            omega
          constructor
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat (k * w.bytes)) vWrite (s1 + UInt64.ofNat off) w.bytes (fun j hj heq => safeAlias16_later hsafe1 (hltOff j hj) hhi (by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq))]
            exact (hbytes0 off hge hhi).1
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat (k * w.bytes)) vWrite (s2 + UInt64.ofNat off) w.bytes (fun j hj heq => safeAlias16_later hsafe2 (hltOff j hj) hhi (by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq))]
            exact (hbytes0 off hge hhi).2
        obtain ⟨hrm', hwm', hrw', hins', hout'⟩ :=
          hsafeR ρ₄ mem0 _ ctx ρ' mem' s1 s2 d op hop hs1_4 hs2_4 hd_4 hsafe1 hsafe2 hnodTs' hts'Disj
            (hmem4Perm.1.trans hrm0) (hmem4Perm.2.trans hwm0) hbytesNext hexTail
        refine ⟨hrm', hwm', ?_, ?_, ?_⟩
        · intro off hlo hhi
          by_cases hcur : off < (k + 1) * w.bytes
          · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
            have hj : off - k * w.bytes < w.bytes := by omega
            have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
            have hr01 := rangeAllowed_iff.mp hral1 (off - k * w.bytes) hj
            have hr02 := rangeAllowed_iff.mp hral2 (off - k * w.bytes) hj
            have hw0 := rangeAllowed_iff.mp hwal (off - k * w.bytes) hj
            rw [hrm0] at hr01 hr02; rw [hwm0] at hw0; rw [hoff]
            exact ⟨by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hr01,
                   by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hr02,
                   by simpa [UInt64.add_assoc, UInt64.ofNat_add] using hw0⟩
          · have hlt' : off < (k + 1 + rem) * w.bytes := by
              have : k + 1 + rem = k + (rem + 1) := by omega
              rw [this]; exact hhi
            exact hrw' off (by omega) hlt'
        · intro i hi j hj
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              have hlt16 : k * w.bytes + j < 16 := by
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                have : (k + 1) * w.bytes ≤ (k + (rem + 1)) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega
              rw [hout' (d + UInt64.ofNat (k * w.bytes + j)) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj hlt16 (by omega) heq
                have : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
                omega)]
              rw [UInt64.ofNat_add, ← UInt64.add_assoc, writeLittle_bytes_inside mem _ _ w.bytes (width_bytes_le8 w) hj]
              simp only [vWrite, hread1Eq, hread2Eq]
          | succ i =>
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i (by omega) j hj
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by
            have : k * w.bytes ≤ (k + 1) * w.bytes := Nat.mul_le_mul_right _ (by omega); omega) (by
            have : k + 1 + rem = k + (rem + 1) := by omega
            rw [← this]; exact h2))]
          apply writeLittle_bytes_outside'; intro j hj heq
          have heq' : z = d + UInt64.ofNat (k * w.bytes + j) := by simpa [UInt64.add_assoc, UInt64.ofNat_add] using heq
          have hlt : k * w.bytes + j < (k + (rem + 1)) * w.bytes := by
            have : (k + (rem + 1)) * w.bytes = k * w.bytes + (rem + 1) * w.bytes := Nat.add_mul _ _ _
            have : w.bytes ≤ (rem + 1) * w.bytes := Nat.le_mul_of_pos_left _ (by omega); omega
          exact hz (k * w.bytes + j) (by omega) hlt heq'
  | _, _ + 1, [], _, _, _, _, h => by simp [takeInterleavedBinRegWide] at h
  | _, _ + 1, [_], _, _, _, _, h => by simp [takeInterleavedBinRegWide] at h
  | _, _ + 1, [_, _], _, _, _, _, h => by simp [takeInterleavedBinRegWide] at h

/-- Step-inversion helper for `takeInterleavedBinRegByte` (keeps recursion shallow). -/
private theorem takeInterleavedBinRegByte_step_inv {mn : X86.Mnemonic} {src1 src2 dst0 : Amode VReg}
    {k rem : Nat} {i1 i2 i3 i4 : Inst VReg} {is seg rest : List (Inst VReg)} {ts : List VReg}
    (h : takeInterleavedBinRegByte mn src1 src2 dst0 k (rem + 1) (i1 :: i2 :: i3 :: i4 :: is) = some (seg, ts, rest)) :
    ∃ a b t c exp1 exp2 expD stInsts mTmp rest2 seg' ts',
      seg = i1 :: i2 :: i3 :: i4 :: stInsts ++ seg' ∧
      ts = a :: b :: t :: c :: mTmp ++ ts' ∧
      matchLoad? i1 = some (.w8, a, exp1) ∧ shiftAmode? src1 k = some exp1 ∧
      matchLoad? i2 = some (.w8, b, exp2) ∧ shiftAmode? src2 k = some exp2 ∧
      matchAluRR? i3 = some (mn, .w32, t, a, b) ∧
      matchMovzx8R? i4 = some (c, t) ∧
      shiftAmode? dst0 k = some expD ∧
      takeOneStore .w8 expD c is = some (stInsts, mTmp, rest2) ∧
      takeInterleavedBinRegByte mn src1 src2 dst0 (k + 1) rem rest2 = some (seg', ts', rest) := by
  simp only [takeInterleavedBinRegByte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨w1, a, s1⟩, hm1, _, hg1, exp1, hsh1, _, hgS1,
    ⟨w2, b, s2⟩, hm2, _, hg2, exp2, hsh2, _, hgS2,
    ⟨mn', w3, t, a', b'⟩, hm3, _, hg3,
    ⟨c, t'⟩, hm4, _, hg4,
    expD, hshD, ⟨stInsts, mTmp, rest2⟩, hst, ⟨seg', ts', rest'⟩, hrec, hret⟩ := h
  simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hgS1 hg2 hgS2 hg3 hg4
  split at hg1 <;> try cases hg1
  split at hgS1 <;> try cases hgS1
  split at hg2 <;> try cases hg2
  split at hgS2 <;> try cases hgS2
  split at hg3 <;> try cases hg3
  split at hg4 <;> try cases hg4
  rename_i hw1 hs1e hw2 hs2e h3cond htEq
  obtain ⟨⟨⟨hmnEq, hw3Eq⟩, haEq⟩, hbEq⟩ := h3cond
  cases hret; subst w1; subst s1; subst w2; subst s2; subst mn'; subst w3; subst a'; subst b'; subst t'
  exact ⟨a, b, t, c, exp1, exp2, expD, stInsts, mTmp, rest2, seg', ts',
    rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hm4, hshD, hst, hrec⟩

private theorem exec_interleavedByteLane_congr {i1 i2 i3 i4 : Inst VReg} {mn : X86.Mnemonic}
    {a b t c : VReg} {exp1 exp2 expD : Amode VReg} {stInsts : List (Inst VReg)} {mTmp : List VReg}
    {src1 src2 dst0 : Amode VReg} {ρ σ ρ' : Env} {mem mem' : Memory} {ctx : Word}
    (hm1 : matchLoad? i1 = some (.w8, a, exp1)) (hr1Regs : exp1.regs = src1.regs)
    (hm2 : matchLoad? i2 = some (.w8, b, exp2)) (hr2Regs : exp2.regs = src2.regs)
    (hm3 : matchAluRR? i3 = some (mn, .w32, t, a, b))
    (hm4 : matchMovzx8R? i4 = some (c, t))
    (hrDRegs : expD.regs = dst0.regs)
    (hspecSt : ∀ ρ mem ctx ρ' mem' vx,
      ρ[c]? = some vx → (∀ m ∈ mTmp, m ∉ expD.regs) →
      execSeq ρ mem ctx stInsts = some (ρ', mem') →
      (∃ addr, evalAmode ρ ctx expD = some addr ∧ mem.write? .w8 addr vx = .ok mem') ∧
      (∀ u, u ∉ mTmp → ρ'[u]? = ρ[u]?) ∧
      (∀ σ, σ[c]? = some vx → (∀ r ∈ expD.regs, ρ[r]? = σ[r]?) →
        ∃ σ', execSeq σ mem ctx stInsts = some (σ', mem') ∧ ∀ u, u ∉ mTmp → σ'[u]? = σ[u]?))
    (hba : a ≠ b)
    (haD : a ∉ src1.regs ∧ a ∉ src2.regs ∧ a ∉ dst0.regs)
    (hbD : b ∉ src1.regs ∧ b ∉ src2.regs ∧ b ∉ dst0.regs)
    (htD : t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs)
    (hcD : c ∉ src1.regs ∧ c ∉ src2.regs ∧ c ∉ dst0.regs)
    (hmD : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs)
    (hag : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]?)
    (hex : execSeq ρ mem ctx (i1 :: i2 :: i3 :: i4 :: stInsts) = some (ρ', mem')) :
    (∀ u, u ≠ a → u ≠ b → u ≠ t → u ≠ c → u ∉ mTmp → ρ'[u]? = ρ[u]?) ∧
    (∃ σ', execSeq σ mem ctx (i1 :: i2 :: i3 :: i4 :: stInsts) = some (σ', mem') ∧
      ∀ u, u ≠ a → u ≠ b → u ≠ t → u ≠ c → u ∉ mTmp → σ'[u]? = σ[u]?) := by
  simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, ⟨ρ₄, mem₄⟩, hex4, hexSt⟩ := hex
  obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
  obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hex2; subst mem₂
  obtain ⟨op, va, vb, hop, hra, hrb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hex3; subst mem₃
  dsimp only at hev2 hra hrb hex4 hexSt ⊢
  rw [insert_ne (Ne.symm hba)] at hra; simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra hrb
  subst va; subst vb
  obtain ⟨vt, hrt, rfl, hmem4⟩ := exec_movzx8R_inv hm4 hex4; subst mem₄
  simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hrt; subst vt
  let vc := Width.w8.truncate (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2)))
  obtain ⟨_, hfrSt, hcongrSt⟩ := hspecSt _ mem ctx ρ' mem' vc (by simp [vc])
    (fun m hm => by rw [hrDRegs]; exact (hmD m hm).2.2) hexSt
  have hev1σ : exp1.evalV σ ctx = some addr1 := by
    rw [← evalAmode_eq_evalV] at hev1 ⊢
    rw [← evalAmode_congr (fun r hr => hag r (List.mem_append_left _ (List.mem_append_left _ (hr1Regs ▸ hr)))), hev1]
  have hex1σ := exec_load_fwd hm1 hev1σ hr1
  have hev2σ : exp2.evalV (σ.insert a (Width.w8.truncate v1)) ctx = some addr2 := by
    rw [← evalAmode_eq_evalV] at hev2 ⊢
    rw [← evalAmode_congr (ρ₁ := ρ.insert a (Width.w8.truncate v1)) (ρ₂ := σ.insert a (Width.w8.truncate v1)) (fun r hr => by
      have hr2' : r ∈ src2.regs := hr2Regs ▸ hr
      rw [insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr2')),
          insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr2'))]
      exact hag r (List.mem_append_left _ (List.mem_append_right _ hr2'))), hev2]
  have hex2σ := exec_load_fwd hm2 hev2σ hr2
  have hex3σ := exec_aluRR_fwd hm3 hop (σ := (σ.insert a (Width.w8.truncate v1)).insert b (Width.w8.truncate v2))
    (mem := mem) (ctx := ctx) (va := Width.w8.truncate v1) (vb := Width.w8.truncate v2)
    (by rw [insert_ne (Ne.symm hba)]; simp) (by simp)
  have hex4σ := exec_movzx8R_fwd hm4
    (σ := ((σ.insert a (Width.w8.truncate v1)).insert b (Width.w8.truncate v2)).insert t (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2))))
    (mem := mem) (ctx := ctx) (va := Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2))) (by simp)
  obtain ⟨σ', hexStσ, hfrStσ⟩ := hcongrSt
    ((((σ.insert a (Width.w8.truncate v1)).insert b (Width.w8.truncate v2)).insert t
      (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2)))).insert c vc)
    (by simp [vc]) (fun r hr => by
    have hrD : r ∈ dst0.regs := hrDRegs ▸ hr
    rw [insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hrD)),
        insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hrD)),
        insert_ne (t := t) (fun he => htD.2.2 (he ▸ hrD)),
        insert_ne (t := t) (fun he => htD.2.2 (he ▸ hrD)),
        insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hrD)),
        insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hrD)),
        insert_ne (t := a) (fun he => haD.2.2 (he ▸ hrD)),
        insert_ne (t := a) (fun he => haD.2.2 (he ▸ hrD))]
    exact hag r (List.mem_append_right _ hrD))
  refine ⟨fun u hua hub hut huc hum => ?_, σ', ?_, fun u hua hub hut huc hum => ?_⟩
  · rw [hfrSt u hum, insert_ne (Ne.symm huc), insert_ne (Ne.symm hut), insert_ne (Ne.symm hub), insert_ne (Ne.symm hua)]
  · rw [execSeq_cons hex1σ, execSeq_cons hex2σ, execSeq_cons hex3σ, execSeq_cons hex4σ, hexStσ]
  · rw [hfrStσ u hum, insert_ne (Ne.symm huc), insert_ne (Ne.symm hut), insert_ne (Ne.symm hub), insert_ne (Ne.symm hua)]

private theorem takeInterleavedBinRegByte_ok (mn : X86.Mnemonic) (src1 src2 dst0 : Amode VReg) :
    ∀ (k rem : Nat) (is seg : List (Inst VReg)) (ts : List VReg) (rest : List (Inst VReg)),
      k + rem ≤ 16 →
      takeInterleavedBinRegByte mn src1 src2 dst0 k rem is = some (seg, ts, rest) →
      is = seg ++ rest ∧ (rem > 0 → 4 ≤ seg.length) ∧ (∀ i ∈ seg, i.isCall = false) ∧
      (∀ ρ σ mem ctx ρ' mem',
        ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        (∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]?) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        (∀ u, u ∉ ts → ρ'[u]? = ρ[u]?) ∧
        (∃ σ', execSeq σ mem ctx seg = some (σ', mem') ∧ ∀ u, u ∉ ts → σ'[u]? = σ[u]?)) ∧
      (∀ (ρ : Env) (mem0 mem : Memory) (ctx : Word) (ρ' : Env) (mem' : Memory) (s1 s2 d : Word) (op : X86.AluOp),
        mnToAluOp? mn = some op →
        evalAmode ρ ctx src1 = some s1 → evalAmode ρ ctx src2 = some s2 → evalAmode ρ ctx dst0 = some d →
        SafeAlias16 d s1 → SafeAlias16 d s2 →
        ts.Nodup → (∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs) →
        mem.readable = mem0.readable → mem.writable = mem0.writable →
        (∀ off, k ≤ off → off < 16 →
          mem.bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
          mem.bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off)) →
        execSeq ρ mem ctx seg = some (ρ', mem') →
        mem'.readable = mem0.readable ∧ mem'.writable = mem0.writable ∧
        (∀ off, k ≤ off → off < k + rem →
          mem0.readable (s1 + UInt64.ofNat off) = true ∧
          mem0.readable (s2 + UInt64.ofNat off) = true ∧
          mem0.writable (d + UInt64.ofNat off) = true) ∧
        (∀ i, i < rem →
          mem'.bytes (d + UInt64.ofNat (k + i)) =
            byte64 (Width.w8.truncate (Width.w32.truncate (op.eval
              (Width.w8.truncate (mem0.read .w8 (s1 + UInt64.ofNat (k + i))))
              (Width.w8.truncate (mem0.read .w8 (s2 + UInt64.ofNat (k + i))))))) 0) ∧
        (∀ x, (∀ off, k ≤ off → off < k + rem → x ≠ d + UInt64.ofNat off) →
          mem'.bytes x = mem.bytes x))
  | k, 0, is, seg, ts, rest, _, h => by
      cases h
      refine ⟨rfl, fun h0 => by omega, by simp, ?_, ?_⟩
      · intro ρ σ mem ctx ρ' mem' _ _ _ hex; cases hex
        exact ⟨fun _ _ => rfl, ⟨σ, rfl, fun _ _ => rfl⟩⟩
      · intro ρ mem0 mem ctx ρ' mem' s1 s2 d op _ _ _ _ _ _ _ _ hrm hwm _ hex; cases hex
        exact ⟨hrm, hwm, fun _ h1 h2 => by omega, fun _ hi => by omega, fun _ _ => rfl⟩
  | k, rem + 1, i1 :: i2 :: i3 :: i4 :: is1, seg, ts, rest, hbd, h => by
      obtain ⟨a, b, t, c, exp1, exp2, expD, stInsts, mTmp, rest2, seg', ts',
        rfl, rfl, hm1, hsh1, hm2, hsh2, hm3, hm4, hshD, hst, hrec⟩ := takeInterleavedBinRegByte_step_inv h
      simp only [List.cons_append]
      obtain ⟨hspSt, _, hncSt, hspecSt⟩ := takeOneStore_spec hst
      obtain ⟨hspR, _, hncR, hcongrR, hsafeR⟩ :=
        takeInterleavedBinRegByte_ok mn src1 src2 dst0 (k + 1) rem rest2 seg' ts' rest (by omega) hrec
      have hi1Call : i1.isCall = false := by unfold matchLoad? at hm1; split at hm1 <;> try cases hm1 <;> rfl
      have hi2Call : i2.isCall = false := by unfold matchLoad? at hm2; split at hm2 <;> try cases hm2 <;> rfl
      have hi3Call : i3.isCall = false := by unfold matchAluRR? at hm3; split at hm3 <;> first | rfl | cases hm3
      have hi4Call : i4.isCall = false := by unfold matchMovzx8R? at hm4; split at hm4 <;> try cases hm4 <;> rfl
      obtain ⟨hexp1Regs, hsh1Eval⟩ := shiftAmode_spec hsh1
      obtain ⟨hexp2Regs, hsh2Eval⟩ := shiftAmode_spec hsh2
      obtain ⟨hexpDRegs, hshDEval⟩ := shiftAmode_spec hshD
      refine ⟨by rw [hspSt, hspR]; simp [List.append_assoc], fun _ => by simp,
        fun j hj => by
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hi1Call
          · rcases List.mem_cons.mp hj with rfl | hj
            · exact hi2Call
            · rcases List.mem_cons.mp hj with rfl | hj
              · exact hi3Call
              · rcases List.mem_cons.mp hj with rfl | hj
                · exact hi4Call
                · rcases List.mem_append.mp hj with hj | hj
                  · exact hncSt j hj
                  · exact hncR j hj, ?_, ?_⟩
      · -- (1) Frame + slow-path congruence
        intro ρ σ mem ctx ρ' mem' hnod hdisj hag hex
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnod
        obtain ⟨⟨hba, _, _, _, _⟩, _, _, _, hnodMt⟩ := hnod
        have hnodTs' : ts'.Nodup := (List.nodup_append.mp hnodMt).2.1
        have haD := hdisj a (by simp)
        have hbD := hdisj b (by simp)
        have htD := hdisj t (by simp)
        have hcD := hdisj c (by simp)
        have hmD : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))))
        have hts'D : ∀ z ∈ ts', z ∉ src1.regs ∧ z ∉ src2.regs ∧ z ∉ dst0.regs := fun z hz =>
          hdisj z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz)))))
        have hsplitLane : i1 :: i2 :: i3 :: i4 :: (stInsts ++ seg') = (i1 :: i2 :: i3 :: i4 :: stInsts) ++ seg' := rfl
        rw [hsplitLane] at hex
        obtain ⟨ρL, memL, hexLane, hexTail⟩ := execSeq_append_inv hex
        obtain ⟨hfrL, σL, hexLaneσ, hfrLσ⟩ :=
          exec_interleavedByteLane_congr hm1 hexp1Regs hm2 hexp2Regs hm3 hm4 hexpDRegs hspecSt
            hba haD hbD htD hcD hmD hag hexLane
        have hagL : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρL[r]? = σL[r]? := fun r hr => by
          have hr1 : r ≠ a ∧ r ≠ b ∧ r ≠ t ∧ r ≠ c ∧ r ∉ mTmp := by
            simp only [List.mem_append] at hr
            rcases hr with (h1 | h2) | h3
            · exact ⟨fun e => haD.1 (e ▸ h1), fun e => hbD.1 (e ▸ h1), fun e => htD.1 (e ▸ h1), fun e => hcD.1 (e ▸ h1), fun hm => (hmD r hm).1 h1⟩
            · exact ⟨fun e => haD.2.1 (e ▸ h2), fun e => hbD.2.1 (e ▸ h2), fun e => htD.2.1 (e ▸ h2), fun e => hcD.2.1 (e ▸ h2), fun hm => (hmD r hm).2.1 h2⟩
            · exact ⟨fun e => haD.2.2 (e ▸ h3), fun e => hbD.2.2 (e ▸ h3), fun e => htD.2.2 (e ▸ h3), fun e => hcD.2.2 (e ▸ h3), fun hm => (hmD r hm).2.2 h3⟩
          rw [hfrL r hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2,
              hfrLσ r hr1.1 hr1.2.1 hr1.2.2.1 hr1.2.2.2.1 hr1.2.2.2.2]
          exact hag r hr
        obtain ⟨hfrTail, σ', hexTailσ, hfrTailσ⟩ := hcongrR ρL σL memL ctx ρ' mem' hnodTs' hts'D hagL hexTail
        refine ⟨fun u hu => ?_, σ', ?_, fun u hu => ?_⟩
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTail u hu.2.2.2.2.2, hfrL u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1]
        · rw [hsplitLane, execSeq_append hexLaneσ, hexTailσ]
        · simp only [List.mem_cons, List.mem_append, not_or] at hu
          rw [hfrTailσ u hu.2.2.2.2.2, hfrLσ u hu.1 hu.2.1 hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2.1]
      · -- (2) SafeAlias16 memory equivalence
        intro ρ mem0 mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd0 hsafe1 hsafe2 hnod hdisj hrm0 hwm0 hbytes0 hex
        simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or] at hnod
        obtain ⟨⟨hba, _, _, _, _⟩, _, _, _, hnodMt⟩ := hnod
        have hnodTs' : ts'.Nodup := (List.nodup_append.mp hnodMt).2.1
        have haD := hdisj a (by simp)
        have hbD := hdisj b (by simp)
        have htD := hdisj t (by simp)
        have hcD := hdisj c (by simp)
        have hmD : ∀ m ∈ mTmp, m ∉ src1.regs ∧ m ∉ src2.regs ∧ m ∉ dst0.regs := fun m hm =>
          hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))))
        have hts'D : ∀ z ∈ ts', z ∉ src1.regs ∧ z ∉ src2.regs ∧ z ∉ dst0.regs := fun z hz =>
          hdisj z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hz)))))
        simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
        obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, ⟨ρ₄, mem₄⟩, hex4, hexRest⟩ := hex
        obtain ⟨addr1, v1, hev1, hr1, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
        obtain ⟨addr2, v2, hev2, hr2, rfl, hmem2⟩ := exec_load_inv hm2 hex2; subst mem₂
        obtain ⟨op', va, vb, hop', hra, hrb, rfl, hmem3⟩ := exec_aluRR_inv hm3 hex3; subst mem₃
        rw [hop] at hop'; cases hop'
        rw [insert_ne (Ne.symm hba)] at hra; simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hra hrb
        subst va; subst vb
        obtain ⟨vt, hrt, rfl, hmem4⟩ := exec_movzx8R_inv hm4 hex4; subst mem₄
        simp only [Std.HashMap.getElem?_insert_self, Option.some.injEq] at hrt; subst vt
        obtain ⟨ρ₅, mem₅, hexSt, hexTail⟩ := execSeq_append_inv hexRest
        let vc := Width.w8.truncate (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2)))
        obtain ⟨⟨addrD, hevD, hw1⟩, hfrSt, _⟩ := hspecSt _ mem ctx ρ₅ mem₅ vc (by simp [vc])
          (fun m hm => by rw [hexpDRegs]; exact (hmD m hm).2.2) hexSt
        have haddr1 : addr1 = s1 + UInt64.ofNat k := by
          have he := hsh1Eval ρ ctx; rw [evalAmode_eq_evalV, hev1, hs1] at he; simpa using he
        subst haddr1
        have hs2' : evalAmode (ρ.insert a (Width.w8.truncate v1)) ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr))), hs2]
        have haddr2 : addr2 = s2 + UInt64.ofNat k := by
          have he := hsh2Eval (ρ.insert a (Width.w8.truncate v1)) ctx; rw [evalAmode_eq_evalV, hev2, hs2'] at he; simpa using he
        subst haddr2
        have hd4 : evalAmode
            ((((ρ.insert a (Width.w8.truncate v1)).insert b (Width.w8.truncate v2)).insert t
              (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2)))).insert c vc)
            ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hr)), insert_ne (t := t) (fun he => htD.2.2 (he ▸ hr)),
                insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hr)), insert_ne (t := a) (fun he => haD.2.2 (he ▸ hr))]), hd0]
        have haddrD : addrD = d + UInt64.ofNat k := by
          have he := hshDEval
            ((((ρ.insert a (Width.w8.truncate v1)).insert b (Width.w8.truncate v2)).insert t
              (Width.w32.truncate (op.eval (Width.w8.truncate v1) (Width.w8.truncate v2)))).insert c vc) ctx
          rw [hevD, hd4] at he; simpa using he
        subst haddrD
        obtain ⟨hral1, rfl⟩ := mem_read?_ok hr1
        obtain ⟨hral2, rfl⟩ := mem_read?_ok hr2
        obtain ⟨hwal, rfl⟩ := mem_write?_ok hw1
        have hread1Eq : mem.read .w8 (s1 + UInt64.ofNat k) = mem0.read .w8 (s1 + UInt64.ofNat k) := by
          apply mem_read_congr_range; intro j hj
          have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
          subst hj0; simpa using (hbytes0 k (Nat.le_refl _) (by omega)).1
        have hread2Eq : mem.read .w8 (s2 + UInt64.ofNat k) = mem0.read .w8 (s2 + UInt64.ofNat k) := by
          apply mem_read_congr_range; intro j hj
          have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
          subst hj0; simpa using (hbytes0 k (Nat.le_refl _) (by omega)).2
        have hmem5Perm := writeLittle_perms mem (d + UInt64.ofNat k) vc Width.w8.bytes
        have hs1_5 : evalAmode ρ₅ ctx src1 = some s1 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmD r hm).1 hr), insert_ne (t := c) (fun he => hcD.1 (he ▸ hr)),
                insert_ne (t := t) (fun he => htD.1 (he ▸ hr)), insert_ne (t := b) (fun he => hbD.1 (he ▸ hr)),
                insert_ne (t := a) (fun he => haD.1 (he ▸ hr))]), hs1]
        have hs2_5 : evalAmode ρ₅ ctx src2 = some s2 := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmD r hm).2.1 hr), insert_ne (t := c) (fun he => hcD.2.1 (he ▸ hr)),
                insert_ne (t := t) (fun he => htD.2.1 (he ▸ hr)), insert_ne (t := b) (fun he => hbD.2.1 (he ▸ hr)),
                insert_ne (t := a) (fun he => haD.2.1 (he ▸ hr))]), hs2]
        have hd_5 : evalAmode ρ₅ ctx dst0 = some d := by
          rw [evalAmode_congr (ρ₂ := ρ) (fun r hr => by
            rw [hfrSt r (fun hm => (hmD r hm).2.2 hr), insert_ne (t := c) (fun he => hcD.2.2 (he ▸ hr)),
                insert_ne (t := t) (fun he => htD.2.2 (he ▸ hr)), insert_ne (t := b) (fun he => hbD.2.2 (he ▸ hr)),
                insert_ne (t := a) (fun he => haD.2.2 (he ▸ hr))]), hd0]
        have hbytesNext : ∀ off, k + 1 ≤ off → off < 16 →
            (mem.writeLittle (d + UInt64.ofNat k) vc Width.w8.bytes).bytes (s1 + UInt64.ofNat off) = mem0.bytes (s1 + UInt64.ofNat off) ∧
            (mem.writeLittle (d + UInt64.ofNat k) vc Width.w8.bytes).bytes (s2 + UInt64.ofNat off) = mem0.bytes (s2 + UInt64.ofNat off) := by
          intro off hlo hhi
          constructor
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat k) vc (s1 + UInt64.ofNat off) Width.w8.bytes (fun j hj heq => by
              have hj0 : j = 0 := by change j < 1 at hj; omega
              subst hj0; exact safeAlias16_later (lo := k) hsafe1 (by omega) hhi (by simpa using heq))]
            exact (hbytes0 off (by omega) hhi).1
          · rw [writeLittle_bytes_outside' mem (d + UInt64.ofNat k) vc (s2 + UInt64.ofNat off) Width.w8.bytes (fun j hj heq => by
              have hj0 : j = 0 := by change j < 1 at hj; omega
              subst hj0; exact safeAlias16_later (lo := k) hsafe2 (by omega) hhi (by simpa using heq))]
            exact (hbytes0 off (by omega) hhi).2
        obtain ⟨hrm', hwm', hrw', hins', hout'⟩ :=
          hsafeR ρ₅ mem0 _ ctx ρ' mem' s1 s2 d op hop hs1_5 hs2_5 hd_5 hsafe1 hsafe2 hnodTs' hts'D
            (hmem5Perm.1.trans hrm0) (hmem5Perm.2.trans hwm0) hbytesNext hexTail
        refine ⟨hrm', hwm', ?_, ?_, ?_⟩
        · intro off hlo hhi
          by_cases hcur : off = k
          · subst hcur
            have hr01 := rangeAllowed_iff.mp hral1 0 (by decide)
            have hr02 := rangeAllowed_iff.mp hral2 0 (by decide)
            have hw0 := rangeAllowed_iff.mp hwal 0 (by decide)
            rw [hrm0] at hr01 hr02; rw [hwm0] at hw0
            exact ⟨by simpa using hr01, by simpa using hr02, by simpa using hw0⟩
          · exact hrw' off (by omega) (by omega)
        · intro i hi
          cases i with
          | zero =>
              simp only [Nat.add_zero]
              rw [hout' (d + UInt64.ofNat k) (fun off' h1 h2 heq => by
                have := uint64_add_ofNat_inj (by omega) (by omega) heq; omega)]
              have hwIn := writeLittle_bytes_inside mem (d + UInt64.ofNat k) vc Width.w8.bytes (by decide) (i := 0) (by decide)
              simpa [vc, hread1Eq, hread2Eq] using hwIn
          | succ i =>
              have hidx : k + (i + 1) = k + 1 + i := by omega
              rw [hidx]; exact hins' i (by omega)
        · intro z hz
          rw [hout' z (fun off h1 h2 => hz off (by omega) (by omega))]
          apply writeLittle_bytes_outside'; intro j hj heq
          have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
          subst hj0
          exact hz k (Nat.le_refl _) (by omega) (by simpa using heq)
  | _, _ + 1, [], _, _, _, _, h => by simp [takeInterleavedBinRegByte] at h
  | _, _ + 1, [_], _, _, _, _, h => by simp [takeInterleavedBinRegByte] at h
  | _, _ + 1, [_, _], _, _, _, _, h => by simp [takeInterleavedBinRegByte] at h
  | _, _ + 1, [_, _, _], _, _, _, _, h => by simp [takeInterleavedBinRegByte] at h

/-! ### Master Pass 2 matcher soundness (`matchInterleaved_sound`, `findInterleaved_spec`) -/

private theorem checkSrcs_cases (h : InterleavedHit) :
    h.checkSrcs = [] ∨ (∃ s, h.checkSrcs = [s]) ∨ (∃ s1 s2, h.checkSrcs = [s1, s2]) := by
  unfold InterleavedHit.checkSrcs
  cases h.src2 with
  | none =>
      by_cases h1 : (h.src1 == h.dst) = true
      · simp [h1]
      · simp [h1]
  | some s2 =>
      by_cases h1 : (h.src1 == h.dst) = true <;> by_cases h2 : (s2 == h.dst || s2 == h.src1) = true <;> simp [h1, h2]

private theorem checkSrcs_safe1 {h : InterleavedHit} {σ : Env} {ctx d s1 : Word}
    (hd : evalAmode σ ctx h.dst = some d) (hs1 : evalAmode σ ctx h.src1 = some s1)
    (hchk : ∀ src ∈ h.checkSrcs, ∀ d' s', evalAmode σ ctx h.dst = some d' → evalAmode σ ctx src = some s' →
      ∀ i < 16, ∀ j < 16, d' + UInt64.ofNat j ≠ s' + UInt64.ofNat i) :
    SafeAlias16 d s1 := by
  by_cases he : (h.src1 == h.dst) = true
  · have heq : h.src1 = h.dst := beq_iff_eq.mp he
    rw [heq, hd] at hs1; cases hs1; exact .inl rfl
  · refine .inr (hchk h.src1 ?_ d s1 hd hs1)
    unfold InterleavedHit.checkSrcs
    cases h.src2 with
    | none => simp [he]
    | some s2 => by_cases h2 : (s2 == h.dst || s2 == h.src1) = true <;> simp [he, h2]

private theorem checkSrcs_safe2 {h : InterleavedHit} {σ : Env} {ctx d s1 s2 : Word} {s2a : Amode VReg}
    (hs2eq : h.src2 = some s2a)
    (hd : evalAmode σ ctx h.dst = some d) (hs1 : evalAmode σ ctx h.src1 = some s1)
    (hs2 : evalAmode σ ctx s2a = some s2)
    (hchk : ∀ src ∈ h.checkSrcs, ∀ d' s', evalAmode σ ctx h.dst = some d' → evalAmode σ ctx src = some s' →
      ∀ i < 16, ∀ j < 16, d' + UInt64.ofNat j ≠ s' + UInt64.ofNat i) :
    SafeAlias16 d s2 := by
  by_cases h2d : (s2a == h.dst) = true
  · have heq : s2a = h.dst := beq_iff_eq.mp h2d
    rw [heq, hd] at hs2; cases hs2; exact .inl rfl
  · by_cases h21 : (s2a == h.src1) = true
    · have heq : s2a = h.src1 := beq_iff_eq.mp h21
      rw [heq, hs1] at hs2; cases hs2
      exact checkSrcs_safe1 hd hs1 hchk
    · refine .inr (hchk s2a ?_ d s2 hd hs2)
      unfold InterleavedHit.checkSrcs
      rw [hs2eq]
      have hor : (s2a == h.dst || s2a == h.src1) = false := by
        simp [Bool.eq_false_iff.mpr h2d, Bool.eq_false_iff.mpr h21]
      by_cases h1 : (h.src1 == h.dst) = true <;> simp [h1, hor]

private theorem shiftAmode_zero (a : Amode VReg) : shiftAmode? a 0 = some a := by
  unfold shiftAmode?
  have h1 : -(2147483648 : Int) ≤ a.disp.toInt := BitVec.le_toInt (x := a.disp.toBitVec)
  have h2 : a.disp.toInt ≤ 2147483647 := by
    have hlt := BitVec.toInt_lt (x := a.disp.toBitVec)
    change a.disp.toBitVec.toInt ≤ 2147483647
    omega
  have hcond : (-2147483648 ≤ a.disp.toInt && a.disp.toInt ≤ 2147483647) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  simp only [Int.natCast_zero, Int.add_zero, hcond, ↓reduceIte]
  congr 1; cases a; simp [Int32.ofInt_toInt]

/-- Master soundness theorem for Pass 2 (`matchInterleaved?`):
every matched interleaved window `h.seg` is non-empty and call-free, evaluates all
operand addressing modes, executes identically on the slow fallback path from any
congruent `σ`, and equals `Inst.exec σ mem ctx h.vecInst` whenever the runtime
guard checks in `h.checkSrcs` pass. -/
theorem matchInterleaved_sound {uses : NatMap Nat} {is : List (Inst VReg)} {h : InterleavedHit}
    (hm : matchInterleaved? uses is = some h) :
    is = h.seg ++ h.rest ∧
    h.seg ≠ [] ∧
    (∀ i ∈ h.seg, i.isCall = false) ∧
    (∀ u ∈ h.vecInst.uses, u ∉ h.dead) ∧
    (∀ src ∈ h.checkSrcs, ∀ u ∈ src.regs, u ∈ h.vecInst.uses) ∧
    ∀ ρ σ mem ctx ρ' mem',
      execSeq ρ mem ctx h.seg = some (ρ', mem') →
      (∀ u ∈ h.vecInst.uses, ρ[u]? = σ[u]?) →
      (∀ u, u ∉ h.dead → ρ'[u]? = ρ[u]?) ∧
      (∃ d, evalAmode σ ctx h.dst = some d ∧
        ∀ src ∈ h.checkSrcs, ∃ s, evalAmode σ ctx src = some s) ∧
      (∃ σ', execSeq σ mem ctx h.seg = some (σ', mem') ∧ ∀ u, u ∉ h.dead → σ'[u]? = σ[u]?) ∧
      ((∀ src ∈ h.checkSrcs, ∀ d s, evalAmode σ ctx h.dst = some d → evalAmode σ ctx src = some s →
          ∀ i < 16, ∀ j < 16, d + UInt64.ofNat j ≠ s + UInt64.ofNat i) →
        Inst.exec σ mem ctx h.vecInst = some (σ, mem')) := by
  have hchkSub : ∀ h0 : InterleavedHit, ∀ src ∈ h0.checkSrcs, ∀ u ∈ src.regs, u ∈ h0.vecInst.uses := by
    intro h0 src hsrc u hu
    unfold InterleavedHit.checkSrcs at hsrc
    cases hs2 : h0.src2 with
    | none =>
        rw [hs2] at hsrc
        by_cases h1 : (h0.src1 == h0.dst) = true
        · simp [h1] at hsrc
        · simp [h1] at hsrc; subst hsrc; simp [InterleavedHit.vecInst, Inst.uses, hu]
    | some s2 =>
        rw [hs2] at hsrc
        by_cases h1 : (h0.src1 == h0.dst) = true <;> by_cases h2 : (s2 == h0.dst || s2 == h0.src1) = true <;>
          simp [h1, h2] at hsrc
        · subst hsrc; simp [InterleavedHit.vecInst, Inst.uses, hs2, hu]
        · subst hsrc; simp [InterleavedHit.vecInst, Inst.uses, hs2, hu]
        · rcases hsrc with rfl | rfl <;> simp [InterleavedHit.vecInst, Inst.uses, hs2, hu]
  unfold matchInterleaved? at hm
  -- 1. tryInterleavedCopy16
  cases hc : tryInterleavedCopy16 uses is with
  | some h0 =>
      rw [hc] at hm; cases hm
      unfold tryInterleavedCopy16 at hc
      cases is with
      | nil => simp at hc
      | cons i0 rest0 =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
          obtain ⟨⟨w, x0, src0⟩, hm0, ⟨ws, dst0⟩, _, _, hg1, ⟨seg, ts, rest⟩, htk, _, hg2, hret⟩ := hc
          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
          split at hg1 <;> try cases hg1
          split at hg2 <;> try cases hg2
          rename_i hws htok
          cases hret
          obtain ⟨_, hdisjAll⟩ := tempsOk_spec htok
          have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
          have hpos : laneCount w > 0 := by cases w <;> decide
          obtain ⟨hsp, hne, hnc, hcongr, hsafe⟩ :=
            takeInterleavedCopy_ok w src0 dst0 0 (laneCount w) (i0 :: rest0) seg ts rest hbd htk
          have hdisj : ∀ t ∈ ts, t ∉ src0.regs ∧ t ∉ dst0.regs := fun t ht =>
            ⟨fun h1 => hdisjAll t ht (List.mem_append_left _ h1), fun h2 => hdisjAll t ht (List.mem_append_right _ h2)⟩
          refine ⟨hsp, hne hpos, hnc,
            fun u hu ht => by
              simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.map_none,
                Option.getD_some, Option.getD_none, List.append_nil, List.mem_append] at hu
              rcases hu with hu | hu
              · exact (hdisj u ht).2 hu
              · exact (hdisj u ht).1 hu,
            hchkSub _, ?_⟩
          intro ρ σ mem ctx ρ' mem' hex hag
          have hagSD : ∀ r ∈ src0.regs ++ dst0.regs, ρ[r]? = σ[r]? := fun r hr =>
            hag r (by
              simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.map_none,
                Option.getD_some, Option.getD_none, List.append_nil, List.mem_append]
              rcases List.mem_append.mp hr with h1 | h2
              · exact .inr h1
              · exact .inl h2)
          obtain ⟨hfr, σ', hexσ, hfrσ⟩ := hcongr ρ σ mem ctx ρ' mem' hdisj hagSD hex
          -- Extract `s` and `d` from the first lane of `seg`
          have hsd : ∃ s d, evalAmode ρ ctx src0 = some s ∧ evalAmode ρ ctx dst0 = some d := by
            have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
            obtain ⟨n, hn⟩ := hl
            rw [hn] at htk
            simp only [takeInterleavedCopy, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
            obtain ⟨⟨w1, x1, s1⟩, hm1, _, hg1', expS, hshS, _, hgS', expD, hshD,
              ⟨stInsts, mTmp, rest2⟩, hst1, ⟨seg', ts', rest'⟩, _, hret'⟩ := htk
            simp only [guard, pure, beq_iff_eq] at hg1' hgS'
            split at hg1' <;> try cases hg1'
            split at hgS' <;> try cases hgS'
            cases hret'
            rw [Nat.zero_mul, shiftAmode_zero] at hshS hshD
            cases hshS; cases hshD; subst s1; subst w1
            obtain ⟨_, _, _, hspecSt⟩ := takeOneStore_spec hst1
            simp only [List.cons_append, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
            obtain ⟨⟨ρ₁, mem₁⟩, hex1, hexRest⟩ := hex
            obtain ⟨s, v, hevS, _, rfl, hmem1⟩ := exec_load_inv hm1 hex1; subst mem₁
            obtain ⟨ρ₂, mem₂, hexSt, _⟩ := execSeq_append_inv hexRest
            obtain ⟨⟨d, hevD, _⟩, _, _⟩ := hspecSt _ mem ctx ρ₂ mem₂ (w.truncate v) (by simp)
              (fun m hm => (hdisj m (List.mem_cons_of_mem _ (List.mem_append_left _ hm))).2) hexSt
            have hd0 : evalAmode ρ ctx dst0 = some d := by
              rw [← hevD]; apply evalAmode_congr; intro r hr
              exact (insert_ne (t := x1) (fun he => (hdisj x1 (by simp)).2 (he ▸ hr))).symm
            exact ⟨s, d, by rwa [evalAmode_eq_evalV], hd0⟩
          obtain ⟨s, d, hs, hd⟩ := hsd
          have hsσ : evalAmode σ ctx src0 = some s := by
            rw [← hs]; apply evalAmode_congr; intro r hr; exact (hagSD r (List.mem_append_left _ hr)).symm
          have hdσ : evalAmode σ ctx dst0 = some d := by
            rw [← hd]; apply evalAmode_congr; intro r hr; exact (hagSD r (List.mem_append_right _ hr)).symm
          refine ⟨hfr, ⟨d, hdσ, fun src hsrc => ?_⟩, ⟨σ', hexσ, hfrσ⟩, fun hchk => ?_⟩
          · unfold InterleavedHit.checkSrcs at hsrc; dsimp only at hsrc
            by_cases he : (src0 == dst0) = true
            · simp [he] at hsrc
            · simp [he] at hsrc; subst hsrc; exact ⟨s, hsσ⟩
          · have hsafe1 : SafeAlias16 d s := checkSrcs_safe1 hdσ hsσ hchk
            obtain ⟨hrm, hwm, hrw, hins, hout⟩ :=
              hsafe ρ mem mem ctx ρ' mem' s d hs hd hsafe1 hdisj rfl rfl (fun _ _ _ => rfl) hex
            have hrd16 : Memory.rangeAllowed mem.readable s 16 = true :=
              rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
            have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
              rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2
            have hmemEq : mem' = mem.write128 d (mem.read128 s) := by
              apply mem_eq_write128 (w := w) hrm hwm
              · intro i hi j hj
                have hlt16 : i * w.bytes + j < 16 := by
                  have hmul := laneCount_mul_bytes w
                  have : (i + 1) * w.bytes ≤ laneCount w * w.bytes := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at this; omega
                have h1 := hins i hi j hj; simp only [Nat.zero_add] at h1
                rw [h1, read128_vecByte mem s hlt16]
              · intro x hx
                exact hout x (fun off _ hoff => hx off (by simpa [laneCount_mul_bytes] using hoff))
            simp [InterleavedHit.vecInst, Inst.exec, hdσ, hsσ, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd16, hwr16, hmemEq]
  | none =>
      rw [hc] at hm
      -- 2. tryInterleavedBinMem16
      cases hbm : tryInterleavedBinMem16 uses is with
      | some h0 =>
          rw [hbm] at hm; cases hm
          unfold tryInterleavedBinMem16 at hbm
          cases is with
          | nil => simp at hbm
          | cons i0 rest0 =>
              cases rest0 with
              | nil => simp at hbm
              | cons i1 rest1 =>
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hbm
                  obtain ⟨⟨w, x0, src1⟩, hm0, _, hgW, ⟨mn, w2, c0, a0, src2⟩, hm1, _, hgW2,
                    vop, hvop, ⟨ws, dst0⟩, _, _, hgDs, ⟨seg, ts, rest⟩, htk, _, hgTok, hret⟩ := hbm
                  simp only [guard, pure, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hgW hgW2 hgDs hgTok
                  split at hgW <;> try cases hgW
                  split at hgW2 <;> try cases hgW2
                  split at hgDs <;> try cases hgDs
                  split at hgTok <;> try cases hgTok
                  rename_i hw6432 hwEq _ htok
                  subst w2; cases hret
                  obtain ⟨_, hdisjAll⟩ := tempsOk_spec htok
                  have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
                  have hpos : laneCount w > 0 := by cases w <;> decide
                  obtain ⟨hsp, hlen2, hnc, hcongr, hsafe⟩ :=
                    takeInterleavedBinMem_ok mn w src1 src2 dst0 0 (laneCount w) (i0 :: i1 :: rest1) seg ts rest hbd htk
                  have hne : seg ≠ [] := by intro he; rw [he] at hlen2; have := hlen2 hpos; simp at this
                  have hdisj : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
                    ⟨fun h1 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_left _ h1)),
                     fun h2 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_right _ h2)),
                     fun h3 => hdisjAll t ht (List.mem_append_right _ h3)⟩
                  refine ⟨hsp, hne, hnc,
                    fun u hu ht => by
                      simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                      rcases hu with (hu | hu) | hu
                      · exact (hdisj u ht).2.2 hu
                      · exact (hdisj u ht).1 hu
                      · exact (hdisj u ht).2.1 hu,
                    hchkSub _, ?_⟩
                  intro ρ σ mem ctx ρ' mem' hex hag
                  have hagSD : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]? := fun r hr =>
                    hag r (by
                      simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hr ⊢
                      rcases hr with (h1 | h2) | h3
                      · exact .inl (.inr h1)
                      · exact .inr h2
                      · exact .inl (.inl h3))
                  obtain ⟨hfr, σ', hexσ, hfrσ⟩ := hcongr ρ σ mem ctx ρ' mem' hdisj hagSD hex
                  have hsd : ∃ op s1 s2 d, mnToAluOp? mn = some op ∧
                      evalAmode ρ ctx src1 = some s1 ∧ evalAmode ρ ctx src2 = some s2 ∧ evalAmode ρ ctx dst0 = some d := by
                    have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
                    obtain ⟨n, hn⟩ := hl
                    rw [hn] at htk
                    simp only [takeInterleavedBinMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
                    obtain ⟨⟨w1, a1, s1a⟩, hm1', _, hg1', exp1, hsh1, _, hgS1',
                      ⟨mn', w2', c1, a1', s2a⟩, hm2', _, hg2', exp2, hsh2, _, hgS2',
                      expD, hshD, ⟨stInsts, mTmp, rest2⟩, hst1, ⟨seg', ts', rest'⟩, _, hret'⟩ := htk
                    simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1' hgS1' hg2' hgS2'
                    split at hg1' <;> try cases hg1'
                    split at hgS1' <;> try cases hgS1'
                    split at hg2' <;> try cases hg2'
                    split at hgS2' <;> try cases hgS2'
                    rename_i _ _ h2c _; obtain ⟨⟨hmn', hw2'⟩, ha1'⟩ := h2c
                    cases hret'
                    rw [Nat.zero_mul, shiftAmode_zero] at hsh1 hsh2 hshD
                    cases hsh1; cases hsh2; cases hshD; subst w1; subst s1a; subst mn'; subst w2'; subst a1'; subst s2a
                    obtain ⟨_, _, _, hspecSt⟩ := takeOneStore_spec hst1
                    simp only [List.cons_append, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
                    obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, hexRest⟩ := hex
                    obtain ⟨s1, v1, hev1, _, rfl, hmem1⟩ := exec_load_inv hm1' hex1; subst mem₁
                    obtain ⟨op, s2, va, v2, hop, _, hev2, _, rfl, hmem2⟩ := exec_aluRM_inv hm2' hex2; subst mem₂
                    obtain ⟨ρ₃, mem₃, hexSt, _⟩ := execSeq_append_inv hexRest
                    obtain ⟨⟨d, hevD, _⟩, _, _⟩ := hspecSt _ mem ctx ρ₃ mem₃ _ Std.HashMap.getElem?_insert_self
                      (fun m hm => (hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))).2.2) hexSt
                    have hs20 : evalAmode ρ ctx src2 = some s2 := by
                      rw [← evalAmode_eq_evalV] at hev2
                      rw [← hev2]; apply evalAmode_congr; intro r hr
                      exact (insert_ne (t := a1) (fun he => (hdisj a1 (by simp)).2.1 (he ▸ hr))).symm
                    have hd0 : evalAmode ρ ctx dst0 = some d := by
                      rw [← hevD]; apply evalAmode_congr; intro r hr
                      rw [insert_ne (t := c1) (fun he => (hdisj c1 (by simp)).2.2 (he ▸ hr)),
                          insert_ne (t := a1) (fun he => (hdisj a1 (by simp)).2.2 (he ▸ hr))]
                    exact ⟨op, s1, s2, d, hop, by rwa [evalAmode_eq_evalV], hs20, hd0⟩
                  obtain ⟨op, s1, s2, d, hop, hs1, hs2, hd⟩ := hsd
                  have hs1σ : evalAmode σ ctx src1 = some s1 := by
                    rw [← hs1]; apply evalAmode_congr; intro r hr
                    exact (hagSD r (List.mem_append_left _ (List.mem_append_left _ hr))).symm
                  have hs2σ : evalAmode σ ctx src2 = some s2 := by
                    rw [← hs2]; apply evalAmode_congr; intro r hr
                    exact (hagSD r (List.mem_append_left _ (List.mem_append_right _ hr))).symm
                  have hdσ : evalAmode σ ctx dst0 = some d := by
                    rw [← hd]; apply evalAmode_congr; intro r hr
                    exact (hagSD r (List.mem_append_right _ hr)).symm
                  refine ⟨hfr, ⟨d, hdσ, fun src hsrc => ?_⟩, ⟨σ', hexσ, hfrσ⟩, fun hchk => ?_⟩
                  · unfold InterleavedHit.checkSrcs at hsrc; dsimp only at hsrc
                    by_cases h1 : (src1 == dst0) = true <;> by_cases h2 : (src2 == dst0 || src2 == src1) = true <;>
                      simp [h1, h2] at hsrc
                    · subst hsrc; exact ⟨s2, hs2σ⟩
                    · subst hsrc; exact ⟨s1, hs1σ⟩
                    · rcases hsrc with rfl | rfl
                      · exact ⟨s1, hs1σ⟩
                      · exact ⟨s2, hs2σ⟩
                  · have hsafe1 : SafeAlias16 d s1 := checkSrcs_safe1 hdσ hs1σ hchk
                    have hsafe2 : SafeAlias16 d s2 := checkSrcs_safe2 rfl hdσ hs1σ hs2σ hchk
                    obtain ⟨hrm, hwm, hrw, hins, hout⟩ :=
                      hsafe ρ mem mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd hsafe1 hsafe2 hdisj rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) hex
                    have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                      rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                    have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                      rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2.1
                    have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                      rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2.2
                    have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                      apply mem_eq_write128 (w := w) hrm hwm
                      · intro i hi j hj
                        have h1 := hins i hi j hj; simp only [Nat.zero_add] at h1
                        rw [h1]; exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                      · intro x hx
                        exact hout x (fun off _ hoff => hx off (by simpa [laneCount_mul_bytes] using hoff))
                    have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                      cases w <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                    rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                      simp [InterleavedHit.vecInst, Inst.exec, hdσ, hs1σ, hs2σ, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
      | none =>
          rw [hbm] at hm
          -- 3. tryInterleavedBinReg16
          unfold tryInterleavedBinReg16 at hm
          cases is with
          | nil => simp at hm
          | cons i0 rest0 =>
              cases rest0 with
              | nil => simp at hm
              | cons i1 rest1 =>
                  cases rest1 with
                  | nil => simp at hm
                  | cons i2 rest2 =>
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
                      obtain ⟨⟨w, x0, src1⟩, hm0, ⟨w2, y0, src2⟩, hm1, _, hgW2,
                        ⟨mn, w3, c0, a0, b0⟩, hm2, vop, hvop, ⟨ws, dst0⟩, _, _, hgDs, hif⟩ := hm
                      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hgW2 hgDs
                      split at hgW2 <;> try cases hgW2
                      split at hgDs <;> try cases hgDs
                      subst w2
                      have hwCases : w = .w8 ∨ w = .w64 ∨ w = .w32 := by
                        unfold matchLoad? at hm0; split at hm0 <;> try cases hm0
                        · exact .inr (.inl rfl)
                        · exact .inr (.inr rfl)
                        · exact .inl rfl
                      rcases hwCases with rfl | hw6432
                      · -- Byte interleaved (`.w8` × 16)
                        simp only [beq_self_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hif
                        obtain ⟨⟨seg, ts, rest⟩, htk, _, hgTok, hret⟩ := hif
                        simp only [guard, pure] at hgTok; split at hgTok <;> try cases hgTok
                        rename_i htok; cases hret
                        obtain ⟨hnod, hdisjAll⟩ := tempsOk_spec htok
                        obtain ⟨hsp, hlen4, hnc, hcongr, hsafe⟩ :=
                          takeInterleavedBinRegByte_ok mn src1 src2 dst0 0 16 (i0 :: i1 :: i2 :: rest2) seg ts rest (by omega) htk
                        have hne : seg ≠ [] := by intro he; rw [he] at hlen4; have := hlen4 (by decide); simp at this
                        have hdisj : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
                          ⟨fun h1 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_left _ h1)),
                           fun h2 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_right _ h2)),
                           fun h3 => hdisjAll t ht (List.mem_append_right _ h3)⟩
                        refine ⟨hsp, hne, hnc,
                          fun u hu ht => by
                            simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                            rcases hu with (hu | hu) | hu
                            · exact (hdisj u ht).2.2 hu
                            · exact (hdisj u ht).1 hu
                            · exact (hdisj u ht).2.1 hu,
                          hchkSub _, ?_⟩
                        intro ρ σ mem ctx ρ' mem' hex hag
                        have hagSD : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]? := fun r hr =>
                          hag r (by
                            simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hr ⊢
                            rcases hr with (h1 | h2) | h3
                            · exact .inl (.inr h1)
                            · exact .inr h2
                            · exact .inl (.inl h3))
                        obtain ⟨hfr, σ', hexσ, hfrσ⟩ := hcongr ρ σ mem ctx ρ' mem' hnod hdisj hagSD hex
                        have hsd : ∃ op s1 s2 d, mnToAluOp? mn = some op ∧
                            evalAmode ρ ctx src1 = some s1 ∧ evalAmode ρ ctx src2 = some s2 ∧ evalAmode ρ ctx dst0 = some d := by
                          rcases rest2 with _ | ⟨i3, rest3⟩
                          · simp [takeInterleavedBinRegByte] at htk
                          · obtain ⟨a1, b1, t1, c1, exp1, exp2, expD, stInsts, mTmp, _, _, _,
                              hsegEq, htsEq, hm1', hsh1, hm2', hsh2, hm3', hm4', hshD, hst1, _⟩ :=
                              takeInterleavedBinRegByte_step_inv htk
                            rw [shiftAmode_zero] at hsh1 hsh2 hshD; cases hsh1; cases hsh2; cases hshD
                            obtain ⟨_, _, _, hspecSt⟩ := takeOneStore_spec hst1
                            rw [hsegEq] at hex
                            simp only [List.cons_append, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
                            obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, ⟨ρ₄, mem₄⟩, hex4, hexRest⟩ := hex
                            obtain ⟨s1, v1, hev1, _, rfl, hmem1⟩ := exec_load_inv hm1' hex1; subst mem₁
                            obtain ⟨s2, v2, hev2, _, rfl, hmem2⟩ := exec_load_inv hm2' hex2; subst mem₂
                            obtain ⟨op, _, _, hop, _, _, rfl, hmem3⟩ := exec_aluRR_inv hm3' hex3; subst mem₃
                            obtain ⟨_, _, rfl, hmem4⟩ := exec_movzx8R_inv hm4' hex4; subst mem₄
                            obtain ⟨ρ₅, mem₅, hexSt, _⟩ := execSeq_append_inv hexRest
                            have ha1D := hdisj a1 (by rw [htsEq]; simp)
                            have hb1D := hdisj b1 (by rw [htsEq]; simp)
                            have ht1D := hdisj t1 (by rw [htsEq]; simp)
                            have hc1D := hdisj c1 (by rw [htsEq]; simp)
                            obtain ⟨⟨d, hevD, _⟩, _, _⟩ := hspecSt _ mem ctx ρ₅ mem₅ _ Std.HashMap.getElem?_insert_self
                              (fun m hm => (hdisj m (by rw [htsEq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))))).2.2) hexSt
                            have hs20 : evalAmode ρ ctx src2 = some s2 := by
                              rw [← evalAmode_eq_evalV] at hev2
                              rw [← hev2]; apply evalAmode_congr; intro r hr
                              exact (insert_ne (t := a1) (fun he => ha1D.2.1 (he ▸ hr))).symm
                            have hd0 : evalAmode ρ ctx dst0 = some d := by
                              rw [← hevD]; apply evalAmode_congr; intro r hr
                              rw [insert_ne (t := c1) (fun he => hc1D.2.2 (he ▸ hr)), insert_ne (t := t1) (fun he => ht1D.2.2 (he ▸ hr)),
                                  insert_ne (t := b1) (fun he => hb1D.2.2 (he ▸ hr)), insert_ne (t := a1) (fun he => ha1D.2.2 (he ▸ hr))]
                            exact ⟨op, s1, s2, d, hop, by rwa [evalAmode_eq_evalV], hs20, hd0⟩
                        obtain ⟨op, s1, s2, d, hop, hs1, hs2, hd⟩ := hsd
                        have hs1σ : evalAmode σ ctx src1 = some s1 := by
                          rw [← hs1]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_left _ (List.mem_append_left _ hr))).symm
                        have hs2σ : evalAmode σ ctx src2 = some s2 := by
                          rw [← hs2]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_left _ (List.mem_append_right _ hr))).symm
                        have hdσ : evalAmode σ ctx dst0 = some d := by
                          rw [← hd]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_right _ hr)).symm
                        refine ⟨hfr, ⟨d, hdσ, fun src hsrc => ?_⟩, ⟨σ', hexσ, hfrσ⟩, fun hchk => ?_⟩
                        · unfold InterleavedHit.checkSrcs at hsrc; dsimp only at hsrc
                          by_cases h1 : (src1 == dst0) = true <;> by_cases h2 : (src2 == dst0 || src2 == src1) = true <;>
                            simp [h1, h2] at hsrc
                          · subst hsrc; exact ⟨s2, hs2σ⟩
                          · subst hsrc; exact ⟨s1, hs1σ⟩
                          · rcases hsrc with rfl | rfl
                            · exact ⟨s1, hs1σ⟩
                            · exact ⟨s2, hs2σ⟩
                        · have hsafe1 : SafeAlias16 d s1 := checkSrcs_safe1 hdσ hs1σ hchk
                          have hsafe2 : SafeAlias16 d s2 := checkSrcs_safe2 rfl hdσ hs1σ hs2σ hchk
                          obtain ⟨hrm, hwm, hrw, hins, hout⟩ :=
                            hsafe ρ mem mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd hsafe1 hsafe2 hnod hdisj rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) hex
                          have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) hoff).1
                          have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) hoff).2.1
                          have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) hoff).2.2
                          have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                            apply mem_eq_write128 (w := .w8) hrm hwm
                            · intro i hi j hj
                              have hj0 : j = 0 := by simp [Width.bytes] at hj; omega
                              subst hj0
                              have hi16 : i < 16 := by simpa [laneCount] using hi
                              have h1 := hins i hi16; simp only [Nat.zero_add] at h1
                              simp only [Width.bytes, Nat.mul_one, Nat.add_zero]
                              rw [h1]; exact laneBin_byte_eq_byte hop hvop mem s1 s2 hi16
                            · intro x hx
                              exact hout x (fun off _ hoff => hx off hoff)
                          have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                            cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                          rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                            simp [InterleavedHit.vecInst, Inst.exec, hdσ, hs1σ, hs2σ, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
                      · -- Wide interleaved (`.w64` × 2 or `.w32` × 4)
                        have hne8 : (w == .w8) = false := by rcases hw6432 with rfl | rfl <;> rfl
                        simp only [hne8, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hif
                        obtain ⟨⟨seg, ts, rest⟩, htk, _, hgTok, hret⟩ := hif
                        simp only [guard, pure] at hgTok; split at hgTok <;> try cases hgTok
                        rename_i htok; cases hret
                        obtain ⟨hnod, hdisjAll⟩ := tempsOk_spec htok
                        have hbd : (0 + laneCount w) * w.bytes ≤ 16 := by simp [laneCount_mul_bytes]
                        have hpos : laneCount w > 0 := by cases w <;> decide
                        obtain ⟨hsp, hlen3, hnc, hcongr, hsafe⟩ :=
                          takeInterleavedBinRegWide_ok mn w src1 src2 dst0 0 (laneCount w) (i0 :: i1 :: i2 :: rest2) seg ts rest hbd htk
                        have hne : seg ≠ [] := by intro he; rw [he] at hlen3; have := hlen3 hpos; simp at this
                        have hdisj : ∀ t ∈ ts, t ∉ src1.regs ∧ t ∉ src2.regs ∧ t ∉ dst0.regs := fun t ht =>
                          ⟨fun h1 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_left _ h1)),
                           fun h2 => hdisjAll t ht (List.mem_append_left _ (List.mem_append_right _ h2)),
                           fun h3 => hdisjAll t ht (List.mem_append_right _ h3)⟩
                        refine ⟨hsp, hne, hnc,
                          fun u hu ht => by
                            simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                            rcases hu with (hu | hu) | hu
                            · exact (hdisj u ht).2.2 hu
                            · exact (hdisj u ht).1 hu
                            · exact (hdisj u ht).2.1 hu,
                          hchkSub _, ?_⟩
                        intro ρ σ mem ctx ρ' mem' hex hag
                        have hagSD : ∀ r ∈ src1.regs ++ src2.regs ++ dst0.regs, ρ[r]? = σ[r]? := fun r hr =>
                          hag r (by
                            simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hr ⊢
                            rcases hr with (h1 | h2) | h3
                            · exact .inl (.inr h1)
                            · exact .inr h2
                            · exact .inl (.inl h3))
                        obtain ⟨hfr, σ', hexσ, hfrσ⟩ := hcongr ρ σ mem ctx ρ' mem' hnod hdisj hagSD hex
                        have hsd : ∃ op s1 s2 d, mnToAluOp? mn = some op ∧
                            evalAmode ρ ctx src1 = some s1 ∧ evalAmode ρ ctx src2 = some s2 ∧ evalAmode ρ ctx dst0 = some d := by
                          have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
                          obtain ⟨n, hn⟩ := hl
                          rw [hn] at htk
                          simp only [takeInterleavedBinRegWide, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
                          obtain ⟨⟨w1, a1, s1a⟩, hm1', _, hg1', exp1, hsh1, _, hgS1',
                            ⟨w2', b1, s2a⟩, hm2', _, hg2', exp2, hsh2, _, hgS2',
                            ⟨mn', w3', c1, a1', b1'⟩, hm3', _, hg3',
                            expD, hshD, ⟨stInsts, mTmp, rest2'⟩, hst1, ⟨seg', ts', rest'⟩, _, hret'⟩ := htk
                          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1' hgS1' hg2' hgS2' hg3'
                          split at hg1' <;> try cases hg1'
                          split at hgS1' <;> try cases hgS1'
                          split at hg2' <;> try cases hg2'
                          split at hgS2' <;> try cases hgS2'
                          split at hg3' <;> try cases hg3'
                          rename_i _ _ _ _ h3c; obtain ⟨⟨⟨hmn', hw3'⟩, ha1'⟩, hb1'⟩ := h3c
                          cases hret'
                          rw [Nat.zero_mul, shiftAmode_zero] at hsh1 hsh2 hshD
                          cases hsh1; cases hsh2; cases hshD
                          subst w1; subst s1a; subst w2'; subst s2a; subst mn'; subst w3'; subst a1'; subst b1'
                          obtain ⟨_, _, _, hspecSt⟩ := takeOneStore_spec hst1
                          simp only [List.cons_append, execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
                          obtain ⟨⟨ρ₁, mem₁⟩, hex1, ⟨ρ₂, mem₂⟩, hex2, ⟨ρ₃, mem₃⟩, hex3, hexRest⟩ := hex
                          obtain ⟨s1, v1, hev1, _, rfl, hmem1⟩ := exec_load_inv hm1' hex1; subst mem₁
                          obtain ⟨s2, v2, hev2, _, rfl, hmem2⟩ := exec_load_inv hm2' hex2; subst mem₂
                          obtain ⟨op, _, _, hop, _, _, rfl, hmem3⟩ := exec_aluRR_inv hm3' hex3; subst mem₃
                          obtain ⟨ρ₄, mem₄, hexSt, _⟩ := execSeq_append_inv hexRest
                          obtain ⟨⟨d, hevD, _⟩, _, _⟩ := hspecSt _ mem ctx ρ₄ mem₄ _ Std.HashMap.getElem?_insert_self
                            (fun m hm => (hdisj m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hm))))).2.2) hexSt
                          have hs20 : evalAmode ρ ctx src2 = some s2 := by
                            rw [← evalAmode_eq_evalV] at hev2
                            rw [← hev2]; apply evalAmode_congr; intro r hr
                            exact (insert_ne (t := a1) (fun he => (hdisj a1 (by simp)).2.1 (he ▸ hr))).symm
                          have hd0 : evalAmode ρ ctx dst0 = some d := by
                            rw [← hevD]; apply evalAmode_congr; intro r hr
                            rw [insert_ne (t := c1) (fun he => (hdisj c1 (by simp)).2.2 (he ▸ hr)),
                                insert_ne (t := b1) (fun he => (hdisj b1 (by simp)).2.2 (he ▸ hr)),
                                insert_ne (t := a1) (fun he => (hdisj a1 (by simp)).2.2 (he ▸ hr))]
                          exact ⟨op, s1, s2, d, hop, by rwa [evalAmode_eq_evalV], hs20, hd0⟩
                        obtain ⟨op, s1, s2, d, hop, hs1, hs2, hd⟩ := hsd
                        have hs1σ : evalAmode σ ctx src1 = some s1 := by
                          rw [← hs1]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_left _ (List.mem_append_left _ hr))).symm
                        have hs2σ : evalAmode σ ctx src2 = some s2 := by
                          rw [← hs2]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_left _ (List.mem_append_right _ hr))).symm
                        have hdσ : evalAmode σ ctx dst0 = some d := by
                          rw [← hd]; apply evalAmode_congr; intro r hr
                          exact (hagSD r (List.mem_append_right _ hr)).symm
                        refine ⟨hfr, ⟨d, hdσ, fun src hsrc => ?_⟩, ⟨σ', hexσ, hfrσ⟩, fun hchk => ?_⟩
                        · unfold InterleavedHit.checkSrcs at hsrc; dsimp only at hsrc
                          by_cases h1 : (src1 == dst0) = true <;> by_cases h2 : (src2 == dst0 || src2 == src1) = true <;>
                            simp [h1, h2] at hsrc
                          · subst hsrc; exact ⟨s2, hs2σ⟩
                          · subst hsrc; exact ⟨s1, hs1σ⟩
                          · rcases hsrc with rfl | rfl
                            · exact ⟨s1, hs1σ⟩
                            · exact ⟨s2, hs2σ⟩
                        · have hsafe1 : SafeAlias16 d s1 := checkSrcs_safe1 hdσ hs1σ hchk
                          have hsafe2 : SafeAlias16 d s2 := checkSrcs_safe2 rfl hdσ hs1σ hs2σ hchk
                          obtain ⟨hrm, hwm, hrw, hins, hout⟩ :=
                            hsafe ρ mem mem ctx ρ' mem' s1 s2 d op hop hs1 hs2 hd hsafe1 hsafe2 hnod hdisj rfl rfl (fun _ _ _ => ⟨rfl, rfl⟩) hex
                          have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                          have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2.1
                          have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hrw off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2.2
                          have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                            apply mem_eq_write128 (w := w) hrm hwm
                            · intro i hi j hj
                              have h1 := hins i hi j hj; simp only [Nat.zero_add] at h1
                              rw [h1]
                              have hreadTrunc : w.truncate (mem.read w (s2 + UInt64.ofNat (i * w.bytes))) =
                                  mem.read w (s2 + UInt64.ofNat (i * w.bytes)) := by
                                rcases hw6432 with rfl | rfl
                                · apply u64_eq
                                  simp only [Width.truncate, Width.mask, UInt64.toNat_and]
                                  change (mem.read .w64 _).toNat &&& (2 ^ 64 - 1) = (mem.read .w64 _).toNat
                                  rw [Nat.and_two_pow_sub_one_eq_mod]
                                  exact Nat.mod_eq_of_lt (mem.read .w64 _).toBitVec.isLt
                                · apply u64_eq
                                  simp only [Width.truncate, Width.mask, UInt64.toNat_and]
                                  change (mem.read .w32 _).toNat &&& (2 ^ 32 - 1) = (mem.read .w32 _).toNat
                                  rw [Nat.and_two_pow_sub_one_eq_mod]
                                  exact Nat.mod_eq_of_lt (readLittle_lt mem _ 4 (by omega))
                              rw [hreadTrunc]
                              exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                            · intro x hx
                              exact hout x (fun off _ hoff => hx off (by simpa [laneCount_mul_bytes] using hoff))
                          have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                            cases w <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                          rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                            simp [InterleavedHit.vecInst, Inst.exec, hdσ, hs1σ, hs2σ, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]

private theorem takeOneStore_dst_uses {w : Width} {exp : Amode VReg} {x : VReg}
    {is stInsts rest : List (Inst VReg)} {mTmp : List VReg}
    (h : takeOneStore w exp x is = some (stInsts, mTmp, rest)) :
    ∀ u ∈ exp.regs, ∃ i ∈ stInsts, u ∈ i.uses := by
  have hst : ∀ st w' y, matchStoreReg? st = some (w', exp, y) → ∀ u ∈ exp.regs, u ∈ st.uses := by
    intro st w' y hm u hu
    unfold matchStoreReg? at hm
    split at hm
    · split at hm
      · cases hm; simp [Inst.uses, xargsRegs, XArg.regs, hu]
      · cases hm
    · cases hm
  rcases takeOneStore_inv h with ⟨m, st, _, rfl, _, hm⟩ | ⟨st, _, rfl, _, hm⟩
  · intro u hu; exact ⟨st, by simp, hst st w m hm u hu⟩
  · intro u hu; exact ⟨st, by simp, hst st w x hm u hu⟩

private theorem matchInterleaved_vecUses_in_seg {uses : NatMap Nat} {is : List (Inst VReg)} {h : InterleavedHit}
    (hm : matchInterleaved? uses is = some h) :
    ∀ u ∈ h.vecInst.uses, ∃ i ∈ h.seg, u ∈ i.uses := by
  have hloadUses : ∀ inst w x am, matchLoad? inst = some (w, x, am) → ∀ u ∈ am.regs, u ∈ inst.uses := by
    intro inst w x am hm u hu
    unfold matchLoad? at hm; split at hm <;> cases hm <;> simp [Inst.uses, xargsRegs, XArg.regs, hu]
  have haluRMUses : ∀ inst mn w d a am, matchAluRM? inst = some (mn, w, d, a, am) → ∀ u ∈ am.regs, u ∈ inst.uses := by
    intro inst mn w d a am hm u hu
    unfold matchAluRM? at hm
    split at hm
    · split at hm
      · cases hm; simp [Inst.uses, xargsRegs, XArg.regs, hu]
      · cases hm
    · cases hm
  unfold matchInterleaved? at hm
  cases hc : tryInterleavedCopy16 uses is with
  | some h0 =>
      rw [hc] at hm; cases hm
      unfold tryInterleavedCopy16 at hc
      cases is with
      | nil => simp at hc
      | cons i0 rest0 =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
          obtain ⟨⟨w, _, src0⟩, _, ⟨_, dst0⟩, _, _, _, ⟨seg, ts, rest⟩, htk, _, _, hret⟩ := hc; cases hret
          have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
          obtain ⟨n, hn⟩ := hl; rw [hn] at htk
          simp only [takeInterleavedCopy, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
          obtain ⟨⟨_, _, s1⟩, hm1, _, hg1, expS, hshS, _, hgS, expD, hshD, ⟨stInsts, _, _⟩, hst1, ⟨seg', _, _⟩, _, hret'⟩ := htk
          simp only [guard, pure, beq_iff_eq] at hg1 hgS
          split at hg1 <;> try cases hg1
          split at hgS <;> try cases hgS
          cases hret'
          rw [Nat.zero_mul, shiftAmode_zero] at hshS hshD; cases hshS; cases hshD; subst s1
          intro u hu
          simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.map_none,
            Option.getD_some, Option.getD_none, List.append_nil, List.mem_append] at hu
          rcases hu with huD | huS
          · obtain ⟨iw, hiw, huw⟩ := takeOneStore_dst_uses hst1 u huD
            exact ⟨iw, by simp [hiw], huw⟩
          · exact ⟨i0, by simp, hloadUses i0 _ _ src0 hm1 u huS⟩
  | none =>
      rw [hc] at hm
      cases hbm : tryInterleavedBinMem16 uses is with
      | some h0 =>
          rw [hbm] at hm; cases hm
          unfold tryInterleavedBinMem16 at hbm
          cases is with
          | nil => simp at hbm
          | cons i0 r0 =>
              cases r0 with
              | nil => simp at hbm
              | cons i1 r1 =>
                  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hbm
                  obtain ⟨⟨w, _, src1⟩, _, _, _, ⟨mn, _, _, _, src2⟩, _, _, _, vop, _, ⟨_, dst0⟩, _, _, _,
                    ⟨seg, ts, rest⟩, htk, _, _, hret⟩ := hbm; cases hret
                  have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
                  obtain ⟨n, hn⟩ := hl; rw [hn] at htk
                  simp only [takeInterleavedBinMem, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
                  obtain ⟨⟨_, _, s1⟩, hm1, _, hg1, exp1, hsh1, _, hgS1,
                    ⟨_, _, _, _, s2⟩, hm2, _, hg2, exp2, hsh2, _, hgS2,
                    expD, hshD, ⟨stInsts, _, _⟩, hst1, ⟨seg', _, _⟩, _, hret'⟩ := htk
                  simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hgS1 hg2 hgS2
                  split at hg1 <;> try cases hg1
                  split at hgS1 <;> try cases hgS1
                  split at hg2 <;> try cases hg2
                  split at hgS2 <;> try cases hgS2
                  cases hret'
                  rw [Nat.zero_mul, shiftAmode_zero] at hsh1 hsh2 hshD; cases hsh1; cases hsh2; cases hshD; subst s1; subst s2
                  intro u hu
                  simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                  rcases hu with (huD | hu1) | hu2
                  · obtain ⟨iw, hiw, huw⟩ := takeOneStore_dst_uses hst1 u huD
                    exact ⟨iw, by simp [hiw], huw⟩
                  · exact ⟨i0, by simp, hloadUses i0 _ _ src1 hm1 u hu1⟩
                  · exact ⟨i1, by simp, haluRMUses i1 _ _ _ _ src2 hm2 u hu2⟩
      | none =>
          rw [hbm] at hm
          unfold tryInterleavedBinReg16 at hm
          cases is with
          | nil => simp at hm
          | cons i0 r0 =>
              cases r0 with
              | nil => simp at hm
              | cons i1 r1 =>
                  cases r1 with
                  | nil => simp at hm
                  | cons i2 r2 =>
                      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hm
                      obtain ⟨⟨w, _, src1⟩, _, ⟨_, _, src2⟩, _, _, _, ⟨mn, _, _, _, _⟩, _, vop, _, ⟨_, dst0⟩, _, _, _, hif⟩ := hm
                      split at hif
                      · simp only [Option.bind_eq_some_iff] at hif
                        obtain ⟨⟨seg, ts, rest⟩, htk, _, _, hret⟩ := hif; cases hret
                        cases r2 with
                        | nil => simp [takeInterleavedBinRegByte] at htk
                        | cons i3 r3 =>
                            obtain ⟨_, _, _, _, exp1, exp2, expD, stInsts, _, _, seg', _,
                              rfl, _, hm1, hsh1, hm2, hsh2, _, _, hshD, hst1, _⟩ := takeInterleavedBinRegByte_step_inv htk
                            rw [shiftAmode_zero] at hsh1 hsh2 hshD; cases hsh1; cases hsh2; cases hshD
                            intro u hu
                            simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                            rcases hu with (huD | hu1) | hu2
                            · obtain ⟨iw, hiw, huw⟩ := takeOneStore_dst_uses hst1 u huD
                              exact ⟨iw, by simp [hiw], huw⟩
                            · exact ⟨i0, by simp, hloadUses i0 _ _ src1 hm1 u hu1⟩
                            · exact ⟨i1, by simp, hloadUses i1 _ _ src2 hm2 u hu2⟩
                      · simp only [Option.bind_eq_some_iff] at hif
                        obtain ⟨⟨seg, ts, rest⟩, htk, _, _, hret⟩ := hif; cases hret
                        have hl : ∃ n, laneCount w = n + 1 := by cases w <;> exact ⟨_, rfl⟩
                        obtain ⟨n, hn⟩ := hl; rw [hn] at htk
                        simp only [takeInterleavedBinRegWide, Option.bind_eq_bind, Option.bind_eq_some_iff] at htk
                        obtain ⟨⟨_, _, s1⟩, hm1, _, hg1, exp1, hsh1, _, hgS1,
                          ⟨_, _, s2⟩, hm2, _, hg2, exp2, hsh2, _, hgS2,
                          ⟨_, _, _, _, _⟩, _, _, hg3, expD, hshD, ⟨stInsts, _, _⟩, hst1, ⟨seg', _, _⟩, _, hret'⟩ := htk
                        simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hgS1 hg2 hgS2 hg3
                        split at hg1 <;> try cases hg1
                        split at hgS1 <;> try cases hgS1
                        split at hg2 <;> try cases hg2
                        split at hgS2 <;> try cases hgS2
                        split at hg3 <;> try cases hg3
                        cases hret'
                        rw [Nat.zero_mul, shiftAmode_zero] at hsh1 hsh2 hshD; cases hsh1; cases hsh2; cases hshD; subst s1; subst s2
                        intro u hu
                        simp only [InterleavedHit.vecInst, Inst.uses, Option.map_some, Option.getD_some, List.mem_append] at hu
                        rcases hu with (huD | hu1) | hu2
                        · obtain ⟨iw, hiw, huw⟩ := takeOneStore_dst_uses hst1 u huD
                          exact ⟨iw, by simp [hiw], huw⟩
                        · exact ⟨i0, by simp, hloadUses i0 _ _ src1 hm1 u hu1⟩
                        · exact ⟨i1, by simp, hloadUses i1 _ _ src2 hm2 u hu2⟩

private theorem findInterleaved_spec (uses : NatMap Nat) :
    ∀ (is pfx : List (Inst VReg)) (h : InterleavedHit),
      findInterleaved uses is = some (pfx, h) →
      ∃ tail, is = pfx ++ tail ∧ matchInterleaved? uses tail = some h
  | [], _, _, h => by simp [findInterleaved] at h
  | i :: rest, pfx, h0, hf => by
      unfold findInterleaved at hf
      cases hm : matchInterleaved? uses (i :: rest) with
      | some h1 =>
          rw [hm] at hf; cases hf
          exact ⟨i :: rest, rfl, hm⟩
      | none =>
          rw [hm] at hf
          cases hrec : findInterleaved uses rest with
          | none => rw [hrec] at hf; cases hf
          | some r =>
              rcases r with ⟨pfx', h1⟩
              rw [hrec] at hf
              obtain ⟨tail, hsp, hm'⟩ := findInterleaved_spec uses rest pfx' h1 hrec
              cases hf
              exact ⟨tail, by simp [hsp], hm'⟩

/-! ## Section 6b: Pass 2 register bounds, block layout offsets, and `optProgramGuard_sim` -/

private theorem foldl_max_ge_init : ∀ (xs : List Nat) (init : Nat), init ≤ xs.foldl max init
  | [], _ => Nat.le_refl _
  | x :: xs, init => Nat.le_trans (Nat.le_max_left init x) (foldl_max_ge_init xs (max init x))

private theorem foldl_max_ge_mem : ∀ (xs : List Nat) (init x : Nat), x ∈ xs → x ≤ xs.foldl max init
  | [], _, _, h => by simp at h
  | y :: xs, init, x, h => by
      rcases List.mem_cons.mp h with rfl | hx
      · exact Nat.le_trans (Nat.le_max_right init x) (foldl_max_ge_init xs (max init x))
      · exact foldl_max_ge_mem xs (max init y) x hx

private theorem foldl_block_max_ge_init (g : Block VReg → Nat) :
    ∀ (bs : List (Block VReg)) (init : Nat), init ≤ bs.foldl (fun m b => max m (g b)) init
  | [], _ => Nat.le_refl _
  | b :: bs, init => Nat.le_trans (Nat.le_max_left init (g b)) (foldl_block_max_ge_init g bs (max init (g b)))

private theorem foldl_block_max_ge_mem (g : Block VReg → Nat) :
    ∀ (bs : List (Block VReg)) (init : Nat) (b : Block VReg), b ∈ bs → g b ≤ bs.foldl (fun m b => max m (g b)) init
  | [], _, _, h => by simp at h
  | b0 :: bs, init, b, h => by
      rcases List.mem_cons.mp h with rfl | hb
      · exact Nat.le_trans (Nat.le_max_right init (g b)) (foldl_block_max_ge_init g bs (max init (g b)))
      · exact foldl_block_max_ge_mem g bs (max init (g b0)) b hb

private theorem maxXvVReg_ge_body_use {f : Func VReg} {b : Block VReg} {i : Inst VReg} {u : VReg}
    (hb : b ∈ f.blocks.toList) (hi : i ∈ b.body.toList) (hu : u ∈ i.uses) : u ≤ maxXvVReg f := by
  unfold maxXvVReg
  refine Nat.le_trans ?_ (foldl_block_max_ge_mem _ f.blocks.toList _ b hb)
  apply foldl_max_ge_mem
  simp only [List.mem_append, List.mem_flatMap]
  exact .inl (.inl (.inl (.inr ⟨i, hi, .inl hu⟩)))

private theorem maxXvVReg_ge_term_use {f : Func VReg} {b : Block VReg} {u : VReg}
    (hb : b ∈ f.blocks.toList) (hu : u ∈ b.term.uses) : u ≤ maxXvVReg f := by
  unfold maxXvVReg
  refine Nat.le_trans ?_ (foldl_block_max_ge_mem _ f.blocks.toList _ b hb)
  apply foldl_max_ge_mem
  simp only [List.mem_append]
  exact .inl (.inl (.inr hu))

private theorem maxXvVReg_ge_term_edgeUse {f : Func VReg} {b : Block VReg} {u : VReg}
    (hb : b ∈ f.blocks.toList) (hu : u ∈ b.term.edgeUses) : u ≤ maxXvVReg f := by
  unfold maxXvVReg
  refine Nat.le_trans ?_ (foldl_block_max_ge_mem _ f.blocks.toList _ b hb)
  apply foldl_max_ge_mem
  simp only [List.mem_append]
  exact .inr hu

private theorem not_mem_range'_of_le {u s n : Nat} (h : u < s) : u ∉ List.range' s n := by
  intro hm
  have := List.mem_range'.mp hm
  omega

private theorem splitBlockCount_pos (sp : Option (List (Inst VReg) × InterleavedHit)) :
    1 ≤ splitBlockCount sp := by
  rcases sp with _ | ⟨pfx, h⟩
  · decide
  · dsimp only [splitBlockCount]
    cases h.checkSrcs with
    | nil => simp
    | cons _ rest => cases rest <;> simp

private theorem emitSplitBlocks_length (off : Label → Label) (b : Block VReg) (baseLbl : Label) (fresh : VReg)
    (sp : Option (List (Inst VReg) × InterleavedHit)) :
    (emitSplitBlocks off b baseLbl fresh sp).length = splitBlockCount sp := by
  rcases sp with _ | ⟨pfx, h⟩
  · rfl
  · dsimp only [emitSplitBlocks, splitBlockCount]
    cases h.checkSrcs with
    | nil => rfl
    | cons _ rest => cases rest <;> rfl

private theorem emitSplitBlocks_head_params (off : Label → Label) (b : Block VReg) (baseLbl : Label) (fresh : VReg)
    (sp : Option (List (Inst VReg) × InterleavedHit)) :
    ((emitSplitBlocks off b baseLbl fresh sp)[0]'(by rw [emitSplitBlocks_length]; exact splitBlockCount_pos sp)).params = b.params := by
  have hhd : ∃ hd tl, emitSplitBlocks off b baseLbl fresh sp = hd :: tl ∧ hd.params = b.params := by
    rcases sp with _ | ⟨pfx, h⟩
    · exact ⟨_, _, rfl, rfl⟩
    · dsimp only [emitSplitBlocks]
      cases h.checkSrcs with
      | nil => exact ⟨_, _, rfl, rfl⟩
      | cons _ rest => cases rest <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨hd, tl, heq, hpar⟩ := hhd
  simp [heq, hpar]

private theorem computeOffsets_length :
    ∀ (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit))) (cur : Nat),
      (computeOffsets ps cur).length = ps.length
  | [], _ => rfl
  | _ :: rest, cur => by simp [computeOffsets, computeOffsets_length rest]

private theorem computeOffsets_zero (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit)))
    (h : 0 < ps.length) :
    (computeOffsets ps 0)[0]'(by rw [computeOffsets_length]; exact h) = 0 := by
  cases ps with
  | nil => simp at h
  | cons _ _ => rfl

private theorem computeOffsets_ge :
    ∀ (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit))) (cur i : Nat)
      (hi : i < (computeOffsets ps cur).length),
      cur ≤ (computeOffsets ps cur)[i]
  | [], _, _, hi => by simp [computeOffsets] at hi
  | (_, sp) :: rest, cur, 0, _ => Nat.le_refl cur
  | (_, sp) :: rest, cur, i + 1, hi => by
      simp only [computeOffsets, List.getElem_cons_succ]
      exact Nat.le_trans (Nat.le_add_right cur (splitBlockCount sp))
        (computeOffsets_ge rest (cur + splitBlockCount sp) i (by simp [computeOffsets] at hi; exact hi))

private theorem computeOffsets_step_le :
    ∀ (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit))) (cur i j : Nat)
      (hi : i < ps.length) (hj : j < ps.length),
      i < j →
      (computeOffsets ps cur)[i]'(by rw [computeOffsets_length]; exact hi) + splitBlockCount ps[i].2 ≤
        (computeOffsets ps cur)[j]'(by rw [computeOffsets_length]; exact hj)
  | [], _, _, _, hi, _, _ => by simp at hi
  | (_, sp) :: rest, cur, 0, j + 1, _, hj, _ => by
      simp only [computeOffsets, List.getElem_cons_zero, List.getElem_cons_succ]
      exact computeOffsets_ge rest (cur + splitBlockCount sp) j (by rw [computeOffsets_length]; simp at hj; omega)
  | (_, sp) :: rest, cur, i + 1, j + 1, hi, hj, hlt => by
      simp only [computeOffsets, List.getElem_cons_succ]
      exact computeOffsets_step_le rest (cur + splitBlockCount sp) i j
        (by simp at hi; omega) (by simp at hj; omega) (by omega)
  | _ :: _, _, _, 0, _, _, hlt => by omega

private theorem computeOffsets_mono (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit)))
    (cur i j : Nat) (hi : i < ps.length) (hj : j < ps.length) (hle : i ≤ j) :
    (computeOffsets ps cur)[i]'(by rw [computeOffsets_length]; exact hi) ≤
      (computeOffsets ps cur)[j]'(by rw [computeOffsets_length]; exact hj) := by
  by_cases he : i = j
  · subst he; exact Nat.le_refl _
  · have := computeOffsets_step_le ps cur i j hi hj (by omega)
    omega

private theorem flatMap_zipIdx_getElem (off : Label → Label) (freshBase : VReg) :
    ∀ (ps : List (Block VReg × Option (List (Inst VReg) × InterleavedHit))) (startIdx cur : Nat)
      (l : Nat) (hl : l < ps.length),
      (∀ i (hi : i < ps.length),
        off (startIdx + i) = (computeOffsets ps cur)[i]'(by rw [computeOffsets_length]; exact hi)) →
      ∀ delta (hd : delta < splitBlockCount ps[l].2),
        (ps.zipIdx startIdx |>.flatMap fun ((b, sp), idx) =>
          emitSplitBlocks off b (off idx) (freshBase + 8 * idx) sp)[(computeOffsets ps cur)[l]'(by rw [computeOffsets_length]; exact hl) - cur + delta]? =
        some ((emitSplitBlocks off ps[l].1 (off (startIdx + l)) (freshBase + 8 * (startIdx + l)) ps[l].2)[delta]'(by rw [emitSplitBlocks_length]; exact hd))
  | [], _, _, _, hl, _, _, _ => by simp at hl
  | (b0, sp0) :: rest, startIdx, cur, 0, _, hoff, delta, hd => by
      simp only [List.zipIdx_cons, List.flatMap_cons, computeOffsets, List.getElem_cons_zero,
        Nat.sub_self, Nat.zero_add, Nat.add_zero]
      have hlen0 : (emitSplitBlocks off b0 (off startIdx) (freshBase + 8 * startIdx) sp0).length = splitBlockCount sp0 :=
        emitSplitBlocks_length _ _ _ _ _
      simp only [List.getElem_cons_zero] at hd
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
  | (b0, sp0) :: rest, startIdx, cur, l + 1, hl, hoff, delta, hd => by
      simp only [List.zipIdx_cons, List.flatMap_cons, computeOffsets, List.getElem_cons_succ]
      have hl' : l < rest.length := by simp at hl; omega
      have hge := computeOffsets_ge rest (cur + splitBlockCount sp0) l (by rw [computeOffsets_length]; exact hl')
      have hlen0 : (emitSplitBlocks off b0 (off startIdx) (freshBase + 8 * startIdx) sp0).length = splitBlockCount sp0 :=
        emitSplitBlocks_length _ _ _ _ _
      rw [List.getElem?_append_right (by omega)]
      have hidx : (computeOffsets rest (cur + splitBlockCount sp0))[l]'(by rw [computeOffsets_length]; exact hl') - cur + delta -
          (emitSplitBlocks off b0 (off startIdx) (freshBase + 8 * startIdx) sp0).length =
          (computeOffsets rest (cur + splitBlockCount sp0))[l]'(by rw [computeOffsets_length]; exact hl') - (cur + splitBlockCount sp0) + delta := by
        rw [hlen0]; omega
      rw [hidx]
      have hoff' : ∀ i (hi : i < rest.length),
          off (startIdx + 1 + i) = (computeOffsets rest (cur + splitBlockCount sp0))[i]'(by rw [computeOffsets_length]; exact hi) := by
        intro i hi
        have h1 := hoff (i + 1) (by simp; omega)
        have hadd : startIdx + 1 + i = startIdx + (i + 1) := by omega
        rw [hadd]; simpa [computeOffsets] using h1
      have hrec := flatMap_zipIdx_getElem off freshBase rest (startIdx + 1) (cur + splitBlockCount sp0) l hl' hoff' delta hd
      have haddL : startIdx + 1 + l = startIdx + (l + 1) := by omega
      simpa [haddL] using hrec

private theorem remapTerm_id : ∀ t : Term VReg, remapTerm id t = t
  | .jmp e => by cases e; rfl
  | .jcc p pa d c t e => by cases t; cases e; rfl
  | .ret _ => rfl
  | .tail _ _ => rfl
  | .fail _ => rfl
  | .trap => rfl

/-- Function-level relation between `f` and `optFuncGuard f`. -/
structure FuncOptGuard (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv
  dead : List VReg
  off : Label → Label
  offZero : 0 < f.blocks.size → off 0 = 0
  plans : List (Block VReg × Option (List (Inst VReg) × InterleavedHit))
  plansLen : plans.length = f.blocks.size
  plansB : ∀ l (hl : l < f.blocks.size), (plans[l]'(by omega)).1 = f.blocks[l]
  planSpec : ∀ l (hl : l < f.blocks.size) pfx h, (plans[l]'(by omega)).2 = some (pfx, h) →
    ∃ tail, f.blocks[l].body.toList = pfx ++ tail ∧ matchInterleaved? (xvUseCounts f) tail = some h
  freshBase : VReg
  freshGuard : ∀ l (hl : l < f.blocks.size) pfx h, (plans[l]'(by omega)).2 = some (pfx, h) →
    ∀ k < 8, freshBase + 8 * l + k ∈ dead
  avoids : ∀ l (hl : l < f.blocks.size),
    match (plans[l]'(by omega)).2 with
    | none =>
        (∀ i ∈ f.blocks[l].body.toList, ∀ u ∈ i.uses, u ∉ dead) ∧
        (∀ u ∈ f.blocks[l].term.uses, u ∉ dead) ∧
        (∀ u ∈ f.blocks[l].term.edgeUses, u ∉ dead)
    | some (pfx, h) =>
        (∀ x ∈ h.dead, x ∈ dead) ∧
        (∀ i ∈ pfx, ∀ u ∈ i.uses, u ∉ dead) ∧
        (∀ u ∈ h.vecInst.uses, u ∉ dead) ∧
        (∀ i ∈ h.rest, ∀ u ∈ i.uses, u ∉ dead) ∧
        (∀ u ∈ f.blocks[l].term.uses, u ∉ dead) ∧
        (∀ u ∈ f.blocks[l].term.edgeUses, u ∉ dead)
  joinCharge : ∀ l (hl : l < f.blocks.size) t (_ : t < f.blocks.size),
    decide (off t ≤ off l + splitBlockCount (plans[l]'(by omega)).2 - 1) = decide (t ≤ l)
  blockGet : ∀ l (hl : l < f.blocks.size) delta (hd : delta < splitBlockCount (plans[l]'(by omega)).2),
    f'.blocks[off l + delta]? =
      some ((emitSplitBlocks off f.blocks[l] (off l) (freshBase + 8 * l) (plans[l]'(by omega)).2)[delta]'(by rw [emitSplitBlocks_length]; exact hd))
  whenVec : funcHasVec f = true → ∀ l (hl : l < f.blocks.size), (plans[l]'(by omega)).2 = none

private def funcOptGuard_refl (f : Func VReg) : FuncOptGuard f f where
  params := rfl
  results := rfl
  conv := rfl
  dead := []
  off := id
  offZero := fun _ => rfl
  plans := f.blocks.toList.map fun b => (b, none)
  plansLen := by simp
  plansB := fun l hl => by simp
  planSpec := fun l hl _ _ h => by simp at h
  freshBase := 0
  freshGuard := fun l hl _ _ h => by simp at h
  avoids := fun l hl => by simp
  joinCharge := fun l hl t ht => by simp [splitBlockCount]
  blockGet := fun l hl delta hd => by
    simp only [List.getElem_map, splitBlockCount] at hd
    have hd0 : delta = 0 := by omega
    subst hd0
    simp only [id_eq, Nat.add_zero, List.getElem_map, emitSplitBlocks, remapTerm_id,
      List.getElem_cons_zero]
    exact Array.getElem?_eq_getElem hl
  whenVec := fun _ _ _ => by simp

private def optFuncGuard_spec (f : Func VReg) : FuncOptGuard f (optFuncGuard f) := by
  unfold optFuncGuard
  split
  · exact funcOptGuard_refl f
  · rename_i hcond
    have hnoVec : funcHasVec f = false := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hcond
      exact Bool.eq_false_iff.mpr (fun h => hcond.2 h)
    dsimp only
    split
    · exact funcOptGuard_refl f
    · split
      · rename_i hav
        let uses := xvUseCounts f
        let plans := f.blocks.toList.map fun b => (b, findInterleaved uses b.body.toList)
        let dead0 := plans.flatMap fun p => match p.2 with | some (_, h) => h.dead | none => []
        let freshBase := maxXvVReg f + 1
        let D := dead0 ++ List.range' freshBase (8 * f.blocks.size)
        let offs := (computeOffsets plans 0).toArray
        let offFn : Label → Label := fun l => offs.getD l l
        have hplansLen : plans.length = f.blocks.size := by simp [plans]
        have hoffsSize : offs.size = f.blocks.size := by simp [offs, computeOffsets_length, hplansLen]
        have hoffEq : ∀ l (hl : l < f.blocks.size),
            offFn l = (computeOffsets plans 0)[l]'(by rw [computeOffsets_length]; omega) := by
          intro l hl
          simp only [offFn, Array.getD, hoffsSize, hl, ↓reduceDIte, offs]
          rfl
        have havAll : ∀ l (hl : l < f.blocks.size), planAvoids dead0 (plans[l]'(by rw [hplansLen]; exact hl)) = true := by
          intro l hl
          simp only [List.all_eq_true] at hav
          exact hav _ (List.getElem_mem (by rw [hplansLen]; exact hl))
        refine
          { params := rfl
            results := rfl
            conv := rfl
            dead := D
            off := offFn
            offZero := fun h0 => by
              rw [hoffEq 0 h0]
              exact computeOffsets_zero plans (by rw [hplansLen]; exact h0)
            plans := plans
            plansLen := hplansLen
            plansB := fun l hl => by simp [plans]
            planSpec := fun l hl pfx h hsp => by
              simp only [plans, List.getElem_map] at hsp
              exact findInterleaved_spec uses f.blocks[l].body.toList pfx h hsp
            freshBase := freshBase
            freshGuard := fun l hl _ _ _ k hk => by
              refine List.mem_append_right _ (List.mem_range'.mpr ⟨8 * l + k, ?_, ?_⟩)
              · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (8 * l))
                  (by have h1 : 8 * l + 8 = 8 * (l + 1) := by omega
                      rw [h1]; exact Nat.mul_le_mul_left 8 hl)
              · show freshBase + 8 * l + k = freshBase + 1 * (8 * l + k)
                rw [Nat.one_mul, Nat.add_assoc]
            avoids := fun l hl => by
              have hbMem : f.blocks[l] ∈ f.blocks.toList := Array.getElem_mem_toList hl
              have hnotRange : ∀ u, u ≤ maxXvVReg f → u ∉ List.range' freshBase (8 * f.blocks.size) :=
                fun u hu => not_mem_range'_of_le (Nat.lt_succ_of_le hu)
              have hpa := havAll l hl
              cases hsp : (plans[l]'(by omega)).2 with
              | none =>
                  have hpEq : plans[l]'(by omega) = (f.blocks[l], none) :=
                    Prod.ext (by simp [plans]) hsp
                  rw [hpEq] at hpa
                  simp only [planAvoids, blockAvoids, Bool.and_eq_true] at hpa
                  refine ⟨fun i hi u hu hmem => ?_, fun u hu hmem => ?_, fun u hu hmem => ?_⟩
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact instsAvoid_mem hpa.1 i hi u hu h1
                    · exact hnotRange u (maxXvVReg_ge_body_use hbMem hi hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact termAvoids_uses hpa.2 u hu h1
                    · exact hnotRange u (maxXvVReg_ge_term_use hbMem hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact termAvoids_edges hpa.2 u hu h1
                    · exact hnotRange u (maxXvVReg_ge_term_edgeUse hbMem hu) h2
              | some p =>
                  rcases p with ⟨pfx, h⟩
                  have hpEq : plans[l]'(by omega) = (f.blocks[l], some (pfx, h)) :=
                    Prod.ext (by simp [plans]) hsp
                  rw [hpEq] at hpa
                  simp only [planAvoids, Bool.and_eq_true] at hpa
                  obtain ⟨⟨⟨hpfxAv, hvecAv⟩, hrestAv⟩, htermAv⟩ := hpa
                  simp only [plans, List.getElem_map] at hsp
                  obtain ⟨tail, hbodyEq, hmI⟩ := findInterleaved_spec uses f.blocks[l].body.toList pfx h hsp
                  obtain ⟨htailEq, _, _, _, _, _⟩ := matchInterleaved_sound hmI
                  have hbodyFull : f.blocks[l].body.toList = pfx ++ h.seg ++ h.rest := by
                    rw [hbodyEq, htailEq, List.append_assoc]
                  have hvecUseInBody : ∀ u ∈ h.vecInst.uses, u ≤ maxXvVReg f := by
                    intro u hu
                    obtain ⟨iw, hiw, huw⟩ := matchInterleaved_vecUses_in_seg hmI u hu
                    exact maxXvVReg_ge_body_use hbMem (by rw [hbodyFull]; exact List.mem_append_left _ (List.mem_append_right _ hiw)) huw
                  refine ⟨fun x hx => ?_, fun i hi u hu hmem => ?_, fun u hu hmem => ?_,
                    fun i hi u hu hmem => ?_, fun u hu hmem => ?_, fun u hu hmem => ?_⟩
                  · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨plans[l]'(by omega), List.getElem_mem (by omega), ?_⟩)
                    rw [hpEq]; exact hx
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact instsAvoid_mem hpfxAv i hi u hu h1
                    · exact hnotRange u (maxXvVReg_ge_body_use hbMem (by rw [hbodyFull]; exact List.mem_append_left _ (List.mem_append_left _ hi)) hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact instsAvoid_mem hvecAv h.vecInst (by simp) u hu h1
                    · exact hnotRange u (hvecUseInBody u hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact instsAvoid_mem hrestAv i hi u hu h1
                    · exact hnotRange u (maxXvVReg_ge_body_use hbMem (by rw [hbodyFull]; exact List.mem_append_right _ hi) hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact termAvoids_uses htermAv u hu h1
                    · exact hnotRange u (maxXvVReg_ge_term_use hbMem hu) h2
                  · rcases List.mem_append.mp hmem with h1 | h2
                    · exact termAvoids_edges htermAv u hu h1
                    · exact hnotRange u (maxXvVReg_ge_term_edgeUse hbMem hu) h2
            joinCharge := fun l hl t ht => by
              rw [hoffEq t ht, hoffEq l hl]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · intro hle
                have hle' : ((computeOffsets plans 0)[t]'(by rw [computeOffsets_length]; omega) : Nat) ≤
                    (computeOffsets plans 0)[l]'(by rw [computeOffsets_length]; omega) +
                      splitBlockCount (plans[l]'(by omega)).2 - 1 := hle
                cases Nat.lt_or_ge (l : Nat) (t : Nat) with
                | inl hgt =>
                    have hstep := computeOffsets_step_le plans 0 l t (by omega) (by omega) hgt
                    have hpos := splitBlockCount_pos (plans[l]'(by omega)).2
                    omega
                | inr hle2 => exact hle2
              · intro hle
                have hmo := computeOffsets_mono plans 0 t l (by omega) (by omega) hle
                have hpos := splitBlockCount_pos (plans[l]'(by omega)).2
                show ((computeOffsets plans 0)[t]'(by rw [computeOffsets_length]; omega) : Nat) ≤
                  (computeOffsets plans 0)[l]'(by rw [computeOffsets_length]; omega) +
                    splitBlockCount (plans[l]'(by omega)).2 - 1
                omega
            blockGet := fun l hl delta hd => by
              have hfl := flatMap_zipIdx_getElem offFn freshBase plans 0 0 l (by omega)
                (fun i hi => by simpa using hoffEq i (by omega)) delta hd
              simp only [Nat.sub_zero, Nat.zero_add, ← hoffEq l hl] at hfl
              have hpB : (plans[l]'(by omega)).1 = f.blocks[l] := by simp [plans]
              rw [hpB] at hfl
              change ((plans.zipIdx 0).flatMap fun ((b, sp), idx) =>
                emitSplitBlocks offFn b (offFn idx) (freshBase + 8 * idx) sp).toArray[offFn l + delta]? = _
              rw [List.getElem?_toArray]
              exact hfl
            whenVec := fun hv => by rw [hnoVec] at hv; cases hv }
      · exact funcOptGuard_refl f

/-! ### Pass 2 lock-step simulation (`optProgramGuard_lockstep`, `optProgramGuard_sim`) -/

private theorem optProgramGuard_func_get (q : VProgram) {fn : FunId} {f : Func VReg}
    (hf : q.funcs[fn]? = some f) :
    (optProgramGuard q).funcs[fn]? = some (optFuncGuard f) := by
  have hlt : fn < q.funcs.size := (Array.getElem?_eq_some_iff.mp hf).1
  have hval : q.funcs[fn] = f := (Array.getElem?_eq_some_iff.mp hf).2
  have hlt' : fn < (optProgramGuard q).funcs.size := by simp [optProgramGuard, hlt]
  rw [Array.getElem?_eq_getElem hlt']
  simp [optProgramGuard, hval]

private theorem enter_optProgramGuard {q : VProgram} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) :
    Xv.enter (optProgramGuard q) g vals = some fr := by
  unfold Xv.enter at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  have hf' := optProgramGuard_func_get q hf
  have hp : (optFuncGuard f).params = f.params := (optFuncGuard_spec f).params
  simp [hf', hp, hbp]

/-- Target join block label for original block `l`. -/
def joinLblOf {f f' : Func VReg} (hf : FuncOptGuard f f') (l : Label) (hl : l < f.blocks.size) : Label :=
  hf.off l + splitBlockCount (hf.plans[l]'(by rw [hf.plansLen]; exact hl)).2 - 1

/-- Synced `(srcPos, tgtLbl, tgtPos)` relation for original block `l`. -/
def SyncPosG {f f' : Func VReg} (hf : FuncOptGuard f f') (l : Label) (hl : l < f.blocks.size)
    (srcPos : Nat) (tgtLbl : Label) (tgtPos : Nat) : Prop :=
  match (hf.plans[l]'(by rw [hf.plansLen]; exact hl)).2 with
  | none =>
      tgtLbl = hf.off l ∧ tgtPos = srcPos ∧ srcPos ≤ f.blocks[l].body.size
  | some (pfx, h) =>
      (tgtLbl = hf.off l ∧ tgtPos = srcPos ∧ srcPos ≤ pfx.length) ∨
      (∃ r, r ≤ h.rest.length ∧ srcPos = pfx.length + h.seg.length + r ∧
        match h.checkSrcs with
        | [] => tgtLbl = hf.off l ∧ tgtPos = pfx.length + 1 + r
        | [_] => tgtLbl = hf.off l + 3 ∧ tgtPos = r
        | _ => tgtLbl = hf.off l + 6 ∧ tgtPos = r)

/-- Suspended frame relation for Pass 2. -/
def SyncFrameRelG (q : VProgram) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramGuard q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOptGuard f f',
      EnvEq hf.dead fr.env fr'.env ∧
      ∀ hl : fr.label < f.blocks.size, SyncPosG hf fr.label hl fr.pos fr'.label fr'.pos

/-- Running frame + memory relation for Pass 2: either synced at `SyncPosG`, or
mid-way (`1 ≤ j < h.seg.length`) inside a matched interleaved window while the
target waits at `(hf.off fr.label, pfx.length)`. -/
def TopRelG (q : VProgram) (ctx : Word) (mem₁ mem₂ : Memory) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgramGuard q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOptGuard f f',
      (mem₁ = mem₂ ∧ EnvEq hf.dead fr.env fr'.env ∧
        ∀ hl : fr.label < f.blocks.size, SyncPosG hf fr.label hl fr.pos fr'.label fr'.pos)
      ∨
      (∃ (hl : fr.label < f.blocks.size) (pfx : List (Inst VReg)) (h : InterleavedHit) (j : Nat) (ρ₀ : Env),
        (hf.plans[fr.label]'(by rw [hf.plansLen]; exact hl)).2 = some (pfx, h) ∧
        1 ≤ j ∧ j < h.seg.length ∧
        fr.pos = pfx.length + j ∧
        fr'.label = hf.off fr.label ∧
        fr'.pos = pfx.length ∧
        EnvEq hf.dead ρ₀ fr'.env ∧
        execSeq ρ₀ mem₂ ctx (h.seg.take j) = some (fr.env, mem₁))

inductive StackRelG (q : VProgram) : List Frame → List Frame → Prop where
  | nil : StackRelG q [] []
  | cons {fr fr' rest rest'} : SyncFrameRelG q fr fr' → StackRelG q rest rest' → StackRelG q (fr :: rest) (fr' :: rest')

def StateRelG (q : VProgram) (s₁ s₂ : State) : Prop :=
  s₂.ctx = s₁.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => s₁.mem = s₂.mem
  | fr :: rest, fr' :: rest' =>
      XmmSync q fr.fn s₁.xmms s₂.xmms ∧ TopRelG q s₁.ctx s₁.mem s₂.mem fr fr' ∧ StackRelG q rest rest'
  | _, _ => False

private theorem topRelG_enter {q : VProgram} {ctx : Word} {mem : Memory} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) : TopRelG q ctx mem mem fr fr := by
  unfold Xv.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  let hfopt := optFuncGuard_spec f
  refine ⟨rfl, rfl, f, optFuncGuard f, hf, optProgramGuard_func_get q hf, hfopt, .inl ⟨rfl, EnvEq.refl _ _, ?_⟩⟩
  intro h0
  unfold SyncPosG
  have hoff0 : hfopt.off 0 = 0 := hfopt.offZero h0
  cases (hfopt.plans[0]'(by rw [hfopt.plansLen]; exact h0)).2 with
  | none => exact ⟨hoff0.symm, rfl, Nat.zero_le _⟩
  | some p => exact .inl ⟨hoff0.symm, rfl, Nat.zero_le _⟩

/-- Helper: execute a 0-tick unconditional jump to an internal diamond block with `params = []`. -/
private theorem xv_step_internal_jmp {q : VProgram} {f' : Func VReg} {b' tb' : Block VReg}
    {fr' : Frame} {rest' : List Frame} {xmms : X86.Xmms} {mem : Memory} {ctx : Word} {tgt : Label}
    (hfq' : q.funcs[fr'.fn]? = some f') (hb' : f'.blocks[fr'.label]? = some b')
    (hpos : fr'.pos = b'.body.size) (hterm : b'.term = .jmp { target := tgt, args := [] })
    (htb' : f'.blocks[tgt]? = some tb') (hparams : tb'.params = []) (hfwd : fr'.label < tgt) :
    Xv.step q { mem, ctx, xmms, stack := fr' :: rest' } =
      .next { mem, ctx, xmms, stack := { fr' with label := tgt, pos := 0 } :: rest' } false := by
  have hnotLt : ¬ fr'.pos < b'.body.size := by omega
  have hnotLe : decide (tgt ≤ fr'.label) = false := decide_eq_false (Nat.not_le.mpr hfwd)
  unfold Xv.step Xv.takeEdge
  simp [hfq', hb', hnotLt, hterm, readAll, htb', hparams, Lir.bindParams, hnotLe]

/-- Helper: execute a 0-tick `guardTerm` conditional jump to an internal diamond block with `params = []`. -/
private theorem xv_step_guard_jcc {q : VProgram} {f' : Func VReg} {b' tb' : Block VReg}
    {fr' : Frame} {rest' : List Frame} {xmms : X86.Xmms} {mem : Memory} {ctx v : Word} {rOff : VReg}
    {fast slow : Label}
    (hfq' : q.funcs[fr'.fn]? = some f') (hb' : f'.blocks[fr'.label]? = some b')
    (hpos : fr'.pos = b'.body.size) (hterm : b'.term = guardTerm rOff fast slow)
    (hr : fr'.env[rOff]? = some v)
    (htb' : f'.blocks[if decide (31 ≤ v.toNat) then fast else slow]? = some tb')
    (hparams : tb'.params = [])
    (hfwd : fr'.label < (if decide (31 ≤ v.toNat) then fast else slow)) :
    Xv.step q { mem, ctx, xmms, stack := fr' :: rest' } =
      .next { mem, ctx, xmms, stack := { fr' with label := if decide (31 ≤ v.toNat) then fast else slow, pos := 0 } :: rest' } false := by
  have hnotLt : ¬ fr'.pos < b'.body.size := by omega
  have hj := execJcc_guardTerm (mem := mem) (ctx := ctx) hr
  have hnotLe : decide ((if decide (31 ≤ v.toNat) then fast else slow) ≤ fr'.label) = false :=
    decide_eq_false (Nat.not_le.mpr hfwd)
  unfold Xv.step Xv.takeEdge
  simp only [hfq', hb', hnotLt, ↓reduceDIte, hterm, guardTerm, hj]
  cases hdec : decide (31 ≤ v.toNat) <;>
    simp only [hdec, Bool.false_eq_true, ↓reduceIte] at htb' hnotLe ⊢ <;>
    simp [readAll, htb', hparams, Lir.bindParams, hnotLe]

/-- Execute a Pass 2 matched window in the target program in `0` clock ticks:
- 0 guards (`checkSrcs = []`): fires `h.vecInst` in 1 free step.
- 1 guard (`checkSrcs = [s]`): runs `guardInsts` + `guardTerm`, taking `fast` (`vec16`) or `slow` (`h.seg`) to `join`.
- 2 guards (`checkSrcs = [s1, s2]`): runs `check1` (+ `check2`), taking `fast` (`vec16`) or `slow1`/`slow2` → `slow` (`h.seg`) to `join`. -/
private theorem exec_guard_diamond_star {q : VProgram} {f f' : Func VReg} {hf : FuncOptGuard f f'}
    {l : Label} (hl : l < f.blocks.size) {pfx : List (Inst VReg)} {h : InterleavedHit}
    (hsp : (hf.plans[l]'(by rw [hf.plansLen]; exact hl)).2 = some (pfx, h))
    {fr' : Frame} {rest' : List Frame} {xmms0 : X86.Xmms} {mem mem' : Memory} {ctx : Word} {ρ₀ ρ' : Env}
    (hfq' : (optProgramGuard q).funcs[fr'.fn]? = some f')
    (hlbl : fr'.label = hf.off l) (hpos : fr'.pos = pfx.length)
    (heq : EnvEq hf.dead ρ₀ fr'.env)
    (hex : execSeq ρ₀ mem ctx h.seg = some (ρ', mem')) :
    ∃ σ' xmms',
      Sem.Star (Xv.step (optProgramGuard q))
        { mem, ctx, xmms := xmms0, stack := fr' :: rest' }
        0
        { mem := mem', ctx, xmms := xmms',
          stack := { fr' with
            label := match h.checkSrcs with | [] => hf.off l | [_] => hf.off l + 3 | _ => hf.off l + 6,
            pos := match h.checkSrcs with | [] => pfx.length + 1 | _ => 0,
            env := σ' } :: rest' } ∧
      EnvEq hf.dead ρ' σ' := by
  obtain ⟨tail, _, hmI⟩ := hf.planSpec l hl pfx h hsp
  obtain ⟨_, hne, hnc, _, hchkSub, hsem⟩ := matchInterleaved_sound hmI
  have hav := hf.avoids l hl
  rw [hsp] at hav
  obtain ⟨hdeadSub, _, hvecAv, _, _, _⟩ := hav
  have hag : ∀ u ∈ h.vecInst.uses, ρ₀[u]? = fr'.env[u]? := fun u hu => heq u (hvecAv u hu)
  obtain ⟨hfrρ, ⟨d, hdσ, hchkEval⟩, ⟨σSlow, hexSlow, hfrSlow⟩, hfastExec⟩ := hsem ρ₀ fr'.env mem ctx ρ' mem' hex hag
  have hfrEnvEq : ∀ (σ1 : Env), (∀ u, u ∉ hf.dead → σ1[u]? = fr'.env[u]?) → EnvEq hf.dead ρ' σ1 := fun σ1 h1 u hu => by
    rw [hfrρ u (fun hm => hu (hdeadSub u hm)), h1 u hu]; exact heq u hu
  rcases checkSrcs_cases h with hchk0 | ⟨s, hchk1⟩ | ⟨s1, s2, hchk2⟩
  · -- Case 1: `checkSrcs = []` (0 guards, direct `vec16` in same block)
    have hvec : Inst.exec fr'.env mem ctx h.vecInst = some (fr'.env, mem') :=
      hfastExec (fun src hsrc => by simp [hchk0] at hsrc)
    have hblk := hf.blockGet l hl 0 (by simp [hsp, splitBlockCount, hchk0])
    simp only [hsp, emitSplitBlocks, hchk0, Nat.add_zero, List.getElem_cons_zero] at hblk
    have hlt' : pfx.length < (pfx ++ [h.vecInst] ++ h.rest).toArray.size := by simp
    have hgetV : (pfx ++ [h.vecInst] ++ h.rest).toArray[pfx.length]'hlt' = h.vecInst := by
      simp [List.getElem_append_right]
    have hncV : ((pfx ++ [h.vecInst] ++ h.rest).toArray[pfx.length]'hlt').isCall = false := by
      rw [hgetV]; rfl
    have hs1 := step_noncall (q := optProgramGuard q) (mem := mem) (ctx := ctx) (xmms := xmms0) (fr := fr') (rest := rest')
      hfq' (hlbl ▸ hblk) (by simp [hpos]) (by simpa [hpos] using hncV)
    have hvecX := execXmm_of_exec' (xmms := xmms0) hvec
    have hstep : Xv.step (optProgramGuard q) { mem, ctx, xmms := xmms0, stack := fr' :: rest' } =
        .next { mem := mem', ctx, xmms := (xmms0.clear .xmm0).clear .xmm1, stack := { fr' with pos := pfx.length + 1 } :: rest' } false := by
      simp only [hpos, hgetV] at hs1
      rw [hvecX] at hs1
      simpa [InterleavedHit.vecInst, xmmAfter] using hs1
    refine ⟨fr'.env, (xmms0.clear .xmm0).clear .xmm1, ?_, hfrEnvEq fr'.env (fun _ _ => rfl)⟩
    simp only [hchk0]
    have hfrEq : ({ fr' with label := hf.off l, pos := pfx.length + 1, env := fr'.env } : Frame) =
        { fr' with pos := pfx.length + 1 } := by cases fr'; simp_all
    rw [hfrEq]
    exact Sem.Star.single hstep
  · -- Case 2: `checkSrcs = [s]` (4-block diamond: head, fast, slow, join)
    obtain ⟨sv, hsv⟩ := hchkEval s (by simp [hchk1])
    let r0 := hf.freshBase + 8 * l
    let r1 := r0 + 1; let r2 := r0 + 2; let r3 := r0 + 3
    have hrD : r0 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 0 (by decide)
    have hrS : r1 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 1 (by decide)
    have hrDf : r2 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 2 (by decide)
    have hrOf : r3 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 3 (by decide)
    have hr0NotS : r0 ∉ s.regs := fun hm => hvecAv r0 (hchkSub s (by simp [hchk1]) r0 hm) hrD
    obtain ⟨σ1, hexG, hr3Val, hfrG⟩ := exec_guardInsts (mem := mem) (ctx := ctx)
      (rD := r0) (rS := r1) (rDiff := r2) (rOff := r3) hdσ hsv hr0NotS
      (Nat.ne_of_gt (Nat.lt_succ_self _))
    have hfrGDead : ∀ u, u ∉ hf.dead → σ1[u]? = fr'.env[u]? := fun u hu =>
      hfrG u (fun e => hu (e ▸ hrD)) (fun e => hu (e ▸ hrS)) (fun e => hu (e ▸ hrDf)) (fun e => hu (e ▸ hrOf))
    have hbHead := hf.blockGet l hl 0 (by simp [hsp, splitBlockCount, hchk1])
    have hbFast := hf.blockGet l hl 1 (by simp [hsp, splitBlockCount, hchk1])
    have hbSlow := hf.blockGet l hl 2 (by simp [hsp, splitBlockCount, hchk1])
    have hbJoin := hf.blockGet l hl 3 (by simp [hsp, splitBlockCount, hchk1])
    simp only [hsp, emitSplitBlocks, hchk1, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hbHead hbFast hbSlow hbJoin
    -- Execute `guardInsts` in `head` (4 free steps)
    obtain ⟨xmmsG, hstarG⟩ : ∃ xmmsG, Sem.Star (Xv.step (optProgramGuard q))
        { mem, ctx, xmms := xmms0, stack := fr' :: rest' } 0
        { mem, ctx, xmms := xmmsG, stack := { fr' with pos := pfx.length + 4, env := σ1 } :: rest' } := by
      obtain ⟨xmmsG, h1⟩ := xv_star_seq (q := optProgramGuard q) (fr := fr') (rest := rest') hfq' (hlbl ▸ hbHead)
        (guardInsts h.dst s r0 r1 r2 r3) pfx.length fr'.env xmms0 mem (by simp [guardInsts])
        (fun idx hidx => by simp only [List.getElem_toArray, List.getElem_append_right (Nat.le_add_right pfx.length idx), Nat.add_sub_cancel_left]; rfl)
        (guardInsts_isCall _ _ _ _ _ _) hexG
      have hfrEq : ({ fr' with pos := pfx.length, env := fr'.env } : Frame) = fr' := by cases fr'; simp_all
      exact ⟨xmmsG, by simpa [hfrEq, guardInsts] using h1⟩
    -- Branch via `guardTerm`
    by_cases htake : 31 ≤ ((d - sv) + 15).toNat
    · -- Fast path (`taken = true`, jump to `hf.off l + 1`)
      have hdec : decide (31 ≤ ((d - sv) + 15).toNat) = true := decide_eq_true htake
      have hstepJcc := xv_step_guard_jcc (q := optProgramGuard q) (fr' := { fr' with pos := pfx.length + 4, env := σ1 })
        (rest' := rest') (xmms := xmmsG) (mem := mem) (ctx := ctx) (rOff := r3) (fast := hf.off l + 1) (slow := hf.off l + 2)
        hfq' (by simpa [hlbl] using hbHead) (by simp [guardInsts]) rfl hr3Val
        (by rw [hdec]; exact hbFast) rfl (by rw [hlbl, hdec]; exact Nat.lt_add_of_pos_right (by decide))
      simp only [hdec, ↓reduceIte] at hstepJcc
      have hdisj : ∀ i < 16, ∀ j < 16, d + UInt64.ofNat j ≠ sv + UInt64.ofNat i := u64_disjoint16_of_guard htake
      have hvec0 : Inst.exec fr'.env mem ctx h.vecInst = some (fr'.env, mem') := by
        apply hfastExec; intro src hsrc d' s' hd' hs'
        simp only [hchk1, List.mem_singleton] at hsrc; subst hsrc
        rw [hdσ] at hd'; cases hd'; rw [hsv] at hs'; cases hs'; exact hdisj
      have hvec1 : Inst.exec σ1 mem ctx h.vecInst = some (σ1, mem') := by
        obtain ⟨σ1', hex1, heq1⟩ := Inst.exec_congr (D := hf.dead) (ρ := fr'.env) (σ := σ1)
          (fun u hu => (hfrGDead u hu).symm) hvecAv hvec0
        have hσ1Eq : σ1' = σ1 := by
          simp only [InterleavedHit.vecInst, Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex1
          obtain ⟨_, _, _, _, _, _, _, _, hret⟩ := hex1; cases hret; rfl
        rwa [hσ1Eq] at hex1
      have hvec1X := execXmm_of_exec' (xmms := xmmsG) hvec1
      have hstepFast : Xv.step (optProgramGuard q)
          { mem, ctx, xmms := xmmsG, stack := { fr' with label := hf.off l + 1, pos := 0, env := σ1 } :: rest' } =
          .next { mem := mem', ctx, xmms := (xmmsG.clear .xmm0).clear .xmm1, stack := { fr' with label := hf.off l + 1, pos := 1, env := σ1 } :: rest' } false := by
        have hs := step_noncall (q := optProgramGuard q) (mem := mem) (ctx := ctx) (xmms := xmmsG)
          (fr := { fr' with label := hf.off l + 1, pos := 0, env := σ1 }) (rest := rest')
          hfq' hbFast (by simp) (by rfl)
        simp only [List.getElem_toArray, List.getElem_singleton] at hs
        rw [hvec1X] at hs
        simpa [InterleavedHit.vecInst, xmmAfter] using hs
      have hstepJoin := xv_step_internal_jmp (q := optProgramGuard q)
        (fr' := { fr' with label := hf.off l + 1, pos := 1, env := σ1 }) (rest' := rest')
        (xmms := (xmmsG.clear .xmm0).clear .xmm1) (mem := mem') (ctx := ctx) (tgt := hf.off l + 3) hfq' hbFast (by simp) rfl hbJoin rfl
        (Nat.add_lt_add_left (by decide) _)
      refine ⟨σ1, (xmmsG.clear .xmm0).clear .xmm1, ?_, hfrEnvEq σ1 hfrGDead⟩
      simp only [hchk1]
      exact hstarG.trans (Sem.Star.free hstepJcc (Sem.Star.free hstepFast (Sem.Star.single hstepJoin)))
    · -- Slow path (`taken = false`, jump to `hf.off l + 2`, run `h.seg`, jump to `hf.off l + 3`)
      have hdec : decide (31 ≤ ((d - sv) + 15).toNat) = false := decide_eq_false htake
      have hstepJcc := xv_step_guard_jcc (q := optProgramGuard q) (fr' := { fr' with pos := pfx.length + 4, env := σ1 })
        (rest' := rest') (xmms := xmmsG) (mem := mem) (ctx := ctx) (rOff := r3) (fast := hf.off l + 1) (slow := hf.off l + 2)
        hfq' (by simpa [hlbl] using hbHead) (by simp [guardInsts]) rfl hr3Val
        (by rw [hdec]; exact hbSlow) rfl (by rw [hlbl, hdec]; exact Nat.lt_add_of_pos_right (by decide))
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hstepJcc
      have hag1 : ∀ u ∈ h.vecInst.uses, ρ₀[u]? = σ1[u]? := fun u hu => by
        rw [hfrGDead u (hvecAv u hu)]; exact hag u hu
      obtain ⟨_, _, ⟨σ2, hexSlow1, hfrSlow1⟩, _⟩ := hsem ρ₀ σ1 mem ctx ρ' mem' hex hag1
      obtain ⟨xmmsS, hstarSlow⟩ : ∃ xmmsS, Sem.Star (Xv.step (optProgramGuard q))
          { mem, ctx, xmms := xmmsG, stack := { fr' with label := hf.off l + 2, pos := 0, env := σ1 } :: rest' } 0
          { mem := mem', ctx, xmms := xmmsS, stack := { fr' with label := hf.off l + 2, pos := h.seg.length, env := σ2 } :: rest' } := by
        obtain ⟨xmmsS, h1⟩ := xv_star_seq (q := optProgramGuard q)
          (fr := { fr' with label := hf.off l + 2, pos := 0, env := σ1 }) (rest := rest')
          hfq' hbSlow h.seg 0 σ1 xmmsG mem (by simp) (fun idx hidx => by simp) hnc hexSlow1
        exact ⟨xmmsS, by simpa using h1⟩
      have hstepJoin := xv_step_internal_jmp (q := optProgramGuard q)
        (fr' := { fr' with label := hf.off l + 2, pos := h.seg.length, env := σ2 }) (rest' := rest')
        (xmms := xmmsS) (mem := mem') (ctx := ctx) (tgt := hf.off l + 3) hfq' hbSlow (by simp) rfl hbJoin rfl
        (Nat.add_lt_add_left (by decide) _)
      refine ⟨σ2, xmmsS, ?_, hfrEnvEq σ2 (fun u hu => by rw [hfrSlow1 u (fun hm => hu (hdeadSub u hm))]; exact hfrGDead u hu)⟩
      simp only [hchk1]
      exact hstarG.trans (Sem.Star.free hstepJcc (hstarSlow.trans (Sem.Star.single hstepJoin)))
  · -- Case 3: `checkSrcs = [s1, s2]` (7-block diamond: check1, check2, fast, slow1, slow2, slow, join)
    obtain ⟨sv1, hsv1⟩ := hchkEval s1 (by simp [hchk2])
    obtain ⟨sv2, hsv2⟩ := hchkEval s2 (by simp [hchk2])
    let r0 := hf.freshBase + 8 * l
    let r1 := r0 + 1; let r2 := r0 + 2; let r3 := r0 + 3
    let r4 := r0 + 4; let r5 := r0 + 5; let r6 := r0 + 6; let r7 := r0 + 7
    have hr0 : r0 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 0 (by decide)
    have hr1 : r1 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 1 (by decide)
    have hr2 : r2 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 2 (by decide)
    have hr3 : r3 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 3 (by decide)
    have hr4 : r4 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 4 (by decide)
    have hr5 : r5 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 5 (by decide)
    have hr6 : r6 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 6 (by decide)
    have hr7 : r7 ∈ hf.dead := hf.freshGuard l hl pfx h hsp 7 (by decide)
    have hr0NotS1 : r0 ∉ s1.regs := fun hm => hvecAv r0 (hchkSub s1 (by simp [hchk2]) r0 hm) hr0
    have hr4NotS2 : r4 ∉ s2.regs := fun hm => hvecAv r4 (hchkSub s2 (by simp [hchk2]) r4 hm) hr4
    obtain ⟨σ1, hexG1, hr3Val, hfrG1⟩ := exec_guardInsts (mem := mem) (ctx := ctx)
      (rD := r0) (rS := r1) (rDiff := r2) (rOff := r3) hdσ hsv1 hr0NotS1
      (Nat.ne_of_gt (Nat.lt_succ_self _))
    have hfrG1Dead : ∀ u, u ∉ hf.dead → σ1[u]? = fr'.env[u]? := fun u hu =>
      hfrG1 u (fun e => hu (e ▸ hr0)) (fun e => hu (e ▸ hr1)) (fun e => hu (e ▸ hr2)) (fun e => hu (e ▸ hr3))
    have hbC1 := hf.blockGet l hl 0 (by simp [hsp, splitBlockCount, hchk2])
    have hbC2 := hf.blockGet l hl 1 (by simp [hsp, splitBlockCount, hchk2])
    have hbFast := hf.blockGet l hl 2 (by simp [hsp, splitBlockCount, hchk2])
    have hbS1 := hf.blockGet l hl 3 (by simp [hsp, splitBlockCount, hchk2])
    have hbS2 := hf.blockGet l hl 4 (by simp [hsp, splitBlockCount, hchk2])
    have hbSlow := hf.blockGet l hl 5 (by simp [hsp, splitBlockCount, hchk2])
    have hbJoin := hf.blockGet l hl 6 (by simp [hsp, splitBlockCount, hchk2])
    simp only [hsp, emitSplitBlocks, hchk2, Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hbC1 hbC2 hbFast hbS1 hbS2 hbSlow hbJoin
    obtain ⟨xmmsG1, hstarG1⟩ : ∃ xmmsG1, Sem.Star (Xv.step (optProgramGuard q))
        { mem, ctx, xmms := xmms0, stack := fr' :: rest' } 0
        { mem, ctx, xmms := xmmsG1, stack := { fr' with pos := pfx.length + 4, env := σ1 } :: rest' } := by
      obtain ⟨xmmsG1, h1⟩ := xv_star_seq (q := optProgramGuard q) (fr := fr') (rest := rest') hfq' (hlbl ▸ hbC1)
        (guardInsts h.dst s1 r0 r1 r2 r3) pfx.length fr'.env xmms0 mem (by simp [guardInsts])
        (fun idx hidx => by simp only [List.getElem_toArray, List.getElem_append_right (Nat.le_add_right pfx.length idx), Nat.add_sub_cancel_left]; rfl)
        (guardInsts_isCall _ _ _ _ _ _) hexG1
      have hfrEq : ({ fr' with pos := pfx.length, env := fr'.env } : Frame) = fr' := by cases fr'; simp_all
      exact ⟨xmmsG1, by simpa [hfrEq, guardInsts] using h1⟩
    by_cases htake1 : 31 ≤ ((d - sv1) + 15).toNat
    · -- First guard passes → `check2` (`hf.off l + 1`)
      have hdec1 : decide (31 ≤ ((d - sv1) + 15).toNat) = true := decide_eq_true htake1
      have hstepJcc1 := xv_step_guard_jcc (q := optProgramGuard q) (fr' := { fr' with pos := pfx.length + 4, env := σ1 })
        (rest' := rest') (xmms := xmmsG1) (mem := mem) (ctx := ctx) (rOff := r3) (fast := hf.off l + 1) (slow := hf.off l + 3)
        hfq' (by simpa [hlbl] using hbC1) (by simp [guardInsts]) rfl hr3Val
        (by rw [hdec1]; exact hbC2) rfl (by rw [hlbl, hdec1]; exact Nat.lt_add_of_pos_right (by decide))
      simp only [hdec1, ↓reduceIte] at hstepJcc1
      have hd1 : evalAmode σ1 ctx h.dst = some d := by
        rw [← hdσ]; apply evalAmode_congr; intro r hr
        exact hfrG1Dead r (hvecAv r (by simp [InterleavedHit.vecInst, Inst.uses, hr]))
      have hsv2_1 : evalAmode σ1 ctx s2 = some sv2 := by
        rw [← hsv2]; apply evalAmode_congr; intro r hr
        exact hfrG1Dead r (hvecAv r (hchkSub s2 (by simp [hchk2]) r hr))
      obtain ⟨σ2, hexG2, hr7Val, hfrG2⟩ := exec_guardInsts (mem := mem) (ctx := ctx)
        (rD := r4) (rS := r5) (rDiff := r6) (rOff := r7) hd1 hsv2_1 hr4NotS2
        (Nat.ne_of_gt (Nat.lt_succ_self _))
      have hfrG2Dead : ∀ u, u ∉ hf.dead → σ2[u]? = fr'.env[u]? := fun u hu => by
        rw [hfrG2 u (fun e => hu (e ▸ hr4)) (fun e => hu (e ▸ hr5)) (fun e => hu (e ▸ hr6)) (fun e => hu (e ▸ hr7))]
        exact hfrG1Dead u hu
      obtain ⟨xmmsG2, hstarG2⟩ : ∃ xmmsG2, Sem.Star (Xv.step (optProgramGuard q))
          { mem, ctx, xmms := xmmsG1, stack := { fr' with label := hf.off l + 1, pos := 0, env := σ1 } :: rest' } 0
          { mem, ctx, xmms := xmmsG2, stack := { fr' with label := hf.off l + 1, pos := 4, env := σ2 } :: rest' } := by
        obtain ⟨xmmsG2, h1⟩ := xv_star_seq (q := optProgramGuard q)
          (fr := { fr' with label := hf.off l + 1, pos := 0, env := σ1 }) (rest := rest')
          hfq' hbC2 (guardInsts h.dst s2 r4 r5 r6 r7) 0 σ1 xmmsG1 mem (by simp [guardInsts])
          (fun idx hidx => by simp only [List.getElem_toArray, Nat.zero_add]; rfl)
          (guardInsts_isCall _ _ _ _ _ _) hexG2
        exact ⟨xmmsG2, by simpa [guardInsts] using h1⟩
      by_cases htake2 : 31 ≤ ((d - sv2) + 15).toNat
      · -- Both guards pass → `fast` (`hf.off l + 2`) → `join` (`hf.off l + 6`)
        have hdec2 : decide (31 ≤ ((d - sv2) + 15).toNat) = true := decide_eq_true htake2
        have hstepJcc2 := xv_step_guard_jcc (q := optProgramGuard q)
          (fr' := { fr' with label := hf.off l + 1, pos := 4, env := σ2 })
          (rest' := rest') (xmms := xmmsG2) (mem := mem) (ctx := ctx) (rOff := r7) (fast := hf.off l + 2) (slow := hf.off l + 4)
          hfq' hbC2 (by simp [guardInsts]) rfl hr7Val (by rw [hdec2]; exact hbFast) rfl
          (by rw [hdec2]; exact Nat.add_lt_add_left (by decide) _)
        simp only [hdec2, ↓reduceIte] at hstepJcc2
        have hvec0 : Inst.exec fr'.env mem ctx h.vecInst = some (fr'.env, mem') := by
          apply hfastExec; intro src hsrc d' s' hd' hs'
          rw [hdσ] at hd'; cases hd'
          simp only [hchk2, List.mem_cons, List.not_mem_nil, or_false] at hsrc
          rcases hsrc with rfl | rfl
          · rw [hsv1] at hs'; cases hs'; exact u64_disjoint16_of_guard htake1
          · rw [hsv2] at hs'; cases hs'; exact u64_disjoint16_of_guard htake2
        have hvec2 : Inst.exec σ2 mem ctx h.vecInst = some (σ2, mem') := by
          obtain ⟨σ2', hex2, _⟩ := Inst.exec_congr (D := hf.dead) (ρ := fr'.env) (σ := σ2)
            (fun u hu => (hfrG2Dead u hu).symm) hvecAv hvec0
          have hσ2Eq : σ2' = σ2 := by
            simp only [InterleavedHit.vecInst, Inst.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex2
            obtain ⟨_, _, _, _, _, _, _, _, hret⟩ := hex2; cases hret; rfl
          rwa [hσ2Eq] at hex2
        have hvec2X := execXmm_of_exec' (xmms := xmmsG2) hvec2
        have hstepFast : Xv.step (optProgramGuard q)
            { mem, ctx, xmms := xmmsG2, stack := { fr' with label := hf.off l + 2, pos := 0, env := σ2 } :: rest' } =
            .next { mem := mem', ctx, xmms := (xmmsG2.clear .xmm0).clear .xmm1, stack := { fr' with label := hf.off l + 2, pos := 1, env := σ2 } :: rest' } false := by
          have hs := step_noncall (q := optProgramGuard q) (mem := mem) (ctx := ctx) (xmms := xmmsG2)
            (fr := { fr' with label := hf.off l + 2, pos := 0, env := σ2 }) (rest := rest')
            hfq' hbFast (by simp) (by rfl)
          simp only [List.getElem_toArray, List.getElem_singleton] at hs
          rw [hvec2X] at hs
          simpa [InterleavedHit.vecInst, xmmAfter] using hs
        have hstepJoin := xv_step_internal_jmp (q := optProgramGuard q)
          (fr' := { fr' with label := hf.off l + 2, pos := 1, env := σ2 }) (rest' := rest')
          (xmms := (xmmsG2.clear .xmm0).clear .xmm1) (mem := mem') (ctx := ctx) (tgt := hf.off l + 6) hfq' hbFast (by simp) rfl hbJoin rfl
          (Nat.add_lt_add_left (by decide) _)
        refine ⟨σ2, (xmmsG2.clear .xmm0).clear .xmm1, ?_, hfrEnvEq σ2 hfrG2Dead⟩
        simp only [hchk2]
        exact hstarG1.trans (Sem.Star.free hstepJcc1 (hstarG2.trans (Sem.Star.free hstepJcc2 (Sem.Star.free hstepFast (Sem.Star.single hstepJoin)))))
      · -- Second guard fails → `slow2` (`hf.off l + 4`) → `slow` (`hf.off l + 5`) → `join` (`hf.off l + 6`)
        have hdec2 : decide (31 ≤ ((d - sv2) + 15).toNat) = false := decide_eq_false htake2
        have hstepJcc2 := xv_step_guard_jcc (q := optProgramGuard q)
          (fr' := { fr' with label := hf.off l + 1, pos := 4, env := σ2 })
          (rest' := rest') (xmms := xmmsG2) (mem := mem) (ctx := ctx) (rOff := r7) (fast := hf.off l + 2) (slow := hf.off l + 4)
          hfq' hbC2 (by simp [guardInsts]) rfl hr7Val (by rw [hdec2]; exact hbS2) rfl
          (by rw [hdec2]; exact Nat.add_lt_add_left (by decide) _)
        simp only [hdec2, Bool.false_eq_true, ↓reduceIte] at hstepJcc2
        have hstepS2 := xv_step_internal_jmp (q := optProgramGuard q)
          (fr' := { fr' with label := hf.off l + 4, pos := 0, env := σ2 }) (rest' := rest')
          (xmms := xmmsG2) (mem := mem) (ctx := ctx) (tgt := hf.off l + 5) hfq' hbS2 rfl rfl hbSlow rfl
          (Nat.add_lt_add_left (by decide) _)
        have hag2 : ∀ u ∈ h.vecInst.uses, ρ₀[u]? = σ2[u]? := fun u hu => by
          rw [hfrG2Dead u (hvecAv u hu)]; exact hag u hu
        obtain ⟨_, _, ⟨σ3, hexSlow2, hfrSlow2⟩, _⟩ := hsem ρ₀ σ2 mem ctx ρ' mem' hex hag2
        obtain ⟨xmmsS, hstarSlow⟩ : ∃ xmmsS, Sem.Star (Xv.step (optProgramGuard q))
            { mem, ctx, xmms := xmmsG2, stack := { fr' with label := hf.off l + 5, pos := 0, env := σ2 } :: rest' } 0
            { mem := mem', ctx, xmms := xmmsS, stack := { fr' with label := hf.off l + 5, pos := h.seg.length, env := σ3 } :: rest' } := by
          obtain ⟨xmmsS, h1⟩ := xv_star_seq (q := optProgramGuard q)
            (fr := { fr' with label := hf.off l + 5, pos := 0, env := σ2 }) (rest := rest')
            hfq' hbSlow h.seg 0 σ2 xmmsG2 mem (by simp) (fun idx hidx => by simp) hnc hexSlow2
          exact ⟨xmmsS, by simpa using h1⟩
        have hstepJoin := xv_step_internal_jmp (q := optProgramGuard q)
          (fr' := { fr' with label := hf.off l + 5, pos := h.seg.length, env := σ3 }) (rest' := rest')
          (xmms := xmmsS) (mem := mem') (ctx := ctx) (tgt := hf.off l + 6) hfq' hbSlow (by simp) rfl hbJoin rfl
          (Nat.add_lt_add_left (by decide) _)
        refine ⟨σ3, xmmsS, ?_, hfrEnvEq σ3 (fun u hu => by rw [hfrSlow2 u (fun hm => hu (hdeadSub u hm))]; exact hfrG2Dead u hu)⟩
        simp only [hchk2]
        exact hstarG1.trans (Sem.Star.free hstepJcc1 (hstarG2.trans (Sem.Star.free hstepJcc2 (Sem.Star.free hstepS2 (hstarSlow.trans (Sem.Star.single hstepJoin))))))
    · -- First guard fails → `slow1` (`hf.off l + 3`) → `slow` (`hf.off l + 5`) → `join` (`hf.off l + 6`)
      have hdec1 : decide (31 ≤ ((d - sv1) + 15).toNat) = false := decide_eq_false htake1
      have hstepJcc1 := xv_step_guard_jcc (q := optProgramGuard q) (fr' := { fr' with pos := pfx.length + 4, env := σ1 })
        (rest' := rest') (xmms := xmmsG1) (mem := mem) (ctx := ctx) (rOff := r3) (fast := hf.off l + 1) (slow := hf.off l + 3)
        hfq' (by simpa [hlbl] using hbC1) (by simp [guardInsts]) rfl hr3Val
        (by rw [hdec1]; exact hbS1) rfl (by rw [hlbl, hdec1]; exact Nat.lt_add_of_pos_right (by decide))
      simp only [hdec1, Bool.false_eq_true, ↓reduceIte] at hstepJcc1
      have hstepS1 := xv_step_internal_jmp (q := optProgramGuard q)
        (fr' := { fr' with label := hf.off l + 3, pos := 0, env := σ1 }) (rest' := rest')
        (xmms := xmmsG1) (mem := mem) (ctx := ctx) (tgt := hf.off l + 5) hfq' hbS1 rfl rfl hbSlow rfl
        (Nat.add_lt_add_left (by decide) _)
      have hag1 : ∀ u ∈ h.vecInst.uses, ρ₀[u]? = σ1[u]? := fun u hu => by
        rw [hfrG1Dead u (hvecAv u hu)]; exact hag u hu
      obtain ⟨_, _, ⟨σ2, hexSlow1, hfrSlow1⟩, _⟩ := hsem ρ₀ σ1 mem ctx ρ' mem' hex hag1
      obtain ⟨xmmsS, hstarSlow⟩ : ∃ xmmsS, Sem.Star (Xv.step (optProgramGuard q))
          { mem, ctx, xmms := xmmsG1, stack := { fr' with label := hf.off l + 5, pos := 0, env := σ1 } :: rest' } 0
          { mem := mem', ctx, xmms := xmmsS, stack := { fr' with label := hf.off l + 5, pos := h.seg.length, env := σ2 } :: rest' } := by
        obtain ⟨xmmsS, h1⟩ := xv_star_seq (q := optProgramGuard q)
          (fr := { fr' with label := hf.off l + 5, pos := 0, env := σ1 }) (rest := rest')
          hfq' hbSlow h.seg 0 σ1 xmmsG1 mem (by simp) (fun idx hidx => by simp) hnc hexSlow1
        exact ⟨xmmsS, by simpa using h1⟩
      have hstepJoin := xv_step_internal_jmp (q := optProgramGuard q)
        (fr' := { fr' with label := hf.off l + 5, pos := h.seg.length, env := σ2 }) (rest' := rest')
        (xmms := xmmsS) (mem := mem') (ctx := ctx) (tgt := hf.off l + 6) hfq' hbSlow (by simp) rfl hbJoin rfl
        (Nat.add_lt_add_left (by decide) _)
      refine ⟨σ2, xmmsS, ?_, hfrEnvEq σ2 (fun u hu => by rw [hfrSlow1 u (fun hm => hu (hdeadSub u hm))]; exact hfrG1Dead u hu)⟩
      simp only [hchk2]
      exact hstarG1.trans (Sem.Star.free hstepJcc1 (Sem.Star.free hstepS1 (hstarSlow.trans (Sem.Star.single hstepJoin))))

/-- Helper: extract the target join block and its properties when source reaches `b.body.size`. -/
private theorem guard_at_term {f f' : Func VReg} {hf : FuncOptGuard f f'} {l : Label} (hl : l < f.blocks.size)
    {tgtLbl tgtPos : Nat} (hsync : SyncPosG hf l hl f.blocks[l].body.size tgtLbl tgtPos) :
    ∃ jb, f'.blocks[tgtLbl]? = some jb ∧
      tgtLbl = hf.off l + splitBlockCount (hf.plans[l]'(by rw [hf.plansLen]; exact hl)).2 - 1 ∧
      tgtPos = jb.body.size ∧
      jb.term = remapTerm hf.off f.blocks[l].term ∧
      (∀ u ∈ f.blocks[l].term.uses, u ∉ hf.dead) ∧
      (∀ u ∈ f.blocks[l].term.edgeUses, u ∉ hf.dead) := by
  have hav := hf.avoids l hl
  unfold SyncPosG at hsync
  cases hsp : (hf.plans[l]'(by rw [hf.plansLen]; exact hl)).2 with
  | none =>
      rw [hsp] at hsync hav
      obtain ⟨rfl, rfl, _⟩ := hsync
      have hb := hf.blockGet l hl 0 (by simp [hsp, splitBlockCount])
      simp only [hsp, emitSplitBlocks, Nat.add_zero, List.getElem_cons_zero] at hb
      exact ⟨_, hb, by simp [splitBlockCount], rfl, rfl, hav.2.1, hav.2.2⟩
  | some p =>
      rcases p with ⟨pfx, h⟩
      rw [hsp] at hsync hav
      obtain ⟨tail, hbodyEq, hmI⟩ := hf.planSpec l hl pfx h hsp
      obtain ⟨htailEq, hne, _, _, _, _⟩ := matchInterleaved_sound hmI
      have hsegPos : 0 < h.seg.length := by cases hs : h.seg with | nil => exact absurd hs hne | cons _ _ => simp
      have hbodyLen : f.blocks[l].body.size = pfx.length + h.seg.length + h.rest.length := by
        have := congrArg List.length hbodyEq
        rw [htailEq, List.length_append, List.length_append, Array.length_toList] at this; omega
      rcases hsync with ⟨_, _, hle⟩ | ⟨r, hrle, hreq, hchk⟩
      · omega
      · have hrEq : r = h.rest.length := by omega
        subst hrEq
        rcases checkSrcs_cases h with hc0 | ⟨s, hc1⟩ | ⟨s1, s2, hc2⟩
        · rw [hc0] at hchk; obtain ⟨rfl, rfl⟩ := hchk
          have hb := hf.blockGet l hl 0 (by simp [hsp, splitBlockCount, hc0])
          simp only [hsp, emitSplitBlocks, hc0, Nat.add_zero, List.getElem_cons_zero] at hb
          exact ⟨_, hb, by simp [splitBlockCount, hc0], by simp; omega, rfl, hav.2.2.2.2.1, hav.2.2.2.2.2⟩
        · rw [hc1] at hchk; obtain ⟨rfl, rfl⟩ := hchk
          have hb := hf.blockGet l hl 3 (by simp [hsp, splitBlockCount, hc1])
          simp only [hsp, emitSplitBlocks, hc1, List.getElem_cons_succ, List.getElem_cons_zero] at hb
          exact ⟨_, hb, by simp [splitBlockCount, hc1], by simp, rfl, hav.2.2.2.2.1, hav.2.2.2.2.2⟩
        · rw [hc2] at hchk; obtain ⟨rfl, rfl⟩ := hchk
          have hb := hf.blockGet l hl 6 (by simp [hsp, splitBlockCount, hc2])
          simp only [hsp, emitSplitBlocks, hc2, List.getElem_cons_succ, List.getElem_cons_zero] at hb
          exact ⟨_, hb, by simp [splitBlockCount, hc2], by simp, rfl, hav.2.2.2.2.1, hav.2.2.2.2.2⟩

private theorem takeEdge_step_rel_guard {q : VProgram} {f f' : Func VReg} {hf : FuncOptGuard f f'}
    {s₁ s₂ : State} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env} {e : Edge VReg}
    {s₁' : State} {b : Bool} (hl : fr.label < f.blocks.size)
    (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts)
    (hjlbl : fr'.label = hf.off fr.label + splitBlockCount (hf.plans[fr.label]'(by rw [hf.plansLen]; exact hl)).2 - 1)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramGuard q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem) (hxm : XmmSync q fr.fn s₁.xmms s₂.xmms)
    (heq : EnvEq hf.dead ρ σ) (he : ∀ u ∈ e.args, u ∉ hf.dead)
    (hrest : StackRelG q rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' σ (remapEdge hf.off e) = .next s₂' b ∧ StateRelG q s₁' s₂' := by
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
              have hra' : readAll σ e.args = some vals := by rw [← readAll_congr heq he, hra]
              have htLt : e.target < f.blocks.size := (Array.getElem?_eq_some_iff.mp htb).1
              have htEq : f.blocks[e.target] = tb := (Array.getElem?_eq_some_iff.mp htb).2
              have htb0 := hf.blockGet e.target htLt 0 (splitBlockCount_pos _)
              simp only [Nat.add_zero] at htb0
              have hparams : ((emitSplitBlocks hf.off f.blocks[e.target] (hf.off e.target)
                  (hf.freshBase + 8 * e.target) (hf.plans[e.target]'(by rw [hf.plansLen]; exact htLt)).2)[0]'(by
                    rw [emitSplitBlocks_length]; exact splitBlockCount_pos _)).params = tb.params := by
                rw [← htEq]
                exact emitSplitBlocks_head_params _ _ _ _ _
              obtain ⟨σ₁, hbp', heq₁⟩ := heq.bindParams hbp
              have hch : decide (hf.off e.target ≤ fr'.label) = decide (e.target ≤ fr.label) := by
                rw [hjlbl]; exact hf.joinCharge fr.label hl e.target htLt
              refine ⟨{ s₂ with stack := { fr' with label := hf.off e.target, pos := 0, env := σ₁ } :: rest' }, ?_, hctx, hxm, ?_, hrest⟩
              · simp only [remapEdge, hra', htb0, hparams, hbp']
                exact congrArg (Sem.Step.next _) hch
              refine ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨hmem, heq₁, fun htLt' => ?_⟩⟩
              unfold SyncPosG
              cases (hf.plans[e.target]'(by rw [hf.plansLen]; exact htLt')).2 with
              | none => exact ⟨rfl, rfl, Nat.zero_le _⟩
              | some _ => exact .inl ⟨rfl, rfl, Nat.zero_le _⟩

/-- Helper: execute a single unchanged instruction step (either `call` or non-call) at a synced position. -/
private theorem guard_step_unchanged {q : VProgram} {f f' : Func VReg} {hf : FuncOptGuard f f'}
    {mem₁ : Memory} {ctx₁ : Word} {xmms₁ xmms₂ : X86.Xmms} {fr fr' : Frame} {rest rest' : List Frame}
    {s₁' : State} {ch : Bool} {b b' : Block VReg}
    (hl : fr.label < f.blocks.size) (hfn : fr'.fn = fr.fn) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgramGuard q).funcs[fr'.fn]? = some f')
    (hb : f.blocks[fr.label]? = some b) (hb' : f'.blocks[fr'.label]? = some b')
    (hlt : fr.pos < b.body.size) (hlt' : fr'.pos < b'.body.size)
    (hbiEq : b.body[fr.pos] = b'.body[fr'.pos])
    (havI : ∀ u ∈ b'.body[fr'.pos].uses, u ∉ hf.dead)
    (hxm : XmmSync q fr.fn xmms₁ xmms₂)
    (heq : EnvEq hf.dead fr.env fr'.env)
    (hrest : StackRelG q rest rest')
    (hsyncNext : SyncPosG hf fr.label hl (fr.pos + 1) fr'.label (fr'.pos + 1))
    (hs : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s₁' ch) :
    ∃ s₂', Sem.Star (Xv.step (optProgramGuard q)) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } ch.toNat s₂' ∧
      StateRelG q s₁' s₂' := by
  have hs0 := hs
  unfold Xv.step at hs
  simp only [hfq, hb, hlt, ↓reduceDIte, hbiEq] at hs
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
                have havA : ∀ u ∈ args, u ∉ hf.dead := fun u hu => havI u (by simp [hinst, Inst.uses, hu])
                have hread' : readAll fr'.env args = some vals := by rw [← readAll_congr heq havA, hread]
                have hent' := enter_optProgramGuard hent
                have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                    .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rets } :: rest' } true := by
                  unfold Xv.step; simp [hfq', hb', hlt', hinst, hread', hent']
                refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), topRelG_enter hent, StackRelG.cons ?_ hrest⟩
                refine ⟨hfn, rfl, f, f', hfq, hfq', hf, heq, fun _ => hsyncNext⟩
    | op _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | fused _ _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | chain _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | move _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | zero _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | vec16 _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
    | vec _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
  · have hnc' : b'.body[fr'.pos].isCall = false := Bool.eq_false_iff.mpr hcall
    have hncS : b.body[fr.pos].isCall = false := by rw [hbiEq]; exact hnc'
    have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hlt hncS
    rw [hbiEq] at hs1
    have hs' := step_noncall (q := optProgramGuard q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₂) (rest := rest') hfq' hb' hlt' hnc'
    cases hex : Inst.execXmm fr.env xmms₁ mem₁ ctx₁ b'.body[fr'.pos] with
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
          cases hinst : b'.body[fr'.pos] with
          | vec vi =>
              rw [hinst] at hex
              obtain ⟨σ', hex', heq'⟩ := vecInst_exec_congr heq (by rw [← hinst]; exact havI) hex
              have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                  .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                rw [hs', hinst]; simp [Inst.execXmm, hex']
              refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest⟩
              exact ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun _ => hsyncNext⟩⟩
          | _ =>
              have hnv : ∀ vi, b'.body[fr'.pos] ≠ .vec vi := fun vi h => by rw [hinst] at h; cases h
              obtain ⟨hex0, hxmOut⟩ := execXmm_to_exec hnv hex
              obtain ⟨σ', hex', heq'⟩ := Inst.exec_congr heq havI hex0
              have hxm' := execXmm_of_exec' (xmms := xmms₂) hex'
              rw [← hxmOut] at hxm'
              have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                  .next { mem := mem₁', ctx := ctx₁, xmms := xmms₁', stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                rw [hs', hxm']
              refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest⟩
              exact ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun _ => hsyncNext⟩⟩
        · have hfvF : funcHasVec f = false := Bool.eq_false_iff.mpr hfv
          have hnv : ∀ vi, b'.body[fr'.pos] ≠ .vec vi := fun vi h =>
            funcHasVec_false_ne_vec hfvF hb hlt vi (hbiEq.trans h)
          obtain ⟨hex0, _⟩ := execXmm_to_exec hnv hex
          obtain ⟨σ', hex', heq'⟩ := Inst.exec_congr heq havI hex0
          have hxm' := execXmm_of_exec' (xmms := xmms₂) hex'
          have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
              .next { mem := mem₁', ctx := ctx₁, xmms := xmmAfter b'.body[fr'.pos] xmms₂,
                      stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
            rw [hs', hxm']
          refine ⟨_, Sem.Star.single hstep', rfl,
            (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
          exact ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun _ => hsyncNext⟩⟩

theorem optProgramGuard_lockstep (q : VProgram) :
    Validate.LockStep (Xv.step q) (Xv.step (optProgramGuard q)) (StateRelG q) where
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
            obtain ⟨hfn, hd, f, f', hfq, hfq', hf, hmode⟩ := htop
            rcases hmode with ⟨rfl, heq, hsyncAll⟩ | ⟨hl, pfx, h, j, ρ₀, hsp, hj1, hjlt, hpos, hlbl', hpos', heq0, hexTake⟩
            · -- Synced!
              have hs0 := hs
              cases hb : f.blocks[fr.label]? with
              | none => unfold Xv.step at hs; simp [hfq, hb] at hs
              | some b =>
                  have hl : fr.label < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
                  have hbEq : f.blocks[fr.label] = b := (Array.getElem?_eq_some_iff.mp hb).2
                  have hsync := hsyncAll hl
                  by_cases hltB : fr.pos < b.body.size
                  · -- Inside `b.body`
                    have hav := hf.avoids fr.label hl
                    unfold SyncPosG at hsync
                    cases hsp : (hf.plans[fr.label]'(by rw [hf.plansLen]; exact hl)).2 with
                    | none =>
                        rw [hsp] at hsync hav
                        obtain ⟨hlbl', hpos', _⟩ := hsync
                        have hb' := hf.blockGet fr.label hl 0 (by simp [hsp, splitBlockCount])
                        simp only [hsp, emitSplitBlocks, Nat.add_zero, List.getElem_cons_zero, hbEq] at hb'
                        rw [← hlbl'] at hb'
                        have hlt' : fr'.pos < b.body.size := by omega
                        have hbiEq : b.body[fr.pos] = b.body[fr'.pos] := by congr 1; omega
                        have havI : ∀ u ∈ b.body[fr'.pos].uses, u ∉ hf.dead :=
                          hav.1 b.body[fr'.pos] (by rw [hbEq]; exact Array.getElem_mem_toList hlt')
                        exact guard_step_unchanged hl hfn hd hfq hfq' hb hb' hltB hlt' hbiEq havI hxm heq hrest
                          (by unfold SyncPosG; rw [hsp]; exact ⟨hlbl', by omega, by rw [hbEq]; omega⟩) hs0
                    | some p =>
                        rcases p with ⟨pfx, h⟩
                        rw [hsp] at hsync hav
                        obtain ⟨hdeadSub, hpfxAv, _, hrestAv, _, _⟩ := hav
                        obtain ⟨tail, hbodyEq, hmI⟩ := hf.planSpec fr.label hl pfx h hsp
                        obtain ⟨htailEq, hne, hnc, _, _, _⟩ := matchInterleaved_sound hmI
                        have hbodyFull : b.body.toList = pfx ++ h.seg ++ h.rest := by
                          rw [← hbEq, hbodyEq, htailEq, List.append_assoc]
                        rcases hsync with ⟨hlbl', hpos', hlePfx⟩ | ⟨r, hrle, hposR, hchkPos⟩
                        · -- Prefix phase (`fr.pos ≤ pfx.length`)
                          by_cases hltPfx : fr.pos < pfx.length
                          · -- Inside `pfx`: identical step in head block!
                            have hb0 := hf.blockGet fr.label hl 0 (splitBlockCount_pos _)
                            simp only [hsp, Nat.add_zero, ← hlbl'] at hb0
                            have hbiPfx : b.body[fr.pos] = pfx[fr.pos] := by
                              have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hltB]) := rfl
                              rw [this]; simp only [hbodyFull, List.append_assoc, List.getElem_append_left hltPfx]
                            have havPfx : ∀ u ∈ pfx[fr.pos].uses, u ∉ hf.dead := hpfxAv pfx[fr.pos] (List.getElem_mem hltPfx)
                            have hsyncNext : SyncPosG hf fr.label hl (fr.pos + 1) fr'.label (fr'.pos + 1) := by
                              unfold SyncPosG; rw [hsp]; exact .inl ⟨hlbl', by omega, by omega⟩
                            rcases checkSrcs_cases h with hc0 | ⟨s, hc1⟩ | ⟨s1, s2, hc2⟩
                            · simp only [emitSplitBlocks, hc0, List.getElem_cons_zero] at hb0
                              have hlt' : fr'.pos < (pfx ++ [h.vecInst] ++ h.rest).toArray.size := by simp; omega
                              have hbi' : (pfx ++ [h.vecInst] ++ h.rest).toArray[fr'.pos]'hlt' = pfx[fr.pos] := by
                                simp only [List.getElem_toArray, List.append_assoc, hpos', List.getElem_append_left hltPfx]
                              exact guard_step_unchanged hl hfn hd hfq hfq' hb hb0 hltB hlt' (hbiPfx.trans hbi'.symm)
                                (by rw [hbi']; exact havPfx) hxm heq hrest hsyncNext hs0
                            · simp only [emitSplitBlocks, hc1, List.getElem_cons_zero] at hb0
                              let r0 := hf.freshBase + 8 * fr.label
                              have hlt' : fr'.pos < (pfx ++ guardInsts h.dst s r0 (r0 + 1) (r0 + 2) (r0 + 3)).toArray.size := by simp; omega
                              have hbi' : (pfx ++ guardInsts h.dst s r0 (r0 + 1) (r0 + 2) (r0 + 3)).toArray[fr'.pos]'hlt' = pfx[fr.pos] := by
                                simp only [List.getElem_toArray, hpos', List.getElem_append_left hltPfx]
                              exact guard_step_unchanged hl hfn hd hfq hfq' hb hb0 hltB hlt' (hbiPfx.trans hbi'.symm)
                                (by rw [hbi']; exact havPfx) hxm heq hrest hsyncNext hs0
                            · simp only [emitSplitBlocks, hc2, List.getElem_cons_zero] at hb0
                              let r0 := hf.freshBase + 8 * fr.label
                              have hlt' : fr'.pos < (pfx ++ guardInsts h.dst s1 r0 (r0 + 1) (r0 + 2) (r0 + 3)).toArray.size := by simp; omega
                              have hbi' : (pfx ++ guardInsts h.dst s1 r0 (r0 + 1) (r0 + 2) (r0 + 3)).toArray[fr'.pos]'hlt' = pfx[fr.pos] := by
                                simp only [List.getElem_toArray, hpos', List.getElem_append_left hltPfx]
                              exact guard_step_unchanged hl hfn hd hfq hfq' hb hb0 hltB hlt' (hbiPfx.trans hbi'.symm)
                                (by rw [hbi']; exact havPfx) hxm heq hrest hsyncNext hs0
                          · -- Start of `h.seg` (`fr.pos = pfx.length`)!
                            have hfvF : funcHasVec f = false := by
                              cases hfv : funcHasVec f
                              · rfl
                              · have hnone := hf.whenVec hfv fr.label hl
                                rw [hnone] at hsp; cases hsp
                            have hposEq : fr.pos = pfx.length := by omega
                            have hposEq' : fr'.pos = pfx.length := by omega
                            have hsegPos : 0 < h.seg.length := by
                              cases hs' : h.seg with | nil => exact absurd hs' hne | cons _ _ => simp
                            have hbiSeg : b.body[fr.pos] = h.seg[0] := by
                              have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hltB]) := rfl
                              rw [this]; simp only [hbodyFull, hposEq]
                              rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_refl _)]
                              simp
                            have hnv0 : ∀ vi, b.body[fr.pos] ≠ .vec vi := funcHasVec_false_ne_vec hfvF hb hltB
                            have hnotCall : b.body[fr.pos].isCall = false := by rw [hbiSeg]; exact hnc _ (List.getElem_mem hsegPos)
                            have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hltB hnotCall
                            cases hex0 : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] with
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
                                rw [hbiSeg] at hex0
                                have hexTake1 : execSeq fr.env mem₁ ctx₁ (h.seg.take 1) = some (rm.1, rm.2) :=
                                  execSeq_take_succ hsegPos rfl hex0
                                by_cases hlen1 : 1 < h.seg.length
                                · -- Enter mid-window (`j = 1`), target stutters!
                                  refine ⟨_, Sem.Star.refl _, rfl,
                                    (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                                  exact ⟨hfn, hd, f, f', hfq, hfq', hf, .inr ⟨hl, pfx, h, 1, fr.env, hsp, Nat.le_refl 1, hlen1, by dsimp only; omega, hlbl', hposEq', heq, hexTake1⟩⟩
                                · -- Degenerate length-1 `h.seg`: fire diamond immediately!
                                  have hlenEq1 : h.seg.length = 1 := by omega
                                  have htakeAll : h.seg.take 1 = h.seg := List.take_of_length_le (by omega)
                                  rw [htakeAll] at hexTake1
                                  obtain ⟨σ', xmms', hstar, heq'⟩ := exec_guard_diamond_star (rest' := rest') (xmms0 := xmms₂) hl hsp hfq' hlbl' hposEq' heq hexTake1
                                  refine ⟨_, hstar, rfl,
                                    (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                                  refine ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun _ => ?_⟩⟩
                                  unfold SyncPosG; rw [hsp]
                                  refine .inr ⟨0, Nat.zero_le _, by dsimp only; omega, ?_⟩
                                  rcases checkSrcs_cases h with hc0 | ⟨s, hc1⟩ | ⟨s1, s2, hc2⟩
                                  · simp [hc0]
                                  · simp [hc1]
                                  · simp [hc2]
                        · -- Suffix phase (`fr.pos = pfx.length + h.seg.length + r`, `r < h.rest.length`)
                          have hbodyLen : b.body.size = pfx.length + h.seg.length + h.rest.length := by
                            have := congrArg List.length hbodyFull
                            rw [List.length_append, List.length_append, Array.length_toList] at this; omega
                          have hrLt : r < h.rest.length := by omega
                          have hbiRest : b.body[fr.pos] = h.rest[r] := by
                            have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hltB]) := rfl
                            rw [this]; simp only [hbodyFull, hposR]
                            rw [List.getElem_append_right (by simp)]
                            congr 1; simp
                          have havRest : ∀ u ∈ h.rest[r].uses, u ∉ hf.dead := hrestAv h.rest[r] (List.getElem_mem hrLt)
                          rcases checkSrcs_cases h with hc0 | ⟨s, hc1⟩ | ⟨s1, s2, hc2⟩
                          · rw [hc0] at hchkPos; obtain ⟨hlbl', hpos'⟩ := hchkPos
                            have hbJ := hf.blockGet fr.label hl 0 (by simp [hsp, splitBlockCount, hc0])
                            simp only [hsp, emitSplitBlocks, hc0, Nat.add_zero, List.getElem_cons_zero, ← hlbl'] at hbJ
                            have hlt' : fr'.pos < (pfx ++ [h.vecInst] ++ h.rest).toArray.size := by simp; omega
                            have hbi' : (pfx ++ [h.vecInst] ++ h.rest).toArray[fr'.pos]'hlt' = h.rest[r] := by
                              simp only [List.getElem_toArray, hpos']
                              rw [List.getElem_append_right (by simp)]
                              congr 1; simp
                            exact guard_step_unchanged hl hfn hd hfq hfq' hb hbJ hltB hlt' (hbiRest.trans hbi'.symm)
                              (by rw [hbi']; exact havRest) hxm heq hrest
                              (by unfold SyncPosG; rw [hsp]; exact .inr ⟨r + 1, by omega, by omega, by simp [hc0, hlbl', hpos']; omega⟩) hs0
                          · rw [hc1] at hchkPos; obtain ⟨hlbl', hpos'⟩ := hchkPos
                            have hbJ := hf.blockGet fr.label hl 3 (by simp [hsp, splitBlockCount, hc1])
                            simp only [hsp, emitSplitBlocks, hc1, List.getElem_cons_succ, List.getElem_cons_zero, ← hlbl'] at hbJ
                            have hlt' : fr'.pos < h.rest.toArray.size := by simp; omega
                            have hbi' : h.rest.toArray[fr'.pos]'hlt' = h.rest[r] := by simp [hpos']
                            exact guard_step_unchanged hl hfn hd hfq hfq' hb hbJ hltB hlt' (hbiRest.trans hbi'.symm)
                              (by rw [hbi']; exact havRest) hxm heq hrest
                              (by unfold SyncPosG; rw [hsp]; exact .inr ⟨r + 1, by omega, by omega, by simp [hc1, hlbl', hpos']⟩) hs0
                          · rw [hc2] at hchkPos; obtain ⟨hlbl', hpos'⟩ := hchkPos
                            have hbJ := hf.blockGet fr.label hl 6 (by simp [hsp, splitBlockCount, hc2])
                            simp only [hsp, emitSplitBlocks, hc2, List.getElem_cons_succ, List.getElem_cons_zero, ← hlbl'] at hbJ
                            have hlt' : fr'.pos < h.rest.toArray.size := by simp; omega
                            have hbi' : h.rest.toArray[fr'.pos]'hlt' = h.rest[r] := by simp [hpos']
                            exact guard_step_unchanged hl hfn hd hfq hfq' hb hbJ hltB hlt' (hbiRest.trans hbi'.symm)
                              (by rw [hbi']; exact havRest) hxm heq hrest
                              (by unfold SyncPosG; rw [hsp]; exact .inr ⟨r + 1, by omega, by omega, by simp [hc2, hlbl', hpos']⟩) hs0
                  · -- At terminator (`fr.pos = b.body.size`)!
                    have hposSize : fr.pos = f.blocks[fr.label].body.size := by
                      rw [hbEq]
                      unfold SyncPosG at hsync
                      cases hsp : (hf.plans[fr.label]'(by rw [hf.plansLen]; exact hl)).2 with
                      | none => rw [hsp] at hsync; rw [hbEq] at hsync; omega
                      | some p =>
                          rcases p with ⟨pfx, h⟩
                          rw [hsp] at hsync
                          obtain ⟨tail, hbodyEq, hmI⟩ := hf.planSpec fr.label hl pfx h hsp
                          obtain ⟨htailEq, _, _, _, _, _⟩ := matchInterleaved_sound hmI
                          have hbl : b.body.size = pfx.length + h.seg.length + h.rest.length := by
                            have := congrArg List.length hbodyEq
                            rw [hbEq, htailEq, List.length_append, List.length_append, Array.length_toList] at this; omega
                          rcases hsync with ⟨_, _, hle⟩ | ⟨r, hrle, hreq, _⟩ <;> omega
                    obtain ⟨jb, hjb, hjlbl, hjpos, hjterm, havTU, havTE⟩ :=
                      guard_at_term hl (hposSize ▸ hsync)
                    have hnotLt' : ¬ fr'.pos < jb.body.size := by omega
                    unfold Xv.step at hs
                    simp only [hfq, hb, hltB, ↓reduceDIte] at hs
                    rw [hbEq] at hjterm havTU havTE
                    cases ht : b.term with
                    | jmp e =>
                        simp only [ht] at hs
                        have he : ∀ u ∈ e.args, u ∉ hf.dead := fun u hu => havTE u (by simp [ht, Term.edgeUses, Term.edges, hu])
                        obtain ⟨s₂', hte', hrel'⟩ := takeEdge_step_rel_guard (s₁ := { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest }) (s₂ := { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' }) hl hfn hd hjlbl hfq hfq' rfl rfl hxm heq he hrest hs
                        refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                        unfold Xv.step; simp [hfq', hjb, hnotLt', hjterm, ht, remapTerm]; exact hte'
                    | jcc p pargs defs c t e =>
                        simp only [ht] at hs
                        cases hj : execJcc p pargs defs c fr.env mem₁ ctx₁ with
                        | none => simp [hj] at hs
                        | some r =>
                            rcases r with ⟨ρ₁, mem₁', taken⟩
                            simp only [hj] at hs
                            have havJ : ∀ u ∈ (Term.jcc p pargs defs c t e).uses, u ∉ hf.dead := fun u hu => havTU u (by rw [ht]; exact hu)
                            obtain ⟨σ₁, hj', heq₁⟩ := execJcc_congr heq havJ hj
                            have he : ∀ u ∈ (if taken then t else e).args, u ∉ hf.dead := fun u hu => by
                              apply havTE u; rw [ht]; simp [Term.edgeUses, Term.edges]; cases taken <;> simp_all
                            obtain ⟨s₂', hte', hrel'⟩ :=
                              takeEdge_step_rel_guard (s₁ := { mem := mem₁', ctx := ctx₁, xmms := xmms₁, stack := fr :: rest })
                                (s₂ := { mem := mem₁', ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' })
                                hl hfn hd hjlbl hfq hfq' rfl rfl hxm heq₁ he hrest hs
                            refine ⟨s₂', Sem.Star.single ?_, hrel'⟩
                            unfold Xv.step; simp only [hfq', hjb, hnotLt', ↓reduceDIte, hjterm, ht, remapTerm, hj']
                            cases taken <;> simpa using hte'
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
                                            have havR : ∀ u ∈ vs, u ∉ hf.dead := fun u hu => havTU u (by simp [ht, Term.uses, hu])
                                            have hread' : readAll fr'.env vs = some vals := by rw [← readAll_congr heq havR, hread]
                                            obtain ⟨cfn, chd, cf, cf', chfq, chfq', chf, cheq, chsync⟩ := hcal
                                            obtain ⟨σ₁, hbp', cheq'⟩ := cheq.bindParams hbp
                                            have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: caller' :: rest1' } =
                                                .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := { caller' with env := σ₁, dsts := [] } :: rest1' } false := by
                                              unfold Xv.step; simp [hfq', hjb, hnotLt', hjterm, ht, remapTerm, hread', chd, hbp']
                                            refine ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), ?_, hrest1⟩
                                            exact ⟨cfn, rfl, cf, cf', chfq, chfq', chf, .inl ⟨rfl, cheq', chsync⟩⟩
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
                                have havT : ∀ u ∈ args, u ∉ hf.dead := fun u hu => havTU u (by simp [ht, Term.uses, hu])
                                have hread' : readAll fr'.env args = some vals := by rw [← readAll_congr heq havT, hread]
                                have hent' := enter_optProgramGuard hent
                                have hstep' : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } =
                                    .next { mem := mem₁, ctx := ctx₁, xmms := X86.Xmms.empty, stack := callee :: rest' } true := by
                                  unfold Xv.step; simp [hfq', hjb, hnotLt', hjterm, ht, remapTerm, hread', hent']
                                exact ⟨_, Sem.Star.single hstep', rfl, (fun _ _ _ => rfl), topRelG_enter hent, hrest⟩
                    | fail r => rw [ht] at hs; simp at hs
                    | trap => rw [ht] at hs; simp at hs
            · -- Mid-window (`1 ≤ j < h.seg.length`)
              have hfvF : funcHasVec f = false := by
                cases hfv : funcHasVec f
                · rfl
                · have hnone := hf.whenVec hfv fr.label hl
                  rw [hnone] at hsp; cases hsp
              have hb : f.blocks[fr.label]? = some f.blocks[fr.label] := Array.getElem?_eq_getElem hl
              obtain ⟨tail, hbodyEq, hmI⟩ := hf.planSpec fr.label hl pfx h hsp
              obtain ⟨htailEq, _, hnc, _, _, _⟩ := matchInterleaved_sound hmI
              have hbodyFull : f.blocks[fr.label].body.toList = pfx ++ h.seg ++ h.rest := by
                rw [hbodyEq, htailEq, List.append_assoc]
              have hposLtB : fr.pos < f.blocks[fr.label].body.size := by
                have := congrArg List.length hbodyFull
                rw [List.length_append, List.length_append, Array.length_toList] at this; omega
              have hbi : f.blocks[fr.label].body[fr.pos] = h.seg[j] := by
                have : f.blocks[fr.label].body[fr.pos] = f.blocks[fr.label].body.toList[fr.pos]'(by simp [hposLtB]) := rfl
                rw [this]; simp only [hbodyFull, hpos]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
                congr 1; omega
              have hnvj : ∀ vi, f.blocks[fr.label].body[fr.pos] ≠ .vec vi := funcHasVec_false_ne_vec hfvF hb hposLtB
              have hnotCall : f.blocks[fr.label].body[fr.pos].isCall = false := by
                rw [hbi]; exact hnc _ (List.getElem_mem hjlt)
              have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB hnotCall
              cases hexj : Inst.exec fr.env mem₁ ctx₁ f.blocks[fr.label].body[fr.pos] with
              | none =>
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                    rw [hs1, Inst.execXmm_none_of_exec_none hnvj hexj]
                  rw [this] at hs; cases hs
              | some rm =>
                  have hxmj := execXmm_of_exec' (xmms := xmms₁) hexj
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } =
                      .next { mem := rm.2, ctx := ctx₁, xmms := xmmAfter f.blocks[fr.label].body[fr.pos] xmms₁,
                              stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                    rw [hs1, hxmj]
                  rw [this] at hs; cases hs
                  rw [hbi] at hexj
                  have hexNext := execSeq_take_succ hjlt hexTake hexj
                  by_cases hmore : j + 1 < h.seg.length
                  · -- Still inside window: target stutters!
                    refine ⟨_, Sem.Star.refl _, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    exact ⟨hfn, hd, f, f', hfq, hfq', hf, .inr ⟨hl, pfx, h, j + 1, ρ₀, hsp, by omega, hmore, by dsimp only; omega, hlbl', hpos', heq0, hexNext⟩⟩
                  · -- Final instruction of window: fire guarded diamond in 0 ticks and re-sync at suffix `r = 0`!
                    have hlenEq : j + 1 = h.seg.length := by omega
                    have htakeAll : h.seg.take (j + 1) = h.seg := List.take_of_length_le (by omega)
                    rw [htakeAll] at hexNext
                    obtain ⟨σ', xmms', hstar, heq'⟩ := exec_guard_diamond_star (rest' := rest') (xmms0 := xmms₂) hl hsp hfq' hlbl' hpos' heq0 hexNext
                    refine ⟨_, hstar, rfl,
                      (fun f0 hf0 hv => by rw [hfq] at hf0; cases hf0; rw [hfvF] at hv; cases hv), ?_, hrest⟩
                    refine ⟨hfn, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun _ => ?_⟩⟩
                    unfold SyncPosG; rw [hsp]
                    refine .inr ⟨0, Nat.zero_le _, by dsimp only; omega, ?_⟩
                    rcases checkSrcs_cases h with hc0 | ⟨s, hc1⟩ | ⟨s1, s2, hc2⟩
                    · simp [hc0]
                    · simp [hc1]
                    · simp [hc2]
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
            obtain ⟨hfn, hd, f, f', hfq, hfq', hf', hmode⟩ := htop
            rcases hmode with ⟨rfl, heq, hsyncAll⟩ | ⟨hl, pfx, h, j, _, hsp, _, hjlt, hpos, _, _, _, _⟩
            · -- Synced
              cases hb : f.blocks[fr.label]? with
              | none =>
                  have hs : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by simp [Xv.step, hfq, hb]
                  rw [hs] at hf; cases hf; exact absurd rfl hr
              | some b =>
                  have hl : fr.label < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
                  have hbEq : f.blocks[fr.label] = b := (Array.getElem?_eq_some_iff.mp hb).2
                  by_cases hltB : fr.pos < b.body.size
                  · have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hltB
                    rcases hst1 with hst1 | ⟨_, _, hst1⟩
                    · rw [hst1] at hf; cases hf; exact absurd rfl hr
                    · rw [hst1] at hf; cases hf
                  · have hsync := hsyncAll hl
                    have hposSize : fr.pos = f.blocks[fr.label].body.size := by
                      rw [hbEq]
                      unfold SyncPosG at hsync
                      cases hsp : (hf'.plans[fr.label]'(by rw [hf'.plansLen]; exact hl)).2 with
                      | none => rw [hsp] at hsync; rw [hbEq] at hsync; omega
                      | some p =>
                          rcases p with ⟨pfx, h⟩
                          rw [hsp] at hsync
                          obtain ⟨tail, hbodyEq, hmI⟩ := hf'.planSpec fr.label hl pfx h hsp
                          obtain ⟨htailEq, _, _, _, _, _⟩ := matchInterleaved_sound hmI
                          have hbl : b.body.size = pfx.length + h.seg.length + h.rest.length := by
                            have := congrArg List.length hbodyEq
                            rw [hbEq, htailEq, List.length_append, List.length_append, Array.length_toList] at this; omega
                          rcases hsync with ⟨_, _, hle⟩ | ⟨r, hrle, hreq, _⟩ <;> omega
                    obtain ⟨jb, hjb, _, hjpos, hjterm, havTU, _⟩ := guard_at_term hl (hposSize ▸ hsync)
                    have hnotLt' : ¬ fr'.pos < jb.body.size := by omega
                    rw [hbEq] at hjterm havTU
                    refine ⟨_, Sem.Star.refl _, ?_⟩
                    cases ht : b.term with
                    | fail res =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .fail res := by
                          simp [Xv.step, hfq, hb, hltB, ht]
                        have h2 : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .fail res := by
                          simp [Xv.step, hfq', hjb, hnotLt', hjterm, ht, remapTerm]
                        rw [h1] at hf; rw [h2]; exact hf
                    | trap =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .trap := by
                          simp [Xv.step, hfq, hb, hltB, ht]
                        have h2 : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := fr' :: rest' } = .trap := by
                          simp [Xv.step, hfq', hjb, hnotLt', hjterm, ht, remapTerm]
                        rw [h1] at hf; rw [h2]; exact hf
                    | ret vs =>
                        cases hread : readAll fr.env vs with
                        | none =>
                            have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck := by
                              simp [Xv.step, hfq, hb, hltB, ht, hread]
                            rw [h1] at hf; cases hf; exact absurd rfl hr
                        | some vals =>
                            cases rest with
                            | nil =>
                                cases rest' with
                                | cons _ _ => cases hrest
                                | nil =>
                                    have havR : ∀ u ∈ vs, u ∉ hf'.dead := fun u hu => havTU u (by simp [ht, Term.uses, hu])
                                    have hread' : readAll fr'.env vs = some vals := by rw [← readAll_congr heq havR, hread]
                                    have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := [fr] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq, hb, hltB, ht, hread]
                                    have h2 : Xv.step (optProgramGuard q) { mem := mem₁, ctx := ctx₁, xmms := xmms₂, stack := [fr'] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq', hjb, hnotLt', hjterm, ht, remapTerm, hread']
                                    rw [h1] at hf; rw [h2]; exact hf
                            | cons caller rest1 =>
                                have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: caller :: rest1 } = .stuck ∨
                                    ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: caller :: rest1 } = .next s b0 := by
                                  unfold Xv.step; simp only [hfq, hb, hltB, ↓reduceDIte, ht, hread]
                                  cases Lir.bindParams caller.env caller.dsts vals <;> simp
                                rcases h1 with h1 | ⟨_, _, h1⟩
                                · rw [h1] at hf; cases hf; exact absurd rfl hr
                                · rw [h1] at hf; cases hf
                    | jmp e =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, xmms := xmms₁, stack := fr :: rest } = .next s b0 := by
                          unfold Xv.step Xv.takeEdge; simp only [hfq, hb, hltB, ↓reduceDIte, ht]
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
                          unfold Xv.step Xv.takeEdge; simp only [hfq, hb, hltB, ↓reduceDIte, ht]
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
                          unfold Xv.step; simp only [hfq, hb, hltB, ↓reduceDIte, ht]
                          cases readAll fr.env args >>= Xv.enter q g <;> simp
                        rcases h1 with h1 | ⟨_, _, h1⟩
                        · rw [h1] at hf; cases hf; exact absurd rfl hr
                        · rw [h1] at hf; cases hf
            · -- Mid-window: source is at a body instruction
              have hb : f.blocks[fr.label]? = some f.blocks[fr.label] := Array.getElem?_eq_getElem hl
              obtain ⟨tail, hbodyEq, hmI⟩ := hf'.planSpec fr.label hl pfx h hsp
              obtain ⟨htailEq, _, _, _, _, _⟩ := matchInterleaved_sound hmI
              have hposLtB : fr.pos < f.blocks[fr.label].body.size := by
                have := congrArg List.length hbodyEq
                rw [htailEq, List.length_append, List.length_append, Array.length_toList] at this; omega
              have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (xmms := xmms₁) (rest := rest) hfq hb hposLtB
              rcases hst1 with hst1 | ⟨_, _, hst1⟩
              · rw [hst1] at hf; cases hf; exact absurd rfl hr
              · rw [hst1] at hf; cases hf

theorem optProgramGuard_initial {q : VProgram} {args : List Word} {mem : Memory} {ctx : Word} {s : State}
    (hi : Xv.State.initial q args mem ctx = some s) :
    Xv.State.initial (optProgramGuard q) args mem ctx = some s ∧ StateRelG q s s := by
  unfold Xv.State.initial at hi ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
  obtain ⟨fr, hent, hret⟩ := hi; cases hret
  have hent' := enter_optProgramGuard hent
  have hmain : (optProgramGuard q).main = q.main := rfl
  refine ⟨?_, rfl, (fun _ _ _ => rfl), topRelG_enter hent, StackRelG.nil⟩
  rw [hmain, hent']; rfl

theorem optProgramGuard_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgramGuard q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      obtain ⟨hi', hm⟩ := optProgramGuard_initial hi
      exact (optProgramGuard_lockstep q).eq hm (Xv.runs_eval hi) (Xv.runs_eval hi') hk

theorem optProgramGuard_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgramGuard q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      obtain ⟨hi', hm⟩ := optProgramGuard_initial hi
      exact (optProgramGuard_lockstep q).sim hm (Xv.runs_eval hi) (Xv.runs_eval hi')

/-! ## Section 7: Combined Pass 1 + Pass 2 + Pass 3 entry points (`optFunc_spec`, `optProgram_eval_eq`, `optProgram_sim`) -/

/-- Signature preservation witness for `optFunc` (used by `Backend/Proof/Funcs.lean`). -/
structure FuncOpt (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv

theorem optFunc_spec (f : Func VReg) : FuncOpt f (optFunc f) :=
  let h1 := optFuncLinear_spec f
  let h2 := optFuncGuard_spec (optFuncLinear f)
  let h3 := SinkJump.optFunc_spec (optFuncGuard (optFuncLinear f))
  let h4 := RegSimd.optFunc_spec (Select.SinkJump.optFunc (optFuncGuard (optFuncLinear f)))
  ⟨h4.1.trans (h3.1.trans (h2.params.trans h1.params)),
   h4.2.1.trans (h3.2.1.trans (h2.results.trans h1.results)),
   h4.2.2.trans (h3.2.2.trans (h2.conv.trans h1.conv))⟩

private theorem optProgram_eq_compose (q : VProgram) :
    optProgram q = Select.RegSimd.optProgram (Select.SinkJump.optProgram (optProgramGuard (optProgramLinear q))) := by
  unfold optProgram Select.RegSimd.optProgram Select.SinkJump.optProgram optProgramGuard optProgramLinear optFunc
  cases q
  congr 1
  apply Array.ext'
  simp [List.map_map, Function.comp_def]

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  rw [optProgram_eq_compose]
  have h1 := optProgramLinear_eval_eq q hk
  have hk1 : Xv.eval (optProgramLinear q) k args mem ctx ≠ .stuck := by rwa [h1]
  have h2 := (optProgramGuard_eval_eq (optProgramLinear q) hk1).trans h1
  have hk2 : Xv.eval (optProgramGuard (optProgramLinear q)) k args mem ctx ≠ .stuck := by rwa [h2]
  have h3 := (SinkJump.optProgram_eval_eq (optProgramGuard (optProgramLinear q)) hk2).trans h2
  have hk3 : Xv.eval (Select.SinkJump.optProgram (optProgramGuard (optProgramLinear q))) k args mem ctx ≠ .stuck := by rwa [h3]
  exact (RegSimd.optProgram_eval_eq (Select.SinkJump.optProgram (optProgramGuard (optProgramLinear q))) hk3).trans h3

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) where
  forward k _ := by
    by_cases hst : Xv.eval q k args mem ctx = .stuck
    · exact ⟨0, hst ▸ .stuck⟩
    · exact ⟨k, by rw [optProgram_eval_eq q hst]; exact .refl (fun _ => rfl)⟩
  timeout k hk := .inl ((optProgram_eval_eq q (by dsimp only [id] at hk; rw [hk]; exact nofun)).trans hk)

end IxCC.Xv.Select.Proof.Vec16
