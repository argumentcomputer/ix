import IxCC.Xv.Select.Vec16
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

open IxCC.Lir (VReg Label FunId Word Env Frame State)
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

private theorem takeStores_spec (w : Width) (dst0 : Amode VReg) :
    ∀ (k : Nat) (xs : List VReg) (is rest : List (Inst VReg)),
      (k + xs.length) * w.bytes ≤ 16 →
      takeStores w dst0 k xs is = some rest →
      ∃ pfx, is = pfx ++ rest ∧ pfx.length = xs.length ∧ (∀ i ∈ pfx, i.isCall = false) ∧
        ∀ ρ mem ctx ρ' mem' d (vals : Nat → Word),
          evalAmode ρ ctx dst0 = some d →
          (∀ i (hi : i < xs.length), ρ[xs[i]]? = some (vals (k + i))) →
          execSeq ρ mem ctx pfx = some (ρ', mem') →
          ρ' = ρ ∧
          mem'.readable = mem.readable ∧ mem'.writable = mem.writable ∧
          (∀ off, k * w.bytes ≤ off → off < (k + xs.length) * w.bytes →
            mem.writable (d + UInt64.ofNat off) = true) ∧
          (∀ i, i < xs.length → ∀ j < w.bytes,
            mem'.bytes (d + UInt64.ofNat ((k + i) * w.bytes + j)) = byte64 (vals (k + i)) j) ∧
          (∀ x, (∀ off, k * w.bytes ≤ off → off < (k + xs.length) * w.bytes → x ≠ d + UInt64.ofNat off) →
            mem'.bytes x = mem.bytes x)
  | k, [], is, rest, _, h => by
      cases h
      refine ⟨[], rfl, rfl, by simp, fun ρ mem ctx ρ' mem' d _ _ _ hex => ?_⟩
      cases hex
      exact ⟨rfl, rfl, rfl, fun _ h1 h2 => by simp at h2; omega, fun _ hi => by simp at hi, fun _ _ => rfl⟩
  | k, x :: xs, [], rest, _, h => by simp [takeStores] at h
  | k, x :: xs, i :: is, rest, hbd, h => by
      simp only [takeStores, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨w', dst', y⟩, hm, _, hg1, exp, hsh, _, hg2, hrec⟩ := h
      simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
      split at hg1 <;> try cases hg1
      split at hg2 <;> try cases hg2
      rename_i hwy hdstEq
      obtain ⟨hwEq, hyEq⟩ := hwy
      subst w'; subst y; subst dst'
      have hbd' : (k + 1 + xs.length) * w.bytes ≤ 16 := by
        have : k + 1 + xs.length = k + (xs.length + 1) := by omega
        simpa [List.length_cons, this] using hbd
      obtain ⟨pfx, rfl, hlen, hnc, hspec⟩ := takeStores_spec w dst0 (k + 1) xs is rest hbd' hrec
      have hiForm : i = .op { mn := .mov, w, form := .MR, src := w } [] [.m exp, .r x] := by
        unfold matchStoreReg? at hm
        split at hm <;> try cases hm
        split at hm <;> try cases hm
        rename_i src1 hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hsrc, -⟩ := hcond; subst src1; rfl
      have hiCall : i.isCall = false := by rw [hiForm]; rfl
      refine ⟨i :: pfx, rfl, by simp [hlen],
        fun j hj => by rcases List.mem_cons.mp hj with rfl | hj; exact hiCall; exact hnc j hj, ?_⟩
      intro ρ mem ctx ρ' mem' d vals hd0 hvals hex
      simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
      obtain ⟨⟨ρ₁, mem₁⟩, hi1, hex1⟩ := hex
      rw [hiForm] at hi1
      obtain ⟨addr, vy, hev, hrx, hw1, hρ1⟩ := exec_storeReg_inv hi1
      subst ρ₁
      have hvy : vy = vals k := by
        have := hvals 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at this
        rw [hrx] at this; exact Option.some.inj this
      subst hvy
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
      have hwPerm := writeLittle_perms mem (d + UInt64.ofNat (k * w.bytes)) (vals k) w.bytes
      have hvals' : ∀ i (hi : i < xs.length), ρ[xs[i]]? = some (vals (k + 1 + i)) := fun i hi => by
        have := hvals (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        have hidx : k + (i + 1) = k + 1 + i := by omega
        rwa [hidx] at this
      obtain ⟨rfl, hrm, hwm, hwr', hins', hout'⟩ := hspec ρ _ ctx ρ' mem' d vals hd0 hvals' hex1
      refine ⟨rfl, hrm.trans hwPerm.1, hwm.trans hwPerm.2, ?_, ?_, ?_⟩
      · intro off hlo hhi
        by_cases hcur : off < (k + 1) * w.bytes
        · have hk1 : (k + 1) * w.bytes = k * w.bytes + w.bytes := by rw [Nat.add_mul, Nat.one_mul]
          have hj : off - k * w.bytes < w.bytes := by omega
          have hoff : off = k * w.bytes + (off - k * w.bytes) := by omega
          rw [hoff]; exact hwr _ hj
        · have hlt' : off < (k + 1 + xs.length) * w.bytes := by
            have : k + 1 + xs.length = k + (xs.length + 1) := by omega
            simpa [List.length_cons, this] using hhi
          have := hwr' off (by omega) hlt'
          rwa [hwPerm.2] at this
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
            rw [hidx]
            exact hins' i hi' j hj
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

/-- Master soundness theorem for any matched 16-byte SSE2 window. -/
theorem matchWindow_sound {uses : NatMap Nat} {is : List (Inst VReg)}
    {vinst : Inst VReg} {dead : List VReg} {after : List (Inst VReg)}
    (h : matchWindow? uses is = some (vinst, dead, after)) :
    ∃ pfx, is = pfx ++ after ∧ pfx ≠ [] ∧ (∀ i ∈ pfx, i.isCall = false) ∧
      ∀ ρ σ mem ctx ρ' mem',
        execSeq ρ mem ctx pfx = some (ρ', mem') →
        (∀ u ∈ vinst.uses, ρ[u]? = σ[u]?) →
        Inst.exec σ mem ctx vinst = some (σ, mem') ∧ ∀ u, u ∉ dead → ρ'[u]? = ρ[u]? := by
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
          refine ⟨pfx, hsplit, hne, hnc, ?_⟩
          intro ρ σ mem ctx ρ' mem' hex huses
          have hhd : ∃ ps, pfx = i0 :: ps := by
            cases pfx with
            | nil => exact absurd rfl hne
            | cons p0 ps =>
                simp only [List.cons_append, List.cons.injEq] at hsplit
                obtain ⟨rfl, -⟩ := hsplit; exact ⟨ps, rfl⟩
          obtain ⟨ps, hpfx⟩ := hhd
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
            exact (huses r (by simp [Inst.uses, hr])).symm
          refine ⟨?_, fun _ _ => rfl⟩
          simp [Inst.exec, hds, Vec16Op.eval, Memory.write128?, hwr16, hmemEq]
  | none =>
      rw [hz] at h
      -- 2. tryCopy16
      cases hc : tryCopy16 uses is with
      | some r =>
          rw [hc] at h; cases h
          unfold tryCopy16 at hc
          cases is with
          | nil => simp at hc
          | cons i0 rest0 =>
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
              obtain ⟨⟨w, x0, src0⟩, hm0, ⟨ts, afterLoads⟩, hloads, hrest⟩ := hc
              cases afterLoads with
              | nil => simp at hrest
              | cons st0 restSt =>
                  simp only [Option.bind_eq_some_iff] at hrest
                  obtain ⟨⟨ws, dst0, y0⟩, hmst0, _, hg1, _, hg2, after', hstores, hret⟩ := hrest
                  simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
                  split at hg1 <;> try cases hg1
                  split at hg2 <;> try cases hg2
                  rename_i hws htok
                  obtain ⟨hwsEq, -⟩ := hws; subst ws
                  cases hret
                  obtain ⟨hnod, hdisj⟩ := tempsOk_spec htok
                  obtain ⟨pfxL, hspL, hlenL, htslen, hncL, hspecL⟩ :=
                    takeLoads_spec w src0 0 (laneCount w) (i0 :: rest0) dead (st0 :: restSt) hloads
                  have hbdS : (0 + dead.length) * w.bytes ≤ 16 := by simp [htslen, laneCount_mul_bytes]
                  obtain ⟨pfxS, hspS, hlenS, hncS, hspecS⟩ :=
                    takeStores_spec w dst0 0 dead (st0 :: restSt) after hbdS hstores
                  have hneL : pfxL ≠ [] := by intro he; rw [he] at hlenL; cases w <;> simp [laneCount] at hlenL
                  have hneS : pfxS ≠ [] := by intro he; rw [he] at hlenS; rw [htslen] at hlenS; cases w <;> simp [laneCount] at hlenS
                  refine ⟨pfxL ++ pfxS, by rw [hspL, hspS, List.append_assoc], by simp [hneL],
                    fun j hj => by rcases List.mem_append.mp hj with hj | hj; exact hncL j hj; exact hncS j hj, ?_⟩
                  intro ρ σ mem ctx ρ' mem' hex huses
                  obtain ⟨ρ₁, mem₁, hexL, hexS⟩ := execSeq_append_inv hex
                  -- Extract `s` from first load `i0`
                  have hhdL : ∃ ps, pfxL = i0 :: ps := by
                    cases pfxL with
                    | nil => exact absurd rfl hneL
                    | cons p0 ps =>
                        simp only [List.cons_append, List.cons.injEq] at hspL
                        obtain ⟨rfl, -⟩ := hspL; exact ⟨ps, rfl⟩
                  obtain ⟨_, hpL⟩ := hhdL
                  have hexL0 : ∃ r1 m1, Inst.exec ρ mem ctx i0 = some (r1, m1) := by
                    rw [hpL] at hexL; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexL
                    obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexL; exact ⟨r1, m1, h1⟩
                  obtain ⟨_, _, h0L⟩ := hexL0
                  obtain ⟨s, hs⟩ := exec_first_amode_load hm0 h0L
                  obtain ⟨hmem1, hre, hframeL, hvalsL⟩ := hspecL ρ mem ctx ρ₁ mem₁ s hs hnod
                    (fun t ht => fun hm => hdisj t ht (List.mem_append_left _ hm)) hexL
                  subst mem₁
                  -- Extract `d` from first store `st0`
                  have hhdS : ∃ ps, pfxS = st0 :: ps := by
                    cases pfxS with
                    | nil => exact absurd rfl hneS
                    | cons p0 ps =>
                        simp only [List.cons_append, List.cons.injEq] at hspS
                        obtain ⟨rfl, -⟩ := hspS; exact ⟨ps, rfl⟩
                  obtain ⟨_, hpS⟩ := hhdS
                  have hexS0 : ∃ r1 m1, Inst.exec ρ₁ mem ctx st0 = some (r1, m1) := by
                    rw [hpS] at hexS; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexS
                    obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexS; exact ⟨r1, m1, h1⟩
                  obtain ⟨_, _, h0S⟩ := hexS0
                  obtain ⟨d, hd1⟩ := exec_first_amode_store hmst0 h0S
                  have hd : evalAmode ρ ctx dst0 = some d := by
                    rw [← hd1]; apply evalAmode_congr; intro r hr
                    exact (hframeL r (fun hm => hdisj r hm (List.mem_append_right _ hr))).symm
                  obtain ⟨rfl, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₁ mem ctx ρ' mem' d
                    (fun i => w.truncate (mem.read w (s + UInt64.ofNat (i * w.bytes)))) hd1
                    (fun i hi => by simpa using hvalsL i hi) hexS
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
                  have hds : evalAmode σ ctx dst0 = some d := by
                    rw [← hd]; apply evalAmode_congr; intro r hr
                    exact (huses r (by simp [Inst.uses, hr])).symm
                  have hss : evalAmode σ ctx src0 = some s := by
                    rw [← hs]; apply evalAmode_congr; intro r hr
                    exact (huses r (by simp [Inst.uses, hr])).symm
                  refine ⟨?_, hframeL⟩
                  simp [Inst.exec, hds, hss, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd16, hwr16, hmemEq]
      | none =>
          rw [hc] at h
          -- 3. tryBinMem16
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
                        vop, hvop, ⟨cs, ts, afterCalc⟩, hcalc, hrest⟩ := hm
                      simp only [guard, pure, Bool.or_eq_true, beq_iff_eq] at hgW hgW2
                      split at hgW <;> try cases hgW
                      split at hgW2 <;> try cases hgW2
                      rename_i hw6432 hwEq; subst w2
                      cases afterCalc with
                      | nil => simp at hrest
                      | cons st0 restSt =>
                          simp only [Option.bind_eq_some_iff] at hrest
                          obtain ⟨⟨ws, dst0, y0⟩, hmst0, _, hg1, _, hg2, after', hstores, hret⟩ := hrest
                          simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
                          split at hg1 <;> try cases hg1
                          split at hg2 <;> try cases hg2
                          rename_i hws htok
                          obtain ⟨hwsEq, -⟩ := hws; subst ws
                          cases hret
                          obtain ⟨hnod, hdisj⟩ := tempsOk_spec htok
                          obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                            takeBinMemLanes_ok mn w src1 src2 0 (laneCount w) (i0 :: i1 :: rest1) cs dead (st0 :: restSt) hcalc
                          have hbdS : (0 + cs.length) * w.bytes ≤ 16 := by simp [hcslen, laneCount_mul_bytes]
                          obtain ⟨pfxS, hspS, hlenS, hncS, hspecS⟩ :=
                            takeStores_spec w dst0 0 cs (st0 :: restSt) after hbdS hstores
                          have hlenGe2 : 2 ≤ pfxC.length := by rw [hlenC]; rcases hw6432 with rfl | rfl <;> decide
                          have hneS : pfxS ≠ [] := by intro he; rw [he] at hlenS; rw [hcslen] at hlenS; cases w <;> simp [laneCount] at hlenS
                          have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe2; simp at hlenGe2
                          refine ⟨pfxC ++ pfxS, by rw [hspC, hspS, List.append_assoc], by simp [hneC],
                            fun j hj => by rcases List.mem_append.mp hj with hj | hj; exact hncC j hj; exact hncS j hj, ?_⟩
                          intro ρ σ mem ctx ρ' mem' hex huses
                          obtain ⟨ρ₁, mem₁, hexC, hexS⟩ := execSeq_append_inv hex
                          have hhd2 : ∃ ps, pfxC = i0 :: i1 :: ps := by
                            rcases pfxC with _ | ⟨p0, _ | ⟨p1, ps⟩⟩
                            · simp at hlenGe2
                            · simp at hlenGe2
                            · simp only [List.cons_append, List.cons.injEq] at hspC
                              obtain ⟨rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                          obtain ⟨ps, hpC⟩ := hhd2
                          have hexC01 : ∃ r1 m1 r2 m2, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧ Inst.exec r1 m1 ctx i1 = some (r2, m2) := by
                            rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                            obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, _⟩ := hexC; exact ⟨r1, m1, r2, m2, h1, h2⟩
                          obtain ⟨r1, m1, r2, m2, h0C, h1C⟩ := hexC01
                          obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                          obtain ⟨op, s2, _, _, hop, _, hev2, _, _, _⟩ := exec_aluRM_inv hm1 h1C
                          have hx0InTs : x0 ∈ dead := by
                            rcases hw6432 with rfl | rfl <;>
                              · unfold takeBinMemLanes at hcalc
                                simp only [laneCount, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcalc
                                obtain ⟨⟨_, a_, _⟩, hm0', _, _, _, _, _, _, ⟨_, _, c_, _, _⟩, _, _, _, _, _, _, _, ⟨_, ts', _⟩, _, hret'⟩ := hcalc
                                rw [hm0] at hm0'; cases hm0'; cases hret'; simp
                          have hs2 : evalAmode ρ ctx src2 = some s2 := by
                            rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                            exact (insert_ne (t := x0) (fun he => hdisj x0 hx0InTs (List.mem_append_left _ (List.mem_append_right _ (by rw [he]; exact hr))))).symm
                          obtain ⟨hmem1, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnod
                            (fun t ht => ⟨fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_left _ hm)),
                              fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_right _ hm))⟩) hexC
                          subst mem₁
                          have hhdS : ∃ ps, pfxS = st0 :: ps := by
                            cases pfxS with
                            | nil => exact absurd rfl hneS
                            | cons p0 ps =>
                                simp only [List.cons_append, List.cons.injEq] at hspS
                                obtain ⟨rfl, -⟩ := hspS; exact ⟨ps, rfl⟩
                          obtain ⟨_, hpS⟩ := hhdS
                          have hexS0 : ∃ r1 m1, Inst.exec ρ₁ mem ctx st0 = some (r1, m1) := by
                            rw [hpS] at hexS; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexS
                            obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexS; exact ⟨r1, m1, h1⟩
                          obtain ⟨_, _, h0S⟩ := hexS0
                          obtain ⟨d, hd1⟩ := exec_first_amode_store hmst0 h0S
                          have hd : evalAmode ρ ctx dst0 = some d := by
                            rw [← hd1]; apply evalAmode_congr; intro r hr
                            exact (hframeC r (fun hm => hdisj r hm (List.mem_append_right _ hr))).symm
                          obtain ⟨rfl, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₁ mem ctx ρ' mem' d
                            (fun i => w.truncate (op.eval
                              (w.truncate (mem.read w (s1 + UInt64.ofNat (i * w.bytes))))
                              (mem.read w (s2 + UInt64.ofNat (i * w.bytes))))) hd1
                            (fun i hi => by simpa using hvalsC i hi) hexS
                          have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                          have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2
                          have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                            rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [hcslen, laneCount_mul_bytes] using hoff)
                          have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                            apply mem_eq_write128 (w := w) hrm hwm
                            · intro i hi j hj
                              have h1 := hinsS i (by omega) j hj
                              simp only [Nat.zero_add] at h1
                              rw [h1]
                              exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                            · intro x hx
                              exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, laneCount_mul_bytes] using hoff))
                          have hds : evalAmode σ ctx dst0 = some d := by
                            rw [← hd]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                          have hs1s : evalAmode σ ctx src1 = some s1 := by
                            rw [← hev1]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                          have hs2s : evalAmode σ ctx src2 = some s2 := by
                            rw [← hs2]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                          have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                            cases w <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                          refine ⟨?_, hframeC⟩
                          rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                            simp [Inst.exec, hds, hs1s, hs2s, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
          | none =>
              rw [hm] at h
              -- 4. tryBinReg16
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
                            obtain ⟨⟨cs, ts, afterCalc⟩, hcalc, hrest⟩ := hif
                            cases afterCalc with
                            | nil => simp at hrest
                            | cons st0 restSt =>
                                simp only [Option.bind_eq_some_iff] at hrest
                                obtain ⟨⟨ws, dst0, z0⟩, hmst0, _, hg1, _, hg2, after', hstores, hret⟩ := hrest
                                simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
                                split at hg1 <;> try cases hg1
                                split at hg2 <;> try cases hg2
                                rename_i hws htok
                                obtain ⟨hwsEq, -⟩ := hws; subst ws
                                cases hret
                                obtain ⟨hnod, hdisj⟩ := tempsOk_spec htok
                                obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                                  takeBinRegLanesByte_ok mn src1 src2 0 16 (i0 :: i1 :: i2 :: rest2) cs dead (st0 :: restSt) hcalc
                                have hbdS : (0 + cs.length) * Width.w8.bytes ≤ 16 := by simp [hcslen, Width.bytes]
                                obtain ⟨pfxS, hspS, hlenS, hncS, hspecS⟩ :=
                                  takeStores_spec .w8 dst0 0 cs (st0 :: restSt) after hbdS hstores
                                have hlenGe3 : 3 ≤ pfxC.length := by rw [hlenC]; decide
                                have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe3; simp at hlenGe3
                                have hneS : pfxS ≠ [] := by intro he; rw [he] at hlenS; rw [hcslen] at hlenS; simp at hlenS
                                refine ⟨pfxC ++ pfxS, by rw [hspC, hspS, List.append_assoc], by simp [hneC],
                                  fun j hj => by rcases List.mem_append.mp hj with hj | hj; exact hncC j hj; exact hncS j hj, ?_⟩
                                intro ρ σ mem ctx ρ' mem' hex huses
                                obtain ⟨ρ₁, mem₁, hexC, hexS⟩ := execSeq_append_inv hex
                                have hhd3 : ∃ ps, pfxC = i0 :: i1 :: i2 :: ps := by
                                  rcases pfxC with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, ps⟩⟩⟩
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp only [List.cons_append, List.cons.injEq] at hspC
                                    obtain ⟨rfl, rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                                obtain ⟨ps, hpC⟩ := hhd3
                                have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                    Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                  rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                  obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                  exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                obtain ⟨r1, m1, r2, m2, r3, m3, h0C, h1C, h2C⟩ := hexC012
                                obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                have hx0InTs : x0 ∈ dead := by
                                  have hlen4 : 4 ≤ pfxC.length := by rw [hlenC]; decide
                                  rcases rest2 with _ | ⟨i3, rest3⟩
                                  · rcases pfxC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> simp at hlen4
                                    simp at hspC
                                  · unfold takeBinRegLanesByte at hcalc
                                    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hcalc
                                    obtain ⟨⟨_, a_, _⟩, hm0', _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _,
                                      ⟨_, _, _, _, _⟩, _, _, _, ⟨_, _⟩, _, _, _, ⟨_, _, _⟩, _, hret'⟩ := hcalc
                                    rw [hm0] at hm0'; cases hm0'; cases hret'; simp
                                have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                  rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                  exact (insert_ne (t := x0) (fun he => hdisj x0 hx0InTs (List.mem_append_left _ (List.mem_append_right _ (by rw [he]; exact hr))))).symm
                                obtain ⟨hmem1, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnod
                                  (fun t ht => ⟨fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_left _ hm)),
                                    fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_right _ hm))⟩) hexC
                                subst mem₁
                                have hhdS : ∃ ps, pfxS = st0 :: ps := by
                                  cases pfxS with
                                  | nil => exact absurd rfl hneS
                                  | cons p0 ps =>
                                      simp only [List.cons_append, List.cons.injEq] at hspS
                                      obtain ⟨rfl, -⟩ := hspS; exact ⟨ps, rfl⟩
                                obtain ⟨_, hpS⟩ := hhdS
                                have hexS0 : ∃ r1 m1, Inst.exec ρ₁ mem ctx st0 = some (r1, m1) := by
                                  rw [hpS] at hexS; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexS
                                  obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexS; exact ⟨r1, m1, h1⟩
                                obtain ⟨_, _, h0S⟩ := hexS0
                                obtain ⟨d, hd1⟩ := exec_first_amode_store hmst0 h0S
                                have hd : evalAmode ρ ctx dst0 = some d := by
                                  rw [← hd1]; apply evalAmode_congr; intro r hr
                                  exact (hframeC r (fun hm => hdisj r hm (List.mem_append_right _ hr))).symm
                                obtain ⟨rfl, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₁ mem ctx ρ' mem' d
                                  (fun i => Width.w8.truncate (Width.w32.truncate (op.eval
                                    (Width.w8.truncate (mem.read .w8 (s1 + UInt64.ofNat i)))
                                    (Width.w8.truncate (mem.read .w8 (s2 + UInt64.ofNat i)))))) hd1
                                  (fun i hi => by simpa using hvalsC i hi) hexS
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
                                    rw [h1]
                                    exact laneBin_byte_eq_byte hop hvop mem s1 s2 (by simp [laneCount] at hi; exact hi)
                                  · intro x hx
                                    exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, Width.bytes] using hoff))
                                have hds : evalAmode σ ctx dst0 = some d := by
                                  rw [← hd]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hs1s : evalAmode σ ctx src1 = some s1 := by
                                  rw [← hev1]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hs2s : evalAmode σ ctx src2 = some s2 := by
                                  rw [← hs2]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                                  cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                                refine ⟨?_, hframeC⟩
                                rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                                  simp [Inst.exec, hds, hs1s, hs2s, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]
                          · -- Wide case (`.w64` × 2 or `.w32` × 4)
                            have hne8 : (w == .w8) = false := by rcases hw6432 with rfl | rfl <;> rfl
                            simp only [hne8, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at hif
                            obtain ⟨⟨cs, ts, afterCalc⟩, hcalc, hrest⟩ := hif
                            cases afterCalc with
                            | nil => simp at hrest
                            | cons st0 restSt =>
                                simp only [Option.bind_eq_some_iff] at hrest
                                obtain ⟨⟨ws, dst0, z0⟩, hmst0, _, hg1, _, hg2, after', hstores, hret⟩ := hrest
                                simp only [guard, pure, Bool.and_eq_true, beq_iff_eq] at hg1 hg2
                                split at hg1 <;> try cases hg1
                                split at hg2 <;> try cases hg2
                                rename_i hws htok
                                obtain ⟨hwsEq, -⟩ := hws; subst ws
                                cases hret
                                obtain ⟨hnod, hdisj⟩ := tempsOk_spec htok
                                obtain ⟨pfxC, hspC, hlenC, hcslen, hncC, hspecC⟩ :=
                                  takeBinRegLanesWide_ok mn w src1 src2 0 (laneCount w) (i0 :: i1 :: i2 :: rest2) cs dead (st0 :: restSt) hcalc
                                have hbdS : (0 + cs.length) * w.bytes ≤ 16 := by simp [hcslen, laneCount_mul_bytes]
                                obtain ⟨pfxS, hspS, hlenS, hncS, hspecS⟩ :=
                                  takeStores_spec w dst0 0 cs (st0 :: restSt) after hbdS hstores
                                have hlenGe3 : 3 ≤ pfxC.length := by rw [hlenC]; rcases hw6432 with rfl | rfl <;> decide
                                have hneC : pfxC ≠ [] := by intro he; rw [he] at hlenGe3; simp at hlenGe3
                                have hneS : pfxS ≠ [] := by intro he; rw [he] at hlenS; rw [hcslen] at hlenS; cases w <;> simp [laneCount] at hlenS
                                refine ⟨pfxC ++ pfxS, by rw [hspC, hspS, List.append_assoc], by simp [hneC],
                                  fun j hj => by rcases List.mem_append.mp hj with hj | hj; exact hncC j hj; exact hncS j hj, ?_⟩
                                intro ρ σ mem ctx ρ' mem' hex huses
                                obtain ⟨ρ₁, mem₁, hexC, hexS⟩ := execSeq_append_inv hex
                                have hhd3 : ∃ ps, pfxC = i0 :: i1 :: i2 :: ps := by
                                  rcases pfxC with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, ps⟩⟩⟩
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp at hlenGe3
                                  · simp only [List.cons_append, List.cons.injEq] at hspC
                                    obtain ⟨rfl, rfl, rfl, -⟩ := hspC; exact ⟨ps, rfl⟩
                                obtain ⟨ps, hpC⟩ := hhd3
                                have hexC012 : ∃ r1 m1 r2 m2 r3 m3, Inst.exec ρ mem ctx i0 = some (r1, m1) ∧
                                    Inst.exec r1 m1 ctx i1 = some (r2, m2) ∧ Inst.exec r2 m2 ctx i2 = some (r3, m3) := by
                                  rw [hpC] at hexC; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexC
                                  obtain ⟨⟨r1, m1⟩, h1, ⟨r2, m2⟩, h2, ⟨r3, m3⟩, h3, _⟩ := hexC
                                  exact ⟨r1, m1, r2, m2, r3, m3, h1, h2, h3⟩
                                obtain ⟨r1, m1, r2, m2, r3, m3, h0C, h1C, h2C⟩ := hexC012
                                obtain ⟨s1, _, hev1, _, hr1Eq, _⟩ := exec_load_inv hm0 h0C
                                obtain ⟨s2, _, hev2, _, _, _⟩ := exec_load_inv hm1 h1C
                                obtain ⟨op, _, _, hop, _, _, _, _⟩ := exec_aluRR_inv hm2 h2C
                                have hx0InTs : x0 ∈ dead := by
                                  rcases hw6432 with rfl | rfl <;>
                                    · unfold takeBinRegLanesWide at hcalc
                                      simp only [laneCount, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcalc
                                      obtain ⟨⟨_, a_, _⟩, hm0', _, _, _, _, _, _, ⟨_, _, _⟩, _, _, _, _, _, _, _,
                                        ⟨_, _, _, _, _⟩, _, _, _, ⟨_, _, _⟩, _, hret'⟩ := hcalc
                                      rw [hm0] at hm0'; cases hm0'; cases hret'; simp
                                have hs2 : evalAmode ρ ctx src2 = some s2 := by
                                  rw [← hev2, hr1Eq]; apply evalAmode_congr; intro r hr
                                  exact (insert_ne (t := x0) (fun he => hdisj x0 hx0InTs (List.mem_append_left _ (List.mem_append_right _ (by rw [he]; exact hr))))).symm
                                obtain ⟨hmem1, hre, hframeC, hvalsC⟩ := hspecC ρ mem ctx ρ₁ mem₁ s1 s2 op hop hev1 hs2 hnod
                                  (fun t ht => ⟨fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_left _ hm)),
                                    fun hm => hdisj t ht (List.mem_append_left _ (List.mem_append_right _ hm))⟩) hexC
                                subst mem₁
                                have hhdS : ∃ ps, pfxS = st0 :: ps := by
                                  cases pfxS with
                                  | nil => exact absurd rfl hneS
                                  | cons p0 ps =>
                                      simp only [List.cons_append, List.cons.injEq] at hspS
                                      obtain ⟨rfl, -⟩ := hspS; exact ⟨ps, rfl⟩
                                obtain ⟨_, hpS⟩ := hhdS
                                have hexS0 : ∃ r1 m1, Inst.exec ρ₁ mem ctx st0 = some (r1, m1) := by
                                  rw [hpS] at hexS; simp only [execSeq, Option.bind_eq_bind, Option.bind_eq_some_iff] at hexS
                                  obtain ⟨⟨r1, m1⟩, h1, _⟩ := hexS; exact ⟨r1, m1, h1⟩
                                obtain ⟨_, _, h0S⟩ := hexS0
                                obtain ⟨d, hd1⟩ := exec_first_amode_store hmst0 h0S
                                have hd : evalAmode ρ ctx dst0 = some d := by
                                  rw [← hd1]; apply evalAmode_congr; intro r hr
                                  exact (hframeC r (fun hm => hdisj r hm (List.mem_append_right _ hr))).symm
                                obtain ⟨rfl, hrm, hwm, hwr, hinsS, houtS⟩ := hspecS ρ₁ mem ctx ρ' mem' d
                                  (fun i => w.truncate (op.eval
                                    (w.truncate (mem.read w (s1 + UInt64.ofNat (i * w.bytes))))
                                    (w.truncate (mem.read w (s2 + UInt64.ofNat (i * w.bytes)))))) hd1
                                  (fun i hi => by simpa using hvalsC i hi) hexS
                                have hrd1 : Memory.rangeAllowed mem.readable s1 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).1
                                have hrd2 : Memory.rangeAllowed mem.readable s2 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => (hre off (by omega) (by simpa [laneCount_mul_bytes] using hoff)).2
                                have hwr16 : Memory.rangeAllowed mem.writable d 16 = true :=
                                  rangeAllowed_iff.mpr fun off hoff => hwr off (by omega) (by simpa [hcslen, laneCount_mul_bytes] using hoff)
                                have hmemEq : mem' = mem.write128 d (vop.applyBin (mem.read128 s1) (mem.read128 s2)) := by
                                  apply mem_eq_write128 (w := w) hrm hwm
                                  · intro i hi j hj
                                    have h1 := hinsS i (by omega) j hj
                                    simp only [Nat.zero_add] at h1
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
                                        simp only [Width.truncate, Width.mask, UInt64.toNat_and, Memory.read]
                                        change (mem.readLittle _ 4).toNat &&& (2 ^ 32 - 1) = (mem.readLittle _ 4).toNat
                                        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (readLittle_lt mem _ 4 (by omega))]
                                    rw [hreadTrunc]
                                    exact laneBin_byte_eq_wide hw6432 hop hvop mem s1 s2 hi hj
                                  · intro x hx
                                    exact houtS x (fun off _ hoff => hx off (by simpa [hcslen, laneCount_mul_bytes] using hoff))
                                have hds : evalAmode σ ctx dst0 = some d := by
                                  rw [← hd]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hs1s : evalAmode σ ctx src1 = some s1 := by
                                  rw [← hev1]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hs2s : evalAmode σ ctx src2 = some s2 := by
                                  rw [← hs2]; apply evalAmode_congr; intro r hr; exact (huses r (by simp [Inst.uses, hr])).symm
                                have hvopBin : vop = .xor16 ∨ vop = .and16 ∨ vop = .or16 ∨ vop = .add8x16 ∨ vop = .add32x4 := by
                                  rcases hw6432 with rfl | rfl <;> cases mn <;> simp [binVecOp?] at hvop <;> subst hvop <;> simp
                                refine ⟨?_, hframeC⟩
                                rcases hvopBin with rfl | rfl | rfl | rfl | rfl <;>
                                  simp [Inst.exec, hds, hs1s, hs2s, Vec16Op.eval, Memory.read128?, Memory.write128?, hrd1, hrd2, hwr16, hmemEq]

/-! ## Section 4: Environment congruence (`EnvEq`, `execBound_congr`, `Inst.exec_congr`, `execJcc_congr`) -/

/-- Two environments agree outside the dead register set `D`. -/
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

/-! ## Section 5: Segment decomposition, lock-step diagram, and `optProgram_sim` -/

/-- A segment `seg` in the source block corresponds to a single instruction
`inst'` in the target block: either identical `[inst']`, or a fused 16-byte
window whose eliminated registers lie in `D`. -/
def SegRel (D : List VReg) (seg : List (Inst VReg)) (inst' : Inst VReg) : Prop :=
  seg = [inst'] ∨
  (seg ≠ [] ∧ (∀ i ∈ seg, i.isCall = false) ∧
    ∀ ρ σ mem ctx ρ' mem',
      execSeq ρ mem ctx seg = some (ρ', mem') →
      (∀ u ∈ inst'.uses, ρ[u]? = σ[u]?) →
      Inst.exec σ mem ctx inst' = some (σ, mem') ∧ ∀ u, u ∉ D → ρ'[u]? = ρ[u]?)

theorem SegRel.mono {D₁ D₂ : List VReg} {seg : List (Inst VReg)} {inst' : Inst VReg}
    (hsub : ∀ x ∈ D₁, x ∈ D₂) (h : SegRel D₁ seg inst') : SegRel D₂ seg inst' := by
  rcases h with rfl | ⟨hne, hnc, hsem⟩
  · exact .inl rfl
  · exact .inr ⟨hne, hnc, fun ρ σ mem ctx ρ' mem' hex hu =>
      let ⟨h1, h2⟩ := hsem ρ σ mem ctx ρ' mem' hex hu
      ⟨h1, fun u hu' => h2 u (fun hm => hu' (hsub u hm))⟩⟩

private theorem flatten_map_singleton {α : Type} :
    ∀ (xs : List α), (xs.map (fun x => [x])).flatten = xs
  | [] => rfl
  | x :: xs => by simp [flatten_map_singleton xs]

theorem optBodyFuel_spec (uses : NatMap Nat) :
    ∀ (fuel : Nat) (is out : List (Inst VReg)) (dead : List VReg),
      optBodyFuel uses fuel is = (out, dead) →
      ∃ segs : List (List (Inst VReg)),
        ∃ hlen : segs.length = out.length, is = segs.flatten ∧
        ∀ i (hi : i < out.length), SegRel dead (segs[i]'(hlen ▸ hi)) out[i]
  | 0, is, out, dead, hopt => by
      simp only [optBodyFuel, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      refine ⟨is.map (fun x => [x]), by simp, (flatten_map_singleton is).symm, fun i hi => .inl (by simp)⟩
  | fuel + 1, [], out, dead, hopt => by
      simp only [optBodyFuel, Prod.mk.injEq] at hopt
      obtain ⟨rfl, rfl⟩ := hopt
      exact ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | fuel + 1, i :: rest, out, dead, hopt => by
      simp only [optBodyFuel] at hopt
      cases hm : matchWindow? uses (i :: rest) with
      | none =>
          rw [hm] at hopt; dsimp only at hopt
          rcases hrec : optBodyFuel uses fuel rest with ⟨out', dead'⟩
          rw [hrec] at hopt; cases hopt
          obtain ⟨segs, hlen, hflat, hseg⟩ := optBodyFuel_spec uses fuel rest out' dead' hrec
          refine ⟨[i] :: segs, by simp [hlen], by simp [hflat], fun idx hidx => ?_⟩
          cases idx with
          | zero => exact .inl rfl
          | succ idx => exact hseg idx (by simp at hidx; omega)
      | some r =>
          rcases r with ⟨vinst, dead0, after⟩
          rw [hm] at hopt; dsimp only at hopt
          rcases hrec : optBodyFuel uses fuel after with ⟨out', dead'⟩
          rw [hrec] at hopt; cases hopt
          obtain ⟨pfx, hsp, hne, hnc, hsem⟩ := matchWindow_sound hm
          obtain ⟨segs, hlen, hflat, hseg⟩ := optBodyFuel_spec uses fuel after out' dead' hrec
          refine ⟨pfx :: segs, by simp [hlen], by simp [hsp, hflat], fun idx hidx => ?_⟩
          cases idx with
          | zero =>
              refine .inr ⟨hne, hnc, fun ρ σ mem ctx ρ' mem' hex hu => ?_⟩
              obtain ⟨h1, h2⟩ := hsem ρ σ mem ctx ρ' mem' hex hu
              exact ⟨h1, fun u hu' => h2 u (fun hm => hu' (List.mem_append_left _ hm))⟩
          | succ idx =>
              exact (hseg idx (by simp at hidx; omega)).mono (fun x hx => List.mem_append_right _ hx)

/-- Position offset in the source block for target index `i`. -/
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

/-- Block-level relation between an original block `b` and its vectorized block `b'`. -/
structure BlockOpt (D : List VReg) (b b' : Block VReg) where
  params : b'.params = b.params
  term : b'.term = b.term
  cold : b'.cold = b.cold
  avoids : blockAvoids D b' = true
  segs : List (List (Inst VReg))
  len : segs.length = b'.body.size
  flat : b.body.toList = segs.flatten
  rel : ∀ i (hi : i < b'.body.size), SegRel D (segs[i]'(by omega)) b'.body[i]

/-- Function-level relation between `f` and `optFunc f`. -/
structure FuncOpt (f f' : Func VReg) where
  params : f'.params = f.params
  results : f'.results = f.results
  conv : f'.conv = f.conv
  dead : List VReg
  blocksLen : f'.blocks.size = f.blocks.size
  block : ∀ l (hl : l < f.blocks.size), BlockOpt dead f.blocks[l] (f'.blocks[l]'(by omega))

private def funcOpt_refl (f : Func VReg) : FuncOpt f f :=
  ⟨rfl, rfl, rfl, [], rfl, fun l hl =>
    ⟨rfl, rfl, rfl, by simp [blockAvoids], f.blocks[l].body.toList.map (fun x => [x]),
      by simp, (flatten_map_singleton _).symm, fun i hi => .inl (by simp)⟩⟩

noncomputable def optFunc_spec (f : Func VReg) : FuncOpt f (optFunc f) := by
  unfold optFunc
  split
  · exact funcOpt_refl f
  · dsimp only
    split
    · rename_i hav
      simp only [List.all_eq_true, List.mem_map] at hav
      refine ⟨rfl, rfl, rfl, (f.blocks.toList.map (optBlock (xvUseCounts f))).flatMap (·.2), by simp, ?_⟩
      intro l hl
      have hb_eq : ((f.blocks.toList.map (optBlock (xvUseCounts f))).map (·.1)).toArray[l]'(by simp; omega) =
          (optBlock (xvUseCounts f) f.blocks[l]).1 := by
        simp [List.getElem_map]
      rw [hb_eq]
      have hmemL : f.blocks[l] ∈ f.blocks.toList := Array.getElem_mem_toList hl
      have havB : blockAvoids ((f.blocks.toList.map (optBlock (xvUseCounts f))).flatMap (·.2))
          (optBlock (xvUseCounts f) f.blocks[l]).1 = true :=
        hav _ ⟨optBlock (xvUseCounts f) f.blocks[l], ⟨f.blocks[l], hmemL, rfl⟩, rfl⟩
      unfold optBlock
      rcases hopt : optBodyFuel (xvUseCounts f) f.blocks[l].body.toList.length f.blocks[l].body.toList with ⟨out, deadB⟩
      have hsp := optBodyFuel_spec (xvUseCounts f) f.blocks[l].body.toList.length f.blocks[l].body.toList out deadB hopt
      have hsegs := Classical.choose_spec hsp
      let segs := Classical.choose hsp
      have hlen : segs.length = out.length := hsegs.1
      have hflat : f.blocks[l].body.toList = segs.flatten := hsegs.2.1
      have hrel := hsegs.2.2
      have hsub : ∀ x ∈ deadB, x ∈ (f.blocks.toList.map (optBlock (xvUseCounts f))).flatMap (·.2) := by
        intro x hx
        refine List.mem_flatMap.mpr ⟨(optBlock (xvUseCounts f) f.blocks[l]),
          List.mem_map.mpr ⟨f.blocks[l], hmemL, rfl⟩, ?_⟩
        unfold optBlock; rw [hopt]; exact hx
      have havB' : blockAvoids ((f.blocks.toList.map (optBlock (xvUseCounts f))).flatMap (·.2))
          { params := f.blocks[l].params, body := out.toArray, term := f.blocks[l].term, cold := f.blocks[l].cold } = true := by
        have h1 : (optBlock (xvUseCounts f) f.blocks[l]).1 =
            { params := f.blocks[l].params, body := out.toArray, term := f.blocks[l].term, cold := f.blocks[l].cold } := by
          unfold optBlock; rw [hopt]
        rwa [← h1]
      refine ⟨rfl, rfl, rfl, havB', segs, by simpa using hlen, hflat, ?_⟩
      intro i hi
      exact (hrel i (by simpa using hi)).mono hsub
    · exact funcOpt_refl f

private theorem avoids_inst {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true)
    {i : Nat} (hi : i < b'.body.size) : ∀ u ∈ b'.body[i].uses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hav
  exact hav.1 b'.body[i] (by simp)

private theorem avoids_term_uses {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true) :
    ∀ u ∈ b'.term.uses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hav
  intro u hu; exact hav.2 u (List.mem_append_left _ hu)

private theorem avoids_term_edges {D : List VReg} {b' : Block VReg} (hav : blockAvoids D b' = true) :
    ∀ u ∈ b'.term.edgeUses, u ∉ D := by
  simp only [blockAvoids, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem] at hav
  intro u hu; exact hav.2 u (List.mem_append_right _ hu)

/-- Relation on a suspended (non-top) frame: always synced at a segment boundary. -/
def SyncFrameRel (q : VProgram) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOpt f f',
      EnvEq hf.dead fr.env fr'.env ∧
      ∀ b, f.blocks[fr.label]? = some b →
        ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOpt hf.dead b b',
          fr'.pos ≤ b'.body.size ∧ fr.pos = segOff hbo.segs fr'.pos

/-- Relation on the running (top) frame + memory: either synced at a segment
boundary, or mid-way (`1 ≤ j < seg.length`) inside a fused window while the
target waits at the window's start. -/
def TopRel (q : VProgram) (ctx : Word) (mem₁ mem₂ : Memory) (fr fr' : Frame) : Prop :=
  fr'.fn = fr.fn ∧ fr'.label = fr.label ∧ fr'.dsts = fr.dsts ∧
  ∃ f f', q.funcs[fr.fn]? = some f ∧ (optProgram q).funcs[fr'.fn]? = some f' ∧
    ∃ hf : FuncOpt f f',
      (mem₁ = mem₂ ∧ EnvEq hf.dead fr.env fr'.env ∧
        ∀ b, f.blocks[fr.label]? = some b →
          ∃ b', f'.blocks[fr'.label]? = some b' ∧ ∃ hbo : BlockOpt hf.dead b b',
            fr'.pos ≤ b'.body.size ∧ fr.pos = segOff hbo.segs fr'.pos)
      ∨
      (∃ b b', f.blocks[fr.label]? = some b ∧ f'.blocks[fr'.label]? = some b' ∧
        ∃ (hbo : BlockOpt hf.dead b b') (hi : fr'.pos < b'.body.size) (j : Nat) (ρ₀ : Env),
        let seg := hbo.segs[fr'.pos]'(by have := hbo.len; omega)
        1 ≤ j ∧ j < seg.length ∧ fr.pos = segOff hbo.segs fr'.pos + j ∧
        (∀ i ∈ seg, i.isCall = false) ∧
        (∀ ρ σ mem ctx ρ' mem',
          execSeq ρ mem ctx seg = some (ρ', mem') →
          (∀ u ∈ b'.body[fr'.pos].uses, ρ[u]? = σ[u]?) →
          Inst.exec σ mem ctx b'.body[fr'.pos] = some (σ, mem') ∧ ∀ u, u ∉ hf.dead → ρ'[u]? = ρ[u]?) ∧
        EnvEq hf.dead ρ₀ fr'.env ∧
        execSeq ρ₀ mem₂ ctx (seg.take j) = some (fr.env, mem₁))

/-- Relation on the suspended frame stack. -/
inductive StackRel (q : VProgram) : List Frame → List Frame → Prop where
  | nil : StackRel q [] []
  | cons {fr fr' rest rest'} : SyncFrameRel q fr fr' → StackRel q rest rest' → StackRel q (fr :: rest) (fr' :: rest')

/-- State relation for `optProgram_lockstep`. -/
def StateRel (q : VProgram) (s₁ s₂ : State) : Prop :=
  s₂.ctx = s₁.ctx ∧
  match s₁.stack, s₂.stack with
  | [], [] => s₁.mem = s₂.mem
  | fr :: rest, fr' :: rest' =>
      TopRel q s₁.ctx s₁.mem s₂.mem fr fr' ∧ StackRel q rest rest'
  | _, _ => False

private theorem optProgram_func_get (q : VProgram) {fn : FunId} {f : Func VReg}
    (hf : q.funcs[fn]? = some f) :
    (optProgram q).funcs[fn]? = some (optFunc f) := by
  have hlt : fn < q.funcs.size := (Array.getElem?_eq_some_iff.mp hf).1
  have hval : q.funcs[fn] = f := (Array.getElem?_eq_some_iff.mp hf).2
  have hlt' : fn < (optProgram q).funcs.size := by simp [optProgram, hlt]
  rw [Array.getElem?_eq_getElem hlt']
  simp [optProgram, hval]

private theorem enter_optProgram {q : VProgram} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) :
    Xv.enter (optProgram q) g vals = some fr := by
  unfold Xv.enter at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  have hf' := optProgram_func_get q hf
  have hp : (optFunc f).params = f.params := (optFunc_spec f).params
  simp [hf', hp, hbp]

private theorem topRel_enter {q : VProgram} {ctx : Word} {mem : Memory} {g : FunId} {vals : List Word} {fr : Frame}
    (h : Xv.enter q g vals = some fr) : TopRel q ctx mem mem fr fr := by
  unfold Xv.enter at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, ρ, hbp, hret⟩ := h; cases hret
  let hfopt := optFunc_spec f
  refine ⟨rfl, rfl, rfl, f, optFunc f, hf, optProgram_func_get q hf, hfopt, .inl ⟨rfl, EnvEq.refl _ _, ?_⟩⟩
  intro b hb
  have hlt : 0 < f.blocks.size := (Array.getElem?_eq_some_iff.mp hb).1
  have hbe : f.blocks[0] = b := (Array.getElem?_eq_some_iff.mp hb).2
  have hlt' : 0 < (optFunc f).blocks.size := by rw [hfopt.blocksLen]; exact hlt
  refine ⟨(optFunc f).blocks[0]'hlt', Array.getElem?_eq_getElem hlt', hbe ▸ hfopt.block 0 hlt, Nat.zero_le _, by simp [segOff]⟩

private theorem step_noncall {q : VProgram} {mem : Memory} {ctx : Word} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) (hnc : b.body[fr.pos].isCall = false) :
    Xv.step q { mem, ctx, stack := fr :: rest } =
      match Inst.exec fr.env mem ctx b.body[fr.pos] with
      | some (env, mem') => .next { mem := mem', ctx, stack := { fr with pos := fr.pos + 1, env } :: rest } false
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

private theorem step_body_stuck_or_next {q : VProgram} {mem : Memory} {ctx : Word} {fr : Frame} {rest : List Frame}
    {f : Func VReg} {b : Block VReg} (hfq : q.funcs[fr.fn]? = some f) (hb : f.blocks[fr.label]? = some b)
    (hlt : fr.pos < b.body.size) :
    Xv.step q { mem, ctx, stack := fr :: rest } = .stuck ∨
    ∃ s b0, Xv.step q { mem, ctx, stack := fr :: rest } = .next s b0 := by
  unfold Xv.step; simp only [hfq, hb, hlt, ↓reduceDIte]
  cases b.body[fr.pos] with
  | call g args rets => cases h : readAll fr.env args >>= Xv.enter q g <;> simp [h]
  | op o d a => cases h : Inst.exec fr.env mem ctx (.op o d a) <;> simp [h]
  | fused p pa c d ca => cases h : Inst.exec fr.env mem ctx (.fused p pa c d ca) <;> simp [h]
  | chain parts => cases h : Inst.exec fr.env mem ctx (.chain parts) <;> simp [h]
  | move dst src => cases h : Inst.exec fr.env mem ctx (.move dst src) <;> simp [h]
  | zero x => cases h : Inst.exec fr.env mem ctx (.zero x) <;> simp [h]
  | vec16 vop dst s1 s2 => cases h : Inst.exec fr.env mem ctx (.vec16 vop dst s1 s2) <;> simp [h]

private theorem execSeq_take_succ {ρ₀ ρ₁ ρ₂ : Env} {mem₀ mem₁ mem₂ : Memory} {ctx : Word}
    {seg : List (Inst VReg)} {j : Nat} (hj : j < seg.length)
    (h1 : execSeq ρ₀ mem₀ ctx (seg.take j) = some (ρ₁, mem₁))
    (h2 : Inst.exec ρ₁ mem₁ ctx seg[j] = some (ρ₂, mem₂)) :
    execSeq ρ₀ mem₀ ctx (seg.take (j + 1)) = some (ρ₂, mem₂) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, execSeq_append h1,
    execSeq_singleton, h2]

private theorem takeEdge_step_rel {q : VProgram} {f f' : Func VReg} {hf : FuncOpt f f'}
    {s₁ s₂ : State} {fr fr' : Frame} {rest rest' : List Frame} {ρ σ : Env} {e : Edge VReg}
    {s₁' : State} {b : Bool}
    (hfn : fr'.fn = fr.fn) (hl : fr'.label = fr.label) (hd : fr'.dsts = fr.dsts)
    (hfq : q.funcs[fr.fn]? = some f) (hfq' : (optProgram q).funcs[fr'.fn]? = some f')
    (hctx : s₂.ctx = s₁.ctx) (hmem : s₁.mem = s₂.mem)
    (heq : EnvEq hf.dead ρ σ) (he : ∀ u ∈ e.args, u ∉ hf.dead)
    (hrest : StackRel q rest rest')
    (hs : Xv.takeEdge f s₁ fr rest ρ e = .next s₁' b) :
    ∃ s₂', Xv.takeEdge f' s₂ fr' rest' σ e = .next s₂' b ∧ StateRel q s₁' s₂' := by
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
              refine ⟨_, rfl, hctx, ?_, hrest⟩
              refine ⟨hfn, rfl, hd, f, f', hfq, hfq', hf, .inl ⟨hmem, heq₁, ?_⟩⟩
              intro b0 hb0
              rw [htb] at hb0; cases hb0
              exact ⟨_, htb', hbo, Nat.zero_le _, by simp [segOff]⟩

theorem optProgram_lockstep (q : VProgram) :
    Validate.LockStep (Xv.step q) (Xv.step (optProgram q)) (StateRel q) where
  next := by
    intro s₁ s₁' s₂ ch hm hs
    obtain ⟨mem₁, ctx₁, stack₁⟩ := s₁
    obtain ⟨mem₂, ctx₂, stack₂⟩ := s₂
    obtain ⟨hctx, hst⟩ := hm
    dsimp only at hctx hst; subst ctx₂
    cases stack₁ with
    | nil => simp [Xv.step] at hs
    | cons fr rest =>
        cases stack₂ with
        | nil => exact False.elim hst
        | cons fr' rest' =>
            obtain ⟨htop, hrest⟩ := hst
            obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hf, hmode⟩ := htop
            rcases hmode with ⟨rfl, heq, hblk⟩ | ⟨b, b', hb, hb', hbo, hi', j, ρ₀, hj1, hjlt, hpos, hnc, hsem, heq0, hexTake⟩
            · -- Synced at segment boundary
              have hs0 := hs
              unfold Xv.step at hs
              simp only [hfq] at hs
              cases hb : f.blocks[fr.label]? with
              | none => simp [hb] at hs
              | some b =>
                  rw [hb] at hs
                  obtain ⟨b', hb', hbo, hle', hpos⟩ := hblk b hb
                  by_cases hlt' : fr'.pos < b'.body.size
                  · -- Target is inside `b'.body` at index `fr'.pos`
                    have hsegRel := hbo.rel fr'.pos hlt'
                    have hsegLen : 0 < (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length := by
                      rcases hsegRel with he | ⟨hne, _, _⟩
                      · simp [he]
                      · cases h : hbo.segs[fr'.pos]'(by have := hbo.len; omega) with
                        | nil => exact absurd h hne
                        | cons _ _ => simp
                    obtain ⟨hposLt, hinstEq⟩ := seg_getElem_eq (i := fr'.pos) (j := 0) (by have := hbo.len; omega) hsegLen
                    have hposLtB : fr.pos < b.body.size := by
                      rw [hpos, ← Array.length_toList, hbo.flat]; omega
                    simp only [hposLtB, ↓reduceDIte] at hs
                    have hbi : b.body[fr.pos] = (hbo.segs[fr'.pos]'(by have := hbo.len; omega))[0] := by
                      have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hposLtB]) := rfl
                      rw [this]; simp only [hbo.flat, hpos]; exact hinstEq
                    rcases hsegRel with hsingle | ⟨hne, hnc, hsem⟩
                    · -- Unchanged singleton instruction `[b'.body[fr'.pos]]`
                      have hbEq : b.body[fr.pos] = b'.body[fr'.pos] := by rw [hbi]; simp [hsingle]
                      rw [hbEq] at hs
                      have hposNext : fr.pos + 1 = segOff hbo.segs (fr'.pos + 1) := by
                        rw [segOff_succ (by have := hbo.len; omega), hpos, hsingle]; simp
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
                                      avoids_inst hbo.avoids hlt' u (by simp [hinst, Inst.uses, hu])
                                    have hread' : readAll fr'.env args = some vals := by rw [← readAll_congr heq havA, hread]
                                    have hent' := enter_optProgram hent
                                    have hstep' : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } =
                                        .next { mem := mem₁, ctx := ctx₁, stack := callee :: { fr' with pos := fr'.pos + 1, dsts := rets } :: rest' } true := by
                                      unfold Xv.step; simp [hfq', hb', hlt', hinst, hread', hent']
                                    refine ⟨_, Sem.Star.single hstep', rfl, topRel_enter hent, StackRel.cons ?_ hrest⟩
                                    refine ⟨hfn, hl, rfl, f, f', hfq, hfq', hf, heq, fun b0 hb0 => ?_⟩
                                    rw [hb] at hb0; cases hb0
                                    exact ⟨b', hb', hbo, by dsimp only; omega, hposNext⟩
                        | op _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | fused _ _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | chain _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | move _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | zero _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                        | vec16 _ _ _ _ => rw [hinst] at hcall; simp [Inst.isCall] at hcall
                      · have hnc' : b'.body[fr'.pos].isCall = false := Bool.eq_false_iff.mpr hcall
                        have hnc1 : b.body[fr.pos].isCall = false := by rw [hbEq]; exact hnc'
                        have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (rest := rest) hfq hb hposLtB hnc1
                        rw [hbEq] at hs1
                        have hs' := step_noncall (q := optProgram q) (mem := mem₁) (ctx := ctx₁) (rest := rest') hfq' hb' hlt' hnc'
                        cases hex : Inst.exec fr.env mem₁ ctx₁ b'.body[fr'.pos] with
                        | none =>
                            have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck := by
                              rw [hs1, hex]
                            rw [this] at hs0; cases hs0
                        | some rm =>
                            have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } =
                                .next { mem := rm.2, ctx := ctx₁, stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                              rw [hs1, hex]
                            rw [this] at hs0; cases hs0
                            obtain ⟨σ', hex', heq'⟩ := Inst.exec_congr heq (avoids_inst hbo.avoids hlt') hex
                            have hstep' : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } =
                                .next { mem := rm.2, ctx := ctx₁, stack := { fr' with pos := fr'.pos + 1, env := σ' } :: rest' } false := by
                              rw [hs', hex']
                            refine ⟨_, Sem.Star.single hstep', rfl, ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, heq', fun b0 hb0 => ?_⟩⟩
                            rw [hb] at hb0; cases hb0
                            exact ⟨b', hb', hbo, by dsimp only; omega, hposNext⟩
                    · -- First step of a fused 16-byte window!
                      have hnotCall : b.body[fr.pos].isCall = false := by
                        rw [hbi]; exact hnc _ (List.getElem_mem hsegLen)
                      have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (rest := rest) hfq hb hposLtB hnotCall
                      cases hex0 : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] with
                      | none =>
                          have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck := by
                            rw [hs1, hex0]
                          rw [this] at hs0; cases hs0
                      | some rm =>
                          have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } =
                              .next { mem := rm.2, ctx := ctx₁, stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                            rw [hs1, hex0]
                          rw [this] at hs0; cases hs0
                          rw [hbi] at hex0
                          have hexTake1 : execSeq fr.env mem₁ ctx₁ ((hbo.segs[fr'.pos]'(by have := hbo.len; omega)).take 1) = some (rm.1, rm.2) :=
                            execSeq_take_succ hsegLen rfl hex0
                          by_cases hlen1 : 1 < (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length
                          · -- Enter mid-window (`j = 1`), target stutters (`Star.refl`, 0 steps)!
                            refine ⟨_, Sem.Star.refl _, rfl, ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                            exact ⟨b, b', hb, hb', hbo, hlt', 1, fr.env, Nat.le_refl 1, hlen1, by simp [hpos],
                              hnc, hsem, heq, hexTake1⟩
                          · -- Degenerate length-1 fused window: fire `vec16` immediately
                            have hlenEq1 : (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length = 1 := by omega
                            have htakeAll : (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).take 1 =
                                hbo.segs[fr'.pos]'(by have := hbo.len; omega) := List.take_of_length_le (by omega)
                            rw [htakeAll] at hexTake1
                            obtain ⟨hvx, hframe⟩ := hsem fr.env fr'.env mem₁ ctx₁ rm.1 rm.2 hexTake1
                              (fun u hu => heq u (avoids_inst hbo.avoids hlt' u hu))
                            have hnotCall' : b'.body[fr'.pos].isCall = false := by
                              cases hc : b'.body[fr'.pos] <;> simp [Inst.isCall]
                              rw [hc] at hvx; simp [Inst.exec] at hvx
                            have hs' := step_noncall (q := optProgram q) (mem := mem₁) (ctx := ctx₁) (rest := rest') hfq' hb' hlt' hnotCall'
                            have hstep' : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } =
                                .next { mem := rm.2, ctx := ctx₁, stack := { fr' with pos := fr'.pos + 1 } :: rest' } false := by
                              rw [hs', hvx]
                            refine ⟨_, Sem.Star.single hstep', rfl, ?_, hrest⟩
                            refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, fun u hu => (hframe u hu).trans (heq u hu), fun b0 hb0 => ?_⟩⟩
                            rw [hb] at hb0; cases hb0
                            refine ⟨b', hb', hbo, by dsimp only; omega, ?_⟩
                            dsimp only; rw [segOff_succ (by have := hbo.len; omega), hlenEq1, hpos]
                  · -- At terminator (`fr'.pos = b'.body.size`, `fr.pos = b.body.size`)!
                    have hpeq' : fr'.pos = b'.body.size := by omega
                    have hpeq : fr.pos = b.body.size := by
                      rw [hpos, hpeq', ← hbo.len, segOff_len, ← hbo.flat, Array.length_toList]
                    have hnotLt : ¬ fr.pos < b.body.size := by omega
                    have hnotLt' : ¬ fr'.pos < b'.body.size := by omega
                    simp only [hnotLt, ↓reduceDIte] at hs
                    cases ht : b.term with
                    | jmp e =>
                        simp only [ht] at hs
                        have he : ∀ u ∈ e.args, u ∉ hf.dead := fun u hu =>
                          avoids_term_edges hbo.avoids u (by simp [hbo.term, ht, Term.edgeUses, Term.edges, hu])
                        obtain ⟨s₂', hte', hrel'⟩ := takeEdge_step_rel hfn hl hd hfq hfq' rfl rfl heq he hrest hs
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
                              takeEdge_step_rel (s₁ := { mem := mem₁', ctx := ctx₁, stack := fr :: rest })
                                (s₂ := { mem := mem₁', ctx := ctx₁, stack := fr' :: rest' })
                                hfn hl hd hfq hfq' rfl rfl heq₁ he hrest hs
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
                                            have hstep' : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: caller' :: rest1' } =
                                                .next { mem := mem₁, ctx := ctx₁, stack := { caller' with env := σ₁, dsts := [] } :: rest1' } false := by
                                              unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hread', chd, hbp']
                                            refine ⟨_, Sem.Star.single hstep', rfl, ?_, hrest1⟩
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
                                have hent' := enter_optProgram hent
                                have hstep' : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } =
                                    .next { mem := mem₁, ctx := ctx₁, stack := callee :: rest' } true := by
                                  unfold Xv.step; simp [hfq', hb', hnotLt', hbo.term, ht, hread', hent']
                                exact ⟨_, Sem.Star.single hstep', rfl, topRel_enter hent, hrest⟩
                    | fail r => rw [ht] at hs; simp at hs
                    | trap => rw [ht] at hs; simp at hs
            · -- Mid-window (`1 ≤ j < seg.length`)!
              obtain ⟨hposLt, hinstEq⟩ := seg_getElem_eq (i := fr'.pos) (j := j) (by have := hbo.len; omega) hjlt
              have hposLtB : fr.pos < b.body.size := by
                rw [hpos, ← Array.length_toList, hbo.flat]; omega
              have hbi : b.body[fr.pos] = (hbo.segs[fr'.pos]'(by have := hbo.len; omega))[j] := by
                have : b.body[fr.pos] = b.body.toList[fr.pos]'(by simp [hposLtB]) := rfl
                rw [this]; simp only [hbo.flat, hpos]; exact hinstEq
              have hnotCall : b.body[fr.pos].isCall = false := by
                rw [hbi]; exact hnc _ (List.getElem_mem hjlt)
              have hs1 := step_noncall (q := q) (mem := mem₁) (ctx := ctx₁) (rest := rest) hfq hb hposLtB hnotCall
              cases hexj : Inst.exec fr.env mem₁ ctx₁ b.body[fr.pos] with
              | none =>
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck := by
                    rw [hs1, hexj]
                  rw [this] at hs; cases hs
              | some rm =>
                  have : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } =
                      .next { mem := rm.2, ctx := ctx₁, stack := { fr with pos := fr.pos + 1, env := rm.1 } :: rest } false := by
                    rw [hs1, hexj]
                  rw [this] at hs; cases hs
                  rw [hbi] at hexj
                  have hexNext := execSeq_take_succ hjlt hexTake hexj
                  by_cases hmore : j + 1 < (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length
                  · -- Still inside window: target stutters (`Star.refl`, 0 steps)!
                    refine ⟨_, Sem.Star.refl _, rfl, ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inr ?_⟩
                    exact ⟨b, b', hb, hb', hbo, hi', j + 1, ρ₀, by omega, hmore, by dsimp only; omega, hnc, hsem, heq0, hexNext⟩
                  · -- Final instruction of window! Fire `.vec16` in 1 free target step and re-sync!
                    have hlenEq : j + 1 = (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length := by omega
                    have htakeAll : (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).take (j + 1) =
                        hbo.segs[fr'.pos]'(by have := hbo.len; omega) := List.take_of_length_le (by omega)
                    rw [htakeAll] at hexNext
                    obtain ⟨hvx, hframe⟩ := hsem ρ₀ fr'.env mem₂ ctx₁ rm.1 rm.2 hexNext
                      (fun u hu => heq0 u (avoids_inst hbo.avoids hi' u hu))
                    have hnotCall' : b'.body[fr'.pos].isCall = false := by
                      cases hc : b'.body[fr'.pos] <;> simp [Inst.isCall]
                      rw [hc] at hvx; simp [Inst.exec] at hvx
                    have hs' := step_noncall (q := optProgram q) (mem := mem₂) (ctx := ctx₁) (rest := rest') hfq' hb' hi' hnotCall'
                    have hstep' : Xv.step (optProgram q) { mem := mem₂, ctx := ctx₁, stack := fr' :: rest' } =
                        .next { mem := rm.2, ctx := ctx₁, stack := { fr' with pos := fr'.pos + 1 } :: rest' } false := by
                      rw [hs', hvx]
                    refine ⟨_, Sem.Star.single hstep', rfl, ?_, hrest⟩
                    refine ⟨hfn, hl, hd, f, f', hfq, hfq', hf, .inl ⟨rfl, fun u hu => (hframe u hu).trans (heq0 u hu), fun b0 hb0 => ?_⟩⟩
                    rw [hb] at hb0; cases hb0
                    refine ⟨b', hb', hbo, by dsimp only; omega, ?_⟩
                    dsimp only; rw [segOff_succ (by have := hbo.len; omega), ← hlenEq, hpos]; omega
  final := by
    intro s₁ s₂ r hm hf hr
    obtain ⟨mem₁, ctx₁, stack₁⟩ := s₁
    obtain ⟨mem₂, ctx₂, stack₂⟩ := s₂
    obtain ⟨hctx, hst⟩ := hm
    dsimp only at hctx hst; subst ctx₂
    cases stack₁ with
    | nil => cases hf <;> simp at hr ⊢
    | cons fr rest =>
        cases stack₂ with
        | nil => exact False.elim hst
        | cons fr' rest' =>
            obtain ⟨htop, hrest⟩ := hst
            obtain ⟨hfn, hl, hd, f, f', hfq, hfq', hf', hmode⟩ := htop
            rcases hmode with ⟨rfl, heq, hblk⟩ | ⟨b, b', hb, hb', hbo, hi', j, ρ₀, hj1, hjlt, hpos, hnc, hsem, heq0, hexTake⟩
            · -- Synced
              cases hb : f.blocks[fr.label]? with
              | none =>
                  have hs : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck := by
                    simp [Xv.step, hfq, hb]
                  rw [hs] at hf; cases hf; exact absurd rfl hr
              | some b =>
                  obtain ⟨b', hb', hbo, hle', hpos⟩ := hblk b hb
                  by_cases hlt' : fr'.pos < b'.body.size
                  · have hsegRel := hbo.rel fr'.pos hlt'
                    have hsegLen : 0 < (hbo.segs[fr'.pos]'(by have := hbo.len; omega)).length := by
                      rcases hsegRel with he | ⟨hne, _, _⟩
                      · simp [he]
                      · cases h : hbo.segs[fr'.pos]'(by have := hbo.len; omega) with
                        | nil => exact absurd h hne
                        | cons _ _ => simp
                    obtain ⟨hposLt, _⟩ := seg_getElem_eq (i := fr'.pos) (j := 0) (by have := hbo.len; omega) hsegLen
                    have hposLtB : fr.pos < b.body.size := by rw [hpos, ← Array.length_toList, hbo.flat]; omega
                    -- Body steps can only be `.next` or `.stuck`
                    have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (rest := rest) hfq hb hposLtB
                    rcases hst1 with hst1 | ⟨_, _, hst1⟩
                    · rw [hst1] at hf; cases hf; exact absurd rfl hr
                    · rw [hst1] at hf; cases hf
                  · -- Terminator!
                    have hpeq' : fr'.pos = b'.body.size := by omega
                    have hpeq : fr.pos = b.body.size := by
                      rw [hpos, hpeq', ← hbo.len, segOff_len, ← hbo.flat, Array.length_toList]
                    have hnotLt : ¬ fr.pos < b.body.size := by omega
                    have hnotLt' : ¬ fr'.pos < b'.body.size := by omega
                    refine ⟨_, Sem.Star.refl _, ?_⟩
                    cases ht : b.term with
                    | fail res =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .fail res := by
                          simp [Xv.step, hfq, hb, hnotLt, ht]
                        have h2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } = .fail res := by
                          simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht]
                        rw [h1] at hf; rw [h2]; exact hf
                    | trap =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .trap := by
                          simp [Xv.step, hfq, hb, hnotLt, ht]
                        have h2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := fr' :: rest' } = .trap := by
                          simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht]
                        rw [h1] at hf; rw [h2]; exact hf
                    | ret vs =>
                        cases hread : readAll fr.env vs with
                        | none =>
                            have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck := by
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
                                    have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := [fr] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq, hb, hnotLt, ht, hread]
                                    have h2 : Xv.step (optProgram q) { mem := mem₁, ctx := ctx₁, stack := [fr'] } = .done (vals, mem₁) := by
                                      simp [Xv.step, hfq', hb', hnotLt', hbo.term, ht, hread']
                                    rw [h1] at hf; rw [h2]; exact hf
                            | cons caller rest1 =>
                                have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: caller :: rest1 } = .stuck ∨
                                    ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: caller :: rest1 } = .next s b0 := by
                                  unfold Xv.step; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht, hread]
                                  cases Lir.bindParams caller.env caller.dsts vals <;> simp
                                rcases h1 with h1 | ⟨_, _, h1⟩
                                · rw [h1] at hf; cases hf; exact absurd rfl hr
                                · rw [h1] at hf; cases hf
                    | jmp e =>
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .next s b0 := by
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
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .next s b0 := by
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
                        have h1 : Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .stuck ∨
                            ∃ s b0, Xv.step q { mem := mem₁, ctx := ctx₁, stack := fr :: rest } = .next s b0 := by
                          unfold Xv.step; simp only [hfq, hb, hnotLt, ↓reduceDIte, ht]
                          cases readAll fr.env args >>= Xv.enter q g <;> simp
                        rcases h1 with h1 | ⟨_, _, h1⟩
                        · rw [h1] at hf; cases hf; exact absurd rfl hr
                        · rw [h1] at hf; cases hf
            · -- Mid-window: source is at a body instruction, so it cannot take a non-stuck final step!
              obtain ⟨hposLt, _⟩ := seg_getElem_eq (i := fr'.pos) (j := j) (by have := hbo.len; omega) hjlt
              have hposLtB : fr.pos < b.body.size := by rw [hpos, ← Array.length_toList, hbo.flat]; omega
              have hst1 := step_body_stuck_or_next (q := q) (mem := mem₁) (ctx := ctx₁) (rest := rest) hfq hb hposLtB
              rcases hst1 with hst1 | ⟨_, _, hst1⟩
              · rw [hst1] at hf; cases hf; exact absurd rfl hr
              · rw [hst1] at hf; cases hf

theorem optProgram_initial {q : VProgram} {args : List Word} {mem : Memory} {ctx : Word} {s : State}
    (hi : Xv.State.initial q args mem ctx = some s) :
    Xv.State.initial (optProgram q) args mem ctx = some s ∧ StateRel q s s := by
  unfold Xv.State.initial at hi ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hi
  obtain ⟨fr, hent, hret⟩ := hi; cases hret
  have hent' := enter_optProgram hent
  have hmain : (optProgram q).main = q.main := rfl
  refine ⟨?_, rfl, topRel_enter hent, StackRel.nil⟩
  rw [hmain, hent']; rfl

theorem optProgram_eval_eq (q : VProgram) {k : Nat} {args : List Word} {mem : Memory} {ctx : Word}
    (hk : Xv.eval q k args mem ctx ≠ .stuck) :
    Xv.eval (optProgram q) k args mem ctx = Xv.eval q k args mem ctx := by
  cases hi : Xv.State.initial q args mem ctx with
  | none => exact absurd (by simp [Xv.eval, hi]) hk
  | some s =>
      obtain ⟨hi', hm⟩ := optProgram_initial hi
      exact (optProgram_lockstep q).eq hm (Xv.runs_eval hi) (Xv.runs_eval hi') hk

theorem optProgram_sim (q : VProgram) (args : List Word) (mem : Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval q k args mem ctx) (fun k => Xv.eval (optProgram q) k args mem ctx) := by
  cases hi : Xv.State.initial q args mem ctx with
  | none =>
      have hs : ∀ k, Xv.eval q k args mem ctx = .stuck := fun k => by simp [Xv.eval, hi]
      exact { forward := fun k _ => ⟨0, (hs k) ▸ .stuck⟩,
              timeout := fun k hk => absurd ((hs k).symm.trans hk) (by simp) }
  | some s =>
      obtain ⟨hi', hm⟩ := optProgram_initial hi
      exact (optProgram_lockstep q).sim hm (Xv.runs_eval hi) (Xv.runs_eval hi')

end IxCC.Xv.Select.Proof.Vec16

