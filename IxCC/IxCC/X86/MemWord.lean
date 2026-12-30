import IxCC.X86.Memory
import IxCC.X86.Width

/-!
# Pure word-truncation and byte-memory lemmas (`IxCC.X86.MemWord`)

Shared low-level word and little-endian memory lemmas used by `Lir.Opt`,
`Xv.Select`, and `Rt.Rc.Array.Cell`, factored above `X86.Memory` and
`X86.Width` so `Lir.Proof.Opt.*` and `Rt.Rc.Array.Cell` do not depend on
`Xv.Select.Proof.Words`.
-/

set_option autoImplicit false

namespace IxCC.X86.MemWord

open IxCC.X86 (Memory Width Word)

theorem truncate_lt (w : Width) (z : Word) : (w.truncate z).toNat < 2 ^ w.bits := by
  rw [X86.Encode.truncate_nat]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem truncate_eq_self {w : Width} {z : Word} (h : z.toNat < 2 ^ w.bits) : w.truncate z = z := by
  apply UInt64.toNat_inj.mp
  rw [X86.Encode.truncate_nat, Nat.mod_eq_of_lt h]

theorem truncate_zero (w : Width) : w.truncate (0 : Word) = 0 := by simp [Width.truncate]

theorem width_bytes_le_8 (w : Width) : w.bytes ≤ 8 := by cases w <;> decide

theorem width_bytes_bits (w : Width) : w.bits = 8 * w.bytes := by cases w <;> rfl

theorem readLittle_bit (mem : Memory) (addr : Word) :
    ∀ (n i : Nat), n ≤ 8 → (mem.readLittle addr n).toBitVec.getLsbD i =
      (decide (i < 8 * n) && (mem.bytes (addr + UInt64.ofNat (i / 8))).toBitVec.getLsbD (i % 8))
  | 0, i, _ => by simp [Memory.readLittle]
  | n + 1, i, h => by
      rw [Memory.readLittle, UInt64.toBitVec_or, BitVec.getLsbD_or, readLittle_bit mem addr n i (by omega)]
      simp only [UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64, BitVec.shiftLeft_eq']
      have hn8 : ∀ y : BitVec 64, y.toNat = 8 * n → (y % 64).toNat = 8 * n := by
        intro y hy; simp [BitVec.toNat_umod, hy]; omega
      rw [hn8 _ (by simp; omega)]
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      by_cases h₁ : i < 8 * n
      · simp [h₁, show i < 8 * (n + 1) by omega]
      · by_cases h₂ : i < 8 * (n + 1)
        · have hd : i / 8 = n := by omega
          have hmod : i - 8 * n = i % 8 := by omega
          simp [h₁, h₂, hd, hmod, show i < 64 by omega, show i % 8 < 8 from Nat.mod_lt _ (by decide)]
          omega
        · simp [h₁, h₂]
          intro _ _
          exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem read_write_same (mem : Memory) (w : Width) (addr v : Word) :
    (mem.write w addr v).read w addr = w.truncate v := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hle := width_bytes_le_8 w
  rw [Memory.read, Memory.write, readLittle_bit _ _ _ _ hle,
    X86.Encode.truncate_bits, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
    width_bytes_bits]
  by_cases hlt : i < 8 * w.bytes
  · simp only [hlt, decide_true, Bool.true_and, hi]
    have hdiv : i / 8 < w.bytes := by omega
    rw [Memory.writeLittle_bytes _ _ _ hle hdiv]
    simp only [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight,
      BitVec.getLsbD_setWidth, show i % 8 < 8 from Nat.mod_lt _ (by decide), decide_true,
      Bool.true_and, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    have hshift : ((UInt64.ofNat (8 * (i / 8))).toBitVec % 64).toNat = 8 * (i / 8) := by
      rw [BitVec.toNat_umod]
      change (UInt64.ofNat (8 * (i / 8))).toNat % 64 = 8 * (i / 8)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show 8 * (i / 8) < UInt64.size by simp [UInt64.size]; omega),
        Nat.mod_eq_of_lt (by omega : 8 * (i / 8) < 64)]
    rw [hshift, show 8 * (i / 8) + i % 8 = i by omega]
  · simp [hlt]

theorem rangeAllowed_le (perm : Word → Bool) (addr : Word) :
    ∀ {m n : Nat}, m ≤ n → Memory.rangeAllowed perm addr n = true → Memory.rangeAllowed perm addr m = true
  | m, 0, hmn, h => by rw [Nat.le_zero.mp hmn]; rfl
  | m, n + 1, hmn, h => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      rcases Nat.lt_or_ge m (n + 1) with hm | hm
      · exact rangeAllowed_le perm addr (by omega) h.1
      · rw [show m = n + 1 by omega]
        simp [Memory.rangeAllowed, h.1, h.2]

theorem mem_ext {m1 m2 : Memory}
    (hb : ∀ a, m1.bytes a = m2.bytes a)
    (hr : m1.readable = m2.readable)
    (hw : m1.writable = m2.writable) : m1 = m2 := by
  cases m1; cases m2
  simp only at hb hr hw
  subst hr hw
  congr 1
  funext a
  exact hb a

theorem writeLittle_readable (mem : Memory) (addr v : Word) :
    ∀ n, (mem.writeLittle addr v n).readable = mem.readable
  | 0 => rfl
  | n + 1 => writeLittle_readable _ _ _ n

theorem writeLittle_writable (mem : Memory) (addr v : Word) :
    ∀ n, (mem.writeLittle addr v n).writable = mem.writable
  | 0 => rfl
  | n + 1 => writeLittle_writable _ _ _ n

theorem write_write_overwrite (mem : Memory) (w : Width) (addr v1 v2 : Word) :
    (mem.write w addr v1).write w addr v2 = mem.write w addr v2 := by
  have hb := width_bytes_le_8 w
  apply mem_ext
  · intro x
    simp only [Memory.write]
    by_cases h : ∃ i < w.bytes, x = addr + UInt64.ofNat i
    · obtain ⟨i, hi, rfl⟩ := h
      rw [Memory.writeLittle_bytes _ _ _ hb hi, Memory.writeLittle_bytes _ _ _ hb hi]
    · have hout : ∀ i < w.bytes, x ≠ addr + UInt64.ofNat i := fun i hi heq => h ⟨i, hi, heq⟩
      rw [Memory.writeLittle_bytes_outside _ _ _ _ _ hout,
          Memory.writeLittle_bytes_outside _ _ _ _ _ hout,
          Memory.writeLittle_bytes_outside _ _ _ _ _ hout]
  · simp only [Memory.write, writeLittle_readable]
  · simp only [Memory.write, writeLittle_writable]

end IxCC.X86.MemWord
