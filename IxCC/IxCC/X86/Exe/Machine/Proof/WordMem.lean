import IxCC.X86.Exe.Machine.Proof.Blocks

/-!
# Word and memory helpers for shell proofs (`X86.Exe.Machine.Proof.WordMem`)

Pure word arithmetic, `exec_shr`, and byte-level memory lemmas factored out of
`X86.Exe.Machine.Proof.Paths` so `Plain.Proof.Blocks` and `Cells.Proof.Blocks`
do not depend on `Machine.Proof.Glue`, `Report`, or `Paths`.
-/

set_option autoImplicit false

namespace IxCC.X86.Exe.Process

open IxCC.X86.Encode (instructionOperation execute_linear)
open SB

/-! ## Words -/

private theorem toNat_small {k : Nat} (hk : k < 2 ^ 64) : (UInt64.ofNat k).toNat = k := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hk]

theorem toNat_add_small (x : Word) (k : Nat) (h : x.toNat + k < 2 ^ 64) : (x + UInt64.ofNat k).toNat = x.toNat + k := by
  rw [UInt64.toNat_add, toNat_small (by omega)]
  exact Nat.mod_eq_of_lt h

theorem ne_of_toNat {x y : Word} (h : x.toNat ≠ y.toNat) : x ≠ y := fun e => h (by rw [e])

theorem eval_at (core : Core) (r : GPR) {d : Nat} (h : signExtend32 (UInt32.ofNat d) = UInt64.ofNat d) :
    (SB.at_ r d).eval core = core.readReg r + UInt64.ofNat d := by
  show core.readReg r + 0 + signExtend32 (UInt32.ofNat d) = _
  rw [h, UInt64.add_zero]

/-- `shr r, imm8` (64 bits). -/
theorem exec_shr (s : ByteEval.State) (r : GPR) (v len : Nat) :
    ByteEval.execute ⟨instructionOperation (.op { mn := .shr, w := .w64, form := .MI } [.reg r, .imm (UInt64.ofNat v)]),
      len⟩ s =
      .ok ⟨s.core.setReg r ⟨(ShiftOp.shr.apply .w64 (s.core.readReg r) (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩,
        s.rip + UInt64.ofNat len,
        ByteEval.Flags.merge Table.allSet s.flags (ByteEval.shiftFlags .shr .w64 (s.core.readReg r)
          (shiftCount .w64 (UInt64.ofNat v)))⟩ := by
  rw [instructionOperation, execute_linear rfl]
  simp [Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.shiftDesc, Table.rmSlot, Table.immSlot, Table.shiftSem,
    readSlots, writeSlots, Arg.load, Arg.store, Except.mapError, Core.writeReg, bind, Except.bind, pure, Except.pure]

theorem shr_toNat (x : Word) (v : Nat) (hv : v < 64) :
    (⟨(ShiftOp.shr.apply .w64 x (shiftCount .w64 (UInt64.ofNat v))).setWidth 64⟩ : Word).toNat = x.toNat / 2 ^ v := by
  simp [ShiftOp.apply, shiftCount, Width.bits]
  rw [show (v % 18446744073709551616 &&& 63) = v by
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega]
  have h := BitVec.toNat_ushiftRight x.toBitVec v
  rw [Nat.shiftRight_eq_div_pow] at h
  exact h

theorem and_toNat (x : Word) (k : Nat) (hk : k < 64) : (x &&& UInt64.ofNat (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, toNat_small (by have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega); omega),
    Nat.and_two_pow_sub_one_eq_mod]

theorem odd_test (w : Word) : (Width.w32.truncate (w &&& signExtend32 (UInt32.ofNat 1))).toNat = w.toNat % 2 := by
  show ((w &&& signExtend32 (UInt32.ofNat 1)) &&& 0xffffffff).toNat = _
  rw [show signExtend32 (UInt32.ofNat 1) = UInt64.ofNat (2 ^ 1 - 1) by decide, UInt64.toNat_and, and_toNat w 1 (by decide),
    show (0xffffffff : Word).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem load8_toNat (m : Memory) (a : Word) : (Width.w8.truncate (m.read .w8 a)).toNat = (m.bytes a).toNat := by
  show ((0 ||| (m.bytes (a + UInt64.ofNat 0)).toUInt64 <<< UInt64.ofNat 0) &&& 0xff).toNat = _
  rw [show a + UInt64.ofNat 0 = a from UInt64.add_zero a, show (0xff : Word) = UInt64.ofNat (2 ^ 8 - 1) from rfl,
    and_toNat _ 8 (by decide)]
  simp

/-! ## Memory -/

theorem read64_congr {m m' : Memory} {apart : Word → Prop} (hm : ∀ a, apart a → m'.bytes a = m.bytes a) {slot : Word}
    (hs : ∀ b < 8, apart (slot + UInt64.ofNat b)) : m'.read64 slot = m.read64 slot :=
  Memory.readLittle_congr _ _ _ _ (fun i hi => hm _ (hs i hi))

/-- A store's bytes, away from it. -/
theorem write_bytes_apart {m : Memory} {w : Width} {A v a : Word} (h : ∀ j < w.bytes, a ≠ A + UInt64.ofNat j) :
    (m.write w A v).bytes a = m.bytes a :=
  Memory.writeLittle_bytes_outside _ _ _ _ _ h

theorem write_read64_apart {m : Memory} {w : Width} {A v b : Word}
    (h : ∀ i < 8, ∀ j < w.bytes, b + UInt64.ofNat i ≠ A + UInt64.ofNat j) : (m.write w A v).read64 b = m.read64 b :=
  Memory.readLittle_congr _ _ _ _ (fun i hi => write_bytes_apart (h i hi))

theorem write_read64_same (m : Memory) (A v : Word) : (m.write .w64 A v).read64 A = v :=
  Memory.read64_write64 m A v

theorem write?_ok {m m' : Memory} {w : Width} {A v : Word} (h : m.write? w A v = .ok m') : m' = m.write w A v := by
  unfold Memory.write? at h
  split at h
  · cases h; rfl
  · cases h

/-- Writing a word twice is writing it once (the bytes). -/
theorem write_twice_bytes (m : Memory) (p q : Word → Bool) (A v : Word) :
    ((⟨(m.write .w64 A v).bytes, p, q⟩ : Memory).write .w64 A v).bytes = (m.write .w64 A v).bytes := by
  funext a
  by_cases h : ∃ j < 8, a = A + UInt64.ofNat j
  · obtain ⟨j, hj, rfl⟩ := h
    show ((⟨_, p, q⟩ : Memory).writeLittle A v 8).bytes _ = (m.writeLittle A v 8).bytes _
    rw [Memory.writeLittle_bytes _ _ _ (by decide) hj, Memory.writeLittle_bytes _ _ _ (by decide) hj]
  · rw [write_bytes_apart (w := .w64) (fun j hj e => h ⟨j, hj, e⟩),
      write_bytes_apart (w := .w64) (fun j hj e => h ⟨j, hj, e⟩)]

theorem truncate64 (v : Word) : Width.w64.truncate v = v := by
  apply UInt64.toBitVec_inj.mp
  change v.toBitVec &&& BitVec.allOnes 64 = v.toBitVec
  exact BitVec.and_allOnes

theorem byte_of (v : Word) : (v >>> UInt64.ofNat (8 * 0)).toUInt8 = UInt8.ofNat v.toNat := by
  apply UInt8.toNat_inj.mp
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  show _ = v.toNat % 2 ^ 8
  simp

theorem add_zero' (x : Word) : x + UInt64.ofNat 0 = x := UInt64.add_zero x

end IxCC.X86.Exe.Process
