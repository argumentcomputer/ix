import IxCC.X86.IxMP.Machine
import IxCC.X86.IxMP.Algs

/-!
# Symbolic Single-Instruction Execution Lemmas (`IxCC.X86.IxMP.StepLemmas`)

Provides clean, zero-unfolding single-step execution lemmas over `X86.ByteEval.execute`
and `IxCC.X86.IxMP.execFlat` for every scalar x86-64 ADX/BMI2 instruction and every
AVX-512 / AVX-512-Ext instruction used in the certified `IxMP` kernels.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxMP.Word

/-! ## 1. Helper Flag & BitVec Lemmas -/

theorem setWidth_64_self (w : Word) : w.toBitVec.setWidth 64 = w.toBitVec := by
  apply BitVec.eq_of_toNat_eq; simp

theorem width64_truncate (w : Word) : Width.w64.truncate w = w := by
  apply UInt64.toBitVec_inj.mp
  change (w &&& 0xffffffffffffffff).toBitVec = w.toBitVec
  rw [UInt64.toBitVec_and, show (0xffffffffffffffff : UInt64).toBitVec = BitVec.allOnes 64 from rfl]
  exact BitVec.and_allOnes

theorem adcFlags_w64_carry (l r : Word) (cf : Bool) :
    (ByteEval.adcFlags .w64 l r cf).carry =
      some (decide (2 ^ 64 ≤ l.toNat + r.toNat + (if cf then 1 else 0))) := by
  simp only [ByteEval.adcFlags, ByteEval.resultFlags, Width.bits, setWidth_64_self]
  rfl

theorem sbbFlags_w64_carry (l r : Word) (cf : Bool) :
    (ByteEval.sbbFlags .w64 l r cf).carry =
      some (decide (l.toNat < r.toNat + (if cf then 1 else 0))) := by
  simp only [ByteEval.sbbFlags, ByteEval.resultFlags, Width.bits, setWidth_64_self]
  rfl

theorem aluFlags_sub_w64_carry (l r : Word) :
    (ByteEval.aluFlags .sub .w64 l r).carry = some (decide (l.toNat < r.toNat)) := by
  simp only [ByteEval.aluFlags, Width.bits, setWidth_64_self]
  rfl

theorem aluFlags_sub_w64_zero (l r : Word) :
    (ByteEval.aluFlags .sub .w64 l r).zero = some (l - r == 0) := by
  simp only [ByteEval.aluFlags, Width.bits, setWidth_64_self]
  rfl

theorem aluFlags_and_w64_zero (l r : Word) :
    (ByteEval.aluFlags .and .w64 l r).zero = some ((l &&& r) == 0) := by
  simp only [ByteEval.aluFlags, Width.bits, setWidth_64_self]
  rfl

theorem aluFlags_xor_w32_self (v : Word) :
    ByteEval.aluFlags .xor .w32 v v =
      { carry := some false, zero := some true, sign := some false, overflow := some false } := by
  simp only [ByteEval.aluFlags, ByteEval.resultFlags, Width.bits]
  let x : BitVec 32 := v.toBitVec.setWidth 32
  change ({ carry := some false, zero := some ((x ^^^ x) == 0), sign := some (x ^^^ x).msb,
            overflow := some false } : ByteEval.Flags) = _
  rw [show x ^^^ x = 0#32 from BitVec.xor_self]; rfl

theorem u64_xor_self_mask32 (v : Word) : (v ^^^ v) &&& 0xffffffff = 0 := by
  have : v ^^^ v = 0 := UInt64.xor_self
  rw [this]; rfl

theorem mulWideLo_eq_ofNat (a b : Word) :
    UInt64.ofNat ((a.toNat * b.toNat) % 2 ^ 64) = mulWideLo a b := by
  apply UInt64.toNat_inj.mp
  rw [mulWideLo_toNat, UInt64.toNat_ofNat', Nat.mod_mod]

theorem mulWideHi_eq_ofNat (a b : Word) :
    UInt64.ofNat ((a.toNat * b.toNat) / 2 ^ 64) = mulWideHi a b := by
  apply UInt64.toNat_inj.mp
  have ha := UInt64.toNat_lt a; have hb := UInt64.toNat_lt b
  have hmul : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hmul
  rw [mulWideHi_toNat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hdiv]

/-! ## 2. Scalar `ByteEval.execute` Single-Instruction Lemmas -/

theorem exec_movRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { st with core := st.core.setReg dst (st.core.readReg src), rip := st.rip + UInt64.ofNat len } :=
  rfl

theorem exec_movImm32 (dst : GPR) (imm : UInt32) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm imm.toUInt64], len⟩ st =
      .ok { st with core := st.core.setReg dst imm.toUInt64, rip := st.rip + UInt64.ofNat len } := by
  have hmask : imm.toUInt64 &&& 0xffffffff = imm.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt imm.toBitVec.isLt
  change (Except.ok { core := st.core.setReg dst (imm.toUInt64 &&& 0xffffffff),
                      rip := st.rip + UInt64.ofNat len, flags := st.flags } :
    Except ByteEval.Fault ByteEval.State) = _
  rw [hmask]

theorem exec_load64 (dst : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { st with core := st.core.setReg dst v, rip := st.rip + UInt64.ofNat len } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movDesc,
    Table.moveSem, Table.regSlot, Table.rmSlot, readSlots, writeSlots, Arg.load, Arg.store,
    hread', Core.writeReg, readImplicits, writeImplicits, ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_store64 (addr : MemAddr) (src : GPR) (m' : Memory) (len : Nat) (st : ByteEval.State)
    (hwrite : st.core.memory.write64? (addr.eval st.core) (st.core.readReg src) = .ok m') :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .MR } [.mem addr, .reg src], len⟩ st =
      .ok { st with core := { st.core with memory := m' }, rip := st.rip + UInt64.ofNat len } := by
  have hwrite' : st.core.memory.write? .w64 (addr.eval st.core) (st.core.readReg src) = .ok m' := hwrite
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.movDesc,
    Table.moveSem, Table.regSlot, Table.rmSlot, readSlots, writeSlots, Arg.load, Arg.store,
    readImplicits, writeImplicits, List.filterMap, List.append_nil, List.headD, hwrite',
    ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_lea64 (dst : GPR) (addr : MemAddr) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { st with core := st.core.setReg dst (addr.eval st.core), rip := st.rip + UInt64.ofNat len } :=
  rfl

theorem exec_addRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) (st.core.readReg src) } :=
  rfl

theorem exec_addRM (dst : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) v } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.arithDesc,
    Table.Arith.sem, Table.addArith, Table.aluSem, AluOp.eval, Table.regSlot, Table.rmSlot, Table.allSet,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_addImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_addImm32 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MI } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_subRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .sub, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - st.core.readReg src)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) (st.core.readReg src) } :=
  rfl

theorem exec_subImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .sub, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_subImm32 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .sub, w := .w64, form := .MI } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_dec64 (dst : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op (Op.decM .w64) [.reg dst], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - 1)
            rip := st.rip + UInt64.ofNat len
            flags := {
              carry := st.flags.carry
              zero := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).overflow } } :=
  rfl

theorem exec_neg64 (dst : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .neg, w := .w64, form := .M } [.reg dst], len⟩ st =
      .ok { core := st.core.setReg dst (0 - st.core.readReg dst)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 0 (st.core.readReg dst) } :=
  rfl

theorem exec_xor32Self (dst : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .xor, w := .w32, form := .MR } [.reg dst, .reg dst], len⟩ st =
      .ok { core := st.core.setReg dst 0
            rip := st.rip + UInt64.ofNat len
            flags := { carry := some false, zero := some true, sign := some false, overflow := some false } } := by
  change (Except.ok { core := st.core.setReg dst ((st.core.readReg dst ^^^ st.core.readReg dst) &&& 0xffffffff),
                      rip := st.rip + UInt64.ofNat len,
                      flags := ByteEval.aluFlags .xor .w32 (st.core.readReg dst) (st.core.readReg dst) } :
    Except ByteEval.Fault ByteEval.State) = _
  rw [u64_xor_self_mask32, aluFlags_xor_w32_self]

theorem exec_andImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .and, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst &&& imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .and .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_shlImm (dst : GPR) (imm : UInt8) (len : Nat) (st : ByteEval.State)
    (himm : imm.toNat < 64) :
    ByteEval.execute ⟨.op { mn := .shl, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst <<< imm.toUInt64)
            rip := st.rip + UInt64.ofNat len
            flags := st.flags.merge (desc { mn := .shl, w := .w64, form := .MI }).flagsOut
              (ByteEval.shiftFlags .shl .w64 (st.core.readReg dst) imm.toNat) } := by
  have hcnt : shiftCount .w64 imm.toUInt64 = imm.toNat := by
    simp only [shiftCount, beq_self_eq_true, ↓reduceIte, UInt64.toNat_and,
      show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, Nat.mod_eq_of_lt himm]
  have hres : (UInt64.ofBitVec ((ShiftOp.shl.apply .w64 (st.core.readReg dst) imm.toNat).setWidth 64)) =
      st.core.readReg dst <<< imm.toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    simp only [ShiftOp.apply, Width.bits, setWidth_64_self,
      UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq', BitVec.toNat_umod,
      show (64 : BitVec 64).toNat = 64 from rfl,
      show imm.toUInt64.toBitVec.toNat = imm.toNat from UInt8.toNat_toUInt64 imm,
      Nat.mod_eq_of_lt himm]
    rfl
  change (Except.ok { core := st.core.setReg dst (UInt64.ofBitVec ((ShiftOp.shl.apply .w64 (st.core.readReg dst) (shiftCount .w64 imm.toUInt64)).setWidth 64)),
                      rip := st.rip + UInt64.ofNat len,
                      flags := st.flags.merge (desc { mn := .shl, w := .w64, form := .MI }).flagsOut
                        (ByteEval.shiftFlags .shl .w64 (st.core.readReg dst) (shiftCount .w64 imm.toUInt64)) } :
    Except ByteEval.Fault ByteEval.State) = _
  rw [hcnt, hres]

theorem exec_shrImm (dst : GPR) (imm : UInt8) (len : Nat) (st : ByteEval.State)
    (himm : imm.toNat < 64) :
    ByteEval.execute ⟨.op { mn := .shr, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst >>> imm.toUInt64)
            rip := st.rip + UInt64.ofNat len
            flags := st.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut
              (ByteEval.shiftFlags .shr .w64 (st.core.readReg dst) imm.toNat) } := by
  have hcnt : shiftCount .w64 imm.toUInt64 = imm.toNat := by
    simp only [shiftCount, beq_self_eq_true, ↓reduceIte, UInt64.toNat_and,
      show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      UInt8.toNat_toUInt64, Nat.mod_eq_of_lt himm]
  have hres : (UInt64.ofBitVec ((ShiftOp.shr.apply .w64 (st.core.readReg dst) imm.toNat).setWidth 64)) =
      st.core.readReg dst >>> imm.toUInt64 := by
    apply UInt64.toBitVec_inj.mp
    simp only [ShiftOp.apply, Width.bits, setWidth_64_self,
      UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.toNat_umod,
      show (64 : BitVec 64).toNat = 64 from rfl,
      show imm.toUInt64.toBitVec.toNat = imm.toNat from UInt8.toNat_toUInt64 imm,
      Nat.mod_eq_of_lt himm]
    rfl
  change (Except.ok { core := st.core.setReg dst (UInt64.ofBitVec ((ShiftOp.shr.apply .w64 (st.core.readReg dst) (shiftCount .w64 imm.toUInt64)).setWidth 64)),
                      rip := st.rip + UInt64.ofNat len,
                      flags := st.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut
                        (ByteEval.shiftFlags .shr .w64 (st.core.readReg dst) (shiftCount .w64 imm.toUInt64)) } :
    Except ByteEval.Fault ByteEval.State) = _
  rw [hcnt, hres]

theorem exec_adcRM (dst : GPR) (addr : MemAddr) (v : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .adc, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.adcFlags .w64 (st.core.readReg dst) v cf } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.adcDesc,
    Table.carryArithDesc, Table.adcSem, Table.regSlot, Table.rmSlot, Table.allSet,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_adcImm8 (dst : GPR) (imm : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op { mn := .adc, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + imm + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.adcFlags .w64 (st.core.readReg dst) imm cf } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.adcDesc,
    Table.carryArithDesc, Table.adcSem, Table.rmSlot, Table.immSlot, Table.allSet,
    readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_sbbRM (dst : GPR) (addr : MemAddr) (v : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .sbb, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - v - if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.sbbFlags .w64 (st.core.readReg dst) v cf } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.sbbDesc,
    Table.carryArithDesc, Table.sbbSem, Table.regSlot, Table.rmSlot, Table.allSet,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_sbbImm8 (dst : GPR) (imm : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op { mn := .sbb, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - imm - if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.sbbFlags .w64 (st.core.readReg dst) imm cf } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.sbbDesc,
    Table.carryArithDesc, Table.sbbSem, Table.rmSlot, Table.immSlot, Table.allSet,
    readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_mulxRR (lo hi src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op (Op.mulxVRM .w64) [.reg lo, .reg hi, .reg src], len⟩ st =
      .ok { st with
        core := (st.core.setReg lo (mulWideLo (st.core.readReg src) (st.core.readReg .rdx)))
                  |>.setReg hi (mulWideHi (st.core.readReg src) (st.core.readReg .rdx))
        rip := st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.mulxVRM,
    Table.mulxDesc, Table.mulxSem, Table.regSlot, Table.rmSlot,
    readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits, writeImplicits,
    width64_truncate, Width.bits, mulWideLo_eq_ofNat, mulWideHi_eq_ofNat,
    ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_mulxRM (lo hi : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.mulxVRM .w64) [.reg lo, .reg hi, .mem addr], len⟩ st =
      .ok { st with
        core := (st.core.setReg lo (mulWideLo v (st.core.readReg .rdx)))
                  |>.setReg hi (mulWideHi v (st.core.readReg .rdx))
        rip := st.rip + UInt64.ofNat len } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.mulxVRM,
    Table.mulxDesc, Table.mulxSem, Table.regSlot, Table.rmSlot,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    width64_truncate, Width.bits, mulWideLo_eq_ofNat, mulWideHi_eq_ofNat,
    ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_adcxRR (dst src : GPR) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.adcxRM .w64) [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              carry := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                (st.core.readReg src).toNat + (if cf then 1 else 0))) } } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.adcxRM,
    Table.adcxDesc, Table.adcxSem, Table.regSlot, Table.rmSlot, Table.cfOnlyEffect,
    readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf, adcFlags_w64_carry,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_adcxRM (dst : GPR) (addr : MemAddr) (v : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.adcxRM .w64) [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              carry := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                v.toNat + (if cf then 1 else 0))) } } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.adcxRM,
    Table.adcxDesc, Table.adcxSem, Table.regSlot, Table.rmSlot, Table.cfOnlyEffect,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hcf, adcFlags_w64_carry,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_adoxRR (dst src : GPR) (of_ : Bool) (len : Nat) (st : ByteEval.State)
    (hof : st.flags.overflow = some of_) :
    ByteEval.execute ⟨.op (Op.adoxRM .w64) [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src + if of_ then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              overflow := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                (st.core.readReg src).toNat + (if of_ then 1 else 0))) } } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.adoxRM,
    Table.adoxDesc, Table.adoxSem, Table.regSlot, Table.rmSlot, Table.ofOnlyEffect,
    readSlots, writeSlots, Arg.load, Arg.store, Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hof, adcFlags_w64_carry,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_adoxRM (dst : GPR) (addr : MemAddr) (v : Word) (of_ : Bool) (len : Nat) (st : ByteEval.State)
    (hof : st.flags.overflow = some of_)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.adoxRM .w64) [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if of_ then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              overflow := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                v.toNat + (if of_ then 1 else 0))) } } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Op.adoxRM,
    Table.adoxDesc, Table.adoxSem, Table.regSlot, Table.rmSlot, Table.ofOnlyEffect,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.merge, ByteEval.Flags.restrict, hof, adcFlags_w64_carry,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_imulRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .imul, w := .w64, form := .RM } [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst * st.core.readReg src)
            rip := st.rip + UInt64.ofNat len
            flags := st.flags.merge Table.mulEffect
              (ByteEval.mulFlags .w64 (st.core.readReg dst) (st.core.readReg src)) } :=
  rfl

theorem exec_imulRM (dst : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .imul, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst * v)
            rip := st.rip + UInt64.ofNat len
            flags := st.flags.merge Table.mulEffect
              (ByteEval.mulFlags .w64 (st.core.readReg dst) v) } := by
  have hread' : st.core.memory.read? .w64 (addr.eval st.core) = .ok v := hread
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.imulDesc,
    Table.mulSem, Table.regSlot, Table.rmSlot,
    readSlots, writeSlots, Arg.load, Arg.store, hread', Core.writeReg, readImplicits, writeImplicits,
    ByteEval.Flags.restrict, Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_cmpImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .cmp, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) imm } :=
  rfl

theorem exec_testRR (a b : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .test, w := .w64, form := .MR } [.reg a, .reg b], len⟩ st =
      .ok { core := st.core
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .and .w64 (st.core.readReg a) (st.core.readReg b) } :=
  rfl

theorem exec_cmovB_RR (dst src : GPR) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.cmovRM .unsignedLt .w64) [.reg dst, .reg src], len⟩ st =
      .ok { st with
        core := st.core.setReg dst (if cf then st.core.readReg src else st.core.readReg dst)
        rip := st.rip + UInt64.ofNat len } := by
  rcases st with ⟨core, rip, ⟨carry, zero, sign, overflow⟩⟩
  dsimp only at hcf; subst hcf
  cases cf <;> rfl

theorem exec_cmovAE_RR (dst src : GPR) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.cmovRM .unsignedGe .w64) [.reg dst, .reg src], len⟩ st =
      .ok { st with
        core := st.core.setReg dst (if !cf then st.core.readReg src else st.core.readReg dst)
        rip := st.rip + UInt64.ofNat len } := by
  rcases st with ⟨core, rip, ⟨carry, zero, sign, overflow⟩⟩
  dsimp only at hcf; subst hcf
  cases cf <;> rfl

theorem exec_push64 (r : GPR) (m' : Memory) (len : Nat) (st : ByteEval.State)
    (hwrite : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.core.readReg r) = .ok m') :
    ByteEval.execute ⟨.op { mn := .push, w := .w64, form := .O } [.reg r], len⟩ st =
      .ok { st with
        core := { st.core.setReg .rsp (st.core.readReg .rsp - 8) with memory := m' }
        rip := st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.pushDesc,
    Table.moveSem, Table.regSlot, readSlots, writeSlots, Arg.load,
    readImplicits, writeImplicits, List.filterMap, List.append_nil, List.headD, hwrite,
    ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  rfl

theorem exec_pop64 (r : GPR) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (st.core.readReg .rsp) = .ok v) :
    ByteEval.execute ⟨.op { mn := .pop, w := .w64, form := .O } [.reg r], len⟩ st =
      .ok { st with
        core := (st.core.setReg .rsp (st.core.readReg .rsp + 8)).setReg r v
        rip := st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.popDesc,
    Table.moveSem, Table.regSlot, readSlots, writeSlots, Arg.store, hread,
    Core.writeReg, readImplicits, writeImplicits, ByteEval.Flags.merge, ByteEval.Flags.restrict,
    Except.mapError, bind, Except.bind, pure, Except.pure, List.nil_append, List.headD]
  rfl

theorem exec_jmp (disp : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op Op.jmpRel32 [.imm disp], len⟩ st =
      .ok { st with rip := st.rip + UInt64.ofNat len + disp } := rfl

theorem exec_jcc_ne (disp : Word) (zf : Bool) (len : Nat) (st : ByteEval.State)
    (hzf : st.flags.zero = some zf) :
    ByteEval.execute ⟨.op (Op.jccRel32 .ne) [.imm disp], len⟩ st =
      .ok { st with
        rip := if !zf then st.rip + UInt64.ofNat len + disp else st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, desc, Op.jccRel32, Table.jccDesc, Table.jccSem,
    Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test, hzf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases zf <;> rfl

theorem exec_jcc_eq (disp : Word) (zf : Bool) (len : Nat) (st : ByteEval.State)
    (hzf : st.flags.zero = some zf) :
    ByteEval.execute ⟨.op (Op.jccRel32 .eq) [.imm disp], len⟩ st =
      .ok { st with
        rip := if zf then st.rip + UInt64.ofNat len + disp else st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, desc, Op.jccRel32, Table.jccDesc, Table.jccSem,
    Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test, hzf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases zf <;> rfl

theorem exec_jcc_unsignedLt (disp : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.jccRel32 .unsignedLt) [.imm disp], len⟩ st =
      .ok { st with
        rip := if cf then st.rip + UInt64.ofNat len + disp else st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, desc, Op.jccRel32, Table.jccDesc, Table.jccSem,
    Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases cf <;> rfl

theorem exec_jcc_unsignedGe (disp : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.jccRel32 .unsignedGe) [.imm disp], len⟩ st =
      .ok { st with
        rip := if !cf then st.rip + UInt64.ofNat len + disp else st.rip + UInt64.ofNat len } := by
  simp only [ByteEval.execute, desc, Op.jccRel32, Table.jccDesc, Table.jccSem,
    Condition.reads, ByteEval.Flags.restrict, ByteEval.Flags.test, hcf,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  cases cf <;> rfl

theorem exec_ret (retAddr : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (st.core.readReg .rsp) = .ok retAddr) :
    ByteEval.execute ⟨.op Op.retZO [], len⟩ st =
      .ok { st with core := st.core.setReg .rsp (st.core.readReg .rsp + 8), rip := retAddr } := by
  simp only [ByteEval.execute, Op.retZO, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

/-! ## 3. Lifting to `execFlat` (Mixed Scalar + AVX-512 Execution) -/

theorem execFlat_scalar_of_byte {o : Op} {args : List Arg} {len : Nat}
    {st : Avx512State} {bs' : ByteEval.State}
    (h : ByteEval.execute ⟨.op o args, len⟩ ⟨st.core, st.rip, st.flags⟩ = .ok bs') :
    execFlat (.scalar o args) len st =
      .ok { st with core := bs'.core, rip := bs'.rip, flags := bs'.flags } := by
  simp [execFlat, h]

theorem execFlat_avx512_ok {i : Avx512Instr} {len : Nat} {st st' : Avx512State}
    (h : Avx512State.execInstr i st = .ok st') :
    execFlat (.avx512 i) len st = .ok { st' with rip := st.rip + UInt64.ofNat len } := by
  simp [execFlat, h]

theorem execFlat_ext_ok {i : Avx512ExtInstr} {len : Nat} {st st' : Avx512State}
    (h : execExtInstr i st = .ok st') :
    execFlat (.ext i) len st = .ok { st' with rip := st.rip + UInt64.ofNat len } := by
  simp [execFlat, h]

/-! ## 4. Program Splitting Helpers for Modular Block Proofs -/

/-- Convert a pure-scalar `List FlatInstr` into `List (Op × List Arg)`. -/
def toScalarRows : List FlatInstr → List (Op × List Arg)
  | [] => []
  | .scalar o args :: rest => (o, args) :: toScalarRows rest
  | _ :: rest => toScalarRows rest

theorem encodeFlatList_eq_encodeRowsList {prog : List FlatInstr}
    (h : ∀ ins ∈ prog, ins.isScalar = true) :
    encodeFlatList prog = Encode.encodeRowsList (toScalarRows prog) := by
  induction prog with
  | nil => rfl
  | cons ins rest ih =>
      have h1 := h ins List.mem_cons_self
      cases ins with
      | scalar o args =>
          simp only [encodeFlatList, List.flatMap_cons, FlatInstr.encode, toScalarRows,
            Encode.encodeRowsList]
          congr 1
          exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      | avx512 _ => simp [FlatInstr.isScalar] at h1
      | ext _ => simp [FlatInstr.isScalar] at h1

theorem encodeFlat_eq_rows {prog : List FlatInstr}
    (h : ∀ ins ∈ prog, ins.isScalar = true) :
    encodeFlat prog = ⟨(Encode.encodeRowsList (toScalarRows prog)).toArray⟩ := by
  simp [encodeFlat, encodeFlatList_eq_encodeRowsList h]

theorem execScalarSeq_cons_ok {o : Op} {args : List Arg} {rest : List (Op × List Arg)}
    {st st1 : ByteEval.State}
    (h : ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ st = .ok st1) :
    execScalarSeq ((o, args) :: rest) st = execScalarSeq rest st1 := by
  simp [execScalarSeq, bind, Except.bind, h]

theorem execScalarSeq_nil (st : ByteEval.State) :
    execScalarSeq [] st = .ok st := rfl

theorem execScalarSeq_step {o : Op} {args : List Arg} {rest : List (Op × List Arg)}
    {st mid st' : ByteEval.State}
    (h1 : ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ st = .ok mid)
    (h2 : execScalarSeq rest mid = .ok st') :
    execScalarSeq ((o, args) :: rest) st = .ok st' := by
  rw [execScalarSeq_cons_ok h1, h2]

theorem execScalarSeq_append (xs ys : List (Op × List Arg)) {st mid st' : ByteEval.State}
    (h1 : execScalarSeq xs st = .ok mid) (h2 : execScalarSeq ys mid = .ok st') :
    execScalarSeq (xs ++ ys) st = .ok st' := by
  induction xs generalizing st with
  | nil => simp only [List.nil_append, execScalarSeq] at h1 ⊢
           cases h1; exact h2
  | cons p ps ih =>
      simp only [List.cons_append, execScalarSeq] at h1 ⊢
      cases hx : ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩ st with
      | error e => simp [bind, Except.bind, hx] at h1
      | ok s1 => simp only [bind, Except.bind, hx] at h1 ⊢; exact ih h1

theorem execFlatSeq_cons_ok {ins : FlatInstr} {rest : List FlatInstr}
    {st st1 : Avx512State}
    (h : execFlat ins ins.encode.length st = .ok st1) :
    execFlatSeq (ins :: rest) st = execFlatSeq rest st1 := by
  simp [execFlatSeq, bind, Except.bind, h]

theorem execFlatSeq_nil (st : Avx512State) :
    execFlatSeq [] st = .ok st := rfl

theorem execFlatSeq_step {ins : FlatInstr} {rest : List FlatInstr}
    {st mid st' : Avx512State}
    (h1 : execFlat ins ins.encode.length st = .ok mid)
    (h2 : execFlatSeq rest mid = .ok st') :
    execFlatSeq (ins :: rest) st = .ok st' := by
  rw [execFlatSeq_cons_ok h1, h2]

theorem execFlatSeq_append (xs ys : List FlatInstr) {st mid st' : Avx512State}
    (h1 : execFlatSeq xs st = .ok mid) (h2 : execFlatSeq ys mid = .ok st') :
    execFlatSeq (xs ++ ys) st = .ok st' := by
  induction xs generalizing st with
  | nil => simp only [List.nil_append, execFlatSeq] at h1 ⊢
           cases h1; exact h2
  | cons ins rest ih =>
      simp only [List.cons_append, execFlatSeq] at h1 ⊢
      cases hx : execFlat ins ins.encode.length st with
      | error e => simp [bind, Except.bind, hx] at h1
      | ok s1 => simp only [bind, Except.bind, hx] at h1 ⊢; exact ih h1

end IxCC.X86.IxMP
