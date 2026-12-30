import IxCC.X86.Proof.SymAttr
import IxCC.X86.Proof.SepMem
import IxCC.X86.Proof.SeparationTactics
import IxCC.X86.IxMP.StepLemmas
import Lean

/-!
# Lean 4.37 `SymM` Symbolic Execution Engine (`IxCC.X86.Proof.SymStep`)

Port of Kraken's `Kraken/Tactics.lean` (MIT License, Copyright (c) 2026 AeneasVerif;
see `IxCC/IxCC/X86/Proof/NOTICE`) to `IxCC.X86` scalar, ADX/BMI2, stack, and
AVX-512 execution (`execScalarSeq`, `execFlatSeq`, `ByteEval.execute`, `execFlat`).

Provides:
- `peelLambdaLets`, `peelLets`, `peelArgsLets`, and `kdeltaBetaOnly` (let-hoisting
  delta-unfolding preventing expression blowup).
- `kzetaNatLit` (inlining `Nat`-literal `let` telescopes), `kdsimpMatch`, `kdsimpProj`, `kbeta`.
- `DiscrTree`-indexed `@[kspec]` dispatch integrated with `ecancelGoal` for `⋆`
  separation-logic side goals and automatic post-store memory frame propagation.
- `kprologue` tactic for setting up straight-line `IxCC.X86` symbolic stepping.
- `kstep` grind tactic (`sym => kstep` / `sym => kstep N`) and standalone `kstep` tactic.
-/

set_option autoImplicit false

namespace IxCC.X86.Proof

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.IxMP
open IxCC.X86.Proof.SepPred

/-! ## 1. Core `@[ksimp]` & `@[kspec]` Rewrite Library for `IxCC.X86` -/

attribute [ksimp]
  BitVec.add_zero
  BitVec.ofInt_add
  BitVec.ofInt_ofNat
  BitVec.ofInt_toInt
  BitVec.setWidth_eq
  UInt64.add_zero
  UInt64.sub_zero
  ite_false
  ite_true
  Nat.shiftRight_zero
  SepPred.emp_sep
  SepPred.sep_emp

@[ksimp] theorem ksimp_except_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α).bind f = f a := rfl

@[ksimp] theorem ksimp_bind_ok {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Bind.bind (Except.ok a : Except ε α) f) = f a := rfl

@[ksimp] theorem ksimp_execScalarSeq_nil (st : ByteEval.State) :
    execScalarSeq [] st = .ok st := rfl

@[ksimp] theorem ksimp_execScalarSeq_cons (o : Op) (args : List Arg)
    (rest : List (Op × List Arg)) (st : ByteEval.State) :
    execScalarSeq ((o, args) :: rest) st =
      (ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ st).bind
        (execScalarSeq rest) := rfl

@[ksimp] theorem ksimp_execFlatSeq_nil (st : Avx512State) :
    execFlatSeq [] st = .ok st := rfl

@[ksimp] theorem ksimp_execFlatSeq_cons (ins : FlatInstr) (rest : List FlatInstr)
    (st : Avx512State) :
    execFlatSeq (ins :: rest) st =
      (execFlat ins ins.encode.length st).bind (execFlatSeq rest) := rfl

@[ksimp] theorem ksimp_ite_true_eq {α : Sort _} (a b : α) :
    (if (true = true) then a else b) = a := rfl

@[ksimp] theorem ksimp_ite_false_eq {α : Sort _} (a b : α) :
    (if (false = true) then a else b) = b := rfl

@[ksimp] theorem ksimp_setReg_setReg_same (c : Core) (r : GPR) (v₁ v₂ : Word) :
    (c.setReg r v₁).setReg r v₂ = c.setReg r v₂ := by
  cases c with
  | mk regs mem xmms zmms =>
      simp only [Core.setReg, Core.mk.injEq, and_true]
      funext r'
      simp [Registers.set]
      split <;> rfl

@[ksimp] theorem ksimp_readReg_setReg (c : Core) (r₁ r₂ : GPR) (v : Word) :
    (c.setReg r₁ v).readReg r₂ = if (r₂ == r₁) then v else c.readReg r₂ := by
  simp [Core.readReg, Core.setReg, Registers.set]

@[ksimp] theorem ksimp_memory_setReg (c : Core) (r : GPR) (v : Word) :
    (c.setReg r v).memory = c.memory := rfl

@[ksimp] theorem ksimp_readReg_withMem (c : Core) (m : Memory) (r : GPR) :
    ({ c with memory := m } : Core).readReg r = c.readReg r := rfl

@[ksimp] theorem ksimp_readZmm_setZmm (st : Avx512State) (r₁ r₂ : Zmm) (v : Vec512) :
    (st.setZmm r₁ v).readZmm r₂ = if (r₂ == r₁) then v else st.readZmm r₂ := by
  by_cases h : r₂ = r₁
  · subst h; simp [Avx512State.readZmm, Avx512State.setZmm]
  · simp [Avx512State.readZmm, Avx512State.setZmm, ZmmRegisters.read_set_ne _ h, beq_false_of_ne h]

@[ksimp] theorem ksimp_core_setZmm_readReg (st : Avx512State) (r : Zmm) (v : Vec512) (g : GPR) :
    (st.setZmm r v).core.readReg g = st.core.readReg g := by
  unfold Avx512State.setZmm Core.readReg
  cases r.toXmm? <;> rfl

@[ksimp] theorem ksimp_core_setZmm_memory (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).core.memory = st.core.memory := by
  unfold Avx512State.setZmm
  cases r.toXmm? <;> rfl

@[ksimp] theorem ksimp_mBase_eval (b : GPR) (disp : Int32) (c : Core) :
    (Asm.mBase b disp).eval c = c.readReg b + signExtend32 disp.toUInt32 := by
  simp [Asm.mBase, MemAddr.eval]

@[ksimp] theorem ksimp_memAddr_base_eval (b : GPR) (disp : Imm32) (c : Core) :
    ({ base := some b, index := none, scale := .one, displacement := disp } : MemAddr).eval c =
      c.readReg b + signExtend32 disp := by
  simp [MemAddr.eval]

@[ksimp] theorem ksimp_signExtend32_0 : signExtend32 (0 : Int32).toUInt32 = 0 := rfl
@[ksimp] theorem ksimp_signExtend32_8 : signExtend32 (8 : Int32).toUInt32 = 8 := rfl
@[ksimp] theorem ksimp_signExtend32_16 : signExtend32 (16 : Int32).toUInt32 = 16 := rfl
@[ksimp] theorem ksimp_signExtend32_24 : signExtend32 (24 : Int32).toUInt32 = 24 := rfl
@[ksimp] theorem ksimp_signExtend32_32 : signExtend32 (32 : Int32).toUInt32 = 32 := rfl
@[ksimp] theorem ksimp_signExtend32_64 : signExtend32 (64 : Int32).toUInt32 = 64 := rfl

@[ksimp] theorem ksimp_adcFlags_carry (l r : Word) (cf : Bool) :
    (ByteEval.adcFlags .w64 l r cf).carry =
      some (decide (2 ^ 64 ≤ l.toNat + r.toNat + (if cf then 1 else 0))) :=
  adcFlags_w64_carry l r cf

@[ksimp] theorem ksimp_sbbFlags_carry (l r : Word) (cf : Bool) :
    (ByteEval.sbbFlags .w64 l r cf).carry =
      some (decide (l.toNat < r.toNat + (if cf then 1 else 0))) :=
  sbbFlags_w64_carry l r cf

@[ksimp] theorem ksimp_aluFlags_sub_carry (l r : Word) :
    (ByteEval.aluFlags .sub .w64 l r).carry = some (decide (l.toNat < r.toNat)) :=
  aluFlags_sub_w64_carry l r

@[ksimp] theorem ksimp_aluFlags_sub_zero (l r : Word) :
    (ByteEval.aluFlags .sub .w64 l r).zero = some (l - r == 0) :=
  aluFlags_sub_w64_zero l r

@[ksimp] theorem ksimp_u64_add_sub_cancel_left (a b : Word) : (a + b) - a = b :=
  u64_add_sub_cancel_left a b

@[ksimp] theorem ksimp_u64_sub_add_cancel (a b : Word) : (a - b) + b = a :=
  u64_sub_add_cancel a b

/-! ### `@[kspec]` Single-Instruction & Separation-Logic Lemmas (Indexed in `DiscrTree`) -/

@[kspec] theorem kspec_read64_rw (m : Memory) (addr v : Word) (R : SepPred)
    (hmem : m ⊨ word64RW addr v ⋆ R) :
    m.read64? addr = .ok v :=
  read64?_sep_rw hmem

@[kspec] theorem kspec_read64_ro (m : Memory) (addr v : Word) (R : SepPred)
    (hmem : m ⊨ word64RO addr v ⋆ R) :
    m.read64? addr = .ok v :=
  read64?_sep_ro hmem

@[kspec] theorem kspec_write64_rw (m : Memory) (addr old v : Word) (R : SepPred)
    (hmem : m ⊨ word64RW addr old ⋆ R) :
    m.write64? addr v = .ok (m.write64 addr v) :=
  (write64?_sep_rw hmem).1

@[kspec] theorem kspec_write64_owned (m : Memory) (addr v : Word) (R : SepPred)
    (hmem : m ⊨ Owned 8 addr ⋆ R) :
    m.write64? addr v = .ok (m.write64 addr v) :=
  (write64?_sep_owned hmem).1

@[kspec] theorem kspec_read512_rw (m : Memory) (addr : Word) (v : Vec512) (R : SepPred)
    (hmem : m ⊨ vec512RW addr v ⋆ R) :
    Avx512.read512? m addr = .ok v :=
  read512?_sep_rw hmem

@[kspec] theorem kspec_read512_ro (m : Memory) (addr : Word) (v : Vec512) (R : SepPred)
    (hmem : m ⊨ vec512RO addr v ⋆ R) :
    Avx512.read512? m addr = .ok v :=
  read512?_sep_ro hmem

@[kspec] theorem kspec_write512_rw (m : Memory) (addr : Word) (old v : Vec512) (R : SepPred)
    (hmem : m ⊨ vec512RW addr old ⋆ R) :
    Avx512.write512? m addr v = .ok (Avx512.writeBytes64 m addr v) :=
  (write512?_sep_rw hmem).1

@[kspec] theorem kspec_exec_movRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { st with core := st.core.setReg dst (st.core.readReg src), rip := st.rip + UInt64.ofNat len } :=
  exec_movRR dst src len st

@[kspec] theorem kspec_exec_load64 (dst : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { st with core := st.core.setReg dst v, rip := st.rip + UInt64.ofNat len } :=
  exec_load64 dst addr v len st hread

@[kspec] theorem kspec_exec_store64 (addr : MemAddr) (src : GPR) (m' : Memory) (len : Nat) (st : ByteEval.State)
    (hwrite : st.core.memory.write64? (addr.eval st.core) (st.core.readReg src) = .ok m') :
    ByteEval.execute ⟨.op { mn := .mov, w := .w64, form := .MR } [.mem addr, .reg src], len⟩ st =
      .ok { st with core := { st.core with memory := m' }, rip := st.rip + UInt64.ofNat len } :=
  exec_store64 addr src m' len st hwrite

@[kspec] theorem kspec_exec_lea64 (dst : GPR) (addr : MemAddr) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { st with core := st.core.setReg dst (addr.eval st.core), rip := st.rip + UInt64.ofNat len } :=
  exec_lea64 dst addr len st

@[kspec] theorem kspec_exec_addRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) (st.core.readReg src) } :=
  exec_addRR dst src len st

@[kspec] theorem kspec_exec_addRM (dst : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) v } :=
  exec_addRM dst addr v len st hread

@[kspec] theorem kspec_exec_addImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .add, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) imm } :=
  exec_addImm8 dst imm len st

@[kspec] theorem kspec_exec_subRR (dst src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .sub, w := .w64, form := .MR } [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - st.core.readReg src)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) (st.core.readReg src) } :=
  exec_subRR dst src len st

@[kspec] theorem kspec_exec_subImm8 (dst : GPR) (imm : Word) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .sub, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - imm)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.aluFlags .sub .w64 (st.core.readReg dst) imm } :=
  exec_subImm8 dst imm len st

@[kspec] theorem kspec_exec_dec64 (dst : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op (Op.decM .w64) [.reg dst], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst - 1)
            rip := st.rip + UInt64.ofNat len
            flags := {
              carry := st.flags.carry
              zero := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).zero
              sign := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).sign
              overflow := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).overflow } } :=
  exec_dec64 dst len st

@[kspec] theorem kspec_exec_xor32Self (dst : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op { mn := .xor, w := .w32, form := .MR } [.reg dst, .reg dst], len⟩ st =
      .ok { core := st.core.setReg dst 0
            rip := st.rip + UInt64.ofNat len
            flags := { carry := some false, zero := some true, sign := some false, overflow := some false } } :=
  exec_xor32Self dst len st

@[kspec] theorem kspec_exec_adcRM (dst : GPR) (addr : MemAddr) (v : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op { mn := .adc, w := .w64, form := .RM } [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.adcFlags .w64 (st.core.readReg dst) v cf } :=
  exec_adcRM dst addr v cf len st hcf hread

@[kspec] theorem kspec_exec_adcImm8 (dst : GPR) (imm : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op { mn := .adc, w := .w64, form := .MI8 } [.reg dst, .imm imm], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + imm + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := ByteEval.adcFlags .w64 (st.core.readReg dst) imm cf } :=
  exec_adcImm8 dst imm cf len st hcf

@[kspec] theorem kspec_exec_mulxRR (lo hi src : GPR) (len : Nat) (st : ByteEval.State) :
    ByteEval.execute ⟨.op (Op.mulxVRM .w64) [.reg lo, .reg hi, .reg src], len⟩ st =
      .ok { st with
        core := (st.core.setReg lo (IxMP.Word.mulWideLo (st.core.readReg src) (st.core.readReg .rdx)))
                  |>.setReg hi (IxMP.Word.mulWideHi (st.core.readReg src) (st.core.readReg .rdx))
        rip := st.rip + UInt64.ofNat len } :=
  exec_mulxRR lo hi src len st

@[kspec] theorem kspec_exec_mulxRM (lo hi : GPR) (addr : MemAddr) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.mulxVRM .w64) [.reg lo, .reg hi, .mem addr], len⟩ st =
      .ok { st with
        core := (st.core.setReg lo (IxMP.Word.mulWideLo v (st.core.readReg .rdx)))
                  |>.setReg hi (IxMP.Word.mulWideHi v (st.core.readReg .rdx))
        rip := st.rip + UInt64.ofNat len } :=
  exec_mulxRM lo hi addr v len st hread

@[kspec] theorem kspec_exec_adcxRR (dst src : GPR) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf) :
    ByteEval.execute ⟨.op (Op.adcxRM .w64) [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              carry := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                (st.core.readReg src).toNat + (if cf then 1 else 0))) } } :=
  exec_adcxRR dst src cf len st hcf

@[kspec] theorem kspec_exec_adcxRM (dst : GPR) (addr : MemAddr) (v : Word) (cf : Bool) (len : Nat) (st : ByteEval.State)
    (hcf : st.flags.carry = some cf)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.adcxRM .w64) [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if cf then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              carry := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                v.toNat + (if cf then 1 else 0))) } } :=
  exec_adcxRM dst addr v cf len st hcf hread

@[kspec] theorem kspec_exec_adoxRR (dst src : GPR) (of_ : Bool) (len : Nat) (st : ByteEval.State)
    (hof : st.flags.overflow = some of_) :
    ByteEval.execute ⟨.op (Op.adoxRM .w64) [.reg dst, .reg src], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src + if of_ then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              overflow := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                (st.core.readReg src).toNat + (if of_ then 1 else 0))) } } :=
  exec_adoxRR dst src of_ len st hof

@[kspec] theorem kspec_exec_adoxRM (dst : GPR) (addr : MemAddr) (v : Word) (of_ : Bool) (len : Nat) (st : ByteEval.State)
    (hof : st.flags.overflow = some of_)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    ByteEval.execute ⟨.op (Op.adoxRM .w64) [.reg dst, .mem addr], len⟩ st =
      .ok { core := st.core.setReg dst (st.core.readReg dst + v + if of_ then 1 else 0)
            rip := st.rip + UInt64.ofNat len
            flags := { st.flags with
              overflow := some (decide (2 ^ 64 ≤ (st.core.readReg dst).toNat +
                v.toNat + (if of_ then 1 else 0))) } } :=
  exec_adoxRM dst addr v of_ len st hof hread

@[kspec] theorem kspec_exec_push64 (r : GPR) (m' : Memory) (len : Nat) (st : ByteEval.State)
    (hwrite : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.core.readReg r) = .ok m') :
    ByteEval.execute ⟨.op { mn := .push, w := .w64, form := .O } [.reg r], len⟩ st =
      .ok { st with
        core := { st.core.setReg .rsp (st.core.readReg .rsp - 8) with memory := m' }
        rip := st.rip + UInt64.ofNat len } :=
  exec_push64 r m' len st hwrite

@[kspec] theorem kspec_exec_pop64 (r : GPR) (v : Word) (len : Nat) (st : ByteEval.State)
    (hread : st.core.memory.read64? (st.core.readReg .rsp) = .ok v) :
    ByteEval.execute ⟨.op { mn := .pop, w := .w64, form := .O } [.reg r], len⟩ st =
      .ok { st with
        core := (st.core.setReg .rsp (st.core.readReg .rsp + 8)).setReg r v
        rip := st.rip + UInt64.ofNat len } :=
  exec_pop64 r v len st hread

@[kspec] theorem kspec_execFlat_scalar (o : Op) (args : List Arg) (len : Nat)
    (st : Avx512State) (bs' : ByteEval.State)
    (h : ByteEval.execute ⟨.op o args, len⟩ ⟨st.core, st.rip, st.flags⟩ = .ok bs') :
    execFlat (.scalar o args) len st =
      .ok { st with core := bs'.core, rip := bs'.rip, flags := bs'.flags } :=
  execFlat_scalar_of_byte h

@[kspec] theorem kspec_execFlat_vmovdqu64Load (dst : Zmm) (addr : MemAddr) (v : Vec512)
    (len : Nat) (st : Avx512State)
    (hread : Avx512.read512? st.core.memory (addr.eval st.core) = .ok v) :
    execFlat (.avx512 (.vmovdqu64Load dst addr)) len st =
      .ok { st.setZmm dst v with rip := st.rip + UInt64.ofNat len } := by
  apply execFlat_avx512_ok
  simp [Avx512State.execInstr, hread, Except.mapError, bind, Except.bind, Pure.pure, Except.pure]

@[kspec] theorem kspec_execFlat_vmovdqu64Store (addr : MemAddr) (src : Zmm) (m' : Memory)
    (len : Nat) (st : Avx512State)
    (hwrite : Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) = .ok m') :
    execFlat (.avx512 (.vmovdqu64Store addr src)) len st =
      .ok { st with core := { st.core with memory := m' }, rip := st.rip + UInt64.ofNat len } := by
  unfold execFlat Avx512State.execInstr
  simp [hwrite, Except.mapError, bind, Except.bind, Pure.pure, Except.pure]

@[kspec] theorem kspec_execFlat_vpaddq (dst s1 s2 : Zmm) (len : Nat) (st : Avx512State) :
    execFlat (.avx512 (.vpaddq dst s1 s2)) len st =
      .ok { st.setZmm dst (vec512Add64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat len } :=
  execFlat_avx512_ok rfl

@[kspec] theorem kspec_execFlat_vpxorq (dst s1 s2 : Zmm) (len : Nat) (st : Avx512State) :
    execFlat (.avx512 (.vpxorq dst s1 s2)) len st =
      .ok { st.setZmm dst (vec512Xor (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat len } :=
  execFlat_avx512_ok rfl

@[kspec] theorem kspec_execFlat_vpmullq (dst s1 s2 : Zmm) (len : Nat) (st : Avx512State) :
    execFlat (.avx512 (.vpmullq dst s1 s2)) len st =
      .ok { st.setZmm dst (vec512Mul64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat len } :=
  execFlat_avx512_ok rfl

/-! ## 2. Lean 4.37 `SymM` DSimprocs (`kdeltaBetaOnly`, `kzetaNatLit`, `kdsimpMatch`, `kdsimpProj`, `kbeta`) -/

section SymEngine

open Lean Meta Elab Tactic
open Sym Sym.DSimp

/-- Marker wrapper matching Kraken's `gimmickId` so `kstep` traces and tracks top-level goals. -/
def kstepMark (p : Prop) : Prop := p

theorem kstepMark_intro {p : Prop} (h : kstepMark p) : p := h
theorem kstepMark_elim {p : Prop} (h : p) : kstepMark p := h

initialize registerTraceClass `IxCC.X86.kstep

/-- Hoist `let`-bindings out of a lambda body applied to arguments:
`(fun y => let x := e1; e2) a ~~> let x := e1; (fun y => e2) a`. -/
def peelLambdaLetsFuel : Nat → Expr → Array Expr → Array Expr →
    (Expr → Array Expr → DSimpM Result) → DSimpM Result
  | 0, f, args, fvars, k => k (mkAppN f args) fvars
  | fuel + 1, f, args, fvars, k => do
    match f with
    | .lam binderName binderType body binderInfo =>
        match body with
        | .letE letName letType letVal letBody _ =>
            if !letType.hasLooseBVar 0 && !letVal.hasLooseBVar 0 then
              withLetDecl letName letType letVal fun fvarLet => do
                let instBody : Expr := letBody.instantiate1 fvarLet
                let newLambda := .lam binderName binderType instBody binderInfo
                peelLambdaLetsFuel fuel newLambda args (fvars.push fvarLet) k
            else
              k (mkAppN f args) fvars
        | _ => k (mkAppN f args) fvars
    | _ => k (mkAppN f args) fvars

def peelLambdaLets (f : Expr) (args : Array Expr) (fvars : Array Expr)
    (k : Expr → Array Expr → DSimpM Result) : DSimpM Result :=
  peelLambdaLetsFuel 512 f args fvars k

/-- Hoist leading `let`-bindings out of an argument expression. -/
def peelLetsFuel : Nat → Expr → Array Expr →
    (Expr → Array Expr → DSimpM Result) → DSimpM Result
  | 0, e, fvars, k => k e fvars
  | fuel + 1, e, fvars, k => do
    match e with
    | .letE name type val body _ =>
        withLetDecl name type val fun fvar =>
          peelLetsFuel fuel (body.instantiate1 fvar) (fvars.push fvar) k
    | _ =>
        if e.isApp && e.getAppFn.isLambda then
          peelLambdaLets e.getAppFn e.getAppArgs fvars k
        else
          k e fvars

def peelLets (e : Expr) (fvars : Array Expr)
    (k : Expr → Array Expr → DSimpM Result) : DSimpM Result :=
  peelLetsFuel 512 e fvars k

/-- Hoist `let`-bindings out of every argument of an application before delta-unfolding. -/
def peelArgsLets (args : Array Expr) (i : Nat) (peeled : Array Expr) (fvars : Array Expr)
    (k : Array Expr → Array Expr → DSimpM Result) : DSimpM Result := do
  if h : i < args.size then
    let arg := args[i]
    peelLets arg fvars fun arg' fvars' =>
      peelArgsLets args (i + 1) (peeled.push arg') fvars' k
  else
    k peeled fvars
termination_by args.size - i

/-- Port of Kraken's `kdeltaBetaOnly`: hoists `let`s out of argument positions prior to
unfolding any target in `targets`, preventing exponential term duplication. -/
def kdeltaBetaOnly (targets : List Name) : DSimproc := fun e => do
  unless e.isApp && targets.any e.getAppFn'.isConstOf do return .rfl
  let f := e.getAppFn'
  let args := e.getAppArgs
  peelArgsLets args 0 #[] #[] fun args fvars => do
    let eRebuilt := mkAppN f args
    if let some e' ← Meta.unfoldDefinition? eRebuilt true then
      let e' ← shareCommon e'
      let e'' ← betaRevS e'.getAppFn e'.getAppRevArgs
      let e'' ← mkLetFVars fvars e''
      return .step e''
    else if fvars.size > 0 then
      let e ← mkLetFVars fvars eRebuilt
      return .step e
    else
      return .rfl

def klog : DSimproc := fun e => do
  let s := (← get).numSteps
  if e.isApp && e.getAppFn'.isConstOf ``kstepMark then
    trace[IxCC.X86.kstep] "step {s}: {e.getAppRevArgs[0]!}"
  return .rfl

def kdsimpMatch : DSimproc := fun e => do
  let some e' ← reduceRecMatcher? e | return .rfl
  let e'' ← Sym.foldProjs e'
  if isSameExpr e e'' then
    return .rfl
  else
    return .step (← share e'')

def kbeta : DSimproc := fun e => do
  unless e.isApp do return .rfl
  let f := e.getAppFn
  if f.isHeadBetaTargetFn false then
    let e' ← betaRevS f e.getAppRevArgs
    return .step e'
  else
    return .rfl

/-- Port of Kraken's `kzetaNatLit`: inlines `Nat`-literal `let` telescopes so shift counts
and constant offsets reduce immediately without unfolding symbolic `let`s. -/
def kzetaNatLit : DSimproc := fun e => do
  let .letE .. := e | return .rfl
  go 4096 e #[] #[] false
where
  go : Nat → Expr → Array Expr → Array Expr → Bool → DSimpM Result
    | 0, e, fvars, subst, modified => do
        unless modified do return .rfl
        let e ← instantiateRevS e subst
        return .step (← mkLetFVars (generalizeNondepLet := false) (usedLetOnly := false) fvars e)
    | fuel + 1, e, fvars, subst, modified => do
        match e with
        | .letE n t v b nd =>
            let t ← instantiateRevS t subst
            let v' ← instantiateRevS v subst
            let v ← if !(modified && v.hasLooseBVars) then pure v' else
              match ← Sym.DSimp.dsimp v' with
              | .rfl _ => pure v'
              | .step v'' _ => pure v''
            if t.isConstOf ``Nat && (v.nat?.isSome || v.rawNatLit?.isSome) then
              go fuel b fvars (subst.push v) true
            else
              withLetDeclS n t v (nondep := nd) fun x => go fuel b (fvars.push x) (subst.push x) modified
        | _ =>
            unless modified do return .rfl
            let e ← instantiateRevS e subst
            return .step (← mkLetFVars (generalizeNondepLet := false) (usedLetOnly := false) fvars e)

def kdsimpProj : DSimproc := fun e => do
  let f := e.getAppFn
  let .const declName _ := f | return .rfl
  let some _projInfo ← getProjectionFnInfo? declName | return .rfl
  match ← unfoldDefinition? e with
  | none => return .rfl
  | some e' =>
      match ← reduceProj? e'.getAppFn with
      | some f' => return .step (← shareCommon (mkAppN f' e'.getAppArgs))
      | none => return .rfl

/-- Constant-time ground reduction of `BEq.beq` on `GPR` and `Zmm` register constructors. -/
def kdsimpRegBeq : DSimproc := fun e => do
  if e.isAppOfArity ``BEq.beq 4 then
    let ty := e.getArg! 0
    if ty.isConstOf ``IxCC.X86.GPR || ty.isConstOf ``IxCC.X86.Avx2.Avx512.Zmm then
      let a := e.getArg! 2
      let b := e.getArg! 3
      if a.isConst && b.isConst then
        return .step (← shareCommon (mkConst (if a == b then ``Bool.true else ``Bool.false)))
  return .rfl

/-! ## 3. `DiscrTree`-Indexed `@[kspec]` Rewriting + `ecancel` Integration -/

/-- Rewrite `goal`'s target with equation `term`, returning the updated goal and generated
side goals (adapted from Kraken's `rwTarget`). -/
def rwTarget (goal : Grind.Goal) (symm : Bool) (term : Expr) :
    Grind.GrindTacticM (Grind.Goal × List Grind.Goal) := do
  goal.withContext do
    let mvarCounterSaved := (← getMCtx).mvarCounter
    let r ← Term.withSynthesize do
      let heqType ← instantiateMVars (← inferType term)
      let heqType' ← Sym.unfoldReducible heqType
      let heq ← if isSameExpr heqType heqType' then pure term else mkExpectedTypeHint term heqType'
      goal.mvarId.rewrite (← goal.mvarId.getType) heq symm
    let mctx ← getMCtx
    let mvarIds := r.mvarIds.filter fun mvarId => (mctx.getDecl mvarId |>.index) >= mvarCounterSaved
    let eNew ← Grind.liftSymM <| Sym.preprocessExpr r.eNew
    let mvarId ← goal.mvarId.replaceTargetEq eNew r.eqProof
    let mvarIds ← mvarIds.filterM fun mvarId => return !(← mvarId.isAssigned)
    let sideGoals ← mvarIds.mapM fun mvarId => do
      let target ← mvarId.getType
      let target' ← Grind.liftSymM <| Sym.preprocessExpr target
      if isSameExpr target target' then
        mvarId.setKind .syntheticOpaque
        return { goal with mvarId }
      else
        let mvarId ← mvarId.replaceTargetDefEq target'
        return { goal with mvarId }
    pure ({ goal with mvarId }, sideGoals)

/-- Find the innermost steppable subterm matching an entry in the `@[kspec]` `DiscrTree`. -/
private def findSpecTarget? (specTree : DiscrTree Name) (e : Expr) :
    MetaM (Option (Expr × Array Name)) := do
  let e ← instantiateMVars e
  let skip : List Name := [``kstepMark, ``Eq, ``Exists, ``And, ``Or, ``Iff, ``Not]
  let rec go (curr : Expr) : MetaM (Option (Expr × Array Name)) := do
    match curr with
    | .mdata _ b => go b
    | .letE _ _ v b _ =>
        if let some r ← go v then return some r
        go b
    | .lam _ _ b _ => go b
    | .forallE _ _ b _ => go b
    | .app f a =>
        let head := curr.getAppFn.constName?
        if head.all (fun n => !skip.contains n) && !curr.hasLooseBVars then
          let matches_ := Sym.getMatch (← getMCtx) specTree curr
          if !matches_.isEmpty then
            return some (curr, matches_)
        if let some r ← go f then return some r
        go a
    | _ => return none
  go e

structure KStepConfig where
  debug := false
declare_term_config_elab elabKStepConfig KStepConfig

syntax (name := symKStep) "kstep" optConfig (ppSpace num)? : grind

@[grind_tactic symKStep]
def evalSymKStep : Grind.GrindTactic := fun stx => do
  let config ← elabKStepConfig stx[1]
  let maxSteps? : Option Nat := if stx[2].isNone then none else some stx[2][0].toNat
  let goal : Grind.Goal ← Grind.getMainGoal

  let introRule ← Sym.mkBackwardRuleFromDecl ``kstepMark_intro
  let elimRule ← Sym.mkBackwardRuleFromDecl ``kstepMark_elim
  let insertMark (g : Grind.Goal) : Grind.GrindTacticM Grind.Goal := do
    let .goals [mvarId] ← Grind.liftGrindM (introRule.apply g.mvarId) | failure
    pure { g with mvarId }
  let removeMark (g : Grind.Goal) : Grind.GrindTacticM Grind.Goal := do
    let .goals [mvarId] ← Grind.liftGrindM (elimRule.apply g.mvarId) | failure
    pure { g with mvarId }

  let goal ← insertMark goal
  let env ← getEnv
  let declsForDSimp := (kstepExtension.getState env).toList
  let maxInstrCount ← maxSteps?.mapM (IO.mkRef ·)
  let kdsimpDecls := kdeltaBetaOnly declsForDSimp

  let simpTheorems ← ksimpExt.getTheorems
  let simpMethods : Sym.Simp.Methods := { post := Sym.Simp.evalGround >> simpTheorems.rewrite }

  let specLemmas := (kspecExtension.getState env).toList
  let specTree : DiscrTree Name ← specLemmas.foldlM (fun tree name => do
    let (pat, _) ← Sym.mkEqPatternFromDecl name
    pure (Sym.insertPattern tree pat name)
  ) {}

  let normalize (g : Grind.Goal) : Grind.GrindTacticM (Bool × Grind.Goal) := do
    let g ← g.withContext do
      let mvarId ← g.mvarId.replaceTargetDefEq (← Grind.liftGrindM <|
        Sym.dsimp
          (config := { maxSteps := 1000000 })
          (methods := { pre := klog >> kdsimpDecls >> kdsimpRegBeq >> kdsimpMatch >> kdsimpProj >> kbeta })
          (← g.mvarId.getType))
      let mvarId ← mvarId.replaceTargetDefEq (← Grind.liftGrindM <|
        Sym.dsimp
          (config := { maxSteps := 1000000 })
          (methods := {
            pre := klog >> Sym.DSimp.evalGround >> kdsimpDecls >> kdsimpRegBeq >> kdsimpMatch >> kdsimpProj >> kbeta
            post := kzetaNatLit })
          (← mvarId.getType))
      pure { g with mvarId }
    let (progress, g) ← g.withContext do
      Grind.liftGrindM do
        match ← Sym.simpGoal g.mvarId simpMethods with
        | .noProgress => pure (false, g)
        | .goal mvarId => pure (true, { g with mvarId })
        | .closed => pure (true, g)
    pure (progress, g)

  let rec solveSideGoal : Nat → Grind.Goal → Grind.GrindTacticM Bool
    | 0, _ => return false
    | sideFuel + 1, subGoal => do
      if ← subGoal.mvarId.isAssigned then return true
      -- Never run side-goal provers on non-`Prop` metavariables (`?v : Word`, `?R : SepPred`, `?cf : Bool`):
      -- they must be instantiated by unifying/solving the `Prop` side goals (`hread`, `hmem`, `hcf`).
      if !(← subGoal.withContext (isProp (← instantiateMVars (← subGoal.mvarId.getType)))) then
        return false
      let savedEntry ← saveState
      -- 1. Try Sym.dsimp + Sym.simp first
      let subGoal ← subGoal.withContext do
        let mvarId ← subGoal.mvarId.replaceTargetDefEq (← Grind.liftGrindM <|
          Sym.dsimp
            (config := { maxSteps := 1000000 })
            (methods := { pre := Sym.DSimp.evalGround >> kdsimpRegBeq >> kdsimpMatch >> kdsimpProj >> kbeta })
            (← subGoal.mvarId.getType))
        Grind.liftGrindM do
          match ← Sym.simpGoal mvarId simpMethods with
          | .noProgress => pure { subGoal with mvarId }
          | .goal mvarId' => pure { subGoal with mvarId := mvarId' }
          | .closed => pure { subGoal with mvarId }
      if ← subGoal.mvarId.isAssigned then return true
      -- 2. Try `ecancelGoal` for `⋆` / `⊨` separation logic goals!
      let solvedSep ← subGoal.withContext do
        let t ← instantiateMVars (← subGoal.mvarId.getType)
        if t.isAppOfArity ``SepPred.satisfies 2 || t.isAppOfArity ``SepPred.entails 2 ||
           t.getAppFn.constName? == some ``SepPred.sep then
          IxCC.X86.Proof.Tactic.ecancelGoal subGoal.mvarId
        else
          return false
      if solvedSep then return true
      -- 3. Try local assumption
      if ← subGoal.withContext (withReducible subGoal.mvarId.assumptionCore) then
        return true
      -- 4. Try rfl (allowing syntheticOpaque mvar instantiation for flag/value witnesses)
      let reflOk ← subGoal.withContext do
        withConfig (fun cfg => { cfg with assignSyntheticOpaque := true }) do
          try subGoal.mvarId.refl; return true catch _ => return false
      if reflOk then return true
      -- 5. Try firing nested `@[kspec]` (e.g., `kspec_read64_rw` / `kspec_read64_ro` inside `exec_load64`)!
      let nested? ← subGoal.withContext do
        findSpecTarget? specTree (← subGoal.mvarId.getType)
      if let some (_, thms) := nested? then
        for thmName in thms do
          let saved ← saveState
          try
            let (subGoal', nestedSides) ← rwTarget subGoal false (mkConst thmName)
            let mut allOk := true
            for ns in nestedSides do
              if ← ns.withContext (isProp (← instantiateMVars (← ns.mvarId.getType))) then
                if !(← solveSideGoal sideFuel ns) then
                  allOk := false; break
            if allOk then
              let finalOk ← solveSideGoal sideFuel subGoal'
              if finalOk then
                -- Also ensure all non-Prop mvars in `nestedSides` were instantiated!
                let allAssigned ← nestedSides.allM fun ns => ns.mvarId.isAssigned
                if allAssigned then return true
            saved.restore
          catch _ =>
            saved.restore
      savedEntry.restore
      return false

  let rec go : Nat → Grind.Goal → Grind.GrindTacticM (Grind.Goal × List Grind.Goal)
    | 0, g => return (g, [])
    | stepFuel + 1, g => do
      if ← g.mvarId.isAssigned then return (g, [])
      let (progressSimp, g) ← normalize g
      if ← g.mvarId.isAssigned then return (g, [])
      if config.debug then
        g.withContext do
          logInfo m!"kstep normalized: {← g.mvarId.getType}"
      if (← maxInstrCount.mapM (·.get)) == some 0 then
        return (g, [])

      let specHit? ← g.withContext do
        let goalT ← instantiateMVars (← g.mvarId.getType)
        let_expr kstepMark inner := goalT | return none
        findSpecTarget? specTree inner

      match specHit? with
      | some (_, thms) =>
          let mut applied? : Option (Grind.Goal × List Grind.Goal) := none
          for thmName in thms do
            let saved ← saveState
            try
              let (g', subGoals) ← rwTarget g false (mkConst thmName)
              -- Solve `⋆`/`⊨` separation-logic `Prop` side goals first, then other `Prop` side goals;
              -- skip non-`Prop` witness metavariables so they are instantiated by the `Prop` proofs.
              let (sepGoals, otherPropGoals) := ← subGoals.foldlM (fun (s, o) sg => do
                let ty ← sg.withContext do instantiateMVars (← sg.mvarId.getType)
                if !(← sg.withContext (isProp ty)) then
                  return (s, o)
                else if ty.isAppOfArity ``SepPred.satisfies 2 || ty.isAppOfArity ``SepPred.entails 2 ||
                   ty.getAppFn.constName? == some ``SepPred.sep then
                  return (s ++ [sg], o)
                else
                  return (s, o ++ [sg])) ([], [])
              let mut sepOk := true
              for sg in sepGoals do
                if !(← solveSideGoal 32 sg) then
                  sepOk := false; break
              if !sepOk then
                saved.restore
                continue
              for sg in otherPropGoals do
                let _ ← solveSideGoal 32 sg
              let unsolved ← subGoals.filterMapM fun sg => do
                if ← sg.mvarId.isAssigned then return none else return some sg
              if unsolved.isEmpty then
                applied? := some (g', [])
                break
              else if thms.size == 1 then
                applied? := some (g', unsolved)
                break
              else
                saved.restore
            catch _ =>
              saved.restore
          match applied? with
          | some (g', []) =>
              maxInstrCount.forM (·.modify (· - 1))
              go stepFuel g'
          | some (g', unsolved) =>
              let (_, g') ← normalize g'
              return (g', unsolved)
          | none =>
              if progressSimp then go stepFuel g else return (g, [])
      | none =>
          if progressSimp then go stepFuel g else return (g, [])

  let (goal, subGoals) ← go 4096 goal
  let goal ← removeMark goal
  let finalGoals := if (← goal.mvarId.isAssigned) then subGoals else subGoals ++ [goal]
  Grind.setGoals finalGoals

/-- Set up straight-line symbolic execution on an `IxCC.X86` state (`ByteEval.State` or
`Avx512State`), decomposing its structure fields cleanly without shadowing existing locals. -/
syntax (name := kprologue) "kprologue" ident : tactic

elab_rules : tactic
  | `(tactic| kprologue $s:ident) => withMainContext do
      let env ← getEnv
      let state ← Term.elabTerm s none
      let stateType ← whnf (← inferType state)
      let some stateName := stateType.getAppFn.constName?
        | throwErrorAt s "kprologue: expected a structure-typed machine state"
      let some _ := getStructureInfo? env stateName
        | throwErrorAt s "kprologue: `{stateName}` is not a structure"
      let fields := getStructureFields env stateName
      let lctx ← getLCtx
      let collisions := fields.filter fun name => (lctx.findFromUserName? name).isSome
      unless collisions.isEmpty do
        let names := String.intercalate ", " (collisions.toList.map (·.toString))
        throwErrorAt s "kprologue: refusing to shadow existing locals: {names}"
      let pats ← fields.mapM fun field =>
        let id := mkIdentFrom s field
        `(rcasesPat| $id:ident)
      let structPat ← `(rcasesPat| ⟨$[$pats],*⟩)
      evalTactic (← `(tactic| rcases $s:ident with $structPat:rcasesPat))

end SymEngine

end IxCC.X86.Proof
