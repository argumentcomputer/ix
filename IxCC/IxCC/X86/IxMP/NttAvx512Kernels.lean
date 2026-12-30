import IxCC.X86.IxMP.NttAvx512Pointwise

/-!
# Certified 8-Wide AVX-512 Radix-4 NTT Kernels (`IxCC.X86.IxMP.NttAvx512Kernels`)

Formally verified 8-wide AVX-512 (`--isa avx512`) machine-code kernels for `IxMP.Mpn.NttFast`'s
radix-4 DIF and DIT inner butterfly loops over `IxCC.X86.IxMP.mixedRun`, 100% drop-in bit-exact
with `NttFast`'s 62-bit Proth primes, zero index tables, zero stack spills, and reusing the
verified scalar tail loops from `NttScalarKernels`:

5. **`ixmp_ntt_dif_r4_avx512`** — 8-wide ZMM radix-4 DIF butterfly (`load8Pairs_add_zmm` +
   `butterfly2_zmm` + `add2Q_zmm` + 4×`mulShoup_zmm` + scalar tail), proved bit-exact with
   `NttFast.difFwdR4Inner{,U32}` under the standard Harvey `< 2q` invariant (`rem0 ≤ m`).
6. **`ixmp_ntt_dit_r4_avx512`** — 8-wide ZMM radix-4 DIT butterfly (`load8Pairs_sub_zmm` +
   4×`mulShoup_zmm` + 3×`butterfly2_zmm` + `add2Q_zmm` + scalar tail), proved bit-exact with
   `NttFast.ditInvR4Inner{,U32}` under the standard Harvey `< 2q` + Shoup table invariant (`rem0 ≤ m`).

Zero `sorry`, zero new TCB, strictly `⊆ [propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.NttAvx512

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.NttScalarKernels
open IxCC.X86.IxMP.Avx512Macros
open IxMP.Word
open IxMP.Mpn.NttFast

attribute [local irreducible] setArray8

/-! ## 1. Additional Flat Scalar Helpers & Shared Radix-4 AVX-512 Building Blocks -/

theorem execFlat_load64 (dst : GPR) (addr : MemAddr) (v : Word) (st : Avx512State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok v) :
    execFlat (.scalar { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr])
      (FlatInstr.scalar { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr]).encode.length st =
      .ok { st with
        core := st.core.setReg dst v
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .RM } [.reg dst, .mem addr]).encode.length } :=
  execFlat_scalar_of_byte (exec_load64 dst addr v _ ⟨st.core, st.rip, st.flags⟩ hread)

theorem execFlat_shlImm (dst : GPR) (imm : UInt8) (himm : imm.toNat < 64) (st : Avx512State) :
    execFlat (.scalar { mn := .shl, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64])
      (FlatInstr.scalar { mn := .shl, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg dst <<< imm.toUInt64)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shl, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]).encode.length
        flags := st.flags.merge (desc { mn := .shl, w := .w64, form := .MI }).flagsOut
          (ByteEval.shiftFlags .shl .w64 (st.core.readReg dst) imm.toNat) } :=
  execFlat_scalar_of_byte (exec_shlImm dst imm _ ⟨st.core, st.rip, st.flags⟩ himm)

theorem execFlat_addRR (dst src : GPR) (st : Avx512State) :
    execFlat (.scalar { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src])
      (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg dst + st.core.readReg src)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg dst, .reg src]).encode.length
        flags := ByteEval.aluFlags .add .w64 (st.core.readReg dst) (st.core.readReg src) } :=
  execFlat_scalar_of_byte (exec_addRR dst src _ ⟨st.core, st.rip, st.flags⟩)

private theorem u64_ofNat_shl3_eq (n : Nat) (h : 8 * n < 2 ^ 64) :
    UInt64.ofNat n <<< (3 : UInt8).toUInt64 = UInt64.ofNat (8 * n) :=
  u64_ofNat_shl3 n h

private theorem u64_add_ofNat_exact (a b : Nat) (h : a + b < 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat b = UInt64.ofNat (a + b) := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

private theorem mul_two_step (k step2 : Nat) : k * (2 * step2) = k * step2 + k * step2 := by
  rw [Nat.two_mul, Nat.mul_add]

private theorem mul_three_step (k step2 : Nat) :
    k * (3 * step2) = k * step2 + k * step2 + k * step2 := by
  rw [show 3 * step2 = step2 + step2 + step2 by omega, Nat.mul_add, Nat.mul_add]

/-- Shared 15-instruction AVX-512 radix-4 entry setup following `difR4_setup` / `ditR4_setup`:
broadcasts `mask32, q, q2, cJ, cJq` into `zmm24..zmm28`, loads byte strides
`rcx = 8*step2, r10 = 16*step2, r11 = 24*step2`, and sets `rdx = rem0 / 8` with `ZF = (rdx == 0)`. -/
def r4Avx_entry_tail : List FlatInstr := [
  .scalar { mn := .mov, w := .w32, form := .OI } [.reg .rax, .imm 0xffffffffffffffff],
  .ext (.vpbroadcastqGPR .zmm24 .rax),
  .avx512 (.vpbroadcastqMem .zmm25 (Asm.mBase .rbp 0)),
  .avx512 (.vpbroadcastqMem .zmm26 (Asm.mBase .rbp 8)),
  .avx512 (.vpbroadcastqMem .zmm27 (Asm.mBase .rbp 16)),
  .avx512 (.vpbroadcastqMem .zmm28 (Asm.mBase .rbp 24)),
  .scalar { mn := .mov, w := .w64, form := .RM } [.reg .rcx, .mem (Asm.mBase .rbp 32)],
  .scalar { mn := .shl, w := .w64, form := .MI } [.reg .rcx, .imm (3 : UInt8).toUInt64],
  .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rcx],
  .scalar { mn := .add, w := .w64, form := .MR } [.reg .r10, .reg .rcx],
  .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r11, .reg .r10],
  .scalar { mn := .add, w := .w64, form := .MR } [.reg .r11, .reg .rcx],
  .scalar { mn := .mov, w := .w64, form := .MR } [.reg .rdx, .reg .r8],
  .scalar { mn := .shr, w := .w64, form := .MI } [.reg .rdx, .imm (3 : UInt8).toUInt64],
  .scalar { mn := .test, w := .w64, form := .MR } [.reg .rdx, .reg .rdx]
]

private theorem exec_r4Avx_entry_tail
    (parPtr q q2 cJ cJq : Word) (step2 rem0 : Nat) (hremLt : rem0 < 2 ^ 64)
    (st : Avx512State)
    (hrbp : st.core.readReg .rbp = parPtr)
    (hr8  : st.core.readReg .r8 = UInt64.ofNat rem0)
    (hp0  : st.core.memory.read64? parPtr = .ok q)
    (hp1  : st.core.memory.read64? (parPtr + UInt64.ofNat (8 * 1)) = .ok q2)
    (hp2  : st.core.memory.read64? (parPtr + UInt64.ofNat (8 * 2)) = .ok cJ)
    (hp3  : st.core.memory.read64? (parPtr + UInt64.ofNat (8 * 3)) = .ok cJq)
    (hp4  : st.core.memory.read64? (parPtr + UInt64.ofNat (8 * 4)) = .ok (UInt64.ofNat step2)) :
    let s1w := UInt64.ofNat step2 <<< (3 : UInt8).toUInt64
    let s2w := s1w + s1w
    let s3w := s2w + s1w
    ∃ stE, execFlatSeq r4Avx_entry_tail st = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat (rem0 / 8) == 0) ∧
      stE.core.memory = st.core.memory ∧
      stE.core.readReg .rcx = s1w ∧
      stE.core.readReg .r10 = s2w ∧
      stE.core.readReg .r11 = s3w ∧
      stE.core.readReg .rdx = UInt64.ofNat (rem0 / 8) ∧
      (∀ g, g ∉ [.rax, .rcx, .r10, .r11, .rdx] → stE.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm27) k = cJ) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm28) k = cJq) := by
  let vecCnt := rem0 / 8
  let s1w := UInt64.ofNat step2 <<< (3 : UInt8).toUInt64
  let s2w := s1w + s1w
  let s3w := s2w + s1w
  let c1 := st.core.setReg .rax mask32
  let s1 : Avx512State :=
    { st with
      core := c1
      rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg .rax, .imm 0xffffffffffffffff]).encode.length }
  let s2 : Avx512State :=
    { s1.setZmm .zmm24 (vec512Broadcast64Word mask32) with
      rip := s1.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm24 .rax)).encode.length }
  let s3 : Avx512State :=
    { s2.setZmm .zmm25 (vec512Broadcast64Word q) with
      rip := s2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpbroadcastqMem .zmm25 (Asm.mBase .rbp 0))).encode.length }
  let s4 : Avx512State :=
    { s3.setZmm .zmm26 (vec512Broadcast64Word q2) with
      rip := s3.rip + UInt64.ofNat (FlatInstr.avx512 (.vpbroadcastqMem .zmm26 (Asm.mBase .rbp 8))).encode.length }
  let s5 : Avx512State :=
    { s4.setZmm .zmm27 (vec512Broadcast64Word cJ) with
      rip := s4.rip + UInt64.ofNat (FlatInstr.avx512 (.vpbroadcastqMem .zmm27 (Asm.mBase .rbp 16))).encode.length }
  let s6 : Avx512State :=
    { s5.setZmm .zmm28 (vec512Broadcast64Word cJq) with
      rip := s5.rip + UInt64.ofNat (FlatInstr.avx512 (.vpbroadcastqMem .zmm28 (Asm.mBase .rbp 24))).encode.length }
  let c7 := c1.setReg .rcx (UInt64.ofNat step2)
  let c8 := c7.setReg .rcx s1w
  let c9 := c8.setReg .r10 s1w
  let c10 := c9.setReg .r10 s2w
  let c11 := c10.setReg .r11 s2w
  let c12 := c11.setReg .r11 s3w
  let c13 := c12.setReg .rdx (UInt64.ofNat rem0)
  let c14 := c13.setReg .rdx (UInt64.ofNat vecCnt)
  let s7 : Avx512State :=
    { s6 with
      core := c7
      rip := s6.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .RM } [.reg .rcx, .mem (Asm.mBase .rbp 32)]).encode.length }
  let s8 : Avx512State :=
    { s7 with
      core := c8
      rip := s7.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shl, w := .w64, form := .MI } [.reg .rcx, .imm (3 : UInt8).toUInt64]).encode.length
      flags := s7.flags.merge (desc { mn := .shl, w := .w64, form := .MI }).flagsOut (ByteEval.shiftFlags .shl .w64 (UInt64.ofNat step2) 3) }
  let s9 : Avx512State :=
    { s8 with
      core := c9
      rip := s8.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rcx]).encode.length }
  let s10 : Avx512State :=
    { s9 with
      core := c10
      rip := s9.rip + UInt64.ofNat (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg .r10, .reg .rcx]).encode.length
      flags := ByteEval.aluFlags .add .w64 s1w s1w }
  let s11 : Avx512State :=
    { s10 with
      core := c11
      rip := s10.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r11, .reg .r10]).encode.length }
  let s12 : Avx512State :=
    { s11 with
      core := c12
      rip := s11.rip + UInt64.ofNat (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg .r11, .reg .rcx]).encode.length
      flags := ByteEval.aluFlags .add .w64 s2w s1w }
  let s13 : Avx512State :=
    { s12 with
      core := c13
      rip := s12.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .rdx, .reg .r8]).encode.length }
  let s14 : Avx512State :=
    { s13 with
      core := c14
      rip := s13.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg .rdx, .imm (3 : UInt8).toUInt64]).encode.length
      flags := s13.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut (ByteEval.shiftFlags .shr .w64 (UInt64.ofNat rem0) 3) }
  let s15 : Avx512State :=
    { s14 with
      rip := s14.rip + UInt64.ofNat (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg .rdx, .reg .rdx]).encode.length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt) }
  have hrbp1 : c1.readReg .rbp = parPtr := by simp [c1, readReg_setReg, hrbp]
  have hseq : execFlatSeq r4Avx_entry_tail st = .ok s15 := by
    unfold r4Avx_entry_tail
    refine execFlatSeq_step (execFlat_movImm32_mask32 .rax st) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm24 .rax s1
      rw [show s1.core.readReg .rax = mask32 by change c1.readReg .rax = _; simp [c1, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (execFlat_vpbroadcastqMem .zmm25 (Asm.mBase .rbp 0) q s2
      (by change st.core.memory.read64? ((Asm.mBase .rbp 0).eval c1) = .ok q
          rw [mBase_eval_0, hrbp1]; exact hp0)) ?_
    refine execFlatSeq_step (execFlat_vpbroadcastqMem .zmm26 (Asm.mBase .rbp 8) q2 s3
      (by change st.core.memory.read64? ((Asm.mBase .rbp 8).eval c1) = .ok q2
          rw [mBase_eval_disp, hrbp1, show signExtend32 (8 : Int32).toUInt32 = UInt64.ofNat (8 * 1) from rfl]; exact hp1)) ?_
    refine execFlatSeq_step (execFlat_vpbroadcastqMem .zmm27 (Asm.mBase .rbp 16) cJ s4
      (by change st.core.memory.read64? ((Asm.mBase .rbp 16).eval c1) = .ok cJ
          rw [mBase_eval_disp, hrbp1, show signExtend32 (16 : Int32).toUInt32 = UInt64.ofNat (8 * 2) from rfl]; exact hp2)) ?_
    refine execFlatSeq_step (execFlat_vpbroadcastqMem .zmm28 (Asm.mBase .rbp 24) cJq s5
      (by change st.core.memory.read64? ((Asm.mBase .rbp 24).eval c1) = .ok cJq
          rw [mBase_eval_disp, hrbp1, show signExtend32 (24 : Int32).toUInt32 = UInt64.ofNat (8 * 3) from rfl]; exact hp3)) ?_
    refine execFlatSeq_step (execFlat_load64 .rcx (Asm.mBase .rbp 32) (UInt64.ofNat step2) s6
      (by change st.core.memory.read64? ((Asm.mBase .rbp 32).eval c1) = .ok (UInt64.ofNat step2)
          rw [mBase_eval_disp, hrbp1, show signExtend32 (32 : Int32).toUInt32 = UInt64.ofNat (8 * 4) from rfl]; exact hp4)) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_shlImm .rcx 3 (by decide) s7
      rw [show s7.core.readReg .rcx = UInt64.ofNat step2 by change c7.readReg .rcx = _; simp [c7, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_movRR .r10 .rcx s8
      rw [show s8.core.readReg .rcx = s1w by change c8.readReg .rcx = _; simp [c8, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_addRR .r10 .rcx s9
      rw [show s9.core.readReg .r10 = s1w by change c9.readReg .r10 = _; simp [c9, readReg_setReg],
          show s9.core.readReg .rcx = s1w by change c9.readReg .rcx = _; simp [c9, c8, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_movRR .r11 .r10 s10
      rw [show s10.core.readReg .r10 = s2w by change c10.readReg .r10 = _; simp [c10, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_addRR .r11 .rcx s11
      rw [show s11.core.readReg .r11 = s2w by change c11.readReg .r11 = _; simp [c11, readReg_setReg],
          show s11.core.readReg .rcx = s1w by change c11.readReg .rcx = _; simp [c11, c10, c9, c8, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_movRR .rdx .r8 s12
      rw [show s12.core.readReg .r8 = UInt64.ofNat rem0 by change c12.readReg .r8 = _; simp [c12, c11, c10, c9, c8, c7, c1, readReg_setReg, hr8]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_shrImm .rdx 3 (by decide) s13
      rw [show s13.core.readReg .rdx = UInt64.ofNat rem0 by change c13.readReg .rdx = _; simp [c13, readReg_setReg],
          u64_shr3_eq_div8 rem0 hremLt] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_testRR .rdx .rdx s14
      rw [show s14.core.readReg .rdx = UInt64.ofNat vecCnt by change c14.readReg .rdx = _; simp [c14, readReg_setReg]] at hx; exact hx)
      (execFlatSeq_nil _)
  have hcore15 : s15.core = c14 := rfl
  have hmem15 : s15.core.memory = st.core.memory := rfl
  have hzmms15 : s15.zmms = ((((st.zmms.set .zmm24 (vec512Broadcast64Word mask32)).set .zmm25 (vec512Broadcast64Word q)).set .zmm26 (vec512Broadcast64Word q2)).set .zmm27 (vec512Broadcast64Word cJ)).set .zmm28 (vec512Broadcast64Word cJq) := rfl
  have hzf : s15.flags.zero = some (UInt64.ofNat vecCnt == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt)).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  refine ⟨s15, hseq, hzf, hmem15,
    by rw [hcore15]; simp [c14, c13, c12, c11, c10, c9, c8, readReg_setReg]; rfl,
    by rw [hcore15]; simp [c14, c13, c12, c11, c10, readReg_setReg]; rfl,
    by rw [hcore15]; simp [c14, c13, c12, readReg_setReg]; rfl,
    by rw [hcore15]; simp [c14, readReg_setReg]; rfl,
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rw [hcore15]; simp [c14, c13, c12, c11, c10, c9, c8, c7, c1, readReg_setReg, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2],
    fun k => by rw [hzmms15, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]; exact lane64_broadcast64 mask32 k,
    fun k => by rw [hzmms15, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]; exact lane64_broadcast64 q k,
    fun k => by rw [hzmms15, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]; exact lane64_broadcast64 q2 k,
    fun k => by rw [hzmms15, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]; exact lane64_broadcast64 cJ k,
    fun k => by rw [hzmms15, ZmmRegisters.read_set_eq]; exact lane64_broadcast64 cJq k⟩

/-- Shared 4-pointer 64-byte load (`zmm0..zmm3` from `[rdi], [r12], [r13], [r14]`). -/
def r4Avx_load4 : List FlatInstr := [
  .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0)),
  .avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .r12 0)),
  .avx512 (.vmovdqu64Load .zmm2 (Asm.mBase .r13 0)),
  .avx512 (.vmovdqu64Load .zmm3 (Asm.mBase .r14 0))
]

private theorem exec_r4Avx_load4 {PB : Nat → Prop}
    (bPtr : Word) (buf : Array UInt64) (m j : Nat) (hj : j + 3 * m + 8 ≤ buf.size)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (st : Avx512State) (hmB : MemArrayS st.core.memory bPtr buf PB)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m))) :
    ∃ st', execFlatSeq r4Avx_load4 st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = buf[j + k.val]'(by omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = buf[j + m + k.val]'(by omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = buf[j + m + m + k.val]'(by omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = buf[j + m + m + m + k.val]'(by omega)) ∧
      (∀ z, z ∉ [.zmm0, .zmm1, .zmm2, .zmm3] → st'.readZmm z = st.readZmm z) := by
  let v0 := ofLanes64_512 fun k : Fin 8 => buf[j + k.val]'(by omega)
  let v1 := ofLanes64_512 fun k : Fin 8 => buf[j + m + k.val]'(by omega)
  let v2 := ofLanes64_512 fun k : Fin 8 => buf[j + m + m + k.val]'(by omega)
  let v3 := ofLanes64_512 fun k : Fin 8 => buf[j + m + m + m + k.val]'(by omega)
  let st1 : Avx512State :=
    { st.setZmm .zmm0 v0 with
      rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))).encode.length }
  let st2 : Avx512State :=
    { st1.setZmm .zmm1 v1 with
      rip := st1.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .r12 0))).encode.length }
  let st3 : Avx512State :=
    { st2.setZmm .zmm2 v2 with
      rip := st2.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm2 (Asm.mBase .r13 0))).encode.length }
  let st4 : Avx512State :=
    { st3.setZmm .zmm3 v3 with
      rip := st3.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm3 (Asm.mBase .r14 0))).encode.length }
  have hlds : execFlatSeq r4Avx_load4 st = .ok st4 := by
    unfold r4Avx_load4
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm0 (Asm.mBase .rdi 0) v0 st
      (by rw [mBase_eval_0, hrdi]; exact read512?_of_memArrayS hmB (by omega) (fun k hk => (hPB k hk).1))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm1 (Asm.mBase .r12 0) v1 st1
      (by change read512? st.core.memory ((Asm.mBase .r12 0).eval st.core) = .ok v1
          rw [mBase_eval_0, hr12]; exact read512?_of_memArrayS hmB (by omega) (fun k hk => (hPB k hk).2.1))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm2 (Asm.mBase .r13 0) v2 st2
      (by change read512? st.core.memory ((Asm.mBase .r13 0).eval st.core) = .ok v2
          rw [mBase_eval_0, hr13]; exact read512?_of_memArrayS hmB (by omega) (fun k hk => (hPB k hk).2.2.1))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm3 (Asm.mBase .r14 0) v3 st3
      (by change read512? st.core.memory ((Asm.mBase .r14 0).eval st.core) = .ok v3
          rw [mBase_eval_0, hr14]; exact read512?_of_memArrayS hmB (by omega) (fun k hk => (hPB k hk).2.2.2))) (execFlatSeq_nil _)
  have hzmms4 : st4.zmms = (((st.zmms.set .zmm0 v0).set .zmm1 v1).set .zmm2 v2).set .zmm3 v3 := rfl
  refine ⟨st4, hlds, rfl, rfl, rfl,
    fun k => by
      change lane64_512 (st4.zmms.read .zmm0) k = _
      rw [hzmms4, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide),
          ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq, lane64_512_ofLanes64_512],
    fun k => by
      change lane64_512 (st4.zmms.read .zmm1) k = _
      rw [hzmms4, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide),
          ZmmRegisters.read_set_eq, lane64_512_ofLanes64_512],
    fun k => by
      change lane64_512 (st4.zmms.read .zmm2) k = _
      rw [hzmms4, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq, lane64_512_ofLanes64_512],
    fun k => by
      change lane64_512 (st4.zmms.read .zmm3) k = _
      rw [hzmms4, ZmmRegisters.read_set_eq, lane64_512_ofLanes64_512],
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      change st4.zmms.read z = st.zmms.read z
      rw [hzmms4, ZmmRegisters.read_set_ne _ hz.2.2.2, ZmmRegisters.read_set_ne _ hz.2.2.1,
          ZmmRegisters.read_set_ne _ hz.2.1, ZmmRegisters.read_set_ne _ hz.1]⟩

/-- Shared 9-instruction 4-pointer 64-byte store + 4×`lea +64` + `dec rdx` epilogue for both
`dif_r4_avx512` and `dit_r4_avx512`. -/
def r4Avx_store4_step : List FlatInstr := [
  .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
  .avx512 (.vmovdqu64Store (Asm.mBase .r12 0) .zmm1),
  .avx512 (.vmovdqu64Store (Asm.mBase .r13 0) .zmm2),
  .avx512 (.vmovdqu64Store (Asm.mBase .r14 0) .zmm3),
  .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
  .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r12, .mem (Asm.mBase .r12 64)],
  .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r13, .mem (Asm.mBase .r13 64)],
  .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r14, .mem (Asm.mBase .r14 64)],
  .scalar (Op.decM .w64) [.reg .rdx]
]

private theorem exec_r4Avx_store4_step {PB : Nat → Prop}
    (bPtr : Word) (buf : Array UInt64) (m j cnt : Nat)
    (hj : j + 3 * m + 8 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (st : Avx512State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)))
    (hrdx : st.core.readReg .rdx = UInt64.ofNat cnt) :
    let v0 := st.readZmm .zmm0; let v1 := st.readZmm .zmm1
    let v2 := st.readZmm .zmm2; let v3 := st.readZmm .zmm3
    let buf' := setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3
    ∃ st', execFlatSeq r4Avx_store4_step st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      MemArrayS st'.core.memory bPtr buf' PB ∧
      MemWritableP st'.core.memory bPtr buf.size PB ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 8)) ∧
      st'.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + 8 + m)) ∧
      st'.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m)) ∧
      st'.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m + m)) ∧
      st'.core.readReg .rdx = UInt64.ofNat (cnt - 1) ∧
      (∀ g, g ∉ [.rdi, .r12, .r13, .r14, .rdx] → st'.core.readReg g = st.core.readReg g) ∧
      st'.zmms = st.zmms ∧
      (∀ base arr (P' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr P' → MemArrayS st'.core.memory base arr P') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hmB.noWrap
  let v0 := st.readZmm .zmm0; let v1 := st.readZmm .zmm1
  let v2 := st.readZmm .zmm2; let v3 := st.readZmm .zmm3
  obtain ⟨s1, hs1, hreg1, hz1, _, hm1, hw1, hmpS1, hmp1, hoth1⟩ :=
    exec_store512_step_S .rdi 0 .zmm0 bPtr buf j (by omega) (fun k hk => (hPB k hk).1) st hmB hwB (by rw [mBase_eval_0, hrdi])
  have hreg1' : ∀ g, s1.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg1]
  have hsz1 : (setArray8 buf j v0).size = buf.size := size_setArray8 ..
  obtain ⟨s2, hs2, hreg2, hz2, _, hm2, hw2, hmpS2, hmp2, hoth2⟩ :=
    exec_store512_step_S .r12 0 .zmm1 bPtr (setArray8 buf j v0) (j + m) (by rw [hsz1]; omega) (fun k hk => (hPB k hk).2.1) s1
      hm1 (by rw [hsz1]; exact hw1) (by rw [mBase_eval_0, hreg1' .r12, hr12])
  rw [hsz1] at hw2
  have hreg2' : ∀ g, s2.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg2, hreg1]
  have hv1Eq : s1.readZmm .zmm1 = v1 := by unfold Avx512State.readZmm; rw [hz1]; rfl
  rw [hv1Eq] at hm2
  have hsz2 : (setArray8 (setArray8 buf j v0) (j + m) v1).size = buf.size := by simp [size_setArray8]
  obtain ⟨s3, hs3, hreg3, hz3, _, hm3, hw3, hmpS3, hmp3, hoth3⟩ :=
    exec_store512_step_S .r13 0 .zmm2 bPtr (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) (by rw [hsz2]; omega)
      (fun k hk => (hPB k hk).2.2.1) s2 hm2 (by rw [hsz2]; exact hw2) (by rw [mBase_eval_0, hreg2' .r13, hr13])
  rw [hsz2] at hw3
  have hreg3' : ∀ g, s3.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg3, hreg2, hreg1]
  have hv2Eq : s2.readZmm .zmm2 = v2 := by unfold Avx512State.readZmm; rw [hz2, hz1]; rfl
  rw [hv2Eq] at hm3
  have hsz3 : (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2).size = buf.size := by simp [size_setArray8]
  obtain ⟨s4, hs4, hreg4, hz4, _, hm4, hw4, hmpS4, hmp4, hoth4⟩ :=
    exec_store512_step_S .r14 0 .zmm3 bPtr (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m)
      (by rw [hsz3]; omega) (fun k hk => (hPB k hk).2.2.2) s3 hm3 (by rw [hsz3]; exact hw3) (by rw [mBase_eval_0, hreg3' .r14, hr14])
  rw [hsz3] at hw4
  have hreg4' : ∀ g, s4.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg4, hreg3, hreg2, hreg1]
  have hv3Eq : s3.readZmm .zmm3 = v3 := by unfold Avx512State.readZmm; rw [hz3, hz2, hz1]; rfl
  rw [hv3Eq] at hm4
  let c5 := s4.core.setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 8)))
  let c6 := c5.setReg .r12 (bPtr + UInt64.ofNat (8 * (j + 8 + m)))
  let c7 := c6.setReg .r13 (bPtr + UInt64.ofNat (8 * (j + 8 + m + m)))
  let c8 := c7.setReg .r14 (bPtr + UInt64.ofNat (8 * (j + 8 + m + m + m)))
  let c9 := c8.setReg .rdx (UInt64.ofNat (cnt - 1))
  let s5 : Avx512State := { s4 with core := c5, rip := s4.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)]).encode.length }
  let s6 : Avx512State := { s5 with core := c6, rip := s5.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .r12, .mem (Asm.mBase .r12 64)]).encode.length }
  let s7 : Avx512State := { s6 with core := c7, rip := s6.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .r13, .mem (Asm.mBase .r13 64)]).encode.length }
  let s8 : Avx512State := { s7 with core := c8, rip := s7.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .r14, .mem (Asm.mBase .r14 64)]).encode.length }
  let s9 : Avx512State :=
    { s8 with
      core := c9
      rip := s8.rip + UInt64.ofNat (FlatInstr.scalar (Op.decM .w64) [.reg .rdx]).encode.length
      flags := {
        carry := s8.flags.carry
        zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
        sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
        overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } }
  have htail : execFlatSeq [
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r12, .mem (Asm.mBase .r12 64)],
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r13, .mem (Asm.mBase .r13 64)],
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .r14, .mem (Asm.mBase .r14 64)],
      .scalar (Op.decM .w64) [.reg .rdx]] s4 = .ok s9 := by
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .rdi (Asm.mBase .rdi 64) s4
      rw [mBase_eval_disp, hreg4' .rdi, hrdi,
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 bPtr j 8 (by omega)] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .r12 (Asm.mBase .r12 64) s5
      rw [mBase_eval_disp, show s5.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) by
            change c5.readReg .r12 = _; simp [c5, readReg_setReg, hreg4' .r12, hr12],
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 bPtr (j + m) 8 (by omega), show j + m + 8 = j + 8 + m by omega] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .r13 (Asm.mBase .r13 64) s6
      rw [mBase_eval_disp, show s6.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) by
            change c6.readReg .r13 = _; simp [c6, c5, readReg_setReg, hreg4' .r13, hr13],
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 bPtr (j + m + m) 8 (by omega), show j + m + m + 8 = j + 8 + m + m by omega] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .r14 (Asm.mBase .r14 64) s7
      rw [mBase_eval_disp, show s7.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) by
            change c7.readReg .r14 = _; simp [c7, c6, c5, readReg_setReg, hreg4' .r14, hr14],
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 bPtr (j + m + m + m) 8 (by omega), show j + m + m + m + 8 = j + 8 + m + m + m by omega] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_dec64 .rdx s8
      rw [show s8.core.readReg .rdx = UInt64.ofNat cnt by
            change c8.readReg .rdx = _; simp [c8, c7, c6, c5, readReg_setReg, hreg4' .rdx, hrdx],
          u64_ofNat_sub_1 hcnt] at hx; exact hx) (execFlatSeq_nil _)
  have hall : execFlatSeq r4Avx_store4_step st = .ok s9 := by
    unfold r4Avx_store4_step
    exact execFlatSeq_append _ _ hs1 (execFlatSeq_append _ _ hs2 (execFlatSeq_append _ _ hs3 (execFlatSeq_append _ _ hs4 htail)))
  have hmem9 : s9.core.memory = s4.core.memory := rfl
  have hzmms9 : s9.zmms = st.zmms := by change s4.zmms = st.zmms; rw [hz4, hz3, hz2, hz1]
  refine ⟨s9, hall,
    by rw [show s9.flags.zero = (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero from rfl,
           aluFlags_sub_w64_zero, u64_ofNat_sub_1 hcnt],
    by rw [hmem9]; exact hm4, by rw [hmem9]; exact hw4,
    by change c9.readReg .rdi = _; simp [c9, c8, c7, c6, c5, readReg_setReg],
    by change c9.readReg .r12 = _; simp [c9, c8, c7, c6, readReg_setReg],
    by change c9.readReg .r13 = _; simp [c9, c8, c7, readReg_setReg],
    by change c9.readReg .r14 = _; simp [c9, c8, readReg_setReg],
    by change c9.readReg .rdx = _; simp [c9, readReg_setReg],
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      change c9.readReg g = _; simp [c9, c8, c7, c6, c5, readReg_setReg, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2, hreg4' g],
    hzmms9,
    fun base arr P' hd hmA => by
      rw [hmem9]
      exact hmpS4 base arr P' (by rw [hsz3]; exact hd)
        (hmpS3 base arr P' (by rw [hsz2]; exact hd)
          (hmpS2 base arr P' (by rw [hsz1]; exact hd) (hmpS1 base arr P' hd hmA))),
    fun base arr hd hmA => by
      rw [hmem9]
      exact hmp4 base arr (by rw [hsz3]; exact hd)
        (hmp3 base arr (by rw [hsz2]; exact hd)
          (hmp2 base arr (by rw [hsz1]; exact hd) (hmp1 base arr hd hmA))),
    fun addr v hd hnoA hr => by
      rw [hmem9]
      exact hoth4 addr v (by rw [hsz3]; exact hd) hnoA
        (hoth3 addr v (by rw [hsz2]; exact hd) hnoA
          (hoth2 addr v (by rw [hsz1]; exact hd) hnoA (hoth1 addr v hd hnoA hr)))⟩

/-! ## 2. Pure 8-Lane Unfolding Lemmas for `difFwdR4Inner` & `ditInvR4Inner` -/

def difR4Cell (q q2 J Jq : UInt64) (buf pows : Array UInt64) (m j idx : Nat)
    (hb : j + 3 * m < buf.size) (hp : 3 * idx + 1 < pows.size) (c : Nat) : UInt64 :=
  let x0 := buf[j]'(by omega)
  let x1 := buf[j + m]'(by omega)
  let x2 := buf[j + m + m]'(by omega)
  let x3 := buf[j + m + m + m]'(by omega)
  let a0 := add2Q q2 x0 x2
  let d0 := sub2Q q2 x0 x2
  let a1 := add2Q q2 x1 x3
  let d1 := mulShoup q J Jq (x1 + q2 - x3)
  let idx2 := idx + idx
  let idx3 := idx2 + idx
  match c with
  | 0 => add2Q q2 a0 a1
  | 1 => mulShoup q (pows[idx2]'(by omega)) (pows[idx2 + 1]'(by omega)) (a0 + q2 - a1)
  | 2 => mulShoup q (pows[idx]'(by omega)) (pows[idx + 1]'(by omega)) (d0 + d1)
  | _ => mulShoup q (pows[idx3]'(by omega)) (pows[idx3 + 1]'(by omega)) (d0 + q2 - d1)

theorem difR4Cell_congr {q q2 J Jq : UInt64} {a b pows : Array UInt64} {m j1 j2 idx1 idx2 c1 c2 : Nat}
    {ha : j1 + 3 * m < a.size} {hb : j2 + 3 * m < b.size}
    {hp1 : 3 * idx1 + 1 < pows.size} {hp2 : 3 * idx2 + 1 < pows.size}
    (hidx : idx1 = idx2) (hc : c1 = c2)
    (h0 : a[j1]'(by omega) = b[j2]'(by omega))
    (h1 : a[j1 + m]'(by omega) = b[j2 + m]'(by omega))
    (h2 : a[j1 + m + m]'(by omega) = b[j2 + m + m]'(by omega))
    (h3 : a[j1 + m + m + m]'(by omega) = b[j2 + m + m + m]'(by omega)) :
    difR4Cell q q2 J Jq a pows m j1 idx1 ha hp1 c1 =
      difR4Cell q q2 J Jq b pows m j2 idx2 hb hp2 c2 := by
  unfold difR4Cell; subst hidx; subst hc; rw [h0, h1, h2, h3]

private theorem difFwdR4Inner_step1_set (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx step2 rem : Nat) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + (rem + 1) ≤ buf.size)
    (hp : 3 * (idx + (rem + 1) * step2) ≤ pows.size) :
    have hmul : (rem + 1) * step2 = rem * step2 + step2 := Nat.succ_mul rem step2
    difFwdR4Inner q q2 J Jq buf pows m j0 idx step2 (rem + 1) hs2 hb hp =
      difFwdR4Inner q q2 J Jq
        ((((buf.set j0 (difR4Cell q q2 J Jq buf pows m j0 idx (by omega) (by omega) 0) (by omega))
          |>.set (j0 + m) (difR4Cell q q2 J Jq buf pows m j0 idx (by omega) (by omega) 1) (by simp; omega))
          |>.set (j0 + m + m) (difR4Cell q q2 J Jq buf pows m j0 idx (by omega) (by omega) 2) (by simp; omega))
          |>.set (j0 + m + m + m) (difR4Cell q q2 J Jq buf pows m j0 idx (by omega) (by omega) 3) (by simp; omega))
        pows m (j0 + 1) (idx + step2) step2 rem hs2 (by simp; omega) (by omega) := rfl

private theorem difFwdR4Inner_prefix_eq (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j0 idx0 step2 rem : Nat) (hs2 : 2 ≤ step2) (hrm : rem ≤ m)
    (hb : j0 + 3 * m + rem ≤ buf.size) (hp : 3 * (idx0 + rem * step2) ≤ pows.size) :
    ∀ p (hpB : p < buf.size),
      (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem hs2 hb hp)[p]'(by rw [difFwdR4Inner_size]; exact hpB) =
        if h0 : j0 ≤ p ∧ p < j0 + rem then
          difR4Cell q q2 J Jq buf pows m p (idx0 + (p - j0) * step2) (by omega)
            (by have := Nat.mul_le_mul_right step2 (show p - j0 + 1 ≤ rem by omega); rw [Nat.succ_mul] at this; omega) 0
        else if h1 : j0 + m ≤ p ∧ p < j0 + m + rem then
          difR4Cell q q2 J Jq buf pows m (p - m) (idx0 + (p - (j0 + m)) * step2) (by omega)
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + m) + 1 ≤ rem by omega); rw [Nat.succ_mul] at this; omega) 1
        else if h2 : j0 + 2 * m ≤ p ∧ p < j0 + 2 * m + rem then
          difR4Cell q q2 J Jq buf pows m (p - 2 * m) (idx0 + (p - (j0 + 2 * m)) * step2) (by omega)
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + 2 * m) + 1 ≤ rem by omega); rw [Nat.succ_mul] at this; omega) 2
        else if h3 : j0 + 3 * m ≤ p ∧ p < j0 + 3 * m + rem then
          difR4Cell q q2 J Jq buf pows m (p - 3 * m) (idx0 + (p - (j0 + 3 * m)) * step2) (by omega)
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + 3 * m) + 1 ≤ rem by omega); rw [Nat.succ_mul] at this; omega) 3
        else buf[p]'hpB := by
  induction rem generalizing buf j0 idx0 with
  | zero =>
      intro p hpB
      simp only [difFwdR4Inner]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hpB
      have hmul : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2
      let b4 := (((buf.set j0 (difR4Cell q q2 J Jq buf pows m j0 idx0 (by omega) (by omega) 0) (by omega))
        |>.set (j0 + m) (difR4Cell q q2 J Jq buf pows m j0 idx0 (by omega) (by omega) 1) (by simp; omega))
        |>.set (j0 + m + m) (difR4Cell q q2 J Jq buf pows m j0 idx0 (by omega) (by omega) 2) (by simp; omega))
        |>.set (j0 + m + m + m) (difR4Cell q q2 J Jq buf pows m j0 idx0 (by omega) (by omega) 3) (by simp; omega)
      have hsz4 : b4.size = buf.size := by simp [b4]
      have hb4_ne : ∀ idx (hidx : idx < buf.size),
          idx ≠ j0 → idx ≠ j0 + m → idx ≠ j0 + m + m → idx ≠ j0 + m + m + m →
          b4[idx]'(by rw [hsz4]; exact hidx) = buf[idx]'hidx := by
        intro idx hidx h0 h1 h2 h3
        simp only [b4]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) h3.symm,
            Array.getElem_set_ne (by simp; omega) (by simp; omega) h2.symm,
            Array.getElem_set_ne (by simp; omega) (by simp; omega) h1.symm,
            Array.getElem_set_ne (by omega) hidx h0.symm]
      rw [array_get_eq (difFwdR4Inner_step1_set q q2 J Jq buf pows m j0 idx0 step2 rem' hs2 hb hp)
            (hb := by rw [difFwdR4Inner_size]; exact hsz4.symm ▸ hpB)]
      rw [ih b4 (j0 + 1) (idx0 + step2) (by omega) (by rw [hsz4]; omega) (by omega) p (by rw [hsz4]; exact hpB)]
      by_cases s0 : j0 + 1 ≤ p ∧ p < j0 + 1 + rem'
      · rw [dite_eq_left s0, dite_eq_left (by omega)]
        have hi : idx0 + step2 + (p - (j0 + 1)) * step2 = idx0 + (p - j0) * step2 := by
          have : p - j0 = (p - (j0 + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        apply difR4Cell_congr hi rfl <;> exact hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [dite_eq_right s0]
        by_cases s1 : j0 + 1 + m ≤ p ∧ p < j0 + 1 + m + rem'
        · rw [dite_eq_left s1, dite_eq_right (by omega), dite_eq_left (by omega)]
          have hi : idx0 + step2 + (p - (j0 + 1 + m)) * step2 = idx0 + (p - (j0 + m)) * step2 := by
            have : p - (j0 + m) = (p - (j0 + 1 + m)) + 1 := by omega
            rw [this, Nat.succ_mul]; omega
          apply difR4Cell_congr hi rfl <;> exact hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [dite_eq_right s1]
          by_cases s2 : j0 + 1 + 2 * m ≤ p ∧ p < j0 + 1 + 2 * m + rem'
          · rw [dite_eq_left s2, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            have hi : idx0 + step2 + (p - (j0 + 1 + 2 * m)) * step2 = idx0 + (p - (j0 + 2 * m)) * step2 := by
              have : p - (j0 + 2 * m) = (p - (j0 + 1 + 2 * m)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]; omega
            apply difR4Cell_congr hi rfl <;> exact (hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (array_get_congr (by omega))
          · rw [dite_eq_right s2]
            by_cases s3 : j0 + 1 + 3 * m ≤ p ∧ p < j0 + 1 + 3 * m + rem'
            · rw [dite_eq_left s3, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              have hi : idx0 + step2 + (p - (j0 + 1 + 3 * m)) * step2 = idx0 + (p - (j0 + 3 * m)) * step2 := by
                have : p - (j0 + 3 * m) = (p - (j0 + 1 + 3 * m)) + 1 := by omega
                rw [this, Nat.add_mul, Nat.one_mul]; omega
              apply difR4Cell_congr hi rfl <;> exact (hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (array_get_congr (by omega))
            · rw [dite_eq_right s3]
              by_cases c0 : p = j0
              · subst c0; rw [dite_eq_left (by omega)]
                simp only [b4]
                rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_self]
                exact difR4Cell_congr (by simp) rfl rfl rfl rfl rfl
              · by_cases c1 : p = j0 + m
                · subst c1; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                  simp only [b4]
                  rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                      Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                      Array.getElem_set_self]
                  exact difR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                    (array_get_congr (by omega)) (array_get_congr (by omega))
                · by_cases c2 : p = j0 + 2 * m
                  · subst c2; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                    simp only [b4]
                    rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                        array_get_congr (hj := by simp; omega) (show j0 + 2 * m = j0 + m + m by omega), Array.getElem_set_self]
                    exact difR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                      (array_get_congr (by omega)) (array_get_congr (by omega))
                  · by_cases c3 : p = j0 + 3 * m
                    · subst c3; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                      simp only [b4]
                      rw [array_get_congr (hj := by simp; omega) (show j0 + 3 * m = j0 + m + m + m by omega), Array.getElem_set_self]
                      exact difR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                        (array_get_congr (by omega)) (array_get_congr (by omega))
                    · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                      exact hb4_ne p hpB c0 c1 (by omega) (by omega)

theorem difFwdR4Inner_step8 (q q2 J Jq : UInt64) (buf pows : Array UInt64)
    (m j idx step2 rem : Nat) (v0 v1 v2 v3 : Vec512)
    (hs2 : 2 ≤ step2) (hrm : rem + 8 ≤ m)
    (hb : j + 3 * m + (rem + 8) ≤ buf.size)
    (hp : 3 * (idx + (rem + 8) * step2) ≤ pows.size)
    (hv0 : ∀ k : Fin 8, lane64_512 v0 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
      (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ rem + 8 by omega); rw [Nat.succ_mul] at this; omega) 0)
    (hv1 : ∀ k : Fin 8, lane64_512 v1 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
      (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ rem + 8 by omega); rw [Nat.succ_mul] at this; omega) 1)
    (hv2 : ∀ k : Fin 8, lane64_512 v2 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
      (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ rem + 8 by omega); rw [Nat.succ_mul] at this; omega) 2)
    (hv3 : ∀ k : Fin 8, lane64_512 v3 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
      (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ rem + 8 by omega); rw [Nat.succ_mul] at this; omega) 3) :
    let buf' := setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3
    have hmul : (rem + 8) * step2 = rem * step2 + 8 * step2 := Nat.add_mul rem 8 step2
    difFwdR4Inner q q2 J Jq buf pows m j idx step2 (rem + 8) hs2 hb hp =
      difFwdR4Inner q q2 J Jq buf' pows m (j + 8) (idx + 8 * step2) step2 rem hs2
        (by simp [buf', size_setArray8]; omega) (by omega) := by
  intro buf' hmul
  have hsz' : buf'.size = buf.size := by simp [buf', size_setArray8]
  have hout : ∀ p (hlt : p < buf.size),
      (p < j ∨ j + 8 ≤ p) → (p < j + m ∨ j + m + 8 ≤ p) →
      (p < j + 2 * m ∨ j + 2 * m + 8 ≤ p) → (p < j + 3 * m ∨ j + 3 * m + 8 ≤ p) →
      buf'[p]'(by rw [hsz']; exact hlt) = buf[p]'hlt := by
    intro p hlt o0 o1 o2 o3
    simp only [buf']
    rw [getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out hlt o0]
  apply setArray8_eq_of_ext (by rw [difFwdR4Inner_size, difFwdR4Inner_size, hsz'])
  intro p hpB
  rw [difFwdR4Inner_size] at hpB
  rw [difFwdR4Inner_prefix_eq q q2 J Jq buf pows m j idx step2 (rem + 8) hs2 hrm hb hp p hpB,
      difFwdR4Inner_prefix_eq q q2 J Jq buf' pows m (j + 8) (idx + 8 * step2) step2 rem hs2 (by omega)
        (by rw [hsz']; omega) (by omega) p (by rw [hsz']; exact hpB)]
  by_cases s0 : j + 8 ≤ p ∧ p < j + 8 + rem
  · rw [dite_eq_left (by omega), dite_eq_left s0]
    have hi : idx + (p - j) * step2 = idx + 8 * step2 + (p - (j + 8)) * step2 := by
      have : p - j = 8 + (p - (j + 8)) := by omega
      rw [this, Nat.add_mul]; omega
    apply difR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · rw [dite_eq_right s0]
    by_cases s1 : j + 8 + m ≤ p ∧ p < j + 8 + m + rem
    · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s1]
      have hi : idx + (p - (j + m)) * step2 = idx + 8 * step2 + (p - (j + 8 + m)) * step2 := by
        have : p - (j + m) = 8 + (p - (j + 8 + m)) := by omega
        rw [this, Nat.add_mul]; omega
      apply difR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    · rw [dite_eq_right s1]
      by_cases s2 : j + 8 + 2 * m ≤ p ∧ p < j + 8 + 2 * m + rem
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s2]
        have hi : idx + (p - (j + 2 * m)) * step2 = idx + 8 * step2 + (p - (j + 8 + 2 * m)) * step2 := by
          have : p - (j + 2 * m) = 8 + (p - (j + 8 + 2 * m)) := by omega
          rw [this, Nat.add_mul]; omega
        apply difR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      · rw [dite_eq_right s2]
        by_cases s3 : j + 8 + 3 * m ≤ p ∧ p < j + 8 + 3 * m + rem
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s3]
          have hi : idx + (p - (j + 3 * m)) * step2 = idx + 8 * step2 + (p - (j + 8 + 3 * m)) * step2 := by
            have : p - (j + 3 * m) = 8 + (p - (j + 8 + 3 * m)) := by omega
            rw [this, Nat.add_mul]; omega
          apply difR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
        · rw [dite_eq_right s3]
          by_cases c0 : j ≤ p ∧ p < j + 8
          · rw [dite_eq_left (by omega)]
            simp only [buf']
            rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_at (by omega) c0.1 c0.2 v0, hv0 ⟨p - j, by omega⟩]
            dsimp only
            apply difR4Cell_congr rfl rfl <;> exact array_get_congr (by omega)
          · by_cases c1 : j + m ≤ p ∧ p < j + m + 8
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              simp only [buf']
              rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                  getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                  getElem_setArray8_at (by rw [size_setArray8]; omega) c1.1 c1.2 v1, hv1 ⟨p - (j + m), by omega⟩]
              dsimp only
              apply difR4Cell_congr rfl rfl <;> exact array_get_congr (by omega)
            · by_cases c2 : j + 2 * m ≤ p ∧ p < j + 2 * m + 8
              · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                simp only [buf']
                rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                    getElem_setArray8_at (by simp [size_setArray8]; omega) (by omega) (by omega) v2,
                    hv2 ⟨p - (j + m + m), by omega⟩]
                dsimp only
                apply difR4Cell_congr (by congr 1; congr 1; omega) rfl <;> exact array_get_congr (by omega)
              · by_cases c3 : j + 3 * m ≤ p ∧ p < j + 3 * m + 8
                · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                  simp only [buf']
                  rw [getElem_setArray8_at (by simp [size_setArray8]; omega) (by omega) (by omega) v3,
                      hv3 ⟨p - (j + m + m + m), by omega⟩]
                  dsimp only
                  apply difR4Cell_congr (by congr 1; congr 1; omega) rfl <;> exact array_get_congr (by omega)
                · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                  exact (hout p hpB (by omega) (by omega) (by omega) (by omega)).symm

def ditR4Cell (q q2 iJ iJq : UInt64) (buf pows : Array UInt64) (twoN m j idx : Nat)
    (hb : j + 3 * m < buf.size) (hpHi : twoN ≤ pows.size) (hpLo : 3 * idx ≤ twoN) (hidx : 2 ≤ idx)
    (c : Nat) : UInt64 :=
  let y0 := buf[j]'(by omega)
  let y1 := buf[j + m]'(by omega)
  let y2 := buf[j + m + m]'(by omega)
  let y3 := buf[j + m + m + m]'(by omega)
  let p1 := twoN - idx
  let p2 := twoN - (idx + idx)
  let p3 := twoN - (idx + idx + idx)
  let t1 := mulShoup q (pows[p2]'(by omega)) (pows[p2 + 1]'(by omega)) y1
  let t2 := mulShoup q (pows[p1]'(by omega)) (pows[p1 + 1]'(by omega)) y2
  let t3 := mulShoup q (pows[p3]'(by omega)) (pows[p3 + 1]'(by omega)) y3
  let a0 := add2Q q2 y0 t1
  let a1 := sub2Q q2 y0 t1
  let b0 := add2Q q2 t2 t3
  let b1 := mulShoup q iJ iJq (t2 + q2 - t3)
  match c with
  | 0 => add2Q q2 a0 b0
  | 1 => add2Q q2 a1 b1
  | 2 => sub2Q q2 a0 b0
  | _ => sub2Q q2 a1 b1

theorem ditR4Cell_congr {q q2 iJ iJq : UInt64} {a b pows : Array UInt64} {twoN m j1 j2 idx1 idx2 c1 c2 : Nat}
    {ha : j1 + 3 * m < a.size} {hb : j2 + 3 * m < b.size}
    {hpHi : twoN ≤ pows.size} {hpLo1 : 3 * idx1 ≤ twoN} {hpLo2 : 3 * idx2 ≤ twoN}
    {hidx1 : 2 ≤ idx1} {hidx2 : 2 ≤ idx2}
    (hidx : idx1 = idx2) (hc : c1 = c2)
    (h0 : a[j1]'(by omega) = b[j2]'(by omega))
    (h1 : a[j1 + m]'(by omega) = b[j2 + m]'(by omega))
    (h2 : a[j1 + m + m]'(by omega) = b[j2 + m + m]'(by omega))
    (h3 : a[j1 + m + m + m]'(by omega) = b[j2 + m + m + m]'(by omega)) :
    ditR4Cell q q2 iJ iJq a pows twoN m j1 idx1 ha hpHi hpLo1 hidx1 c1 =
      ditR4Cell q q2 iJ iJq b pows twoN m j2 idx2 hb hpHi hpLo2 hidx2 c2 := by
  unfold ditR4Cell; subst hidx; subst hc; rw [h0, h1, h2, h3]

private theorem ditInvR4Inner_step1_set (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx step2 rem : Nat)
    (hb : j0 + 3 * m + (rem + 1) ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + (rem + 1) * step2) ≤ twoN) (hidx : 2 ≤ idx) :
    have hmul : (rem + 1) * step2 = rem * step2 + step2 := Nat.succ_mul rem step2
    ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx step2 (rem + 1) hb hpHi hpLo hidx =
      ditInvR4Inner q q2 iJ iJq
        ((((buf.set j0 (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx (by omega) hpHi (by omega) hidx 0) (by omega))
          |>.set (j0 + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx (by omega) hpHi (by omega) hidx 1) (by simp; omega))
          |>.set (j0 + m + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx (by omega) hpHi (by omega) hidx 2) (by simp; omega))
          |>.set (j0 + m + m + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx (by omega) hpHi (by omega) hidx 3) (by simp; omega))
        pows twoN m (j0 + 1) (idx + step2) step2 rem (by simp; omega) hpHi (by omega) (by omega) := rfl

private theorem ditInvR4Inner_prefix_eq (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j0 idx0 step2 rem : Nat) (hrm : rem ≤ m)
    (hb : j0 + 3 * m + rem ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem * step2) ≤ twoN) (hidx : 2 ≤ idx0) :
    ∀ p (hpB : p < buf.size),
      (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem hb hpHi hpLo hidx)[p]'(by rw [ditInvR4Inner_size]; exact hpB) =
        if h0 : j0 ≤ p ∧ p < j0 + rem then
          ditR4Cell q q2 iJ iJq buf pows twoN m p (idx0 + (p - j0) * step2) (by omega) hpHi
            (by have := Nat.mul_le_mul_right step2 (show p - j0 ≤ rem by omega); omega) (by omega) 0
        else if h1 : j0 + m ≤ p ∧ p < j0 + m + rem then
          ditR4Cell q q2 iJ iJq buf pows twoN m (p - m) (idx0 + (p - (j0 + m)) * step2) (by omega) hpHi
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + m) ≤ rem by omega); omega) (by omega) 1
        else if h2 : j0 + 2 * m ≤ p ∧ p < j0 + 2 * m + rem then
          ditR4Cell q q2 iJ iJq buf pows twoN m (p - 2 * m) (idx0 + (p - (j0 + 2 * m)) * step2) (by omega) hpHi
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + 2 * m) ≤ rem by omega); omega) (by omega) 2
        else if h3 : j0 + 3 * m ≤ p ∧ p < j0 + 3 * m + rem then
          ditR4Cell q q2 iJ iJq buf pows twoN m (p - 3 * m) (idx0 + (p - (j0 + 3 * m)) * step2) (by omega) hpHi
            (by have := Nat.mul_le_mul_right step2 (show p - (j0 + 3 * m) ≤ rem by omega); omega) (by omega) 3
        else buf[p]'hpB := by
  induction rem generalizing buf j0 idx0 with
  | zero =>
      intro p hpB
      simp only [ditInvR4Inner]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hpB
      have hmul : (rem' + 1) * step2 = rem' * step2 + step2 := Nat.succ_mul rem' step2
      let b4 := (((buf.set j0 (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx0 (by omega) hpHi (by omega) hidx 0) (by omega))
        |>.set (j0 + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx0 (by omega) hpHi (by omega) hidx 1) (by simp; omega))
        |>.set (j0 + m + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx0 (by omega) hpHi (by omega) hidx 2) (by simp; omega))
        |>.set (j0 + m + m + m) (ditR4Cell q q2 iJ iJq buf pows twoN m j0 idx0 (by omega) hpHi (by omega) hidx 3) (by simp; omega)
      have hsz4 : b4.size = buf.size := by simp [b4]
      have hb4_ne : ∀ idx (hidx' : idx < buf.size),
          idx ≠ j0 → idx ≠ j0 + m → idx ≠ j0 + m + m → idx ≠ j0 + m + m + m →
          b4[idx]'(by rw [hsz4]; exact hidx') = buf[idx]'hidx' := by
        intro idx hidx' h0 h1 h2 h3
        simp only [b4]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) h3.symm,
            Array.getElem_set_ne (by simp; omega) (by simp; omega) h2.symm,
            Array.getElem_set_ne (by simp; omega) (by simp; omega) h1.symm,
            Array.getElem_set_ne (by omega) hidx' h0.symm]
      rw [array_get_eq (ditInvR4Inner_step1_set q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem' hb hpHi hpLo hidx)
            (hb := by rw [ditInvR4Inner_size]; exact hsz4.symm ▸ hpB)]
      rw [ih b4 (j0 + 1) (idx0 + step2) (by omega) (by rw [hsz4]; omega) (by omega) (by omega) p (by rw [hsz4]; exact hpB)]
      by_cases s0 : j0 + 1 ≤ p ∧ p < j0 + 1 + rem'
      · rw [dite_eq_left s0, dite_eq_left (by omega)]
        have hi : idx0 + step2 + (p - (j0 + 1)) * step2 = idx0 + (p - j0) * step2 := by
          have : p - j0 = (p - (j0 + 1)) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        apply ditR4Cell_congr hi rfl <;> exact hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [dite_eq_right s0]
        by_cases s1 : j0 + 1 + m ≤ p ∧ p < j0 + 1 + m + rem'
        · rw [dite_eq_left s1, dite_eq_right (by omega), dite_eq_left (by omega)]
          have hi : idx0 + step2 + (p - (j0 + 1 + m)) * step2 = idx0 + (p - (j0 + m)) * step2 := by
            have : p - (j0 + m) = (p - (j0 + 1 + m)) + 1 := by omega
            rw [this, Nat.succ_mul]; omega
          apply ditR4Cell_congr hi rfl <;> exact hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [dite_eq_right s1]
          by_cases s2 : j0 + 1 + 2 * m ≤ p ∧ p < j0 + 1 + 2 * m + rem'
          · rw [dite_eq_left s2, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
            have hi : idx0 + step2 + (p - (j0 + 1 + 2 * m)) * step2 = idx0 + (p - (j0 + 2 * m)) * step2 := by
              have : p - (j0 + 2 * m) = (p - (j0 + 1 + 2 * m)) + 1 := by omega
              rw [this, Nat.add_mul, Nat.one_mul]; omega
            apply ditR4Cell_congr hi rfl <;> exact (hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (array_get_congr (by omega))
          · rw [dite_eq_right s2]
            by_cases s3 : j0 + 1 + 3 * m ≤ p ∧ p < j0 + 1 + 3 * m + rem'
            · rw [dite_eq_left s3, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
              have hi : idx0 + step2 + (p - (j0 + 1 + 3 * m)) * step2 = idx0 + (p - (j0 + 3 * m)) * step2 := by
                have : p - (j0 + 3 * m) = (p - (j0 + 1 + 3 * m)) + 1 := by omega
                rw [this, Nat.add_mul, Nat.one_mul]; omega
              apply ditR4Cell_congr hi rfl <;> exact (hb4_ne _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans (array_get_congr (by omega))
            · rw [dite_eq_right s3]
              by_cases c0 : p = j0
              · subst c0; rw [dite_eq_left (by omega)]
                simp only [b4]
                rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                    Array.getElem_set_self]
                exact ditR4Cell_congr (by simp) rfl rfl rfl rfl rfl
              · by_cases c1 : p = j0 + m
                · subst c1; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
                  simp only [b4]
                  rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                      Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                      Array.getElem_set_self]
                  exact ditR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                    (array_get_congr (by omega)) (array_get_congr (by omega))
                · by_cases c2 : p = j0 + 2 * m
                  · subst c2; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                    simp only [b4]
                    rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (by omega),
                        array_get_congr (hj := by simp; omega) (show j0 + 2 * m = j0 + m + m by omega), Array.getElem_set_self]
                    exact ditR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                      (array_get_congr (by omega)) (array_get_congr (by omega))
                  · by_cases c3 : p = j0 + 3 * m
                    · subst c3; rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                      simp only [b4]
                      rw [array_get_congr (hj := by simp; omega) (show j0 + 3 * m = j0 + m + m + m by omega), Array.getElem_set_self]
                      exact ditR4Cell_congr (by simp) rfl (array_get_congr (by omega)) (array_get_congr (by omega))
                        (array_get_congr (by omega)) (array_get_congr (by omega))
                    · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                      exact hb4_ne p hpB c0 c1 (by omega) (by omega)

theorem ditInvR4Inner_step8 (q q2 iJ iJq : UInt64) (buf pows : Array UInt64)
    (twoN m j idx step2 rem : Nat) (v0 v1 v2 v3 : Vec512)
    (hrm : rem + 8 ≤ m)
    (hb : j + 3 * m + (rem + 8) ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + (rem + 8) * step2) ≤ twoN) (hidx : 2 ≤ idx)
    (hv0 : ∀ k : Fin 8, lane64_512 v0 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
      (by have := Nat.mul_le_mul_right step2 (show k.val ≤ rem + 8 by omega); omega) (by omega) 0)
    (hv1 : ∀ k : Fin 8, lane64_512 v1 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
      (by have := Nat.mul_le_mul_right step2 (show k.val ≤ rem + 8 by omega); omega) (by omega) 1)
    (hv2 : ∀ k : Fin 8, lane64_512 v2 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
      (by have := Nat.mul_le_mul_right step2 (show k.val ≤ rem + 8 by omega); omega) (by omega) 2)
    (hv3 : ∀ k : Fin 8, lane64_512 v3 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
      (by have := Nat.mul_le_mul_right step2 (show k.val ≤ rem + 8 by omega); omega) (by omega) 3) :
    let buf' := setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3
    have hmul : (rem + 8) * step2 = rem * step2 + 8 * step2 := Nat.add_mul rem 8 step2
    ditInvR4Inner q q2 iJ iJq buf pows twoN m j idx step2 (rem + 8) hb hpHi hpLo hidx =
      ditInvR4Inner q q2 iJ iJq buf' pows twoN m (j + 8) (idx + 8 * step2) step2 rem
        (by simp [buf', size_setArray8]; omega) hpHi (by omega) (by omega) := by
  intro buf' hmul
  have hsz' : buf'.size = buf.size := by simp [buf', size_setArray8]
  have hout : ∀ p (hlt : p < buf.size),
      (p < j ∨ j + 8 ≤ p) → (p < j + m ∨ j + m + 8 ≤ p) →
      (p < j + 2 * m ∨ j + 2 * m + 8 ≤ p) → (p < j + 3 * m ∨ j + 3 * m + 8 ≤ p) →
      buf'[p]'(by rw [hsz']; exact hlt) = buf[p]'hlt := by
    intro p hlt o0 o1 o2 o3
    simp only [buf']
    rw [getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out hlt o0]
  apply setArray8_eq_of_ext (by rw [ditInvR4Inner_size, ditInvR4Inner_size, hsz'])
  intro p hpB
  rw [ditInvR4Inner_size] at hpB
  rw [ditInvR4Inner_prefix_eq q q2 iJ iJq buf pows twoN m j idx step2 (rem + 8) hrm hb hpHi hpLo hidx p hpB,
      ditInvR4Inner_prefix_eq q q2 iJ iJq buf' pows twoN m (j + 8) (idx + 8 * step2) step2 rem (by omega)
        (by rw [hsz']; omega) hpHi (by omega) (by omega) p (by rw [hsz']; exact hpB)]
  by_cases s0 : j + 8 ≤ p ∧ p < j + 8 + rem
  · rw [dite_eq_left (by omega), dite_eq_left s0]
    have hi : idx + (p - j) * step2 = idx + 8 * step2 + (p - (j + 8)) * step2 := by
      have : p - j = 8 + (p - (j + 8)) := by omega
      rw [this, Nat.add_mul]; omega
    apply ditR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · rw [dite_eq_right s0]
    by_cases s1 : j + 8 + m ≤ p ∧ p < j + 8 + m + rem
    · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s1]
      have hi : idx + (p - (j + m)) * step2 = idx + 8 * step2 + (p - (j + 8 + m)) * step2 := by
        have : p - (j + m) = 8 + (p - (j + 8 + m)) := by omega
        rw [this, Nat.add_mul]; omega
      apply ditR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
    · rw [dite_eq_right s1]
      by_cases s2 : j + 8 + 2 * m ≤ p ∧ p < j + 8 + 2 * m + rem
      · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s2]
        have hi : idx + (p - (j + 2 * m)) * step2 = idx + 8 * step2 + (p - (j + 8 + 2 * m)) * step2 := by
          have : p - (j + 2 * m) = 8 + (p - (j + 8 + 2 * m)) := by omega
          rw [this, Nat.add_mul]; omega
        apply ditR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
      · rw [dite_eq_right s2]
        by_cases s3 : j + 8 + 3 * m ≤ p ∧ p < j + 8 + 3 * m + rem
        · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left s3]
          have hi : idx + (p - (j + 3 * m)) * step2 = idx + 8 * step2 + (p - (j + 8 + 3 * m)) * step2 := by
            have : p - (j + 3 * m) = 8 + (p - (j + 8 + 3 * m)) := by omega
            rw [this, Nat.add_mul]; omega
          apply ditR4Cell_congr hi rfl <;> exact (hout _ (by omega) (by omega) (by omega) (by omega) (by omega)).symm
        · rw [dite_eq_right s3]
          by_cases c0 : j ≤ p ∧ p < j + 8
          · rw [dite_eq_left (by omega)]
            simp only [buf']
            rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                getElem_setArray8_at (by omega) c0.1 c0.2 v0, hv0 ⟨p - j, by omega⟩]
            dsimp only
            apply ditR4Cell_congr rfl rfl <;> exact array_get_congr (by omega)
          · by_cases c1 : j + m ≤ p ∧ p < j + m + 8
            · rw [dite_eq_right (by omega), dite_eq_left (by omega)]
              simp only [buf']
              rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                  getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                  getElem_setArray8_at (by rw [size_setArray8]; omega) c1.1 c1.2 v1, hv1 ⟨p - (j + m), by omega⟩]
              dsimp only
              apply ditR4Cell_congr rfl rfl <;> exact array_get_congr (by omega)
            · by_cases c2 : j + 2 * m ≤ p ∧ p < j + 2 * m + 8
              · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                simp only [buf']
                rw [getElem_setArray8_out (by simp [size_setArray8]; exact hpB) (by omega),
                    getElem_setArray8_at (by simp [size_setArray8]; omega) (by omega) (by omega) v2,
                    hv2 ⟨p - (j + m + m), by omega⟩]
                dsimp only
                apply ditR4Cell_congr (by congr 1; congr 1; omega) rfl <;> exact array_get_congr (by omega)
              · by_cases c3 : j + 3 * m ≤ p ∧ p < j + 3 * m + 8
                · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
                  simp only [buf']
                  rw [getElem_setArray8_at (by simp [size_setArray8]; omega) (by omega) (by omega) v3,
                      hv3 ⟨p - (j + m + m + m), by omega⟩]
                  dsimp only
                  apply ditR4Cell_congr (by congr 1; congr 1; omega) rfl <;> exact array_get_congr (by omega)
                · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
                  exact (hout p hpB (by omega) (by omega) (by omega) (by omega)).symm

private theorem difFwdR4Inner_congr' {q q2 J Jq : UInt64} {buf buf' pows : Array UInt64}
    {m j j' idx idx' step2 rem rem' : Nat} {hs2 : 2 ≤ step2}
    {hb : j + 3 * m + rem ≤ buf.size} {hb' : j' + 3 * m + rem' ≤ buf'.size}
    {hp : 3 * (idx + rem * step2) ≤ pows.size} {hp' : 3 * (idx' + rem' * step2) ≤ pows.size}
    (hbuf : buf = buf') (hj : j = j') (hi : idx = idx') (hr : rem = rem') :
    difFwdR4Inner q q2 J Jq buf pows m j idx step2 rem hs2 hb hp =
      difFwdR4Inner q q2 J Jq buf' pows m j' idx' step2 rem' hs2 hb' hp' := by
  subst hbuf; subst hj; subst hi; subst hr; rfl

private theorem ditInvR4Inner_congr' {q q2 iJ iJq : UInt64} {buf buf' pows : Array UInt64}
    {twoN m j j' idx idx' step2 rem rem' : Nat}
    {hb : j + 3 * m + rem ≤ buf.size} {hb' : j' + 3 * m + rem' ≤ buf'.size}
    {hpHi : twoN ≤ pows.size}
    {hpLo : 3 * (idx + rem * step2) ≤ twoN} {hpLo' : 3 * (idx' + rem' * step2) ≤ twoN}
    {hidx : 2 ≤ idx} {hidx' : 2 ≤ idx'}
    (hbuf : buf = buf') (hj : j = j') (hi : idx = idx') (hr : rem = rem') :
    ditInvR4Inner q q2 iJ iJq buf pows twoN m j idx step2 rem hb hpHi hpLo hidx =
      ditInvR4Inner q q2 iJ iJq buf' pows twoN m j' idx' step2 rem' hb' hpHi hpLo' hidx' := by
  subst hbuf; subst hj; subst hi; subst hr; rfl

/-! ## 3. Kernel 5: `ixmp_ntt_dif_r4_avx512` -/

def difR4Avx_part1 : List FlatInstr :=
  r4Avx_load4 ++
  butterfly2_zmm .zmm4 .zmm5 .zmm0 .zmm2 .zmm26 .zmm16 .zmm17 ++
  add2Q_zmm .zmm6 .zmm1 .zmm3 .zmm26 .zmm16 .zmm17 ++ [
    .avx512 (.vpaddq .zmm16 .zmm1 .zmm26),
    .avx512 (.vpsubq .zmm7 .zmm16 .zmm3)
  ] ++
  mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21

def difR4Avx_loadTw : List FlatInstr :=
  load8Pairs_add_zmm .zmm8  .zmm9  .zmm16 .zmm17 .rsi .rcx ++
  load8Pairs_add_zmm .zmm10 .zmm11 .zmm16 .zmm17 .rbx .r10 ++
  load8Pairs_add_zmm .zmm12 .zmm13 .zmm16 .zmm17 .r15 .r11

def difR4Avx_stage2 : List FlatInstr :=
  add2Q_zmm .zmm0 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 ++ [
    .avx512 (.vpaddq .zmm16 .zmm4 .zmm26),
    .avx512 (.vpsubq .zmm1 .zmm16 .zmm6)
  ] ++
  mulShoup_zmm .zmm1 .zmm1 .zmm10 .zmm11 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++ [
    .avx512 (.vpaddq .zmm2 .zmm5 .zmm7)
  ] ++
  mulShoup_zmm .zmm2 .zmm2 .zmm8 .zmm9 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++ [
    .avx512 (.vpaddq .zmm16 .zmm5 .zmm26),
    .avx512 (.vpsubq .zmm3 .zmm16 .zmm7)
  ] ++
  mulShoup_zmm .zmm3 .zmm3 .zmm12 .zmm13 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21

/-- SysV ABI: `void ixmp_ntt_dif_r4_avx512(uint64_t* buf_j0, const uint64_t* pows, uint64_t m,
uint64_t idx, uint64_t rem, const uint64_t* params)` (`params = [q, q2, J, Jq, step2]`). -/
def difR4AvxKernel : TwoLoopAvxKernel :=
  { entry := liftScalar push6_ops ++ liftScalar difR4_setup ++ r4Avx_entry_tail
    body8 := difR4Avx_part1 ++ difR4Avx_loadTw ++ difR4Avx_stage2 ++ r4Avx_store4_step
    tailCheck := [.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r8, .imm 7]]
    body1 := liftScalar difR4Kernel.body
    done  := [.avx512 .vzeroupper] ++ liftScalar pop6_ops }

def ixmp_ntt_dif_r4_avx512_prog : List FlatInstr := difR4AvxKernel.prog
def ixmp_ntt_dif_r4_avx512_bytes : ByteArray := difR4AvxKernel.bytes

private theorem difR4Avx_valid : difR4AvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem difR4Avx_linE  : difR4AvxKernel.entry.all isLinearFlat = true := by decide
private theorem difR4Avx_linB8 : difR4AvxKernel.body8.all isLinearFlat = true := by decide
private theorem difR4Avx_linTC : difR4AvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem difR4Avx_linB1 : difR4AvxKernel.body1.all isLinearFlat = true := by decide
private theorem difR4Avx_linD  : difR4AvxKernel.done.all isLinearFlat = true := by decide
private theorem difR4Avx_lenE  : (encodeFlatList difR4AvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem difR4Avx_lenB8 : (encodeFlatList difR4AvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem difR4Avx_lenTC : (encodeFlatList difR4AvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem difR4Avx_lenB1 : (encodeFlatList difR4AvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem difR4Avx_lenD  : (encodeFlatList difR4AvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_difR4Avx_part1 {PB : Nat → Prop}
    (bPtr q q2 J Jq : Word) (buf : Array UInt64) (m j : Nat) (hj : j + 3 * m + 8 ≤ buf.size)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State) (hmB : MemArrayS st.core.memory bPtr buf PB)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)))
    (hzM  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hzJ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = J)
    (hzJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = Jq) :
    ∃ st1, execFlatSeq difR4Avx_part1 st = .ok st1 ∧
      st1.core.registers = st.core.registers ∧ st1.core.memory = st.core.memory ∧ st1.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st1.readZmm .zmm4) k = add2Q q2 (buf[j + k.val]'(by omega)) (buf[j + m + m + k.val]'(by omega))) ∧
      (∀ k : Fin 8, lane64_512 (st1.readZmm .zmm5) k = sub2Q q2 (buf[j + k.val]'(by omega)) (buf[j + m + m + k.val]'(by omega))) ∧
      (∀ k : Fin 8, lane64_512 (st1.readZmm .zmm6) k = add2Q q2 (buf[j + m + k.val]'(by omega)) (buf[j + m + m + m + k.val]'(by omega))) ∧
      (∀ k : Fin 8, lane64_512 (st1.readZmm .zmm7) k = mulShoup q J Jq (buf[j + m + k.val]'(by omega) + q2 - buf[j + m + m + m + k.val]'(by omega))) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st1.readZmm z = st.readZmm z) := by
  obtain ⟨s0, hs0, hreg0, hmem0, hfl0, hx0, hx1, hx2, hx3, hp0⟩ :=
    exec_r4Avx_load4 bPtr buf m j hj hPB st hmB hrdi hr12 hr13 hr14
  have hs0_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s0.readZmm z = st.readZmm z :=
    fun z hz => hp0 z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, ha0, hd0, hp1⟩ :=
    exec_butterfly2_zmm_uncond .zmm4 .zmm5 .zmm0 .zmm2 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s0
      (fun k => by rw [hs0_c .zmm26 (by decide)]; exact hzQ2 k)
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, ha1, hp2⟩ :=
    exec_add2Q_zmm_uncond .zmm6 .zmm1 .zmm3 .zmm26 .zmm16 .zmm17 q2 (by decide) (by decide) hq2Pos s1
      (fun k => by rw [hp1 .zmm26 (by decide) (by decide) (by decide) (by decide), hs0_c .zmm26 (by decide)]; exact hzQ2 k)
  let v16 := vec512Add64 (s2.readZmm .zmm1) (s2.readZmm .zmm26)
  let v7  := vec512Sub64 v16 (s2.readZmm .zmm3)
  let s3a : Avx512State := { s2.setZmm .zmm16 v16 with rip := s2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm16 .zmm1 .zmm26)).encode.length }
  let s3  : Avx512State := { s3a.setZmm .zmm7 v7 with rip := s3a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm7 .zmm16 .zmm3)).encode.length }
  have hs3 : execFlatSeq [.avx512 (.vpaddq .zmm16 .zmm1 .zmm26), .avx512 (.vpsubq .zmm7 .zmm16 .zmm3)] s2 = .ok s3 := by
    refine execFlatSeq_step (execFlat_vpaddq .zmm16 .zmm1 .zmm26 s2) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpsubq .zmm7 .zmm16 .zmm3 s3a
      have hr16 : s3a.readZmm .zmm16 = v16 := by change (s2.zmms.set .zmm16 v16).read .zmm16 = _; rw [ZmmRegisters.read_set_eq]
      have hr3  : s3a.readZmm .zmm3 = s2.readZmm .zmm3 := by change (s2.zmms.set .zmm16 v16).read .zmm3 = _; rw [ZmmRegisters.read_set_ne _ (by decide)]; rfl
      rw [hr16, hr3] at hx; exact hx) (execFlatSeq_nil _)
  have hzmms3 : s3.zmms = (s2.zmms.set .zmm16 v16).set .zmm7 v7 := rfl
  have hs3_ne : ∀ z, z ≠ .zmm7 → z ≠ .zmm16 → s3.readZmm z = s2.readZmm z := fun z h1 h2 => by
    change s3.zmms.read z = s2.zmms.read z; rw [hzmms3, ZmmRegisters.read_set_ne _ h1, ZmmRegisters.read_set_ne _ h2]
  have hs2_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s2.readZmm z = st.readZmm z := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp2 _ (by decide) (by decide) (by decide)).trans ((hp1 _ (by decide) (by decide) (by decide) (by decide)).trans (hs0_c _ (by decide)))
  obtain ⟨s4, hs4, hreg4, hmem4, hfl4, hd1, hp4⟩ :=
    exec_mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s3
      (fun k => by rw [hs3_ne .zmm24 (by decide) (by decide), hs2_c .zmm24 (by decide)]; exact hzM k)
  have hall : execFlatSeq difR4Avx_part1 st = .ok s4 := by
    unfold difR4Avx_part1
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs0 hs1) hs2) hs3) hs4
  refine ⟨s4, hall, hreg4.trans (hreg2.trans (hreg1.trans hreg0)), hmem4.trans (hmem2.trans (hmem1.trans hmem0)),
    hfl4.trans (hfl2.trans (hfl1.trans hfl0)),
    fun k => by
      rw [hp4 .zmm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3_ne .zmm4 (by decide) (by decide), hp2 .zmm4 (by decide) (by decide) (by decide), ha0 k, hx0 k, hx2 k],
    fun k => by
      rw [hp4 .zmm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3_ne .zmm5 (by decide) (by decide), hp2 .zmm5 (by decide) (by decide) (by decide), hd0 k, hx0 k, hx2 k],
    fun k => by
      rw [hp4 .zmm6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs3_ne .zmm6 (by decide) (by decide), ha1 k,
          hp1 .zmm1 (by decide) (by decide) (by decide) (by decide), hx1 k,
          hp1 .zmm3 (by decide) (by decide) (by decide) (by decide), hx3 k],
    fun k => by
      rw [hd1 k, hs3_ne .zmm25 (by decide) (by decide), hs2_c .zmm25 (by decide), hzQ k,
          hs3_ne .zmm27 (by decide) (by decide), hs2_c .zmm27 (by decide), hzJ k,
          hs3_ne .zmm28 (by decide) (by decide), hs2_c .zmm28 (by decide), hzJq k,
          show s3.readZmm .zmm7 = v7 by change s3.zmms.read .zmm7 = _; rw [hzmms3, ZmmRegisters.read_set_eq],
          lane64_vpsubq, lane64_vpaddq,
          hp2 .zmm1 (by decide) (by decide) (by decide), hp1 .zmm1 (by decide) (by decide) (by decide) (by decide), hx1 k,
          hp2 .zmm26 (by decide) (by decide) (by decide), hp1 .zmm26 (by decide) (by decide) (by decide) (by decide), hs0_c .zmm26 (by decide), hzQ2 k,
          hp2 .zmm3 (by decide) (by decide) (by decide), hp1 .zmm3 (by decide) (by decide) (by decide) (by decide), hx3 k],
    fun z hz => by
      have hz' := hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
      rcases hz' with rfl | rfl | rfl | rfl | rfl <;>
        exact (hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hs3_ne _ (by decide) (by decide)).trans (hs2_c _ (by decide)))⟩

private theorem exec_difR4Avx_loadTw {PP : Nat → Prop}
    (pPtr : Word) (pows : Array UInt64) (idx step2 : Nat)
    (hs2 : 2 ≤ step2) (hp : 3 * (idx + 8 * step2) ≤ pows.size)
    (hPP : ∀ k < 8, let i := idx + k * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat (8 * step2))
    (hr10 : st.core.readReg .r10 = UInt64.ofNat (8 * (2 * step2)))
    (hr11 : st.core.readReg .r11 = UInt64.ofNat (8 * (3 * step2))) :
    ∃ st', execFlatSeq difR4Avx_loadTw st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (idx + 8 * step2)) ∧
      st'.core.readReg .rbx = pPtr + UInt64.ofNat (8 * ((idx + 8 * step2) + (idx + 8 * step2))) ∧
      st'.core.readReg .r15 = pPtr + UInt64.ofNat (8 * ((idx + 8 * step2) + (idx + 8 * step2) + (idx + 8 * step2))) ∧
      (∀ g, g ∉ [.rsi, .rbx, .r15] → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm8)  k = pows[idx + k.val * step2]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm9)  k = pows[idx + k.val * step2 + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm10) k = pows[(idx + k.val * step2) + (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm11) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm12) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm13) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega)) ∧
      (∀ z, z ∉ [.zmm8, .zmm9, .zmm10, .zmm11, .zmm12, .zmm13, .zmm16, .zmm17] → st'.readZmm z = st.readZmm z) := by
  obtain ⟨s1, hs1, hm1, hp1, hg1, hw1, hwq1, hz1⟩ :=
    exec_load8Pairs_add_zmm_S .zmm8 .zmm9 .zmm16 .zmm17 .rsi .rcx (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows idx step2 hs2 (by omega) (fun k hk => ⟨(hPP k hk).1, (hPP k hk).2.1⟩) st hmP hrsi hrcx
  obtain ⟨s2, hs2', hm2, hp2, hg2, hw2, hwq2, hz2⟩ :=
    exec_load8Pairs_add_zmm_S .zmm10 .zmm11 .zmm16 .zmm17 .rbx .r10 (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows (idx + idx) (2 * step2) (by omega) (by omega)
      (fun k hk => by
        have h := hPP k hk; have hm := mul_two_step k step2
        rw [show idx + idx + k * (2 * step2) = (idx + k * step2) + (idx + k * step2) by omega]
        exact ⟨h.2.2.1, h.2.2.2.1⟩)
      s1 (by rw [hm1]; exact hmP)
      (by rw [hg1 .rbx (by decide)]; exact hrbx) (by rw [hg1 .r10 (by decide)]; exact hr10)
  obtain ⟨s3, hs3, hm3, hp3, hg3, hw3, hwq3, hz3⟩ :=
    exec_load8Pairs_add_zmm_S .zmm12 .zmm13 .zmm16 .zmm17 .r15 .r11 (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows (idx + idx + idx) (3 * step2) (by omega) (by omega)
      (fun k hk => by
        have h := hPP k hk; have hm := mul_three_step k step2
        rw [show idx + idx + idx + k * (3 * step2) = (idx + k * step2) + (idx + k * step2) + (idx + k * step2) by omega]
        exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)
      s2 (by rw [hm2, hm1]; exact hmP)
      (by rw [hg2 .r15 (by decide), hg1 .r15 (by decide)]; exact hr15)
      (by rw [hg2 .r11 (by decide), hg1 .r11 (by decide)]; exact hr11)
  have hall : execFlatSeq difR4Avx_loadTw st = .ok s3 := by
    unfold difR4Avx_loadTw; exact execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2') hs3
  refine ⟨s3, hall, hm3.trans (hm2.trans hm1),
    by rw [hg3 .rsi (by decide), hg2 .rsi (by decide), hp1],
    by rw [hg3 .rbx (by decide), hp2]; congr 2; omega,
    by rw [hp3]; congr 2; omega,
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rw [hg3 g hg.2.2, hg2 g hg.2.1, hg1 g hg.1],
    fun k => by rw [hz3 .zmm8 (by decide) (by decide) (by decide) (by decide), hz2 .zmm8 (by decide) (by decide) (by decide) (by decide), hw1 k],
    fun k => by rw [hz3 .zmm9 (by decide) (by decide) (by decide) (by decide), hz2 .zmm9 (by decide) (by decide) (by decide) (by decide), hwq1 k],
    fun k => by
      rw [hz3 .zmm10 (by decide) (by decide) (by decide) (by decide), hw2 k]
      exact array_get_congr (by have := mul_two_step k.val step2; omega),
    fun k => by
      rw [hz3 .zmm11 (by decide) (by decide) (by decide) (by decide), hwq2 k]
      exact array_get_congr (by have := mul_two_step k.val step2; omega),
    fun k => by
      rw [hw3 k]; exact array_get_congr (by have := mul_three_step k.val step2; omega),
    fun k => by
      rw [hwq3 k]; exact array_get_congr (by have := mul_three_step k.val step2; omega),
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      exact (hz3 z hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2).trans
        ((hz2 z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2).trans
          (hz1 z hz.1 hz.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2))⟩

private theorem exec_difR4Avx_stage2
    (q q2 J Jq : Word) (buf pows : Array UInt64) (m j idx step2 : Nat)
    (hs2 : 2 ≤ step2) (hj : j + 3 * m + 8 ≤ buf.size) (hp : 3 * (idx + 8 * step2) ≤ pows.size)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (ha0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm4) k = add2Q q2 (buf[j + k.val]'(by omega)) (buf[j + m + m + k.val]'(by omega)))
    (hd0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm5) k = sub2Q q2 (buf[j + k.val]'(by omega)) (buf[j + m + m + k.val]'(by omega)))
    (ha1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm6) k = add2Q q2 (buf[j + m + k.val]'(by omega)) (buf[j + m + m + m + k.val]'(by omega)))
    (hd1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm7) k = mulShoup q J Jq (buf[j + m + k.val]'(by omega) + q2 - buf[j + m + m + m + k.val]'(by omega)))
    (hw1  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm8)  k = pows[idx + k.val * step2]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hwq1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm9)  k = pows[idx + k.val * step2 + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hw2  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm10) k = pows[(idx + k.val * step2) + (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hwq2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm11) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hw3  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm12) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hwq3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm13) k = pows[(idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega))
    (hzM  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2) :
    ∃ st', execFlatSeq difR4Avx_stage2 st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 0) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 1) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 2) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 3) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) := by
  -- y0 = add2Q q2 a0 a1 -> zmm0
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, hy0, hp1⟩ :=
    exec_add2Q_zmm_uncond .zmm0 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 q2 (by decide) (by decide) hq2Pos st hzQ2
  -- zmm1 = a0 + q2 - a1, then y1 = mulShoup(zmm1, w2, wq2) -> zmm1
  let v16a := vec512Add64 (s1.readZmm .zmm4) (s1.readZmm .zmm26)
  let v1   := vec512Sub64 v16a (s1.readZmm .zmm6)
  let s2a : Avx512State := { s1.setZmm .zmm16 v16a with rip := s1.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm16 .zmm4 .zmm26)).encode.length }
  let s2  : Avx512State := { s2a.setZmm .zmm1 v1 with rip := s2a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm1 .zmm16 .zmm6)).encode.length }
  have hs2' : execFlatSeq [.avx512 (.vpaddq .zmm16 .zmm4 .zmm26), .avx512 (.vpsubq .zmm1 .zmm16 .zmm6)] s1 = .ok s2 := by
    refine execFlatSeq_step (execFlat_vpaddq .zmm16 .zmm4 .zmm26 s1) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpsubq .zmm1 .zmm16 .zmm6 s2a
      have h16 : s2a.readZmm .zmm16 = v16a := by change (s1.zmms.set .zmm16 v16a).read .zmm16 = _; rw [ZmmRegisters.read_set_eq]
      have h6  : s2a.readZmm .zmm6 = s1.readZmm .zmm6 := by change (s1.zmms.set .zmm16 v16a).read .zmm6 = _; rw [ZmmRegisters.read_set_ne _ (by decide)]; rfl
      rw [h16, h6] at hx; exact hx) (execFlatSeq_nil _)
  have hzmms2 : s2.zmms = (s1.zmms.set .zmm16 v16a).set .zmm1 v1 := rfl
  have hs2_ne : ∀ z, z ≠ .zmm1 → z ≠ .zmm16 → s2.readZmm z = s1.readZmm z := fun z h1 h2 => by
    change s2.zmms.read z = s1.zmms.read z; rw [hzmms2, ZmmRegisters.read_set_ne _ h1, ZmmRegisters.read_set_ne _ h2]
  obtain ⟨s3, hs3, hreg3, hmem3, hfl3, hy1, hp3⟩ :=
    exec_mulShoup_zmm .zmm1 .zmm1 .zmm10 .zmm11 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s2
      (fun k => by rw [hs2_ne .zmm24 (by decide) (by decide), hp1 .zmm24 (by decide) (by decide) (by decide)]; exact hzM k)
  -- zmm2 = d0 + d1, then y2 = mulShoup(zmm2, w1, wq1) -> zmm2
  let v2 := vec512Add64 (s3.readZmm .zmm5) (s3.readZmm .zmm7)
  let s4 : Avx512State := { s3.setZmm .zmm2 v2 with rip := s3.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm2 .zmm5 .zmm7)).encode.length }
  have hs4 : execFlatSeq [.avx512 (.vpaddq .zmm2 .zmm5 .zmm7)] s3 = .ok s4 :=
    execFlatSeq_step (execFlat_vpaddq .zmm2 .zmm5 .zmm7 s3) (execFlatSeq_nil _)
  have hzmms4 : s4.zmms = s3.zmms.set .zmm2 v2 := rfl
  have hs4_ne : ∀ z, z ≠ .zmm2 → s4.readZmm z = s3.readZmm z := fun z h => by
    change s4.zmms.read z = s3.zmms.read z; rw [hzmms4, ZmmRegisters.read_set_ne _ h]
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hy2, hp5⟩ :=
    exec_mulShoup_zmm .zmm2 .zmm2 .zmm8 .zmm9 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s4
      (fun k => by
        rw [hs4_ne .zmm24 (by decide), hp3 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hs2_ne .zmm24 (by decide) (by decide), hp1 .zmm24 (by decide) (by decide) (by decide)]; exact hzM k)
  -- zmm3 = d0 + q2 - d1, then y3 = mulShoup(zmm3, w3, wq3) -> zmm3
  let v16b := vec512Add64 (s5.readZmm .zmm5) (s5.readZmm .zmm26)
  let v3   := vec512Sub64 v16b (s5.readZmm .zmm7)
  let s6a : Avx512State := { s5.setZmm .zmm16 v16b with rip := s5.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm16 .zmm5 .zmm26)).encode.length }
  let s6  : Avx512State := { s6a.setZmm .zmm3 v3 with rip := s6a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm3 .zmm16 .zmm7)).encode.length }
  have hs6 : execFlatSeq [.avx512 (.vpaddq .zmm16 .zmm5 .zmm26), .avx512 (.vpsubq .zmm3 .zmm16 .zmm7)] s5 = .ok s6 := by
    refine execFlatSeq_step (execFlat_vpaddq .zmm16 .zmm5 .zmm26 s5) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpsubq .zmm3 .zmm16 .zmm7 s6a
      have h16 : s6a.readZmm .zmm16 = v16b := by change (s5.zmms.set .zmm16 v16b).read .zmm16 = _; rw [ZmmRegisters.read_set_eq]
      have h7  : s6a.readZmm .zmm7 = s5.readZmm .zmm7 := by change (s5.zmms.set .zmm16 v16b).read .zmm7 = _; rw [ZmmRegisters.read_set_ne _ (by decide)]; rfl
      rw [h16, h7] at hx; exact hx) (execFlatSeq_nil _)
  have hzmms6 : s6.zmms = (s5.zmms.set .zmm16 v16b).set .zmm3 v3 := rfl
  have hs6_ne : ∀ z, z ≠ .zmm3 → z ≠ .zmm16 → s6.readZmm z = s5.readZmm z := fun z h1 h2 => by
    change s6.zmms.read z = s5.zmms.read z; rw [hzmms6, ZmmRegisters.read_set_ne _ h1, ZmmRegisters.read_set_ne _ h2]
  have hs5_orig : ∀ z, z ∉ [.zmm0, .zmm1, .zmm2, .zmm16, .zmm17, .zmm18, .zmm19, .zmm20, .zmm21] → s5.readZmm z = st.readZmm z := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    rcases hz with ⟨h0, h1, h2, h16, h17, h18, h19, h20, h21⟩
    exact (hp5 z h2 h16 h17 h18 h19 h20 h21).trans ((hs4_ne z h2).trans
      ((hp3 z h1 h16 h17 h18 h19 h20 h21).trans ((hs2_ne z h1 h16).trans (hp1 z h0 h16 h17))))
  obtain ⟨s7, hs7, hreg7, hmem7, hfl7, hy3, hp7⟩ :=
    exec_mulShoup_zmm .zmm3 .zmm3 .zmm12 .zmm13 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s6
      (fun k => by rw [hs6_ne .zmm24 (by decide) (by decide), hs5_orig .zmm24 (by decide)]; exact hzM k)
  have hall : execFlatSeq difR4Avx_stage2 st = .ok s7 := by
    unfold difR4Avx_stage2
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2') hs3) hs4) hs5) hs6) hs7
  have hgb1 : ∀ k : Fin 8, buf[j + m + k.val]'(by omega) = buf[j + k.val + m]'(by omega) := fun k => array_get_congr (by omega)
  have hgb2 : ∀ k : Fin 8, buf[j + m + m + k.val]'(by omega) = buf[j + k.val + m + m]'(by omega) := fun k => array_get_congr (by omega)
  have hgb3 : ∀ k : Fin 8, buf[j + m + m + m + k.val]'(by omega) = buf[j + k.val + m + m + m]'(by omega) := fun k => array_get_congr (by omega)
  refine ⟨s7, hall, hreg7.trans (hreg5.trans (hreg3.trans hreg1)), hmem7.trans (hmem5.trans (hmem3.trans hmem1)),
    hfl7.trans (hfl5.trans (hfl3.trans hfl1)),
    fun k => by
      rw [hp7 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs6_ne .zmm0 (by decide) (by decide), hp5 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_ne .zmm0 (by decide), hp3 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm0 (by decide) (by decide), hy0 k, ha0 k, ha1 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hp7 .zmm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs6_ne .zmm1 (by decide) (by decide), hp5 .zmm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs4_ne .zmm1 (by decide), hy1 k,
          hs2_ne .zmm25 (by decide) (by decide), hp1 .zmm25 (by decide) (by decide) (by decide), hzQ k,
          hs2_ne .zmm10 (by decide) (by decide), hp1 .zmm10 (by decide) (by decide) (by decide), hw2 k,
          hs2_ne .zmm11 (by decide) (by decide), hp1 .zmm11 (by decide) (by decide) (by decide), hwq2 k,
          show s2.readZmm .zmm1 = v1 by change s2.zmms.read .zmm1 = _; rw [hzmms2, ZmmRegisters.read_set_eq],
          lane64_vpsubq, lane64_vpaddq,
          hp1 .zmm4 (by decide) (by decide) (by decide), ha0 k,
          hp1 .zmm26 (by decide) (by decide) (by decide), hzQ2 k,
          hp1 .zmm6 (by decide) (by decide) (by decide), ha1 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hp7 .zmm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs6_ne .zmm2 (by decide) (by decide), hy2 k,
          hs4_ne .zmm25 (by decide), hp3 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm25 (by decide) (by decide), hp1 .zmm25 (by decide) (by decide) (by decide), hzQ k,
          hs4_ne .zmm8 (by decide), hp3 .zmm8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm8 (by decide) (by decide), hp1 .zmm8 (by decide) (by decide) (by decide), hw1 k,
          hs4_ne .zmm9 (by decide), hp3 .zmm9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm9 (by decide) (by decide), hp1 .zmm9 (by decide) (by decide) (by decide), hwq1 k,
          show s4.readZmm .zmm2 = v2 by change s4.zmms.read .zmm2 = _; rw [hzmms4, ZmmRegisters.read_set_eq],
          lane64_vpaddq,
          hp3 .zmm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm5 (by decide) (by decide), hp1 .zmm5 (by decide) (by decide) (by decide), hd0 k,
          hp3 .zmm7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hs2_ne .zmm7 (by decide) (by decide), hp1 .zmm7 (by decide) (by decide) (by decide), hd1 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hy3 k, hs6_ne .zmm25 (by decide) (by decide), hs5_orig .zmm25 (by decide), hzQ k,
          hs6_ne .zmm12 (by decide) (by decide), hs5_orig .zmm12 (by decide), hw3 k,
          hs6_ne .zmm13 (by decide) (by decide), hs5_orig .zmm13 (by decide), hwq3 k,
          show s6.readZmm .zmm3 = v3 by change s6.zmms.read .zmm3 = _; rw [hzmms6, ZmmRegisters.read_set_eq],
          lane64_vpsubq, lane64_vpaddq,
          hs5_orig .zmm5 (by decide), hd0 k, hs5_orig .zmm26 (by decide), hzQ2 k, hs5_orig .zmm7 (by decide), hd1 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        exact (hp7 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hs6_ne _ (by decide) (by decide)).trans (hs5_orig _ (by decide)))⟩

private theorem exec_difR4Avx_body8 {PB PP : Nat → Prop}
    (bPtr pPtr q q2 J Jq : Word) (buf pows : Array UInt64) (m j idx step2 cnt : Nat)
    (hs2 : 2 ≤ step2) (hj : j + 3 * m + 8 ≤ buf.size) (hp : 3 * (idx + 8 * step2) ≤ pows.size) (hcnt : 1 ≤ cnt)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (hPP : ∀ k < 8, let i := idx + k * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * idx))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat (8 * step2))
    (hr10 : st.core.readReg .r10 = UInt64.ofNat (8 * (2 * step2)))
    (hr11 : st.core.readReg .r11 = UInt64.ofNat (8 * (3 * step2)))
    (hrdx : st.core.readReg .rdx = UInt64.ofNat cnt)
    (hzM  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hzJ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = J)
    (hzJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = Jq) :
    ∃ (st' : Avx512State) (v0 v1 v2 v3 : Vec512),
      execFlatSeq difR4AvxKernel.body8 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ k : Fin 8, lane64_512 v0 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 0) ∧
      (∀ k : Fin 8, lane64_512 v1 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 1) ∧
      (∀ k : Fin 8, lane64_512 v2 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 2) ∧
      (∀ k : Fin 8, lane64_512 v3 k = difR4Cell q q2 J Jq buf pows m (j + k.val) (idx + k.val * step2) (by omega)
        (by have := Nat.mul_le_mul_right step2 (show k.val + 1 ≤ 8 by omega); rw [Nat.succ_mul] at this; omega) 3) ∧
      MemArrayS st'.core.memory bPtr (setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3) PB ∧
      MemWritableP st'.core.memory bPtr buf.size PB ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 8)) ∧
      st'.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + 8 + m)) ∧
      st'.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m)) ∧
      st'.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m + m)) ∧
      st'.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (idx + 8 * step2)) ∧
      st'.core.readReg .rbx = pPtr + UInt64.ofNat (8 * ((idx + 8 * step2) + (idx + 8 * step2))) ∧
      st'.core.readReg .r15 = pPtr + UInt64.ofNat (8 * ((idx + 8 * step2) + (idx + 8 * step2) + (idx + 8 * step2))) ∧
      st'.core.readReg .rdx = UInt64.ofNat (cnt - 1) ∧
      (∀ g, g ∉ [.rdi, .r12, .r13, .r14, .rsi, .rbx, .r15, .rdx] → st'.core.readReg g = st.core.readReg g) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) ∧
      (∀ base arr (P' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr P' → MemArrayS st'.core.memory base arr P') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  obtain ⟨s1, hs1, hreg1, hmem1, _, ha0, hd0, ha1, hd1, hp1⟩ :=
    exec_difR4Avx_part1 bPtr q q2 J Jq buf m j hj hPB hq2Pos st hmB hrdi hr12 hr13 hr14 hzM hzQ hzQ2 hzJ hzJq
  have hreg1' : ∀ g, s1.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg1]
  obtain ⟨s2, hs2', hmem2, hrsi2, hrbx2, hr15_2, hoth2, hw1, hwq1, hw2, hwq2, hw3, hwq3, hp2⟩ :=
    exec_difR4Avx_loadTw pPtr pows idx step2 hs2 hp hPP s1 (by rw [hmem1]; exact hmP)
      (by rw [hreg1']; exact hrsi) (by rw [hreg1']; exact hrbx) (by rw [hreg1']; exact hr15)
      (by rw [hreg1']; exact hrcx) (by rw [hreg1']; exact hr10) (by rw [hreg1']; exact hr11)
  have hs2_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s2.readZmm z = st.readZmm z := by
    intro z hz; have hz' := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl | rfl <;> exact (hp2 _ (by decide)).trans (hp1 _ (by decide))
  obtain ⟨s3, hs3, hreg3, hmem3, _, hy0, hy1, hy2, hy3, hp3⟩ :=
    exec_difR4Avx_stage2 q q2 J Jq buf pows m j idx step2 hs2 hj hp hq2Pos s2
      (fun k => by rw [hp2 .zmm4 (by decide)]; exact ha0 k)
      (fun k => by rw [hp2 .zmm5 (by decide)]; exact hd0 k)
      (fun k => by rw [hp2 .zmm6 (by decide)]; exact ha1 k)
      (fun k => by rw [hp2 .zmm7 (by decide)]; exact hd1 k)
      hw1 hwq1 hw2 hwq2 hw3 hwq3
      (fun k => by rw [hs2_c .zmm24 (by decide)]; exact hzM k)
      (fun k => by rw [hs2_c .zmm25 (by decide)]; exact hzQ k)
      (fun k => by rw [hs2_c .zmm26 (by decide)]; exact hzQ2 k)
  have hreg3' : ∀ g, s3.core.readReg g = s2.core.readReg g := fun g => by unfold Core.readReg; rw [hreg3]
  have hmem3' : s3.core.memory = st.core.memory := hmem3.trans (hmem2.trans hmem1)
  obtain ⟨s4, hs4, hzf4, hm4, hw4, hrdi4, hr12_4, hr13_4, hr14_4, hrdx4, hoth4, hzmms4, hmpS4, hmp4, hothM4⟩ :=
    exec_r4Avx_store4_step bPtr buf m j cnt hj hcnt hPB s3 (by rw [hmem3']; exact hmB) (by rw [hmem3']; exact hwB)
      (by rw [hreg3', hoth2 .rdi (by decide), hreg1']; exact hrdi)
      (by rw [hreg3', hoth2 .r12 (by decide), hreg1']; exact hr12)
      (by rw [hreg3', hoth2 .r13 (by decide), hreg1']; exact hr13)
      (by rw [hreg3', hoth2 .r14 (by decide), hreg1']; exact hr14)
      (by rw [hreg3', hoth2 .rdx (by decide), hreg1']; exact hrdx)
  refine ⟨s4, s3.readZmm .zmm0, s3.readZmm .zmm1, s3.readZmm .zmm2, s3.readZmm .zmm3,
    execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2') hs3) hs4,
    hzf4, hy0, hy1, hy2, hy3, hm4, hw4, hrdi4, hr12_4, hr13_4, hr14_4,
    by rw [hoth4 .rsi (by decide), hreg3', hrsi2],
    by rw [hoth4 .rbx (by decide), hreg3', hrbx2],
    by rw [hoth4 .r15 (by decide), hreg3', hr15_2],
    hrdx4,
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hoth4 g (by simp [h1, h2, h3, h4, h8]), hreg3', hoth2 g (by simp [h5, h6, h7]), hreg1'],
    fun z hz => by unfold Avx512State.readZmm; rw [hzmms4]; exact (hp3 z hz).trans (hs2_c z hz),
    fun base arr P' hd hmA => hmpS4 base arr P' hd (by rw [hmem3']; exact hmA),
    fun base arr hd hmA => hmp4 base arr hd (by rw [hmem3']; exact hmA),
    fun addr v hd hnoA hr => hothM4 addr v hd hnoA (by rw [hmem3']; exact hr)⟩

/-- Body execution theorem for `ixmp_ntt_dif_r4_avx512` stopping at `difR4AvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_dif_r4_avx512_body {PB PP : Nat → Prop}
    (textBase bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size)
    (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size) (hszStk : stkInit.size = 6)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArrayS st0.core.memory bPtr buf PB) (hwB : MemWritableP st0.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st0.core.memory pPtr pows PP)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (st0.core.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_dif_r4_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat difR4AvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArrayS stR.core.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) PB ∧
      MemArrayS stR.core.memory pPtr pows PP ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok rv) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrsp0_lo : 48 ≤ rsp0.toNat := hrspLo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := sub_u64_exact rsp0 48 hrspLo
  have hdisjStkB' : DisjointRangesPL bPtr buf.size PB stkBase 7 := hdisjStkB
  have hdisjBStk6 : DisjointRangesPL bPtr buf.size PB stkBase 6 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : DisjointRangesPL bPtr buf.size PB rsp0 1 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 := #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
    st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let params : Array UInt64 := #[q, q2, J, Jq, UInt64.ofNat step2]
  let vecCnt := rem0 / 8; let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp
  let s1w := UInt64.ofNat step2 <<< (3 : UInt8).toUInt64
  let s2w := s1w + s1w; let s3w := s2w + s1w
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ vecCnt),
      let j := j0 + 8 * (vecCnt - r)
      let idx := idx0 + (8 * (vecCnt - r)) * step2
      have hmul : (8 * (vecCnt - r)) * step2 + (8 * r + tailCnt) * step2 = rem0 * step2 := by
        rw [← Nat.add_mul, show 8 * (vecCnt - r) + (8 * r + tailCnt) = rem0 by omega]
      difFwdR4Inner q q2 J Jq cur pows m j idx step2 (8 * r + tailCnt) hs2 (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) ∧
      c.readReg .rcx = s1w ∧ c.readReg .r10 = s2w ∧ c.readReg .r11 = s3w ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat rem0 ∧
      c.readReg .rdx = UInt64.ofNat r ∧ c.readReg .rsp = stkBase ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm27) k = J) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm28) k = Jq) ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size),
      let j := j0 + 8 * vecCnt
      let idx := idx0 + (8 * vecCnt) * step2
      have hmul : (8 * vecCnt) * step2 + tailCnt * step2 = rem0 * step2 := by rw [← Nat.add_mul, hremEq]
      difFwdR4Inner q q2 J Jq cur pows m j idx step2 tailCnt hs2 (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat rem0 ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ tailCnt),
      let j := j0 + 8 * vecCnt + (tailCnt - r)
      let idx := idx0 + (8 * vecCnt + (tailCnt - r)) * step2
      have hmul : (8 * vecCnt + (tailCnt - r)) * step2 + r * step2 = rem0 * step2 := by
        rw [← Nat.add_mul, show 8 * vecCnt + (tailCnt - r) + r = rem0 by omega]
      difFwdR4Inner q q2 J Jq cur pows m j idx step2 r hs2 (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * idx) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (idx + idx)) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (idx + idx + idx)) ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat r ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core c ∧ MemArrayS c.memory bPtr resArr PB ∧ MemArrayS c.memory pPtr pows PP ∧
    (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    difR4AvxKernel.run_body_spec difR4Avx_valid difR4Avx_linE difR4Avx_linB8 difR4Avx_linTC difR4Avx_linB1 difR4Avx_linD
      difR4Avx_lenE difR4Avx_lenB8 difR4Avx_lenTC difR4Avx_lenB1 difR4Avx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        obtain ⟨ripP, mP, hpush, hstkP, hothP, hmArrP, _, hmArrSP, hwArrPP⟩ :=
          exec_push6_ops_S stkInit ⟨st0.core, st0.rip, st0.flags⟩ hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let bsP : ByteEval.State := { core := { st0.core.setReg .rsp stkBase with memory := mP }, rip := ripP, flags := st0.flags }
        have hseqP := execFlatSeq_liftScalar push6_ops st0 bsP hpush
        have hmParP : MemArray bsP.core.memory parPtr params := hmArrP parPtr params hdisjStkPar hmPar
        obtain ⟨bsS, hsetup, _, hmemS, hrdiS, hr12S, hr13S, hr14S, hrsiS, hrbxS, hr15S, hrbpS, hr9S, hr8S, hrspS⟩ :=
          exec_difR4_setup bPtr pPtr parPtr q q2 J Jq m j0 idx0 step2 rem0 (by omega) (by omega) bsP hmParP
            (by simp [bsP, readReg_withMem, readReg_setReg, hrdi])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrsi])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrdx])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrcx])
            (by simp [bsP, readReg_withMem, readReg_setReg, hr8])
            (by simp [bsP, readReg_withMem, readReg_setReg, hr9])
        let stS : Avx512State := { st0 with core := bsS.core, rip := bsS.rip, flags := bsS.flags }
        have hseqS := execFlatSeq_liftScalar difR4_setup { st0 with core := bsP.core, rip := bsP.rip, flags := bsP.flags } bsS hsetup
        have hmParS : MemArray stS.core.memory parPtr params := by change MemArray bsS.core.memory parPtr params; rw [hmemS]; exact hmParP
        obtain ⟨stE, htailE, hzfE, hmemE, hrcxE, hr10E, hr11E, hrdxE, hothE, hzM, hzQ, hzQ2, hzJ, hzJq⟩ :=
          exec_r4Avx_entry_tail parPtr q q2 J Jq step2 rem0 (by omega) stS hrbpS hr8S
            (read64?_memArray_0 hmParS (by simp [params]))
            (read64?_of_memArray hmParS (show 1 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 2 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 3 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 4 < params.size by simp [params]))
        have hmemAll : stE.core.memory = mP := hmemE.trans hmemS
        refine ⟨stE, execFlatSeq_append _ _ (execFlatSeq_append _ _ hseqP hseqS) htailE, hzfE,
          buf, rfl, Nat.le_refl _, difFwdR4Inner_congr' rfl (by omega) (by simp) hremEq,
          by rw [hmemAll]; exact hmArrSP bPtr buf PB hdisjBStk6 hmB,
          by rw [hmemAll]; exact hwArrPP bPtr buf.size PB hwB,
          by rw [hmemAll]; exact hmArrSP pPtr pows PP hdisjStkP hmP,
          by rw [hmemAll]; exact hmParP, by rw [hmemAll]; exact hstkP,
          by rw [hothE .rdi (by decide), hrdiS]; simp,
          by rw [hothE .r12 (by decide), hr12S]; simp,
          by rw [hothE .r13 (by decide), hr13S]; simp,
          by rw [hothE .r14 (by decide), hr14S]; simp,
          by rw [hothE .rsi (by decide), hrsiS]; simp,
          by rw [hothE .rbx (by decide), hrbxS]; simp,
          by rw [hothE .r15 (by decide), hr15S]; simp,
          hrcxE, hr10E, hr11E,
          by rw [hothE .rbp (by decide), hrbpS], by rw [hothE .r9 (by decide), hr9S],
          by rw [hothE .r8 (by decide), hr8S], hrdxE,
          by rw [hothE .rsp (by decide), hrspS]; simp [bsP, readReg_withMem, readReg_setReg],
          hzM, hzQ, hzQ2, hzJ, hzJq,
          fun rv hrv => by rw [hmemAll]; exact hothP rsp0 rv (Or.inl (by change stkBase.toNat + 48 ≤ rsp0.toNat; omega)) hrspAl hrspNo hrv⟩)
      -- hvecBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrcxC, hr10C, hr11C,
          hrbpC, hr9C, hr8C, hrdxC, hrspC, hzM, hzQ, hzQ2, hzJ, hzJq, hretC⟩
        let j := j0 + 8 * (vecCnt - (r + 1))
        let idx := idx0 + (8 * (vecCnt - (r + 1))) * step2
        have hmulAll : (8 * (vecCnt - (r + 1))) * step2 + (8 * (r + 1) + tailCnt) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * (vecCnt - (r + 1)) + (8 * (r + 1) + tailCnt) = rem0 by omega]
        have hmul8 : (8 * r + tailCnt + 8) * step2 = (8 * r + tailCnt) * step2 + 8 * step2 := Nat.add_mul _ 8 step2
        have hstep8 : 8 * (3 * step2) < 2 ^ 64 := by
          have : 3 * (8 * step2) ≤ pows.size := by
            have := Nat.mul_le_mul_right step2 (show 8 ≤ 8 * (r + 1) + tailCnt by omega); omega
          omega
        have hs1Eq : s1w = UInt64.ofNat (8 * step2) := u64_ofNat_shl3_eq step2 (by omega)
        have hs2Eq : s2w = UInt64.ofNat (8 * (2 * step2)) := by
          show s1w + s1w = _; rw [hs1Eq, u64_add_ofNat_exact _ _ (by omega)]; congr 1; omega
        have hs3Eq : s3w = UInt64.ofNat (8 * (3 * step2)) := by
          show s2w + s1w = _; rw [hs2Eq, hs1Eq, u64_add_ofNat_exact _ _ (by omega)]; congr 1; omega
        have hPB8 : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k) := fun k hk => by
          have h := hPB (8 * (vecCnt - (r + 1)) + k) (by omega)
          rw [show j + k = j0 + (8 * (vecCnt - (r + 1)) + k) by omega,
              show j + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m by omega,
              show j + m + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m + m by omega,
              show j + m + m + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m + m + m by omega]
          exact h
        have hPP8 : ∀ k < 8, let i := idx + k * step2;
            PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1) := fun k hk => by
          have h := hPP (8 * (vecCnt - (r + 1)) + k) (by omega)
          have hi : idx + k * step2 = idx0 + (8 * (vecCnt - (r + 1)) + k) * step2 := by
            rw [Nat.add_mul]; omega
          dsimp only at h ⊢; rw [hi]; exact h
        obtain ⟨st', v0, v1, v2, v3, hseq, hzf, hv0, hv1, hv2, hv3, hmB', hwB',
          hrdi', hr12', hr13', hr14', hrsi', hrbx', hr15', hrdx', hoth', hpresZ, hmpS', hmp', hothM'⟩ :=
          exec_difR4Avx_body8 bPtr pPtr q q2 J Jq cur pows m j idx step2 (r + 1) hs2
            (by omega) (by have := Nat.mul_le_mul_right step2 (show 8 ≤ 8 * (r + 1) + tailCnt by omega); omega) (by omega)
            hPB8 hPP8 hq2Pos st hmBC (by rw [hsz]; exact hwBC) hmPC
            hrdiC hr12C hr13C hr14C hrsiC hrbxC hr15C
            (hrcxC.trans hs1Eq) (hr10C.trans hs2Eq) (hr11C.trans hs3Eq) hrdxC hzM hzQ hzQ2 hzJ hzJq
        let cur' := setArray8 (setArray8 (setArray8 (setArray8 cur j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3
        have hsz' : cur'.size = buf.size := by simp [cur', size_setArray8, hsz]
        have hjNext : j + 8 = j0 + 8 * (vecCnt - r) := by omega
        have hiNext : idx + 8 * step2 = idx0 + (8 * (vecCnt - r)) * step2 := by
          have : 8 * (vecCnt - r) = 8 * (vecCnt - (r + 1)) + 8 := by omega
          rw [this, Nat.add_mul]; omega
        have hmulNext : (8 * (vecCnt - r)) * step2 + (8 * r + tailCnt) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * (vecCnt - r) + (8 * r + tailCnt) = rem0 by omega]
        have hres' : difFwdR4Inner q q2 J Jq cur' pows m (j0 + 8 * (vecCnt - r)) (idx0 + (8 * (vecCnt - r)) * step2) step2 (8 * r + tailCnt) hs2
            (by omega) (by omega) = resArr := by
          rw [← hres]
          have h1e := difFwdR4Inner_congr' (q := q) (q2 := q2) (J := J) (Jq := Jq) (buf := cur) (buf' := cur) (pows := pows)
            (m := m) (j := j) (j' := j) (idx := idx) (idx' := idx) (step2 := step2)
            (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8) (hs2 := hs2)
            (hb := by omega) (hb' := by omega) (hp := by omega) (hp' := by omega) rfl rfl rfl (by omega)
          rw [h1e, difFwdR4Inner_step8 q q2 J Jq cur pows m j idx step2 (8 * r + tailCnt) v0 v1 v2 v3 hs2 (by omega) (by omega) (by omega) hv0 hv1 hv2 hv3]
          exact difFwdR4Inner_congr' rfl hjNext.symm hiNext.symm rfl
        refine ⟨st', hseq, by simpa using hzf, cur', hsz', by omega, hres',
          hmB', by rw [← hsz]; exact hwB', hmpS' pPtr pows PP (by rw [hsz]; exact hdisjBP) hmPC,
          hmp' parPtr params (by rw [hsz]; exact hdisjBPar) hmParC,
          hmp' stkBase saved (by rw [hsz]; exact hdisjBStk6) hmStkC,
          by rw [hrdi', hjNext], by rw [hr12', hjNext], by rw [hr13', hjNext], by rw [hr14', hjNext],
          by rw [hrsi', hiNext], by rw [hrbx', hiNext], by rw [hr15', hiNext],
          by rw [hoth' .rcx (by decide), hrcxC], by rw [hoth' .r10 (by decide), hr10C],
          by rw [hoth' .r11 (by decide), hr11C], by rw [hoth' .rbp (by decide), hrbpC],
          by rw [hoth' .r9 (by decide), hr9C], by rw [hoth' .r8 (by decide), hr8C],
          by simpa using hrdx', by rw [hoth' .rsp (by decide), hrspC],
          fun k => by rw [show st'.zmms.read .zmm24 = st'.readZmm .zmm24 from rfl, hpresZ .zmm24 (by decide)]; exact hzM k,
          fun k => by rw [show st'.zmms.read .zmm25 = st'.readZmm .zmm25 from rfl, hpresZ .zmm25 (by decide)]; exact hzQ k,
          fun k => by rw [show st'.zmms.read .zmm26 = st'.readZmm .zmm26 from rfl, hpresZ .zmm26 (by decide)]; exact hzQ2 k,
          fun k => by rw [show st'.zmms.read .zmm27 = st'.readZmm .zmm27 from rfl, hpresZ .zmm27 (by decide)]; exact hzJ k,
          fun k => by rw [show st'.zmms.read .zmm28 = st'.readZmm .zmm28 from rfl, hpresZ .zmm28 (by decide)]; exact hzJq k,
          fun rv hrv => hothM' rsp0 rv (by rw [hsz]; exact hdisjRet) hrspNo (hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, _, _, _,
          hrbpC, hr9C, hr8C, _, hrspC, _, _, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          by simpa using hrdiC, by simpa using hr12C, by simpa using hr13C, by simpa using hr14C,
          by simpa using hrsiC, by simpa using hrbxC, by simpa using hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩
        let c1 := st.core.setReg .r8 (UInt64.ofNat tailCnt)
        let st1 : Avx512State :=
          { st with
            core := c1
            rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r8, .imm 7]).encode.length
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq difR4AvxKernel.tailCheck st = .ok st1 := by
          unfold difR4AvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .r8 7 st
            rw [hr8C, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        have hmem1 : st1.core.memory = st.core.memory := rfl
        have hcore1 : st1.core = c1 := rfl
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by rw [hmem1]; exact hmBC, by rw [hmem1]; exact hwBC, by rw [hmem1]; exact hmPC,
          by rw [hmem1]; exact hmParC, by rw [hmem1]; exact hmStkC,
          by rw [hcore1]; simp [c1, readReg_setReg, hrdiC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr12C],
          by rw [hcore1]; simp [c1, readReg_setReg, hr13C],
          by rw [hcore1]; simp [c1, readReg_setReg, hr14C],
          by rw [hcore1]; simp [c1, readReg_setReg, hrsiC],
          by rw [hcore1]; simp [c1, readReg_setReg, hrbxC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr15C],
          by rw [hcore1]; simp [c1, readReg_setReg, hrbpC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr9C],
          by rw [hcore1]; simp [c1, readReg_setReg],
          by rw [hcore1]; simp [c1, readReg_setReg, hrspC],
          by rw [hmem1]; exact hretC⟩)
      -- htailBody (reuses NttScalar.exec_difR4_part1/2/3 directly!)
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩
        let j := j0 + 8 * vecCnt + (tailCnt - (r + 1))
        let idx := idx0 + (8 * vecCnt + (tailCnt - (r + 1))) * step2
        have hmulAll : (8 * vecCnt + (tailCnt - (r + 1))) * step2 + (r + 1) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * vecCnt + (tailCnt - (r + 1)) + (r + 1) = rem0 by omega]
        have hstepMul : (r + 1) * step2 = r * step2 + step2 := Nat.succ_mul r step2
        have hPBt : PB j ∧ PB (j + m) ∧ PB (j + m + m) ∧ PB (j + m + m + m) := by
          have h := hPB (8 * vecCnt + (tailCnt - (r + 1))) (by omega)
          rw [show j = j0 + (8 * vecCnt + (tailCnt - (r + 1))) by omega]; exact h
        have hPPt := hPP (8 * vecCnt + (tailCnt - (r + 1))) (by omega)
        obtain ⟨bs1, hs1, hmem1, hr11_1, hrax_1, hr10_1, hrdx_1, hrdi1, hr12_1, hr13_1, hr14_1,
                hrsi1, hrbx1, hr15_1, hrbp1, hr9_1, hr8_1, hrsp1⟩ :=
          exec_difR4_part1 bPtr parPtr q q2 J Jq cur m j step2 (by omega) hPBt ⟨st.core, st.rip, st.flags⟩
            hmBC hmParC hrdiC hr12C hr13C hr14C hrbpC hr9C
        obtain ⟨bs2, hs2', hmB2, hwB2, hmP2, hmPar2, hrdi2, hr12_2, hr13_2, hr14_2,
                hrsi2, hrbx2, hr15_2, hrbp2, hr9_2, hr8_2, hrsp2, hmp2, hoth2⟩ :=
          exec_difR4_part2 bPtr pPtr parPtr q q2 J Jq _ _ _ _ cur pows m j idx step2 hmPos
            (by omega) (by omega) hPBt hPPt (by rw [hsz]; exact hdisjBP) (by rw [hsz]; exact hdisjBPar) bs1
            (by rw [hmem1]; exact hmBC) (by rw [hmem1, hsz]; exact hwBC)
            (by rw [hmem1]; exact hmPC) (by rw [hmem1]; exact hmParC)
            hr11_1 hr10_1 hrax_1 hrdx_1 (hrdi1.trans hrdiC) (hr12_1.trans hr12C) (hr13_1.trans hr13C)
            (hr14_1.trans hr14C) (hrsi1.trans hrsiC) (hrbx1.trans hrbxC) (hr15_1.trans hr15C) hrbp1 hr9_1
        obtain ⟨bs3, hs3, hzf3, hmem3, hrdi3, hr12_3, hr13_3, hr14_3,
                hrsi3, hrbx3, hr15_3, hrbp3, hr9_3, hr8_3, hrsp3⟩ :=
          exec_difR4_part3 bPtr pPtr parPtr q q2 J Jq m j idx step2 (r + 1) (by omega) (by omega) (by omega) bs2
            hmPar2 (hrdi2.trans (hrdi1.trans hrdiC)) (hr12_2.trans (hr12_1.trans hr12C))
            (hr13_2.trans (hr13_1.trans hr13C)) (hr14_2.trans (hr14_1.trans hr14C))
            (hrsi2.trans (hrsi1.trans hrsiC)) (hrbx2.trans (hrbx1.trans hrbxC))
            (hr15_2.trans (hr15_1.trans hr15C)) hrbp2 hr9_2 (hr8_2.trans (hr8_1.trans hr8C))
        have hsc := execScalarSeq_append _ _ (execScalarSeq_append _ _ hs1 hs2') hs3
        have hjNext : j + 1 = j0 + 8 * vecCnt + (tailCnt - r) := by omega
        have hiNext : idx + step2 = idx0 + (8 * vecCnt + (tailCnt - r)) * step2 := by
          have : 8 * vecCnt + (tailCnt - r) = (8 * vecCnt + (tailCnt - (r + 1))) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        have hmStk3 : MemArray bs3.core.memory stkBase saved := by
          rw [hmem3]; exact hmp2 stkBase saved (by rw [hsz]; exact hdisjBStk6) (by rw [hmem1]; exact hmStkC)
        refine ⟨{ st with core := bs3.core, rip := bs3.rip, flags := bs3.flags },
          execFlatSeq_liftScalar difR4Kernel.body st bs3 hsc, by simpa using hzf3,
          _, ?_, by omega, ?_,
          by rw [hmem3]; exact hmB2, by rw [hmem3, ← hsz]; exact hwB2,
          by rw [hmem3]; exact hmP2, by rw [hmem3]; exact hmPar2, hmStk3,
          by rw [hrdi3, hjNext], by rw [hr12_3, hjNext], by rw [hr13_3, hjNext], by rw [hr14_3, hjNext],
          by rw [hrsi3, hiNext], by rw [hrbx3, hiNext], by rw [hr15_3, hiNext],
          hrbp3, hr9_3, by simpa using hr8_3, hrsp3.trans (hrsp2.trans (hrsp1.trans hrspC)),
          fun rv hrv => by rw [hmem3]; exact hoth2 rsp0 rv (by rw [hsz]; exact hdisjRet) hrspAl (by rw [hmem1]; exact hretC rv hrv)⟩
        · simp [hsz]
        · rw [← hres]; dsimp only [difFwdR4Inner]
          exact difFwdR4Inner_congr' rfl hjNext.symm hiNext.symm rfl)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hmBC, _, hmPC, _, hmStkC, _, _, _, _, _, _, _, _, _, _, hrspC, hretC⟩
        have hcurEq : cur = resArr := by simpa [difFwdR4Inner] using hres
        obtain ⟨stR, hpop, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_vzeroupper_pop6 (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD hrspLo hrspNo hrspC hmStkC
        refine ⟨stR, hpop, hrspR,
          ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR, ← hcurEq]; exact hmBC, by rw [hmemR]; exact hmPC,
          fun rv hrv => by rw [hmemR]; exact hretC rv hrv⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2⟩

/-- **Unconditional Theorem (`ixmp_ntt_dif_r4_avx512` refines `NttFast.difFwdR4Inner`)**:
Full 8-wide AVX-512 + scalar-tail machine-code refinement over `IxCC.X86.IxMP.mixedRun`, requiring ONLY `q2 ≠ 0`! -/
theorem ixmp_ntt_dif_r4_avx512_refines_uncond
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size)
    (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) ∧
      MemArray coreR.memory pPtr pows := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmBR, hmPR, hretPres⟩ :=
    ixmp_ntt_dif_r4_avx512_body (PB := fun _ => True) (PP := fun _ => True)
      textBase bPtr pPtr parPtr q q2 J Jq buf pows stkInit m j0 idx0 step2 rem0
      hmPos hremM hs2 hb hp hszStk
      (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      hq2Pos hdisjBP (hdisjBPar.toPL hmB.noWrap) st0 hrip0 hmB.toS hwB.toP hmP.toS hmPar
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk
      (hdisjStkB.toPL hmB.noWrap) (hdisjStkP.toPL_symm hmP.noWrap) hdisjStkPar
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    difR4AvxKernel.finish_ret difR4Avx_valid difR4Avx_lenE difR4Avx_lenB8 difR4Avx_lenTC difR4Avx_lenB1 difR4Avx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hmBR.toMemArray, hmPR.toMemArray⟩

theorem ixmp_ntt_dif_r4_avx512_refines_U32_uncond
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat) (hremM : rem0 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hp : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ pows.size) (hp32 : 3 * (idx0.toNat + rem0 * step2.toNat) < 2 ^ 32)
    (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hb32 hp hp32) ∧
      MemArray coreR.memory pPtr pows := by
  rw [difFwdR4InnerU32_eq]
  exact ixmp_ntt_dif_r4_avx512_refines_uncond textBase retAddr bPtr pPtr parPtr q q2 J Jq buf pows stkInit
    m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hremM hs2 hb hp hszStk hq2Pos
    hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-- **Theorem (`ixmp_ntt_dif_r4_avx512` refines `NttFast.difFwdR4Inner`)**:
Full 8-wide AVX-512 + scalar-tail machine-code refinement over `IxCC.X86.IxMP.mixedRun`. -/
theorem ixmp_ntt_dif_r4_avx512_refines
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size)
    (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size) (hszStk : stkInit.size = 6)
    (hq2 : q2.toNat = 2 * q.toNat) (_hq4 : 4 * q.toNat < 2 ^ 64)
    (hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) ∧
      MemArray coreR.memory pPtr pows :=
  ixmp_ntt_dif_r4_avx512_refines_uncond textBase retAddr bPtr pPtr parPtr q q2 J Jq buf pows stkInit
    m j0 idx0 step2 rem0 hmPos hremM hs2 hb hp hszStk
    (by have := hbufLt 0 (by omega); omega) hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar
    hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-- Corollary refining `NttFast.difFwdR4InnerU32`. -/
theorem ixmp_ntt_dif_r4_avx512_refines_U32
    (textBase retAddr bPtr pPtr parPtr q q2 J Jq : Word)
    (buf pows stkInit : Array UInt64) (m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat) (hremM : rem0 ≤ m.toNat) (hs2 : 2 ≤ step2.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hp : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ pows.size) (hp32 : 3 * (idx0.toNat + rem0 * step2.toNat) < 2 ^ 32)
    (hszStk : stkInit.size = 6)
    (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 5)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 5)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdR4InnerU32 q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hb32 hp hp32) ∧
      MemArray coreR.memory pPtr pows := by
  rw [difFwdR4InnerU32_eq]
  exact ixmp_ntt_dif_r4_avx512_refines textBase retAddr bPtr pPtr parPtr q q2 J Jq buf pows stkInit
    m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hremM hs2 hb hp hszStk hq2 hq4 hbufLt
    hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-! ## 4. Kernel 6: `ixmp_ntt_dit_r4_avx512` -/

def ditR4Avx_loadTw : List FlatInstr :=
  load8Pairs_sub_zmm .zmm8  .zmm9  .zmm16 .zmm17 .rsi .rcx ++
  load8Pairs_sub_zmm .zmm10 .zmm11 .zmm16 .zmm17 .rbx .r10 ++
  load8Pairs_sub_zmm .zmm12 .zmm13 .zmm16 .zmm17 .r15 .r11

def ditR4Avx_loadMul : List FlatInstr :=
  r4Avx_load4 ++
  mulShoup_zmm .zmm1 .zmm1 .zmm10 .zmm11 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++
  mulShoup_zmm .zmm2 .zmm2 .zmm8  .zmm9  .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++
  mulShoup_zmm .zmm3 .zmm3 .zmm12 .zmm13 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21

def ditR4Avx_stage2 : List FlatInstr :=
  butterfly2_zmm .zmm4 .zmm5 .zmm0 .zmm1 .zmm26 .zmm16 .zmm17 ++
  add2Q_zmm .zmm6 .zmm2 .zmm3 .zmm26 .zmm16 .zmm17 ++ [
    .avx512 (.vpaddq .zmm16 .zmm2 .zmm26),
    .avx512 (.vpsubq .zmm7 .zmm16 .zmm3)
  ] ++
  mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++
  butterfly2_zmm .zmm0 .zmm2 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 ++
  butterfly2_zmm .zmm1 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17

/-- SysV ABI: `void ixmp_ntt_dit_r4_avx512(uint64_t* buf_j0, const uint64_t* pows, uint64_t m,
uint64_t idx, uint64_t rem, const uint64_t* params)` (`params = [q, q2, iJ, iJq, step2, twoN]`). -/
def ditR4AvxKernel : TwoLoopAvxKernel :=
  { entry := liftScalar push6_ops ++ liftScalar ditR4_setup ++ r4Avx_entry_tail
    body8 := ditR4Avx_loadTw ++ ditR4Avx_loadMul ++ ditR4Avx_stage2 ++ r4Avx_store4_step
    tailCheck := [.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r8, .imm 7]]
    body1 := liftScalar ditR4Kernel.body
    done  := [.avx512 .vzeroupper] ++ liftScalar pop6_ops }

def ixmp_ntt_dit_r4_avx512_prog : List FlatInstr := ditR4AvxKernel.prog
def ixmp_ntt_dit_r4_avx512_bytes : ByteArray := ditR4AvxKernel.bytes

private theorem ditR4Avx_valid : ditR4AvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem ditR4Avx_linE  : ditR4AvxKernel.entry.all isLinearFlat = true := by decide
private theorem ditR4Avx_linB8 : ditR4AvxKernel.body8.all isLinearFlat = true := by decide
private theorem ditR4Avx_linTC : ditR4AvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem ditR4Avx_linB1 : ditR4AvxKernel.body1.all isLinearFlat = true := by decide
private theorem ditR4Avx_linD  : ditR4AvxKernel.done.all isLinearFlat = true := by decide
private theorem ditR4Avx_lenE  : (encodeFlatList ditR4AvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem ditR4Avx_lenB8 : (encodeFlatList ditR4AvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem ditR4Avx_lenTC : (encodeFlatList ditR4AvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem ditR4Avx_lenB1 : (encodeFlatList ditR4AvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem ditR4Avx_lenD  : (encodeFlatList ditR4AvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_ditR4Avx_loadTw {PP : Nat → Prop}
    (pPtr : Word) (pows : Array UInt64) (twoN idx step2 : Nat)
    (hpHi : twoN ≤ pows.size) (hpLo : 3 * (idx + 8 * step2) ≤ twoN) (hidx : 2 ≤ idx)
    (hPP : ∀ k < 8, let i := idx + k * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat (8 * step2))
    (hr10 : st.core.readReg .r10 = UInt64.ofNat (8 * (2 * step2)))
    (hr11 : st.core.readReg .r11 = UInt64.ofNat (8 * (3 * step2))) :
    ∃ st', execFlatSeq ditR4Avx_loadTw st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - (idx + 8 * step2))) ∧
      st'.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - ((idx + 8 * step2) + (idx + 8 * step2)))) ∧
      st'.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - ((idx + 8 * step2) + (idx + 8 * step2) + (idx + 8 * step2)))) ∧
      (∀ g, g ∉ [.rsi, .rbx, .r15] → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm8)  k = pows[twoN - (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm9)  k = pows[twoN - (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm10) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm11) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm12) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm13) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega)) ∧
      (∀ z, z ∉ [.zmm8, .zmm9, .zmm10, .zmm11, .zmm12, .zmm13, .zmm16, .zmm17] → st'.readZmm z = st.readZmm z) := by
  obtain ⟨s1, hs1, hm1, hp1, hg1, hw1, hwq1, hz1⟩ :=
    exec_load8Pairs_sub_zmm_S .zmm8 .zmm9 .zmm16 .zmm17 .rsi .rcx (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows (twoN - idx) step2 (by omega) (by omega)
      (fun k hk => by
        have h := hPP k hk
        rw [show twoN - idx - k * step2 = twoN - (idx + k * step2) by omega]
        exact ⟨h.1, h.2.1⟩)
      st hmP hrsi hrcx
  obtain ⟨s2, hs2', hm2, hp2, hg2, hw2, hwq2, hz2⟩ :=
    exec_load8Pairs_sub_zmm_S .zmm10 .zmm11 .zmm16 .zmm17 .rbx .r10 (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows (twoN - (idx + idx)) (2 * step2) (by omega) (by omega)
      (fun k hk => by
        have h := hPP k hk; have hm := mul_two_step k step2
        rw [show twoN - (idx + idx) - k * (2 * step2) = twoN - ((idx + k * step2) + (idx + k * step2)) by omega]
        exact ⟨h.2.2.1, h.2.2.2.1⟩)
      s1 (by rw [hm1]; exact hmP)
      (by rw [hg1 .rbx (by decide)]; exact hrbx) (by rw [hg1 .r10 (by decide)]; exact hr10)
  obtain ⟨s3, hs3, hm3, hp3, hg3, hw3, hwq3, hz3⟩ :=
    exec_load8Pairs_sub_zmm_S .zmm12 .zmm13 .zmm16 .zmm17 .r15 .r11 (by decide) (by decide) (by decide) (by decide) (by decide)
      pPtr pows (twoN - (idx + idx + idx)) (3 * step2) (by omega) (by omega)
      (fun k hk => by
        have h := hPP k hk; have hm := mul_three_step k step2
        rw [show twoN - (idx + idx + idx) - k * (3 * step2) = twoN - ((idx + k * step2) + (idx + k * step2) + (idx + k * step2)) by omega]
        exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)
      s2 (by rw [hm2, hm1]; exact hmP)
      (by rw [hg2 .r15 (by decide), hg1 .r15 (by decide)]; exact hr15)
      (by rw [hg2 .r11 (by decide), hg1 .r11 (by decide)]; exact hr11)
  have hall : execFlatSeq ditR4Avx_loadTw st = .ok s3 := by
    unfold ditR4Avx_loadTw; exact execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2') hs3
  refine ⟨s3, hall, hm3.trans (hm2.trans hm1),
    by rw [hg3 .rsi (by decide), hg2 .rsi (by decide), hp1]; congr 2; omega,
    by rw [hg3 .rbx (by decide), hp2]; congr 2; omega,
    by rw [hp3]; congr 2; omega,
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rw [hg3 g hg.2.2, hg2 g hg.2.1, hg1 g hg.1],
    fun k => by
      rw [hz3 .zmm8 (by decide) (by decide) (by decide) (by decide), hz2 .zmm8 (by decide) (by decide) (by decide) (by decide), hw1 k]
      exact array_get_congr (by omega),
    fun k => by
      rw [hz3 .zmm9 (by decide) (by decide) (by decide) (by decide), hz2 .zmm9 (by decide) (by decide) (by decide) (by decide), hwq1 k]
      exact array_get_congr (by omega),
    fun k => by
      rw [hz3 .zmm10 (by decide) (by decide) (by decide) (by decide), hw2 k]
      exact array_get_congr (by have := mul_two_step k.val step2; omega),
    fun k => by
      rw [hz3 .zmm11 (by decide) (by decide) (by decide) (by decide), hwq2 k]
      exact array_get_congr (by have := mul_two_step k.val step2; omega),
    fun k => by
      rw [hw3 k]; exact array_get_congr (by have := mul_three_step k.val step2; omega),
    fun k => by
      rw [hwq3 k]; exact array_get_congr (by have := mul_three_step k.val step2; omega),
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      exact (hz3 z hz.2.2.2.2.1 hz.2.2.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2).trans
        ((hz2 z hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2).trans
          (hz1 z hz.1 hz.2.1 hz.2.2.2.2.2.2.1 hz.2.2.2.2.2.2.2))⟩

private theorem exec_ditR4Avx_loadMul {PB : Nat → Prop}
    (bPtr q : Word) (buf pows : Array UInt64) (twoN m j idx step2 : Nat)
    (hj : j + 3 * m + 8 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + 8 * step2) ≤ twoN) (hidx : 2 ≤ idx)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (st : Avx512State) (hmB : MemArrayS st.core.memory bPtr buf PB)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)))
    (hw1  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm8)  k = pows[twoN - (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hwq1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm9)  k = pows[twoN - (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hw2  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm10) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hwq2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm11) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hw3  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm12) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hwq3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm13) k = pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
    (hzM : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q) :
    ∃ st', execFlatSeq ditR4Avx_loadMul st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = buf[j + k.val]'(by omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k =
        mulShoup q (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (buf[j + m + k.val]'(by omega))) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k =
        mulShoup q (pows[twoN - (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (pows[twoN - (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (buf[j + m + m + k.val]'(by omega))) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k =
        mulShoup q (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
          (buf[j + m + m + m + k.val]'(by omega))) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) := by
  obtain ⟨s0, hs0, hreg0, hmem0, hfl0, hy0, hy1, hy2, hy3, hp0⟩ :=
    exec_r4Avx_load4 bPtr buf m j hj hPB st hmB hrdi hr12 hr13 hr14
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, ht1, hp1⟩ :=
    exec_mulShoup_zmm .zmm1 .zmm1 .zmm10 .zmm11 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s0
      (fun k => by rw [hp0 .zmm24 (by decide)]; exact hzM k)
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, ht2, hp2⟩ :=
    exec_mulShoup_zmm .zmm2 .zmm2 .zmm8 .zmm9 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s1
      (fun k => by rw [hp1 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm24 (by decide)]; exact hzM k)
  obtain ⟨s3, hs3, hreg3, hmem3, hfl3, ht3, hp3⟩ :=
    exec_mulShoup_zmm .zmm3 .zmm3 .zmm12 .zmm13 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s2
      (fun k => by
        rw [hp2 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hp1 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hp0 .zmm24 (by decide)]; exact hzM k)
  have hall : execFlatSeq ditR4Avx_loadMul st = .ok s3 := by
    unfold ditR4Avx_loadMul
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs0 hs1) hs2) hs3
  refine ⟨s3, hall, hreg3.trans (hreg2.trans (hreg1.trans hreg0)), hmem3.trans (hmem2.trans (hmem1.trans hmem0)),
    hfl3.trans (hfl2.trans (hfl1.trans hfl0)),
    fun k => by
      rw [hp3 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp2 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 .zmm0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hy0 k],
    fun k => by
      rw [hp3 .zmm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp2 .zmm1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht1 k,
          hp0 .zmm25 (by decide), hzQ k, hp0 .zmm10 (by decide), hw2 k, hp0 .zmm11 (by decide), hwq2 k, hy1 k],
    fun k => by
      rw [hp3 .zmm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ht2 k,
          hp1 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm25 (by decide), hzQ k,
          hp1 .zmm8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm8 (by decide), hw1 k,
          hp1 .zmm9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm9 (by decide), hwq1 k,
          hp1 .zmm2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hy2 k],
    fun k => by
      rw [ht3 k,
          hp2 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm25 (by decide), hzQ k,
          hp2 .zmm12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 .zmm12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm12 (by decide), hw3 k,
          hp2 .zmm13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 .zmm13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hp0 .zmm13 (by decide), hwq3 k,
          hp2 .zmm3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hp1 .zmm3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hy3 k],
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        exact (hp3 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          ((hp2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
            ((hp1 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hp0 _ (by decide))))⟩

private theorem exec_ditR4Avx_stage2
    (q q2 iJ iJq : Word) (buf pows : Array UInt64) (twoN m j idx step2 : Nat)
    (hj : j + 3 * m + 8 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + 8 * step2) ≤ twoN) (hidx : 2 ≤ idx)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hy0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm0) k = buf[j + k.val]'(by omega))
    (ht1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm1) k =
      mulShoup q (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (buf[j + m + k.val]'(by omega)))
    (ht2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm2) k =
      mulShoup q (pows[twoN - (idx + k.val * step2)]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (pows[twoN - (idx + k.val * step2) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (buf[j + m + m + k.val]'(by omega)))
    (ht3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm3) k =
      mulShoup q (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2))]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (pows[twoN - ((idx + k.val * step2) + (idx + k.val * step2) + (idx + k.val * step2)) + 1]'(by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega))
        (buf[j + m + m + m + k.val]'(by omega)))
    (hzM   : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ   : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hziJ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = iJ)
    (hziJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = iJq) :
    ∃ st', execFlatSeq ditR4Avx_stage2 st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 0) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 1) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 2) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 3) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) := by
  -- (zmm4, zmm5) = butterfly2(y0, t1) = (a0, a1)
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, ha0, ha1, hp1⟩ :=
    exec_butterfly2_zmm_uncond .zmm4 .zmm5 .zmm0 .zmm1 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos st hzQ2
  -- zmm6 = add2Q(t2, t3) = b0
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, hb0, hp2⟩ :=
    exec_add2Q_zmm_uncond .zmm6 .zmm2 .zmm3 .zmm26 .zmm16 .zmm17 q2 (by decide) (by decide) hq2Pos s1
      (fun k => by rw [hp1 .zmm26 (by decide) (by decide) (by decide) (by decide)]; exact hzQ2 k)
  -- zmm7 = t2 + q2 - t3, then b1 = mulShoup(iJ, iJq, zmm7) -> zmm7
  let v16 := vec512Add64 (s2.readZmm .zmm2) (s2.readZmm .zmm26)
  let v7  := vec512Sub64 v16 (s2.readZmm .zmm3)
  let s3a : Avx512State := { s2.setZmm .zmm16 v16 with rip := s2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm16 .zmm2 .zmm26)).encode.length }
  let s3  : Avx512State := { s3a.setZmm .zmm7 v7 with rip := s3a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm7 .zmm16 .zmm3)).encode.length }
  have hs3 : execFlatSeq [.avx512 (.vpaddq .zmm16 .zmm2 .zmm26), .avx512 (.vpsubq .zmm7 .zmm16 .zmm3)] s2 = .ok s3 := by
    refine execFlatSeq_step (execFlat_vpaddq .zmm16 .zmm2 .zmm26 s2) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpsubq .zmm7 .zmm16 .zmm3 s3a
      have h16 : s3a.readZmm .zmm16 = v16 := by change (s2.zmms.set .zmm16 v16).read .zmm16 = _; rw [ZmmRegisters.read_set_eq]
      have h3  : s3a.readZmm .zmm3 = s2.readZmm .zmm3 := by change (s2.zmms.set .zmm16 v16).read .zmm3 = _; rw [ZmmRegisters.read_set_ne _ (by decide)]; rfl
      rw [h16, h3] at hx; exact hx) (execFlatSeq_nil _)
  have hzmms3 : s3.zmms = (s2.zmms.set .zmm16 v16).set .zmm7 v7 := rfl
  have hs3_ne : ∀ z, z ≠ .zmm7 → z ≠ .zmm16 → s3.readZmm z = s2.readZmm z := fun z h1 h2 => by
    change s3.zmms.read z = s2.zmms.read z; rw [hzmms3, ZmmRegisters.read_set_ne _ h1, ZmmRegisters.read_set_ne _ h2]
  have hs2_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s2.readZmm z = st.readZmm z := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp2 _ (by decide) (by decide) (by decide)).trans (hp1 _ (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s4, hs4, hreg4, hmem4, hfl4, hb1, hp4⟩ :=
    exec_mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s3
      (fun k => by rw [hs3_ne .zmm24 (by decide) (by decide), hs2_c .zmm24 (by decide)]; exact hzM k)
  have hs4_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s4.readZmm z = st.readZmm z := by
    intro z hz; have hz' := hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
    rcases hz' with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((hs3_ne _ (by decide) (by decide)).trans (hs2_c _ (by decide)))
  have hs4_a0 : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm4) k = add2Q q2 (lane64_512 (st.readZmm .zmm0) k) (lane64_512 (st.readZmm .zmm1) k) :=
    fun k => by rw [hp4 .zmm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs3_ne .zmm4 (by decide) (by decide), hp2 .zmm4 (by decide) (by decide) (by decide), ha0 k]
  have hs4_a1 : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm5) k = sub2Q q2 (lane64_512 (st.readZmm .zmm0) k) (lane64_512 (st.readZmm .zmm1) k) :=
    fun k => by rw [hp4 .zmm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs3_ne .zmm5 (by decide) (by decide), hp2 .zmm5 (by decide) (by decide) (by decide), ha1 k]
  have hs4_b0 : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm6) k = add2Q q2 (lane64_512 (st.readZmm .zmm2) k) (lane64_512 (st.readZmm .zmm3) k) :=
    fun k => by rw [hp4 .zmm6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hs3_ne .zmm6 (by decide) (by decide), hb0 k,
      hp1 .zmm2 (by decide) (by decide) (by decide) (by decide), hp1 .zmm3 (by decide) (by decide) (by decide) (by decide)]
  have hs4_b1 : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm7) k = mulShoup q iJ iJq (lane64_512 (st.readZmm .zmm2) k + q2 - lane64_512 (st.readZmm .zmm3) k) :=
    fun k => by
      rw [hb1 k, hs3_ne .zmm25 (by decide) (by decide), hs2_c .zmm25 (by decide), hzQ k,
          hs3_ne .zmm27 (by decide) (by decide), hs2_c .zmm27 (by decide), hziJ k,
          hs3_ne .zmm28 (by decide) (by decide), hs2_c .zmm28 (by decide), hziJq k,
          show s3.readZmm .zmm7 = v7 by change s3.zmms.read .zmm7 = _; rw [hzmms3, ZmmRegisters.read_set_eq],
          lane64_vpsubq, lane64_vpaddq,
          hp2 .zmm2 (by decide) (by decide) (by decide), hp1 .zmm2 (by decide) (by decide) (by decide) (by decide),
          hp2 .zmm26 (by decide) (by decide) (by decide), hp1 .zmm26 (by decide) (by decide) (by decide) (by decide), hzQ2 k,
          hp2 .zmm3 (by decide) (by decide) (by decide), hp1 .zmm3 (by decide) (by decide) (by decide) (by decide)]
  -- (zmm0, zmm2) = butterfly2(a0, b0) = (v0, v2)
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hv0, hv2, hp5⟩ :=
    exec_butterfly2_zmm_uncond .zmm0 .zmm2 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s4
      (fun k => by rw [hs4_c .zmm26 (by decide)]; exact hzQ2 k)
  -- (zmm1, zmm3) = butterfly2(a1, b1) = (v1, v3)
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hv1, hv3, hp6⟩ :=
    exec_butterfly2_zmm_uncond .zmm1 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s5
      (fun k => by rw [hp5 .zmm26 (by decide) (by decide) (by decide) (by decide), hs4_c .zmm26 (by decide)]; exact hzQ2 k)
  have hall : execFlatSeq ditR4Avx_stage2 st = .ok s6 := by
    unfold ditR4Avx_stage2
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2) hs3) hs4) hs5) hs6
  have hgb1 : ∀ k : Fin 8, buf[j + m + k.val]'(by omega) = buf[j + k.val + m]'(by omega) := fun k => array_get_congr (by omega)
  have hgb2 : ∀ k : Fin 8, buf[j + m + m + k.val]'(by omega) = buf[j + k.val + m + m]'(by omega) := fun k => array_get_congr (by omega)
  have hgb3 : ∀ k : Fin 8, buf[j + m + m + m + k.val]'(by omega) = buf[j + k.val + m + m + m]'(by omega) := fun k => array_get_congr (by omega)
  refine ⟨s6, hall, hreg6.trans (hreg5.trans (hreg4.trans (hreg2.trans hreg1))),
    hmem6.trans (hmem5.trans (hmem4.trans (hmem2.trans hmem1))),
    hfl6.trans (hfl5.trans (hfl4.trans (hfl2.trans hfl1))),
    fun k => by
      rw [hp6 .zmm0 (by decide) (by decide) (by decide) (by decide), hv0 k, hs4_a0 k, hs4_b0 k, hy0 k, ht1 k, ht2 k, ht3 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hv1 k, hp5 .zmm5 (by decide) (by decide) (by decide) (by decide), hs4_a1 k,
          hp5 .zmm7 (by decide) (by decide) (by decide) (by decide), hs4_b1 k, hy0 k, ht1 k, ht2 k, ht3 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hp6 .zmm2 (by decide) (by decide) (by decide) (by decide), hv2 k, hs4_a0 k, hs4_b0 k, hy0 k, ht1 k, ht2 k, ht3 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun k => by
      rw [hv3 k, hp5 .zmm5 (by decide) (by decide) (by decide) (by decide), hs4_a1 k,
          hp5 .zmm7 (by decide) (by decide) (by decide) (by decide), hs4_b1 k, hy0 k, ht1 k, ht2 k, ht3 k, hgb1 k, hgb2 k, hgb3 k]; rfl,
    fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;>
        exact (hp6 _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hp5 _ (by decide) (by decide) (by decide) (by decide)).trans (hs4_c _ (by decide)))⟩

private theorem exec_ditR4Avx_body8 {PB PP : Nat → Prop}
    (bPtr pPtr q q2 iJ iJq : Word) (buf pows : Array UInt64) (twoN m j idx step2 cnt : Nat)
    (hj : j + 3 * m + 8 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx + 8 * step2) ≤ twoN) (hidx : 2 ≤ idx) (hcnt : 1 ≤ cnt)
    (hPB : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k))
    (hPP : ∀ k < 8, let i := idx + k * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hmB : MemArrayS st.core.memory bPtr buf PB) (hwB : MemWritableP st.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st.core.memory pPtr pows PP)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr12 : st.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)))
    (hr13 : st.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)))
    (hr14 : st.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)))
    (hrsi : st.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)))
    (hrbx : st.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))))
    (hr15 : st.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))))
    (hrcx : st.core.readReg .rcx = UInt64.ofNat (8 * step2))
    (hr10 : st.core.readReg .r10 = UInt64.ofNat (8 * (2 * step2)))
    (hr11 : st.core.readReg .r11 = UInt64.ofNat (8 * (3 * step2)))
    (hrdx : st.core.readReg .rdx = UInt64.ofNat cnt)
    (hzM   : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ   : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hziJ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = iJ)
    (hziJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = iJq) :
    ∃ (st' : Avx512State) (v0 v1 v2 v3 : Vec512),
      execFlatSeq ditR4AvxKernel.body8 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ k : Fin 8, lane64_512 v0 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 0) ∧
      (∀ k : Fin 8, lane64_512 v1 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 1) ∧
      (∀ k : Fin 8, lane64_512 v2 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 2) ∧
      (∀ k : Fin 8, lane64_512 v3 k = ditR4Cell q q2 iJ iJq buf pows twoN m (j + k.val) (idx + k.val * step2) (by omega) hpHi
        (by have := Nat.mul_le_mul_right step2 (show k.val ≤ 8 by omega); omega) (by omega) 3) ∧
      MemArrayS st'.core.memory bPtr (setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3) PB ∧
      MemWritableP st'.core.memory bPtr buf.size PB ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 8)) ∧
      st'.core.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + 8 + m)) ∧
      st'.core.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m)) ∧
      st'.core.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + 8 + m + m + m)) ∧
      st'.core.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - (idx + 8 * step2))) ∧
      st'.core.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - ((idx + 8 * step2) + (idx + 8 * step2)))) ∧
      st'.core.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - ((idx + 8 * step2) + (idx + 8 * step2) + (idx + 8 * step2)))) ∧
      st'.core.readReg .rdx = UInt64.ofNat (cnt - 1) ∧
      (∀ g, g ∉ [.rdi, .r12, .r13, .r14, .rsi, .rbx, .r15, .rdx] → st'.core.readReg g = st.core.readReg g) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) ∧
      (∀ base arr (P' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr P' → MemArrayS st'.core.memory base arr P') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size PB base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size PB addr 1 →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  obtain ⟨s1, hs1, hmem1, hrsi1, hrbx1, hr15_1, hoth1, hw1, hwq1, hw2, hwq2, hw3, hwq3, hp1⟩ :=
    exec_ditR4Avx_loadTw pPtr pows twoN idx step2 hpHi hpLo hidx hPP st hmP hrsi hrbx hr15 hrcx hr10 hr11
  have hs1_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s1.readZmm z = st.readZmm z := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact hp1 _ (by decide)
  obtain ⟨s2, hs2, hreg2, hmem2, _, hy0, ht1, ht2, ht3, hp2⟩ :=
    exec_ditR4Avx_loadMul bPtr q buf pows twoN m j idx step2 hj hpHi hpLo hidx hPB s1 (by rw [hmem1]; exact hmB)
      (by rw [hoth1 .rdi (by decide)]; exact hrdi) (by rw [hoth1 .r12 (by decide)]; exact hr12)
      (by rw [hoth1 .r13 (by decide)]; exact hr13) (by rw [hoth1 .r14 (by decide)]; exact hr14)
      hw1 hwq1 hw2 hwq2 hw3 hwq3
      (fun k => by rw [hs1_c .zmm24 (by decide)]; exact hzM k)
      (fun k => by rw [hs1_c .zmm25 (by decide)]; exact hzQ k)
  have hs2_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s2.readZmm z = st.readZmm z :=
    fun z hz => (hp2 z hz).trans (hs1_c z hz)
  obtain ⟨s3, hs3, hreg3, hmem3, _, hv0, hv1, hv2, hv3, hp3⟩ :=
    exec_ditR4Avx_stage2 q q2 iJ iJq buf pows twoN m j idx step2 hj hpHi hpLo hidx hq2Pos s2
      hy0 ht1 ht2 ht3
      (fun k => by rw [hs2_c .zmm24 (by decide)]; exact hzM k)
      (fun k => by rw [hs2_c .zmm25 (by decide)]; exact hzQ k)
      (fun k => by rw [hs2_c .zmm26 (by decide)]; exact hzQ2 k)
      (fun k => by rw [hs2_c .zmm27 (by decide)]; exact hziJ k)
      (fun k => by rw [hs2_c .zmm28 (by decide)]; exact hziJq k)
  have hreg3' : ∀ g, s3.core.readReg g = s1.core.readReg g := fun g => by unfold Core.readReg; rw [hreg3, hreg2]
  have hmem3' : s3.core.memory = st.core.memory := hmem3.trans (hmem2.trans hmem1)
  obtain ⟨s4, hs4, hzf4, hm4, hw4, hrdi4, hr12_4, hr13_4, hr14_4, hrdx4, hoth4, hzmms4, hmpS4, hmp4, hothM4⟩ :=
    exec_r4Avx_store4_step bPtr buf m j cnt hj hcnt hPB s3 (by rw [hmem3']; exact hmB) (by rw [hmem3']; exact hwB)
      (by rw [hreg3', hoth1 .rdi (by decide)]; exact hrdi)
      (by rw [hreg3', hoth1 .r12 (by decide)]; exact hr12)
      (by rw [hreg3', hoth1 .r13 (by decide)]; exact hr13)
      (by rw [hreg3', hoth1 .r14 (by decide)]; exact hr14)
      (by rw [hreg3', hoth1 .rdx (by decide)]; exact hrdx)
  refine ⟨s4, s3.readZmm .zmm0, s3.readZmm .zmm1, s3.readZmm .zmm2, s3.readZmm .zmm3,
    execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2) hs3) hs4,
    hzf4, hv0, hv1, hv2, hv3, hm4, hw4, hrdi4, hr12_4, hr13_4, hr14_4,
    by rw [hoth4 .rsi (by decide), hreg3', hrsi1],
    by rw [hoth4 .rbx (by decide), hreg3', hrbx1],
    by rw [hoth4 .r15 (by decide), hreg3', hr15_1],
    hrdx4,
    fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
      rcases hg with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      rw [hoth4 g (by simp [h1, h2, h3, h4, h8]), hreg3', hoth1 g (by simp [h5, h6, h7])],
    fun z hz => by unfold Avx512State.readZmm; rw [hzmms4]; exact (hp3 z hz).trans (hs2_c z hz),
    fun base arr P' hd hmA => hmpS4 base arr P' hd (by rw [hmem3']; exact hmA),
    fun base arr hd hmA => hmp4 base arr hd (by rw [hmem3']; exact hmA),
    fun addr v hd hnoA hr => hothM4 addr v hd hnoA (by rw [hmem3']; exact hr)⟩

/-- Body execution theorem for `ixmp_ntt_dit_r4_avx512` stopping at `ditR4AvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_dit_r4_avx512_body {PB PP : Nat → Prop}
    (textBase bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0) (hszStk : stkInit.size = 6)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 6)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArrayS st0.core.memory bPtr buf PB) (hwB : MemWritableP st0.core.memory bPtr buf.size PB)
    (hmP : MemArrayS st0.core.memory pPtr pows PP)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (st0.core.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_dit_r4_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat ditR4AvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArrayS stR.core.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) PB ∧
      MemArrayS stR.core.memory pPtr pows PP ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok rv) := by
  have hnoB := hmB.noWrap; have hnoP := hmP.noWrap
  let rsp0 := st0.core.readReg .rsp; let stkBase := rsp0 - 48
  have hrsp0_lo : 48 ≤ rsp0.toNat := hrspLo
  have hstkToNat : stkBase.toNat = rsp0.toNat - 48 := sub_u64_exact rsp0 48 hrspLo
  have hdisjStkB' : DisjointRangesPL bPtr buf.size PB stkBase 7 := hdisjStkB
  have hdisjBStk6 : DisjointRangesPL bPtr buf.size PB stkBase 6 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl h
    · exact Or.inr (by omega)
  have hdisjRet : DisjointRangesPL bPtr buf.size PB rsp0 1 := by
    intro i hi hp; rcases hdisjStkB' i hi hp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let saved : Array UInt64 := #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
    st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  let params : Array UInt64 := #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN]
  let vecCnt := rem0 / 8; let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos
  let s1w := UInt64.ofNat step2 <<< (3 : UInt8).toUInt64
  let s2w := s1w + s1w; let s3w := s2w + s1w
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ vecCnt),
      let j := j0 + 8 * (vecCnt - r)
      let idx := idx0 + (8 * (vecCnt - r)) * step2
      have hmul : (8 * (vecCnt - r)) * step2 + (8 * r + tailCnt) * step2 = rem0 * step2 := by
        rw [← Nat.add_mul, show 8 * (vecCnt - r) + (8 * r + tailCnt) = rem0 by omega]
      ditInvR4Inner q q2 iJ iJq cur pows twoN m j idx step2 (8 * r + tailCnt) (by omega) hpHi (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) ∧
      c.readReg .rcx = s1w ∧ c.readReg .r10 = s2w ∧ c.readReg .r11 = s3w ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat rem0 ∧
      c.readReg .rdx = UInt64.ofNat r ∧ c.readReg .rsp = stkBase ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm27) k = iJ) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm28) k = iJq) ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size),
      let j := j0 + 8 * vecCnt
      let idx := idx0 + (8 * vecCnt) * step2
      have hmul : (8 * vecCnt) * step2 + tailCnt * step2 = rem0 * step2 := by rw [← Nat.add_mul, hremEq]
      ditInvR4Inner q q2 iJ iJq cur pows twoN m j idx step2 tailCnt (by omega) hpHi (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat rem0 ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ tailCnt),
      let j := j0 + 8 * vecCnt + (tailCnt - r)
      let idx := idx0 + (8 * vecCnt + (tailCnt - r)) * step2
      have hmul : (8 * vecCnt + (tailCnt - r)) * step2 + r * step2 = rem0 * step2 := by
        rw [← Nat.add_mul, show 8 * vecCnt + (tailCnt - r) + r = rem0 by omega]
      ditInvR4Inner q q2 iJ iJq cur pows twoN m j idx step2 r (by omega) hpHi (by omega) (by omega) = resArr ∧
      MemArrayS c.memory bPtr cur PB ∧ MemWritableP c.memory bPtr buf.size PB ∧
      MemArrayS c.memory pPtr pows PP ∧ MemArray c.memory parPtr params ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .r12 = bPtr + UInt64.ofNat (8 * (j + m)) ∧
      c.readReg .r13 = bPtr + UInt64.ofNat (8 * (j + m + m)) ∧
      c.readReg .r14 = bPtr + UInt64.ofNat (8 * (j + m + m + m)) ∧
      c.readReg .rsi = pPtr + UInt64.ofNat (8 * (twoN - idx)) ∧
      c.readReg .rbx = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx))) ∧
      c.readReg .r15 = pPtr + UInt64.ofNat (8 * (twoN - (idx + idx + idx))) ∧
      c.readReg .rbp = parPtr ∧ c.readReg .r9 = q2 ∧ c.readReg .r8 = UInt64.ofNat r ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core c ∧ MemArrayS c.memory bPtr resArr PB ∧ MemArrayS c.memory pPtr pows PP ∧
    (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    ditR4AvxKernel.run_body_spec ditR4Avx_valid ditR4Avx_linE ditR4Avx_linB8 ditR4Avx_linTC ditR4Avx_linB1 ditR4Avx_linD
      ditR4Avx_lenE ditR4Avx_lenB8 ditR4Avx_lenTC ditR4Avx_lenB1 ditR4Avx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        obtain ⟨ripP, mP, hpush, hstkP, hothP, hmArrP, _, hmArrSP, hwArrPP⟩ :=
          exec_push6_ops_S stkInit ⟨st0.core, st0.rip, st0.flags⟩ hszStk hrspLo hrspAl hrspNo hmStk hwStk
        let bsP : ByteEval.State := { core := { st0.core.setReg .rsp stkBase with memory := mP }, rip := ripP, flags := st0.flags }
        have hseqP := execFlatSeq_liftScalar push6_ops st0 bsP hpush
        have hmParP : MemArray bsP.core.memory parPtr params := hmArrP parPtr params hdisjStkPar hmPar
        obtain ⟨bsS, hsetup, _, hmemS, hrdiS, hr12S, hr13S, hr14S, hrsiS, hrbxS, hr15S, hrbpS, hr9S, hr8S, hrspS⟩ :=
          exec_ditR4_setup bPtr pPtr parPtr q q2 iJ iJq twoN m j0 idx0 step2 rem0 (by omega) (by omega) (by omega) bsP hmParP
            (by simp [bsP, readReg_withMem, readReg_setReg, hrdi])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrsi])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrdx])
            (by simp [bsP, readReg_withMem, readReg_setReg, hrcx])
            (by simp [bsP, readReg_withMem, readReg_setReg, hr8])
            (by simp [bsP, readReg_withMem, readReg_setReg, hr9])
        let stS : Avx512State := { st0 with core := bsS.core, rip := bsS.rip, flags := bsS.flags }
        have hseqS := execFlatSeq_liftScalar ditR4_setup { st0 with core := bsP.core, rip := bsP.rip, flags := bsP.flags } bsS hsetup
        have hmParS : MemArray stS.core.memory parPtr params := by change MemArray bsS.core.memory parPtr params; rw [hmemS]; exact hmParP
        obtain ⟨stE, htailE, hzfE, hmemE, hrcxE, hr10E, hr11E, hrdxE, hothE, hzM, hzQ, hzQ2, hziJ, hziJq⟩ :=
          exec_r4Avx_entry_tail parPtr q q2 iJ iJq step2 rem0 (by omega) stS hrbpS hr8S
            (read64?_memArray_0 hmParS (by simp [params]))
            (read64?_of_memArray hmParS (show 1 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 2 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 3 < params.size by simp [params]))
            (read64?_of_memArray hmParS (show 4 < params.size by simp [params]))
        have hmemAll : stE.core.memory = mP := hmemE.trans hmemS
        refine ⟨stE, execFlatSeq_append _ _ (execFlatSeq_append _ _ hseqP hseqS) htailE, hzfE,
          buf, rfl, Nat.le_refl _, ditInvR4Inner_congr' rfl (by omega) (by simp) hremEq,
          by rw [hmemAll]; exact hmArrSP bPtr buf PB hdisjBStk6 hmB,
          by rw [hmemAll]; exact hwArrPP bPtr buf.size PB hwB,
          by rw [hmemAll]; exact hmArrSP pPtr pows PP hdisjStkP hmP,
          by rw [hmemAll]; exact hmParP, by rw [hmemAll]; exact hstkP,
          by rw [hothE .rdi (by decide), hrdiS]; simp,
          by rw [hothE .r12 (by decide), hr12S]; simp,
          by rw [hothE .r13 (by decide), hr13S]; simp,
          by rw [hothE .r14 (by decide), hr14S]; simp,
          by rw [hothE .rsi (by decide), hrsiS]; simp,
          by rw [hothE .rbx (by decide), hrbxS]; simp,
          by rw [hothE .r15 (by decide), hr15S]; simp,
          hrcxE, hr10E, hr11E,
          by rw [hothE .rbp (by decide), hrbpS], by rw [hothE .r9 (by decide), hr9S],
          by rw [hothE .r8 (by decide), hr8S], hrdxE,
          by rw [hothE .rsp (by decide), hrspS]; simp [bsP, readReg_withMem, readReg_setReg],
          hzM, hzQ, hzQ2, hziJ, hziJq,
          fun rv hrv => by rw [hmemAll]; exact hothP rsp0 rv (Or.inl (by change stkBase.toNat + 48 ≤ rsp0.toNat; omega)) hrspAl hrspNo hrv⟩)
      -- hvecBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrcxC, hr10C, hr11C,
          hrbpC, hr9C, hr8C, hrdxC, hrspC, hzM, hzQ, hzQ2, hziJ, hziJq, hretC⟩
        let j := j0 + 8 * (vecCnt - (r + 1))
        let idx := idx0 + (8 * (vecCnt - (r + 1))) * step2
        have hmulAll : (8 * (vecCnt - (r + 1))) * step2 + (8 * (r + 1) + tailCnt) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * (vecCnt - (r + 1)) + (8 * (r + 1) + tailCnt) = rem0 by omega]
        have hmul8 : (8 * r + tailCnt + 8) * step2 = (8 * r + tailCnt) * step2 + 8 * step2 := Nat.add_mul _ 8 step2
        have hstep8 : 8 * (3 * step2) < 2 ^ 64 := by
          have : 3 * (8 * step2) ≤ twoN := by
            have := Nat.mul_le_mul_right step2 (show 8 ≤ 8 * (r + 1) + tailCnt by omega); omega
          omega
        have hs1Eq : s1w = UInt64.ofNat (8 * step2) := u64_ofNat_shl3_eq step2 (by omega)
        have hs2Eq : s2w = UInt64.ofNat (8 * (2 * step2)) := by
          show s1w + s1w = _; rw [hs1Eq, u64_add_ofNat_exact _ _ (by omega)]; congr 1; omega
        have hs3Eq : s3w = UInt64.ofNat (8 * (3 * step2)) := by
          show s2w + s1w = _; rw [hs2Eq, hs1Eq, u64_add_ofNat_exact _ _ (by omega)]; congr 1; omega
        have hPB8 : ∀ k < 8, PB (j + k) ∧ PB (j + m + k) ∧ PB (j + m + m + k) ∧ PB (j + m + m + m + k) := fun k hk => by
          have h := hPB (8 * (vecCnt - (r + 1)) + k) (by omega)
          rw [show j + k = j0 + (8 * (vecCnt - (r + 1)) + k) by omega,
              show j + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m by omega,
              show j + m + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m + m by omega,
              show j + m + m + m + k = j0 + (8 * (vecCnt - (r + 1)) + k) + m + m + m by omega]
          exact h
        have hPP8 : ∀ k < 8, let i := idx + k * step2;
            PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
            PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1) := fun k hk => by
          have h := hPP (8 * (vecCnt - (r + 1)) + k) (by omega)
          have hi : idx + k * step2 = idx0 + (8 * (vecCnt - (r + 1)) + k) * step2 := by
            rw [Nat.add_mul]; omega
          dsimp only at h ⊢; rw [hi]; exact h
        obtain ⟨st', v0, v1, v2, v3, hseq, hzf, hv0, hv1, hv2, hv3, hmB', hwB',
          hrdi', hr12', hr13', hr14', hrsi', hrbx', hr15', hrdx', hoth', hpresZ, hmpS', hmp', hothM'⟩ :=
          exec_ditR4Avx_body8 bPtr pPtr q q2 iJ iJq cur pows twoN m j idx step2 (r + 1)
            (by omega) hpHi (by have := Nat.mul_le_mul_right step2 (show 8 ≤ 8 * (r + 1) + tailCnt by omega); omega)
            (by omega) (by omega) hPB8 hPP8 hq2Pos st hmBC (by rw [hsz]; exact hwBC) hmPC
            hrdiC hr12C hr13C hr14C hrsiC hrbxC hr15C
            (hrcxC.trans hs1Eq) (hr10C.trans hs2Eq) (hr11C.trans hs3Eq) hrdxC hzM hzQ hzQ2 hziJ hziJq
        let cur' := setArray8 (setArray8 (setArray8 (setArray8 cur j v0) (j + m) v1) (j + m + m) v2) (j + m + m + m) v3
        have hsz' : cur'.size = buf.size := by simp [cur', size_setArray8, hsz]
        have hjNext : j + 8 = j0 + 8 * (vecCnt - r) := by omega
        have hiNext : idx + 8 * step2 = idx0 + (8 * (vecCnt - r)) * step2 := by
          have : 8 * (vecCnt - r) = 8 * (vecCnt - (r + 1)) + 8 := by omega
          rw [this, Nat.add_mul]; omega
        have hmulNext : (8 * (vecCnt - r)) * step2 + (8 * r + tailCnt) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * (vecCnt - r) + (8 * r + tailCnt) = rem0 by omega]
        have hres' : ditInvR4Inner q q2 iJ iJq cur' pows twoN m (j0 + 8 * (vecCnt - r)) (idx0 + (8 * (vecCnt - r)) * step2) step2 (8 * r + tailCnt)
            (by omega) hpHi (by omega) (by omega) = resArr := by
          rw [← hres]
          have h1e := ditInvR4Inner_congr' (q := q) (q2 := q2) (iJ := iJ) (iJq := iJq) (buf := cur) (buf' := cur) (pows := pows)
            (twoN := twoN) (m := m) (j := j) (j' := j) (idx := idx) (idx' := idx) (step2 := step2)
            (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8)
            (hb := by omega) (hb' := by omega) (hpHi := hpHi) (hpLo := by omega) (hpLo' := by omega)
            (hidx := by omega) (hidx' := by omega) rfl rfl rfl (by omega)
          rw [h1e, ditInvR4Inner_step8 q q2 iJ iJq cur pows twoN m j idx step2 (8 * r + tailCnt) v0 v1 v2 v3 (by omega) (by omega) hpHi (by omega) (by omega) hv0 hv1 hv2 hv3]
          exact ditInvR4Inner_congr' rfl hjNext.symm hiNext.symm rfl
        refine ⟨st', hseq, by simpa using hzf, cur', hsz', by omega, hres',
          hmB', by rw [← hsz]; exact hwB', hmpS' pPtr pows PP (by rw [hsz]; exact hdisjBP) hmPC,
          hmp' parPtr params (by rw [hsz]; exact hdisjBPar) hmParC,
          hmp' stkBase saved (by rw [hsz]; exact hdisjBStk6) hmStkC,
          by rw [hrdi', hjNext], by rw [hr12', hjNext], by rw [hr13', hjNext], by rw [hr14', hjNext],
          by rw [hrsi', hiNext], by rw [hrbx', hiNext], by rw [hr15', hiNext],
          by rw [hoth' .rcx (by decide), hrcxC], by rw [hoth' .r10 (by decide), hr10C],
          by rw [hoth' .r11 (by decide), hr11C], by rw [hoth' .rbp (by decide), hrbpC],
          by rw [hoth' .r9 (by decide), hr9C], by rw [hoth' .r8 (by decide), hr8C],
          by simpa using hrdx', by rw [hoth' .rsp (by decide), hrspC],
          fun k => by rw [show st'.zmms.read .zmm24 = st'.readZmm .zmm24 from rfl, hpresZ .zmm24 (by decide)]; exact hzM k,
          fun k => by rw [show st'.zmms.read .zmm25 = st'.readZmm .zmm25 from rfl, hpresZ .zmm25 (by decide)]; exact hzQ k,
          fun k => by rw [show st'.zmms.read .zmm26 = st'.readZmm .zmm26 from rfl, hpresZ .zmm26 (by decide)]; exact hzQ2 k,
          fun k => by rw [show st'.zmms.read .zmm27 = st'.readZmm .zmm27 from rfl, hpresZ .zmm27 (by decide)]; exact hziJ k,
          fun k => by rw [show st'.zmms.read .zmm28 = st'.readZmm .zmm28 from rfl, hpresZ .zmm28 (by decide)]; exact hziJq k,
          fun rv hrv => hothM' rsp0 rv (by rw [hsz]; exact hdisjRet) hrspNo (hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, _, _, _,
          hrbpC, hr9C, hr8C, _, hrspC, _, _, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          by simpa using hrdiC, by simpa using hr12C, by simpa using hr13C, by simpa using hr14C,
          by simpa using hrsiC, by simpa using hrbxC, by simpa using hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩
        let c1 := st.core.setReg .r8 (UInt64.ofNat tailCnt)
        let st1 : Avx512State :=
          { st with
            core := c1
            rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r8, .imm 7]).encode.length
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq ditR4AvxKernel.tailCheck st = .ok st1 := by
          unfold ditR4AvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .r8 7 st
            rw [hr8C, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        have hmem1 : st1.core.memory = st.core.memory := rfl
        have hcore1 : st1.core = c1 := rfl
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by rw [hmem1]; exact hmBC, by rw [hmem1]; exact hwBC, by rw [hmem1]; exact hmPC,
          by rw [hmem1]; exact hmParC, by rw [hmem1]; exact hmStkC,
          by rw [hcore1]; simp [c1, readReg_setReg, hrdiC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr12C],
          by rw [hcore1]; simp [c1, readReg_setReg, hr13C],
          by rw [hcore1]; simp [c1, readReg_setReg, hr14C],
          by rw [hcore1]; simp [c1, readReg_setReg, hrsiC],
          by rw [hcore1]; simp [c1, readReg_setReg, hrbxC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr15C],
          by rw [hcore1]; simp [c1, readReg_setReg, hrbpC],
          by rw [hcore1]; simp [c1, readReg_setReg, hr9C],
          by rw [hcore1]; simp [c1, readReg_setReg],
          by rw [hcore1]; simp [c1, readReg_setReg, hrspC],
          by rw [hmem1]; exact hretC⟩)
      -- htailBody (reuses NttScalar.exec_ditR4_part1/2/3 directly!)
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmBC, hwBC, hmPC, hmParC, hmStkC,
          hrdiC, hr12C, hr13C, hr14C, hrsiC, hrbxC, hr15C, hrbpC, hr9C, hr8C, hrspC, hretC⟩
        let j := j0 + 8 * vecCnt + (tailCnt - (r + 1))
        let idx := idx0 + (8 * vecCnt + (tailCnt - (r + 1))) * step2
        have hmulAll : (8 * vecCnt + (tailCnt - (r + 1))) * step2 + (r + 1) * step2 = rem0 * step2 := by
          rw [← Nat.add_mul, show 8 * vecCnt + (tailCnt - (r + 1)) + (r + 1) = rem0 by omega]
        have hstepMul : (r + 1) * step2 = r * step2 + step2 := Nat.succ_mul r step2
        have hPBt : PB j ∧ PB (j + m) ∧ PB (j + m + m) ∧ PB (j + m + m + m) := by
          have h := hPB (8 * vecCnt + (tailCnt - (r + 1))) (by omega)
          rw [show j = j0 + (8 * vecCnt + (tailCnt - (r + 1))) by omega]; exact h
        have hPPt := hPP (8 * vecCnt + (tailCnt - (r + 1))) (by omega)
        obtain ⟨bs1, hs1, hmem1, hr11_1, hrax_1, hr10_1, hrdx_1, hrdi1, hr12_1, hr13_1, hr14_1,
                hrsi1, hrbx1, hr15_1, hrbp1, hr9_1, hr8_1, hrsp1⟩ :=
          exec_ditR4_part1 bPtr pPtr parPtr q q2 iJ iJq cur pows twoN m j idx step2
            (by omega) hpHi (by omega) (by omega) hPBt hPPt ⟨st.core, st.rip, st.flags⟩ hmBC hmPC hmParC
            hrdiC hr12C hr13C hr14C hrsiC hrbxC hr15C hrbpC hr9C
        obtain ⟨bs2, hs2', hmB2, hwB2, hmP2, hmPar2, hrdi2, hr12_2, hr13_2, hr14_2,
                hrsi2, hrbx2, hr15_2, hrbp2, hr9_2, hr8_2, hrsp2, hmp2, hoth2⟩ :=
          exec_ditR4_part2 bPtr pPtr parPtr q q2 iJ iJq _ _ _ _ cur pows twoN m j step2 hmPos
            (by omega) hPBt (by rw [hsz]; exact hdisjBP) (by rw [hsz]; exact hdisjBPar) bs1
            (by rw [hmem1]; exact hmBC) (by rw [hmem1, hsz]; exact hwBC)
            (by rw [hmem1]; exact hmPC) (by rw [hmem1]; exact hmParC)
            hr11_1 hrax_1 hr10_1 hrdx_1 (hrdi1.trans hrdiC) (hr12_1.trans hr12C) (hr13_1.trans hr13C)
            (hr14_1.trans hr14C) hrbp1 hr9_1
        obtain ⟨bs3, hs3, hzf3, hmem3, hrdi3, hr12_3, hr13_3, hr14_3,
                hrsi3, hrbx3, hr15_3, hrbp3, hr9_3, hr8_3, hrsp3⟩ :=
          exec_ditR4_part3 bPtr pPtr parPtr q q2 iJ iJq twoN m j idx step2 (r + 1) (by omega)
            (by omega) (by omega) (by omega) bs2 hmPar2
            (hrdi2.trans (hrdi1.trans hrdiC)) (hr12_2.trans (hr12_1.trans hr12C))
            (hr13_2.trans (hr13_1.trans hr13C)) (hr14_2.trans (hr14_1.trans hr14C))
            (hrsi2.trans (hrsi1.trans hrsiC)) (hrbx2.trans (hrbx1.trans hrbxC))
            (hr15_2.trans (hr15_1.trans hr15C)) hrbp2 hr9_2 (hr8_2.trans (hr8_1.trans hr8C))
        have hsc := execScalarSeq_append _ _ (execScalarSeq_append _ _ hs1 hs2') hs3
        have hjNext : j + 1 = j0 + 8 * vecCnt + (tailCnt - r) := by omega
        have hiNext : idx + step2 = idx0 + (8 * vecCnt + (tailCnt - r)) * step2 := by
          have : 8 * vecCnt + (tailCnt - r) = (8 * vecCnt + (tailCnt - (r + 1))) + 1 := by omega
          rw [this, Nat.succ_mul]; omega
        have hmStk3 : MemArray bs3.core.memory stkBase saved := by
          rw [hmem3]; exact hmp2 stkBase saved (by rw [hsz]; exact hdisjBStk6) (by rw [hmem1]; exact hmStkC)
        refine ⟨{ st with core := bs3.core, rip := bs3.rip, flags := bs3.flags },
          execFlatSeq_liftScalar ditR4Kernel.body st bs3 hsc, by simpa using hzf3,
          _, ?_, by omega, ?_,
          by rw [hmem3]; exact hmB2, by rw [hmem3, ← hsz]; exact hwB2,
          by rw [hmem3]; exact hmP2, by rw [hmem3]; exact hmPar2, hmStk3,
          by rw [hrdi3, hjNext], by rw [hr12_3, hjNext], by rw [hr13_3, hjNext], by rw [hr14_3, hjNext],
          by rw [hrsi3, hiNext], by rw [hrbx3, hiNext], by rw [hr15_3, hiNext],
          hrbp3, hr9_3, by simpa using hr8_3, hrsp3.trans (hrsp2.trans (hrsp1.trans hrspC)),
          fun rv hrv => by rw [hmem3]; exact hoth2 rsp0 rv (by rw [hsz]; exact hdisjRet) hrspAl (by rw [hmem1]; exact hretC rv hrv)⟩
        · simp [hsz]
        · rw [← hres]; dsimp only [ditInvR4Inner]
          exact ditInvR4Inner_congr' rfl hjNext.symm hiNext.symm rfl)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hmBC, _, hmPC, _, hmStkC, _, _, _, _, _, _, _, _, _, _, hrspC, hretC⟩
        have hcurEq : cur = resArr := by simpa [ditInvR4Inner] using hres
        obtain ⟨stR, hpop, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_vzeroupper_pop6 (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD hrspLo hrspNo hrspC hmStkC
        refine ⟨stR, hpop, hrspR,
          ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR, ← hcurEq]; exact hmBC, by rw [hmemR]; exact hmPC,
          fun rv hrv => by rw [hmemR]; exact hretC rv hrv⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2⟩

/-- **Unconditional Theorem (`ixmp_ntt_dit_r4_avx512` refines `NttFast.ditInvR4Inner`)**:
Full 8-wide AVX-512 + scalar-tail machine-code refinement over `IxCC.X86.IxMP.mixedRun`, requiring ONLY `q2 ≠ 0`! -/
theorem ixmp_ntt_dit_r4_avx512_refines_uncond
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) ∧
      MemArray coreR.memory pPtr pows := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmBR, hmPR, hretPres⟩ :=
    ixmp_ntt_dit_r4_avx512_body (PB := fun _ => True) (PP := fun _ => True)
      textBase bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit
      twoN m j0 idx0 step2 rem0 hmPos hremM hb hpHi hpLo hidxPos hszStk
      (fun _ _ => ⟨trivial, trivial, trivial, trivial⟩)
      (fun _ _ => ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩)
      hq2Pos hdisjBP (hdisjBPar.toPL hmB.noWrap) st0 hrip0 hmB.toS hwB.toP hmP.toS hmPar hrdi hrsi hrdx hrcx hr8 hr9
      hrspLo hrspAl hrspNo hmStk hwStk (hdisjStkB.toPL hmB.noWrap) (hdisjStkP.toPL_symm hmP.noWrap) hdisjStkPar
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    ditR4AvxKernel.finish_ret ditR4Avx_valid ditR4Avx_lenE ditR4Avx_lenB8 ditR4Avx_lenTC ditR4Avx_lenB1 ditR4Avx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hmBR.toMemArray, hmPR.toMemArray⟩

theorem ixmp_ntt_dit_r4_avx512_refines_U32_uncond
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat) (hremM : rem0 ≤ m.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size) (hpLo : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx0.toNat) (ht32 : twoN.toNat < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2.toNat, UInt64.ofNat twoN.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hb32 hpHi hpLo hidxPos ht32) ∧
      MemArray coreR.memory pPtr pows := by
  rw [ditInvR4InnerU32_eq]
  exact ixmp_ntt_dit_r4_avx512_refines_uncond textBase retAddr bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit
    twoN.toNat m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hremM hb hpHi hpLo hidxPos hszStk
    hq2Pos hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-- **Theorem (`ixmp_ntt_dit_r4_avx512` refines `NttFast.ditInvR4Inner`)**:
Full 8-wide AVX-512 + scalar-tail machine-code refinement over `IxCC.X86.IxMP.mixedRun`. -/
theorem ixmp_ntt_dit_r4_avx512_refines
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (_hq4 : 4 * q.toNat < 2 ^ 64)
    (_hiJ : iJ.toNat < q.toNat) (_hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (_hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (_hpows : ∀ p (hp : p + 1 < pows.size), p % 2 = 0 →
      (pows[p]'(by omega)).toNat < q.toNat ∧ (pows[p + 1]'(by omega)).toNat = ((pows[p]'(by omega)).toNat * 2 ^ 64) / q.toNat)
    (_htwoNEven : twoN % 2 = 0) (_hidxEven : idx0 % 2 = 0) (_hstepEven : step2 % 2 = 0)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) ∧
      MemArray coreR.memory pPtr pows :=
  ixmp_ntt_dit_r4_avx512_refines_uncond textBase retAddr bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit
    twoN m j0 idx0 step2 rem0 hmPos hremM hb hpHi hpLo hidxPos hszStk (by omega)
    hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

/-- Corollary refining `NttFast.ditInvR4InnerU32`. -/
theorem ixmp_ntt_dit_r4_avx512_refines_U32
    (textBase retAddr bPtr pPtr parPtr q q2 iJ iJq : Word)
    (buf pows stkInit : Array UInt64) (twoN m j0 idx0 step2 : UInt32) (rem0 : Nat)
    (hmPos : 1 ≤ m.toNat) (hremM : rem0 ≤ m.toNat)
    (hb : j0.toNat + 3 * m.toNat + rem0 ≤ buf.size) (hb32 : j0.toNat + 3 * m.toNat + rem0 < 2 ^ 32)
    (hpHi : twoN.toNat ≤ pows.size) (hpLo : 3 * (idx0.toNat + rem0 * step2.toNat) ≤ twoN.toNat)
    (hidxPos : 2 ≤ idx0.toNat) (ht32 : twoN.toNat < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJ : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (hpows : ∀ p (hp : p + 1 < pows.size), p % 2 = 0 →
      (pows[p]'(by omega)).toNat < q.toNat ∧ (pows[p + 1]'(by omega)).toNat = ((pows[p]'(by omega)).toNat * 2 ^ 64) / q.toNat)
    (htwoNEven : twoN.toNat % 2 = 0) (hidxEven : idx0.toNat % 2 = 0) (hstepEven : step2.toNat % 2 = 0)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRanges bPtr buf.size parPtr 6)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hmB : MemArray st0.core.memory bPtr buf) (hwB : MemWritable st0.core.memory bPtr buf.size)
    (hmP : MemArray st0.core.memory pPtr pows)
    (hmPar : MemArray st0.core.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2.toNat, UInt64.ofNat twoN.toNat])
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = pPtr)
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat m.toNat)
    (hrcx : st0.core.readReg .rcx = UInt64.ofNat idx0.toNat)
    (hr8  : st0.core.readReg .r8  = UInt64.ofNat rem0)
    (hr9  : st0.core.readReg .r9  = parPtr)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRanges (st0.core.readReg .rsp - 48) 6 pPtr pows.size)
    (hdisjStkPar : DisjointRanges (st0.core.readReg .rsp - 48) 6 parPtr 6)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_r4_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvR4InnerU32 q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hb32 hpHi hpLo hidxPos ht32) ∧
      MemArray coreR.memory pPtr pows := by
  rw [ditInvR4InnerU32_eq]
  exact ixmp_ntt_dit_r4_avx512_refines textBase retAddr bPtr pPtr parPtr q q2 iJ iJq buf pows stkInit
    twoN.toNat m.toNat j0.toNat idx0.toNat step2.toNat rem0 hmPos hremM hb hpHi hpLo hidxPos hszStk
    hqPos hq2 hq4 hiJ hiJq hbufLt hpows htwoNEven hidxEven hstepEven
    hdisjBP hdisjBPar st0 hrip0 hmB hwB hmP hmPar hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStkB hdisjStkP hdisjStkPar hret

end IxCC.X86.IxMP.NttAvx512
