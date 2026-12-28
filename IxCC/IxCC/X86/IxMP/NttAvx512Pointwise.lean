import IxCC.X86.IxMP.Avx512Macros
import IxCC.X86.IxMP.NttScalarKernels

/-!
# Certified 8-Wide AVX-512 NTT Pointwise & Fused-2 Kernels (`IxCC.X86.IxMP.NttAvx512Pointwise`)

Formally verified 8-wide AVX-512 (`--isa avx512`) machine-code kernels for `IxMP.Mpn.NttFast`
over `IxCC.X86.IxMP.mixedRun`, 100% drop-in bit-exact with `NttFast`'s 62-bit Proth primes
and reusing the verified scalar tail loops from `NttScalarKernels`:

1. **`ixmp_ntt_pointwise_mul_avx512`** — unconditionally bit-exact with `pointwiseMulQLoop{,U32}`.
2. **`ixmp_ntt_pointwise_sqr_avx512`** — unconditionally bit-exact with `pointwiseSqrQLoop{,U32}`.
3. **`ixmp_ntt_dif_last2_avx512`** — zero-table 4×8 transpose + 8-wide fused 2-stage DIF butterfly,
   proved bit-exact with `difFwdLast2{,U32}` under the standard Harvey `< 2q` invariant.
4. **`ixmp_ntt_dit_first2_avx512`** — zero-table 4×8 transpose + 8-wide fused 2-stage DIT butterfly,
   proved bit-exact with `ditInvFirst2{,U32}` under the standard Harvey `< 2q` invariant.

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

/-! ## 1. Shared AVX-512 Memory, Arithmetic & Control Helpers -/

theorem memWritable_write512 {m : Memory} {base : Word} {len : Nat}
    (hw : MemWritable m base len) (addr : Word) (v : Vec512) :
    MemWritable (Avx512.writeBytes64 m addr v) base len := by
  intro off hoff
  rw [writeBytes64_writable]
  exact hw off hoff

theorem read64?_writeBytes64_disjoint {m : Memory} {bPtr : Word} {len i : Nat}
    {addr val : Word} {v : Vec512}
    (hno : bPtr.toNat + 8 * len < 2 ^ 64)
    (hdisj : bPtr.toNat + 8 * len ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat)
    (haddrNo : addr.toNat + 8 ≤ 2 ^ 64)
    (hi : i + 8 ≤ len)
    (hr : m.read64? addr = .ok val) :
    (Avx512.writeBytes64 m (bPtr + UInt64.ofNat (8 * i)) v).read64? addr = .ok val := by
  simp only [Memory.read64?, Memory.read?, Width.bytes] at hr ⊢
  rw [writeBytes64_readable]
  by_cases hallow : Memory.rangeAllowed m.readable addr 8 = true
  · simp only [hallow, ↓reduceIte, Except.ok.injEq] at hr ⊢
    rw [← hr]
    apply Memory.readLittle_congr
    intro off hoff
    change off < 8 at hoff
    apply writeBytes64_bytes_out
    intro b heq
    have htn := congrArg UInt64.toNat heq
    have hblt : b.val < 64 := b.isLt
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show b.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show bPtr.toNat + 8 * i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show bPtr.toNat + 8 * i + b.val < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show addr.toNat + off < 2 ^ 64 by omega)] at htn
    rcases hdisj with h | h <;> omega
  · simp only [hallow] at hr; cases hr

theorem exec_store512_step (reg : GPR) (disp : Int32) (src : Zmm) (bPtr : Word) (buf : Array UInt64)
    (idx : Nat) (hidx : idx + 8 ≤ buf.size) (st : Avx512State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (haddr : (Asm.mBase reg disp).eval st.core = bPtr + UInt64.ofNat (8 * idx)) :
    ∃ st', execFlatSeq [.avx512 (.vmovdqu64Store (Asm.mBase reg disp) src)] st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.zmms = st.zmms ∧ st'.flags = st.flags ∧
      MemArray st'.core.memory bPtr (setArray8 buf idx (st.readZmm src)) ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let v := st.readZmm src
  let m' := Avx512.writeBytes64 st.core.memory (bPtr + UInt64.ofNat (8 * idx)) v
  have hw1 := execFlat_vmovdqu64Store (Asm.mBase reg disp) src m' st
    (by rw [haddr]; exact write512?_of_writable hno hw hidx)
  refine ⟨_, execFlatSeq_step hw1 (execFlatSeq_nil _), rfl, rfl, rfl,
    memArray_write512 hm hidx v, memWritable_write512 hw _ v,
    fun base arr hd hmA => IxCC.X86.IxMP.memArray_write512_disjoint hmA hno hd hidx v,
    fun addr val hd hnoA hr => read64?_writeBytes64_disjoint hno hd hnoA hidx hr⟩

theorem exec_store512_step_S {Pr Pw : Nat → Prop} (reg : GPR) (disp : Int32) (src : Zmm) (bPtr : Word)
    (buf : Array UInt64) (idx : Nat) (hidx : idx + 8 ≤ buf.size) (hpw : ∀ k < 8, Pw (idx + k))
    (st : Avx512State) (hm : MemArrayS st.core.memory bPtr buf Pr)
    (hw : MemWritableP st.core.memory bPtr buf.size Pw)
    (haddr : (Asm.mBase reg disp).eval st.core = bPtr + UInt64.ofNat (8 * idx)) :
    ∃ st', execFlatSeq [.avx512 (.vmovdqu64Store (Asm.mBase reg disp) src)] st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.zmms = st.zmms ∧ st'.flags = st.flags ∧
      MemArrayS st'.core.memory bPtr (setArray8 buf idx (st.readZmm src)) Pr ∧
      MemWritableP st'.core.memory bPtr buf.size Pw ∧
      (∀ base arr (Pr' : Nat → Prop), DisjointRanges bPtr buf.size base arr.size →
        MemArrayS st.core.memory base arr Pr' → MemArrayS st'.core.memory base arr Pr') ∧
      (∀ base arr, DisjointRangesPL bPtr buf.size Pw base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, DisjointRangesPL bPtr buf.size Pw addr 1 →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let v := st.readZmm src
  let m' := Avx512.writeBytes64 st.core.memory (bPtr + UInt64.ofNat (8 * idx)) v
  have hw1 := execFlat_vmovdqu64Store (Asm.mBase reg disp) src m' st
    (by rw [haddr]; exact write512?_of_writableP hno hw hidx hpw)
  refine ⟨_, execFlatSeq_step hw1 (execFlatSeq_nil _), rfl, rfl, rfl,
    memArrayP_write512 hm hidx v, memWritableP_writeBytes64 hw _ v,
    fun base arr _ hd hmA => IxCC.X86.IxMP.memArrayP_write512_disjoint hmA hno hd hidx v,
    fun base arr hd hmA => IxCC.X86.IxMP.memArray_write512_disjointPL hmA hno hd hidx hpw v,
    fun addr val hd hnoA hr => IxCC.X86.IxMP.read64?_writeBytes64_disjointPL hno hnoA hd hidx hpw hr⟩

theorem u64_shr3_eq_div8 (n : Nat) (hn : n < 2 ^ 64) :
    UInt64.ofNat n >>> (3 : UInt8).toUInt64 = UInt64.ofNat (n / 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn,
      show (3 : UInt8).toUInt64.toNat = 3 from rfl,
      UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, show (2 ^ 3 : Nat) = 8 by decide,
      Nat.mod_eq_of_lt (by omega)]

theorem u64_and7_eq_mod8 (n : Nat) (hn : n < 2 ^ 64) :
    UInt64.ofNat n &&& (7 : Word) = UInt64.ofNat (n % 8) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      show (7 : Word).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

theorem u64_ofNat_sub_1 {n : Nat} (h : 1 ≤ n) :
    UInt64.ofNat n - 1 = UInt64.ofNat (n - 1) :=
  u64_ofNat_sub1 h

theorem mBase_eval_disp (r : GPR) (d : Int32) (c : Core) :
    (Asm.mBase r d).eval c = c.readReg r + signExtend32 d.toUInt32 := by
  simp [Asm.mBase, MemAddr.eval]

theorem mBase_eval_0 (r : GPR) (c : Core) :
    (Asm.mBase r 0).eval c = c.readReg r := by
  simp [Asm.mBase, MemAddr.eval, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl]

theorem addr_add_disp8 (base : Word) (i k : Nat) (h : 8 * (i + k) < 2 ^ 64) :
    base + UInt64.ofNat (8 * i) + UInt64.ofNat (8 * k) = base + UInt64.ofNat (8 * (i + k)) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem setArray8_eq_of_ext {a b : Array UInt64} (hsz : a.size = b.size)
    (h : ∀ j (hj : j < a.size), a[j]'hj = b[j]'(hsz ▸ hj)) : a = b :=
  Array.ext hsz (fun j hj1 _ => h j hj1)

theorem array_get_congr {a : Array UInt64} {i j : Nat} {hi : i < a.size} {hj : j < a.size}
    (h : i = j) : a[i]'hi = a[j]'hj := by subst h; rfl

theorem array_get_eq {a b : Array UInt64} {p : Nat} {ha : p < a.size} {hb : p < b.size}
    (h : a = b) : a[p]'ha = b[p]'hb := by subst h; rfl

theorem getElem_setArray8_at {arr : Array UInt64} {i p : Nat} (hi : i + 8 ≤ arr.size)
    (hp1 : i ≤ p) (hp2 : p < i + 8) (v : Vec512) :
    (setArray8 arr i v)[p]'(by rw [size_setArray8]; omega) = lane64_512 v ⟨p - i, by omega⟩ :=
  (@array_get_congr (setArray8 arr i v) p (i + (⟨p - i, by omega⟩ : Fin 8).val)
    (by rw [size_setArray8]; omega) (by rw [size_setArray8]; omega) (by dsimp only; omega)).trans
    (getElem_setArray8_in hi v ⟨p - i, by omega⟩)

theorem lane64_broadcast64 (w : UInt64) (k : Fin 8) :
    lane64_512 (vec512Broadcast64Word w) k = w :=
  lane64_512_ofLanes64_512 (fun _ => w) k

theorem execFlat_movRR (dst src : GPR) (st : Avx512State) :
    execFlat (.scalar { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src])
      (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg src)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg dst, .reg src]).encode.length } :=
  execFlat_scalar_of_byte (exec_movRR dst src _ ⟨st.core, st.rip, st.flags⟩)

theorem execFlat_movImm32_mask32 (dst : GPR) (st : Avx512State) :
    execFlat (.scalar { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm 0xffffffffffffffff])
      (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm 0xffffffffffffffff]).encode.length st =
      .ok { st with
        core := st.core.setReg dst mask32
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg dst, .imm 0xffffffffffffffff]).encode.length } := rfl

theorem execFlat_lea64 (dst : GPR) (addr : MemAddr) (st : Avx512State) :
    execFlat (.scalar { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr])
      (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (addr.eval st.core)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg dst, .mem addr]).encode.length } :=
  execFlat_scalar_of_byte (exec_lea64 dst addr _ ⟨st.core, st.rip, st.flags⟩)

theorem execFlat_dec64 (dst : GPR) (st : Avx512State) :
    execFlat (.scalar (Op.decM .w64) [.reg dst])
      (FlatInstr.scalar (Op.decM .w64) [.reg dst]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg dst - 1)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar (Op.decM .w64) [.reg dst]).encode.length
        flags := {
          carry := st.flags.carry
          zero := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).zero
          sign := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).sign
          overflow := (ByteEval.aluFlags .sub .w64 (st.core.readReg dst) 1).overflow } } :=
  execFlat_scalar_of_byte (exec_dec64 dst _ ⟨st.core, st.rip, st.flags⟩)

theorem execFlat_shrImm (dst : GPR) (imm : UInt8) (himm : imm.toNat < 64) (st : Avx512State) :
    execFlat (.scalar { mn := .shr, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64])
      (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg dst >>> imm.toUInt64)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg dst, .imm imm.toUInt64]).encode.length
        flags := st.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut
          (ByteEval.shiftFlags .shr .w64 (st.core.readReg dst) imm.toNat) } :=
  execFlat_scalar_of_byte (exec_shrImm dst imm _ ⟨st.core, st.rip, st.flags⟩ himm)

theorem execFlat_andImm8 (dst : GPR) (imm : Word) (st : Avx512State) :
    execFlat (.scalar { mn := .and, w := .w64, form := .MI8 } [.reg dst, .imm imm])
      (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg dst, .imm imm]).encode.length st =
      .ok { st with
        core := st.core.setReg dst (st.core.readReg dst &&& imm)
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg dst, .imm imm]).encode.length
        flags := ByteEval.aluFlags .and .w64 (st.core.readReg dst) imm } :=
  execFlat_scalar_of_byte (exec_andImm8 dst imm _ ⟨st.core, st.rip, st.flags⟩)

theorem execFlat_testRR (a b : GPR) (st : Avx512State) :
    execFlat (.scalar { mn := .test, w := .w64, form := .MR } [.reg a, .reg b])
      (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg a, .reg b]).encode.length st =
      .ok { st with
        rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg a, .reg b]).encode.length
        flags := ByteEval.aluFlags .and .w64 (st.core.readReg a) (st.core.readReg b) } :=
  execFlat_scalar_of_byte (exec_testRR a b _ ⟨st.core, st.rip, st.flags⟩)

theorem exec_vzeroupper_pop6 (r15_0 r14_0 r13_0 r12_0 rbp0 rbx0 rsp0 : Word)
    (st : Avx512State)
    (hrspLo : 48 ≤ rsp0.toNat) (hrspNo : rsp0.toNat + 8 ≤ 2 ^ 64)
    (hrsp : st.core.readReg .rsp = rsp0 - 48)
    (hmStk : MemArray st.core.memory (rsp0 - 48) #[r15_0, r14_0, r13_0, r12_0, rbp0, rbx0]) :
    ∃ st', execFlatSeq ([.avx512 .vzeroupper] ++ liftScalar pop6_ops) st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg .rsp = rsp0 ∧
      st'.core.readReg .rbx = rbx0 ∧ st'.core.readReg .rbp = rbp0 ∧
      st'.core.readReg .r12 = r12_0 ∧ st'.core.readReg .r13 = r13_0 ∧
      st'.core.readReg .r14 = r14_0 ∧ st'.core.readReg .r15 = r15_0 := by
  let st1 : Avx512State := { st with
    zmms := st.zmms.zeroAllUpper128
    rip := st.rip + UInt64.ofNat (FlatInstr.avx512 .vzeroupper).encode.length }
  have h1 : execFlatSeq [.avx512 .vzeroupper] st = .ok st1 :=
    execFlatSeq_step (execFlat_vzeroupper st) (execFlatSeq_nil _)
  obtain ⟨rip2, c2, hpop, hmem2, hrsp2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2⟩ :=
    exec_pop6_ops r15_0 r14_0 r13_0 r12_0 rbp0 rbx0 rsp0 ⟨st1.core, st1.rip, st1.flags⟩
      hrspLo hrspNo hrsp hmStk
  have h2 := execFlatSeq_liftScalar pop6_ops st1 { core := c2, rip := rip2, flags := st1.flags } hpop
  exact ⟨_, execFlatSeq_append _ _ h1 h2, hmem2, hrsp2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2⟩

/-! ### 8-Step Unfolding Lemmas for `pointwiseMulQLoop`, `pointwiseSqrQLoop`, `difFwdLast2`, `ditInvFirst2` -/

theorem pointwiseMulQLoop_congr {q qInv : UInt64} {buf1 buf1' buf2 : Array UInt64} {i i' rem rem' : Nat}
    {h1 : i + rem ≤ buf1.size} {h2 : i + rem ≤ buf2.size}
    {h1' : i' + rem' ≤ buf1'.size} {h2' : i' + rem' ≤ buf2.size}
    (hbuf : buf1 = buf1') (hi : i = i') (hrem : rem = rem') :
    pointwiseMulQLoop q qInv buf1 buf2 i rem h1 h2 =
      pointwiseMulQLoop q qInv buf1' buf2 i' rem' h1' h2' := by
  subst hbuf; subst hi; subst hrem; rfl

theorem pointwiseSqrQLoop_congr {q qInv : UInt64} {buf buf' : Array UInt64} {i i' rem rem' : Nat}
    {h : i + rem ≤ buf.size} {h' : i' + rem' ≤ buf'.size}
    (hbuf : buf = buf') (hi : i = i') (hrem : rem = rem') :
    pointwiseSqrQLoop q qInv buf i rem h =
      pointwiseSqrQLoop q qInv buf' i' rem' h' := by
  subst hbuf; subst hi; subst hrem; rfl

theorem difFwdLast2_congr {q q2 J Jq : UInt64} {buf buf' : Array UInt64} {j j' rem rem' : Nat}
    {hb : j + 4 * rem ≤ buf.size} {hb' : j' + 4 * rem' ≤ buf'.size}
    (hbuf : buf = buf') (hj : j = j') (hrem : rem = rem') :
    difFwdLast2 q q2 J Jq buf j rem hb =
      difFwdLast2 q q2 J Jq buf' j' rem' hb' := by
  subst hbuf; subst hj; subst hrem; rfl

theorem ditInvFirst2_congr {q q2 iJ iJq : UInt64} {buf buf' : Array UInt64} {j j' rem rem' : Nat}
    {hb : j + 4 * rem ≤ buf.size} {hb' : j' + 4 * rem' ≤ buf'.size}
    (hbuf : buf = buf') (hj : j = j') (hrem : rem = rem') :
    ditInvFirst2 q q2 iJ iJq buf j rem hb =
      ditInvFirst2 q q2 iJ iJq buf' j' rem' hb' := by
  subst hbuf; subst hj; subst hrem; rfl

private theorem pointwiseMulQLoop_step1 (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (h1 : i + (rem + 1) ≤ buf1.size) (h2 : i + (rem + 1) ≤ buf2.size) :
    pointwiseMulQLoop q qInv buf1 buf2 i (rem + 1) h1 h2 =
      pointwiseMulQLoop q qInv
        (buf1.set i (mulMont q qInv (buf1[i]'(by omega)) (buf2[i]'(by omega))) (by omega))
        buf2 (i + 1) rem (by rw [Array.size_set]; omega) (by omega) := rfl

private theorem pointwiseSqrQLoop_step1 (q qInv : UInt64) (buf : Array UInt64) (i rem : Nat)
    (h : i + (rem + 1) ≤ buf.size) :
    pointwiseSqrQLoop q qInv buf i (rem + 1) h =
      pointwiseSqrQLoop q qInv
        (buf.set i (mulMont q qInv (buf[i]'(by omega)) (buf[i]'(by omega))) (by omega))
        (i + 1) rem (by rw [Array.size_set]; omega) := rfl

private theorem pointwiseMulQLoop_prefix_eq (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i0 rem : Nat)
    (h1 : i0 + rem ≤ buf1.size) (h2 : i0 + rem ≤ buf2.size) :
    ∀ p (hp : p < buf1.size),
      (pointwiseMulQLoop q qInv buf1 buf2 i0 rem h1 h2)[p]'(by rw [pointwiseMulQLoop_size]; exact hp) =
        if h : i0 ≤ p ∧ p < i0 + rem then
          mulMont q qInv (buf1[p]'hp) (buf2[p]'(by omega))
        else buf1[p]'hp := by
  induction rem generalizing buf1 i0 with
  | zero =>
      intro p hp
      simp only [pointwiseMulQLoop]
      rw [dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hp
      let b1 := buf1.set i0 (mulMont q qInv (buf1[i0]'(by omega)) (buf2[i0]'(by omega))) (by omega)
      have hsz1 : b1.size = buf1.size := Array.size_set ..
      rw [array_get_eq (pointwiseMulQLoop_step1 q qInv buf1 buf2 i0 rem' h1 h2)
            (hb := by rw [pointwiseMulQLoop_size]; exact hsz1.symm ▸ hp)]
      rw [ih b1 (i0 + 1) (by rw [hsz1]; omega) (by omega) p (by rw [hsz1]; exact hp)]
      by_cases hhi : i0 + 1 ≤ p ∧ p < i0 + 1 + rem'
      · rw [dite_eq_left hhi, dite_eq_left (by omega)]
        simp only [b1, Array.getElem_set_ne (by omega) hp (show i0 ≠ p by omega)]
      · rw [dite_eq_right hhi]
        by_cases hcur : p = i0
        · subst hcur
          rw [dite_eq_left (by omega)]
          simp only [b1, Array.getElem_set_self]
        · rw [dite_eq_right (by omega)]
          simp only [b1, Array.getElem_set_ne (by omega) hp (Ne.symm hcur)]

theorem pointwiseMulQLoop_step8 (q qInv : UInt64) (buf1 buf2 : Array UInt64) (i rem : Nat)
    (v : Vec512) (h1 : i + (rem + 8) ≤ buf1.size) (h2 : i + (rem + 8) ≤ buf2.size)
    (hv : ∀ k : Fin 8, lane64_512 v k = mulMont q qInv (buf1[i + k.val]'(by omega)) (buf2[i + k.val]'(by omega))) :
    pointwiseMulQLoop q qInv buf1 buf2 i (rem + 8) h1 h2 =
      pointwiseMulQLoop q qInv (setArray8 buf1 i v) buf2 (i + 8) rem
        (by rw [size_setArray8]; omega) (by omega) := by
  apply setArray8_eq_of_ext (by rw [pointwiseMulQLoop_size, pointwiseMulQLoop_size, size_setArray8])
  intro p hp
  rw [pointwiseMulQLoop_size] at hp
  rw [pointwiseMulQLoop_prefix_eq q qInv buf1 buf2 i (rem + 8) h1 h2 p hp,
      pointwiseMulQLoop_prefix_eq q qInv (setArray8 buf1 i v) buf2 (i + 8) rem
        (by rw [size_setArray8]; omega) (by omega) p (by rw [size_setArray8]; exact hp)]
  by_cases hhi : i + 8 ≤ p ∧ p < i + 8 + rem
  · rw [dite_eq_left (by omega), dite_eq_left hhi, getElem_setArray8_out hp (by omega)]
  · rw [dite_eq_right hhi]
    by_cases hcur : i ≤ p ∧ p < i + 8
    · rw [dite_eq_left (by omega), getElem_setArray8_at (by omega) hcur.1 hcur.2 v, hv ⟨p - i, by omega⟩]
      congr 1 <;> exact array_get_congr (by dsimp only; omega)
    · rw [dite_eq_right (by omega), getElem_setArray8_out hp (by omega)]

private theorem pointwiseSqrQLoop_prefix_eq (q qInv : UInt64) (buf : Array UInt64) (i0 rem : Nat)
    (h : i0 + rem ≤ buf.size) :
    ∀ p (hp : p < buf.size),
      (pointwiseSqrQLoop q qInv buf i0 rem h)[p]'(by rw [pointwiseSqrQLoop_size]; exact hp) =
        if _h : i0 ≤ p ∧ p < i0 + rem then
          mulMont q qInv (buf[p]'hp) (buf[p]'hp)
        else buf[p]'hp := by
  induction rem generalizing buf i0 with
  | zero =>
      intro p hp
      simp only [pointwiseSqrQLoop]
      rw [dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hp
      let b1 := buf.set i0 (mulMont q qInv (buf[i0]'(by omega)) (buf[i0]'(by omega))) (by omega)
      have hsz1 : b1.size = buf.size := Array.size_set ..
      rw [array_get_eq (pointwiseSqrQLoop_step1 q qInv buf i0 rem' h)
            (hb := by rw [pointwiseSqrQLoop_size]; exact hsz1.symm ▸ hp)]
      rw [ih b1 (i0 + 1) (by rw [hsz1]; omega) p (by rw [hsz1]; exact hp)]
      by_cases hhi : i0 + 1 ≤ p ∧ p < i0 + 1 + rem'
      · rw [dite_eq_left hhi, dite_eq_left (by omega)]
        simp only [b1, Array.getElem_set_ne (by omega) hp (show i0 ≠ p by omega)]
      · rw [dite_eq_right hhi]
        by_cases hcur : p = i0
        · subst hcur
          rw [dite_eq_left (by omega)]
          simp only [b1, Array.getElem_set_self]
        · rw [dite_eq_right (by omega)]
          simp only [b1, Array.getElem_set_ne (by omega) hp (Ne.symm hcur)]

theorem pointwiseSqrQLoop_step8 (q qInv : UInt64) (buf : Array UInt64) (i rem : Nat)
    (v : Vec512) (h : i + (rem + 8) ≤ buf.size)
    (hv : ∀ k : Fin 8, lane64_512 v k = mulMont q qInv (buf[i + k.val]'(by omega)) (buf[i + k.val]'(by omega))) :
    pointwiseSqrQLoop q qInv buf i (rem + 8) h =
      pointwiseSqrQLoop q qInv (setArray8 buf i v) (i + 8) rem
        (by rw [size_setArray8]; omega) := by
  apply setArray8_eq_of_ext (by rw [pointwiseSqrQLoop_size, pointwiseSqrQLoop_size, size_setArray8])
  intro p hp
  rw [pointwiseSqrQLoop_size] at hp
  rw [pointwiseSqrQLoop_prefix_eq q qInv buf i (rem + 8) h p hp,
      pointwiseSqrQLoop_prefix_eq q qInv (setArray8 buf i v) (i + 8) rem
        (by rw [size_setArray8]; omega) p (by rw [size_setArray8]; exact hp)]
  by_cases hhi : i + 8 ≤ p ∧ p < i + 8 + rem
  · rw [dite_eq_left (by omega), dite_eq_left hhi, getElem_setArray8_out hp (by omega)]
  · rw [dite_eq_right hhi]
    by_cases hcur : i ≤ p ∧ p < i + 8
    · rw [dite_eq_left (by omega), getElem_setArray8_at (by omega) hcur.1 hcur.2 v, hv ⟨p - i, by omega⟩]
      congr 1 <;> exact array_get_congr (by dsimp only; omega)
    · rw [dite_eq_right (by omega), getElem_setArray8_out hp (by omega)]

/-! ### Pure Block Output Functions & 8-Block Unfolding for `difFwdLast2` / `ditInvFirst2` -/

def difL2Block (q q2 J Jq : UInt64) (buf : Array UInt64) (base : Nat) (hb : base + 4 ≤ buf.size)
    (c : Nat) : UInt64 :=
  let x0 := buf[base]'(by omega)
  let x1 := buf[base + 1]'(by omega)
  let x2 := buf[base + 2]'(by omega)
  let x3 := buf[base + 3]'(by omega)
  let a0 := add2Q q2 x0 x2
  let d0 := sub2Q q2 x0 x2
  let a1 := add2Q q2 x1 x3
  let d1 := mulShoup q J Jq (x1 + q2 - x3)
  match c with
  | 0 => add2Q q2 a0 a1
  | 1 => sub2Q q2 a0 a1
  | 2 => add2Q q2 d0 d1
  | _ => sub2Q q2 d0 d1

theorem difL2Block_congr {q q2 J Jq : UInt64} {a b : Array UInt64} {base1 base2 c1 c2 : Nat}
    {ha : base1 + 4 ≤ a.size} {hb : base2 + 4 ≤ b.size}
    (hc : c1 = c2)
    (h0 : a[base1]'(by omega) = b[base2]'(by omega))
    (h1 : a[base1 + 1]'(by omega) = b[base2 + 1]'(by omega))
    (h2 : a[base1 + 2]'(by omega) = b[base2 + 2]'(by omega))
    (h3 : a[base1 + 3]'(by omega) = b[base2 + 3]'(by omega)) :
    difL2Block q q2 J Jq a base1 ha c1 = difL2Block q q2 J Jq b base2 hb c2 := by
  unfold difL2Block; subst hc; rw [h0, h1, h2, h3]

theorem difL2Block_lt (q q2 J Jq : UInt64) (buf : Array UInt64) (base : Nat)
    (hb : base + 4 ≤ buf.size)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJ : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hbuf : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat) (c : Nat) :
    (difL2Block q q2 J Jq buf base hb c).toNat < 2 * q.toNat := by
  unfold difL2Block; dsimp only
  have ha0 := (add2Q_spec q q2 (buf[base]'(by omega)) (buf[base + 2]'(by omega)) hq2 hq4 (hbuf base (by omega)) (hbuf (base + 2) (by omega))).1
  have hd0 := (sub2Q_spec q q2 (buf[base]'(by omega)) (buf[base + 2]'(by omega)) hqPos hq2 hq4 (hbuf base (by omega)) (hbuf (base + 2) (by omega))).1
  have ha1 := (add2Q_spec q q2 (buf[base + 1]'(by omega)) (buf[base + 3]'(by omega)) hq2 hq4 (hbuf (base + 1) (by omega)) (hbuf (base + 3) (by omega))).1
  have hd1 := (mulShoup_spec q J Jq (buf[base + 1]'(by omega) + q2 - buf[base + 3]'(by omega)) hqPos hq4 hJ hJq).1
  cases c with
  | zero => exact (add2Q_spec q q2 _ _ hq2 hq4 ha0 ha1).1
  | succ c1 =>
      cases c1 with
      | zero => exact (sub2Q_spec q q2 _ _ hqPos hq2 hq4 ha0 ha1).1
      | succ c2 =>
          cases c2 with
          | zero => exact (add2Q_spec q q2 _ _ hq2 hq4 hd0 hd1).1
          | succ _ => exact (sub2Q_spec q q2 _ _ hqPos hq2 hq4 hd0 hd1).1

private theorem difFwdLast2_step1_set (q q2 J Jq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * (rem + 1) ≤ buf.size) :
    difFwdLast2 q q2 J Jq buf j (rem + 1) hb =
      difFwdLast2 q q2 J Jq
        ((((buf.set j (difL2Block q q2 J Jq buf j (by omega) 0) (by omega))
          |>.set (j + 1) (difL2Block q q2 J Jq buf j (by omega) 1) (by simp; omega))
          |>.set (j + 2) (difL2Block q q2 J Jq buf j (by omega) 2) (by simp; omega))
          |>.set (j + 3) (difL2Block q q2 J Jq buf j (by omega) 3) (by simp; omega))
        (j + 4) rem (by simp; omega) := rfl

private theorem difFwdLast2_prefix_eq (q q2 J Jq : UInt64) (buf : Array UInt64) (j0 rem : Nat)
    (hb : j0 + 4 * rem ≤ buf.size) :
    ∀ p (hp : p < buf.size),
      (difFwdLast2 q q2 J Jq buf j0 rem hb)[p]'(by rw [difFwdLast2_size]; exact hp) =
        if h : j0 ≤ p ∧ p < j0 + 4 * rem then
          difL2Block q q2 J Jq buf (j0 + 4 * ((p - j0) / 4)) (by omega) ((p - j0) % 4)
        else buf[p]'hp := by
  induction rem generalizing buf j0 with
  | zero =>
      intro p hp
      simp only [difFwdLast2]
      rw [dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hp
      let b4 := (((buf.set j0 (difL2Block q q2 J Jq buf j0 (by omega) 0) (by omega))
        |>.set (j0 + 1) (difL2Block q q2 J Jq buf j0 (by omega) 1) (by simp; omega))
        |>.set (j0 + 2) (difL2Block q q2 J Jq buf j0 (by omega) 2) (by simp; omega))
        |>.set (j0 + 3) (difL2Block q q2 J Jq buf j0 (by omega) 3) (by simp; omega)
      have hsz4 : b4.size = buf.size := by simp [b4]
      rw [array_get_eq (difFwdLast2_step1_set q q2 J Jq buf j0 rem' hb) (hb := by rw [difFwdLast2_size]; exact hsz4.symm ▸ hp)]
      have hb4_ne : ∀ idx (hidx : idx < buf.size), (idx < j0 ∨ j0 + 4 ≤ idx) → b4[idx]'(by rw [hsz4]; exact hidx) = buf[idx]'hidx := by
        intro idx hidx hout
        simp only [b4]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 3 ≠ idx by omega),
            Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 2 ≠ idx by omega),
            Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 1 ≠ idx by omega),
            Array.getElem_set_ne (by omega) hidx (show j0 ≠ idx by omega)]
      rw [ih b4 (j0 + 4) (by rw [hsz4]; omega) p (by rw [hsz4]; exact hp)]
      by_cases hhi : j0 + 4 ≤ p ∧ p < j0 + 4 + 4 * rem'
      · rw [dite_eq_left hhi, dite_eq_left (by omega)]
        have hidx : j0 + 4 + 4 * ((p - (j0 + 4)) / 4) = j0 + 4 * ((p - j0) / 4) := by omega
        apply difL2Block_congr (by omega)
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr hidx)
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
      · rw [dite_eq_right hhi]
        by_cases hcur : j0 ≤ p ∧ p < j0 + 4
        · rw [dite_eq_left (by omega)]
          have hsub : p - j0 = 0 ∨ p - j0 = 1 ∨ p - j0 = 2 ∨ p - j0 = 3 := by omega
          rcases hsub with hc | hc | hc | hc
          · have hpEq : p = j0 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 1 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 2 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 3 := by omega
            subst hpEq; simp [b4]
        · rw [dite_eq_right (by omega)]
          exact hb4_ne p hp (by omega)

theorem difFwdLast2_step8 (q q2 J Jq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (v0 v1 v2 v3 : Vec512) (hb : j + 4 * (rem + 8) ≤ buf.size)
    (hv0 : ∀ k : Fin 8, lane64_512 v0 k = difL2Block q q2 J Jq buf (j + 4 * (k.val / 4)) (by omega) (k.val % 4))
    (hv1 : ∀ k : Fin 8, lane64_512 v1 k = difL2Block q q2 J Jq buf (j + 4 * (2 + k.val / 4)) (by omega) (k.val % 4))
    (hv2 : ∀ k : Fin 8, lane64_512 v2 k = difL2Block q q2 J Jq buf (j + 4 * (4 + k.val / 4)) (by omega) (k.val % 4))
    (hv3 : ∀ k : Fin 8, lane64_512 v3 k = difL2Block q q2 J Jq buf (j + 4 * (6 + k.val / 4)) (by omega) (k.val % 4)) :
    let buf' := setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2) (j + 24) v3
    difFwdLast2 q q2 J Jq buf j (rem + 8) hb =
      difFwdLast2 q q2 J Jq buf' (j + 32) rem (by simp [buf', size_setArray8]; omega) := by
  intro buf'
  have hsz' : buf'.size = buf.size := by simp [buf', size_setArray8]
  have hout : ∀ idx (hlt : idx < buf.size), (idx < j ∨ j + 32 ≤ idx) →
      buf'[idx]'(by rw [hsz']; exact hlt) = buf[idx]'hlt := by
    intro idx hlt hor
    simp only [buf']
    rw [getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out hlt (by omega)]
  apply setArray8_eq_of_ext (by rw [difFwdLast2_size, difFwdLast2_size, hsz'])
  intro p hp
  rw [difFwdLast2_size] at hp
  rw [difFwdLast2_prefix_eq q q2 J Jq buf j (rem + 8) hb p hp,
      difFwdLast2_prefix_eq q q2 J Jq buf' (j + 32) rem (by rw [hsz']; omega) p (by rw [hsz']; exact hp)]
  by_cases hhi : j + 32 ≤ p ∧ p < j + 32 + 4 * rem
  · rw [dite_eq_left (by omega), dite_eq_left hhi]
    have hidx : j + 4 * ((p - j) / 4) = j + 32 + 4 * ((p - (j + 32)) / 4) := by omega
    apply difL2Block_congr (by omega)
    · exact (array_get_congr hidx).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
  · rw [dite_eq_right hhi]
    by_cases hcur : j ≤ p ∧ p < j + 32
    · rw [dite_eq_left (by omega)]
      by_cases h0 : p < j + 8
      · simp only [buf']
        rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_at (show j + 8 ≤ buf.size by omega) (by omega) h0 v0, hv0 ⟨p - j, by omega⟩]
      · by_cases h1 : p < j + 16
        · simp only [buf']
          rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
              getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
              getElem_setArray8_at (show j + 8 + 8 ≤ (setArray8 buf j v0).size by rw [size_setArray8]; omega)
                (by omega) h1 v1, hv1 ⟨p - (j + 8), by omega⟩]
          dsimp only
          apply difL2Block_congr (by omega) <;> exact array_get_congr (by omega)
        · by_cases h2 : p < j + 24
          · simp only [buf']
            rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
                getElem_setArray8_at (show j + 16 + 8 ≤ (setArray8 (setArray8 buf j v0) (j + 8) v1).size by simp [size_setArray8]; omega)
                  (by omega) h2 v2, hv2 ⟨p - (j + 16), by omega⟩]
            dsimp only
            apply difL2Block_congr (by omega) <;> exact array_get_congr (by omega)
          · simp only [buf']
            rw [getElem_setArray8_at (show j + 24 + 8 ≤ (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2).size by simp [size_setArray8]; omega)
                  (by omega) (by omega) v3, hv3 ⟨p - (j + 24), by omega⟩]
            dsimp only
            apply difL2Block_congr (by omega) <;> exact array_get_congr (by omega)
    · rw [dite_eq_right (by omega)]
      exact (hout p hp (by omega)).symm

def ditF2Block (q q2 iJ iJq : UInt64) (buf : Array UInt64) (base : Nat) (hb : base + 4 ≤ buf.size)
    (c : Nat) : UInt64 :=
  let y0 := buf[base]'(by omega)
  let y1 := buf[base + 1]'(by omega)
  let y2 := buf[base + 2]'(by omega)
  let y3 := buf[base + 3]'(by omega)
  let a0 := add2Q q2 y0 y1
  let a1 := sub2Q q2 y0 y1
  let b0 := add2Q q2 y2 y3
  let b1 := mulShoup q iJ iJq (y2 + q2 - y3)
  match c with
  | 0 => add2Q q2 a0 b0
  | 1 => add2Q q2 a1 b1
  | 2 => sub2Q q2 a0 b0
  | _ => sub2Q q2 a1 b1

theorem ditF2Block_congr {q q2 iJ iJq : UInt64} {a b : Array UInt64} {base1 base2 c1 c2 : Nat}
    {ha : base1 + 4 ≤ a.size} {hb : base2 + 4 ≤ b.size}
    (hc : c1 = c2)
    (h0 : a[base1]'(by omega) = b[base2]'(by omega))
    (h1 : a[base1 + 1]'(by omega) = b[base2 + 1]'(by omega))
    (h2 : a[base1 + 2]'(by omega) = b[base2 + 2]'(by omega))
    (h3 : a[base1 + 3]'(by omega) = b[base2 + 3]'(by omega)) :
    ditF2Block q q2 iJ iJq a base1 ha c1 = ditF2Block q q2 iJ iJq b base2 hb c2 := by
  unfold ditF2Block; subst hc; rw [h0, h1, h2, h3]

theorem ditF2Block_lt (q q2 iJ iJq : UInt64) (buf : Array UInt64) (base : Nat)
    (hb : base + 4 ≤ buf.size)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJ : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hbuf : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat) (c : Nat) :
    (ditF2Block q q2 iJ iJq buf base hb c).toNat < 2 * q.toNat := by
  unfold ditF2Block; dsimp only
  have ha0 := (add2Q_spec q q2 (buf[base]'(by omega)) (buf[base + 1]'(by omega)) hq2 hq4 (hbuf base (by omega)) (hbuf (base + 1) (by omega))).1
  have ha1 := (sub2Q_spec q q2 (buf[base]'(by omega)) (buf[base + 1]'(by omega)) hqPos hq2 hq4 (hbuf base (by omega)) (hbuf (base + 1) (by omega))).1
  have hb0 := (add2Q_spec q q2 (buf[base + 2]'(by omega)) (buf[base + 3]'(by omega)) hq2 hq4 (hbuf (base + 2) (by omega)) (hbuf (base + 3) (by omega))).1
  have hb1 := (mulShoup_spec q iJ iJq (buf[base + 2]'(by omega) + q2 - buf[base + 3]'(by omega)) hqPos hq4 hiJ hiJq).1
  cases c with
  | zero => exact (add2Q_spec q q2 _ _ hq2 hq4 ha0 hb0).1
  | succ c1 =>
      cases c1 with
      | zero => exact (add2Q_spec q q2 _ _ hq2 hq4 ha1 hb1).1
      | succ c2 =>
          cases c2 with
          | zero => exact (sub2Q_spec q q2 _ _ hqPos hq2 hq4 ha0 hb0).1
          | succ _ => exact (sub2Q_spec q q2 _ _ hqPos hq2 hq4 ha1 hb1).1

private theorem ditInvFirst2_step1_set (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (hb : j + 4 * (rem + 1) ≤ buf.size) :
    ditInvFirst2 q q2 iJ iJq buf j (rem + 1) hb =
      ditInvFirst2 q q2 iJ iJq
        ((((buf.set j (ditF2Block q q2 iJ iJq buf j (by omega) 0) (by omega))
          |>.set (j + 1) (ditF2Block q q2 iJ iJq buf j (by omega) 1) (by simp; omega))
          |>.set (j + 2) (ditF2Block q q2 iJ iJq buf j (by omega) 2) (by simp; omega))
          |>.set (j + 3) (ditF2Block q q2 iJ iJq buf j (by omega) 3) (by simp; omega))
        (j + 4) rem (by simp; omega) := rfl

private theorem ditInvFirst2_prefix_eq (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j0 rem : Nat)
    (hb : j0 + 4 * rem ≤ buf.size) :
    ∀ p (hp : p < buf.size),
      (ditInvFirst2 q q2 iJ iJq buf j0 rem hb)[p]'(by rw [ditInvFirst2_size]; exact hp) =
        if h : j0 ≤ p ∧ p < j0 + 4 * rem then
          ditF2Block q q2 iJ iJq buf (j0 + 4 * ((p - j0) / 4)) (by omega) ((p - j0) % 4)
        else buf[p]'hp := by
  induction rem generalizing buf j0 with
  | zero =>
      intro p hp
      simp only [ditInvFirst2]
      rw [dite_eq_right (by omega)]
  | succ rem' ih =>
      intro p hp
      let b4 := (((buf.set j0 (ditF2Block q q2 iJ iJq buf j0 (by omega) 0) (by omega))
        |>.set (j0 + 1) (ditF2Block q q2 iJ iJq buf j0 (by omega) 1) (by simp; omega))
        |>.set (j0 + 2) (ditF2Block q q2 iJ iJq buf j0 (by omega) 2) (by simp; omega))
        |>.set (j0 + 3) (ditF2Block q q2 iJ iJq buf j0 (by omega) 3) (by simp; omega)
      have hsz4 : b4.size = buf.size := by simp [b4]
      rw [array_get_eq (ditInvFirst2_step1_set q q2 iJ iJq buf j0 rem' hb) (hb := by rw [ditInvFirst2_size]; exact hsz4.symm ▸ hp)]
      have hb4_ne : ∀ idx (hidx : idx < buf.size), (idx < j0 ∨ j0 + 4 ≤ idx) → b4[idx]'(by rw [hsz4]; exact hidx) = buf[idx]'hidx := by
        intro idx hidx hout
        simp only [b4]
        rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 3 ≠ idx by omega),
            Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 2 ≠ idx by omega),
            Array.getElem_set_ne (by simp; omega) (by simp; omega) (show j0 + 1 ≠ idx by omega),
            Array.getElem_set_ne (by omega) hidx (show j0 ≠ idx by omega)]
      rw [ih b4 (j0 + 4) (by rw [hsz4]; omega) p (by rw [hsz4]; exact hp)]
      by_cases hhi : j0 + 4 ≤ p ∧ p < j0 + 4 + 4 * rem'
      · rw [dite_eq_left hhi, dite_eq_left (by omega)]
        have hidx : j0 + 4 + 4 * ((p - (j0 + 4)) / 4) = j0 + 4 * ((p - j0) / 4) := by omega
        apply ditF2Block_congr (by omega)
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr hidx)
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
        · exact (hb4_ne _ (by omega) (by omega)).trans (array_get_congr (by omega))
      · rw [dite_eq_right hhi]
        by_cases hcur : j0 ≤ p ∧ p < j0 + 4
        · rw [dite_eq_left (by omega)]
          have hsub : p - j0 = 0 ∨ p - j0 = 1 ∨ p - j0 = 2 ∨ p - j0 = 3 := by omega
          rcases hsub with hc | hc | hc | hc
          · have hpEq : p = j0 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 1 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 2 := by omega
            subst hpEq; simp [b4, Array.getElem_set]
          · have hpEq : p = j0 + 3 := by omega
            subst hpEq; simp [b4]
        · rw [dite_eq_right (by omega)]
          exact hb4_ne p hp (by omega)

theorem ditInvFirst2_step8 (q q2 iJ iJq : UInt64) (buf : Array UInt64) (j rem : Nat)
    (v0 v1 v2 v3 : Vec512) (hb : j + 4 * (rem + 8) ≤ buf.size)
    (hv0 : ∀ k : Fin 8, lane64_512 v0 k = ditF2Block q q2 iJ iJq buf (j + 4 * (k.val / 4)) (by omega) (k.val % 4))
    (hv1 : ∀ k : Fin 8, lane64_512 v1 k = ditF2Block q q2 iJ iJq buf (j + 4 * (2 + k.val / 4)) (by omega) (k.val % 4))
    (hv2 : ∀ k : Fin 8, lane64_512 v2 k = ditF2Block q q2 iJ iJq buf (j + 4 * (4 + k.val / 4)) (by omega) (k.val % 4))
    (hv3 : ∀ k : Fin 8, lane64_512 v3 k = ditF2Block q q2 iJ iJq buf (j + 4 * (6 + k.val / 4)) (by omega) (k.val % 4)) :
    let buf' := setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2) (j + 24) v3
    ditInvFirst2 q q2 iJ iJq buf j (rem + 8) hb =
      ditInvFirst2 q q2 iJ iJq buf' (j + 32) rem (by simp [buf', size_setArray8]; omega) := by
  intro buf'
  have hsz' : buf'.size = buf.size := by simp [buf', size_setArray8]
  have hout : ∀ idx (hlt : idx < buf.size), (idx < j ∨ j + 32 ≤ idx) →
      buf'[idx]'(by rw [hsz']; exact hlt) = buf[idx]'hlt := by
    intro idx hlt hor
    simp only [buf']
    rw [getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out (by simp [size_setArray8]; exact hlt) (by omega),
        getElem_setArray8_out hlt (by omega)]
  apply setArray8_eq_of_ext (by rw [ditInvFirst2_size, ditInvFirst2_size, hsz'])
  intro p hp
  rw [ditInvFirst2_size] at hp
  rw [ditInvFirst2_prefix_eq q q2 iJ iJq buf j (rem + 8) hb p hp,
      ditInvFirst2_prefix_eq q q2 iJ iJq buf' (j + 32) rem (by rw [hsz']; omega) p (by rw [hsz']; exact hp)]
  by_cases hhi : j + 32 ≤ p ∧ p < j + 32 + 4 * rem
  · rw [dite_eq_left (by omega), dite_eq_left hhi]
    have hidx : j + 4 * ((p - j) / 4) = j + 32 + 4 * ((p - (j + 32)) / 4) := by omega
    apply ditF2Block_congr (by omega)
    · exact (array_get_congr hidx).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
    · exact (array_get_congr (by omega)).trans (hout _ (by omega) (by omega)).symm
  · rw [dite_eq_right hhi]
    by_cases hcur : j ≤ p ∧ p < j + 32
    · rw [dite_eq_left (by omega)]
      by_cases h0 : p < j + 8
      · simp only [buf']
        rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
            getElem_setArray8_at (show j + 8 ≤ buf.size by omega) (by omega) h0 v0, hv0 ⟨p - j, by omega⟩]
      · by_cases h1 : p < j + 16
        · simp only [buf']
          rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
              getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
              getElem_setArray8_at (show j + 8 + 8 ≤ (setArray8 buf j v0).size by rw [size_setArray8]; omega)
                (by omega) h1 v1, hv1 ⟨p - (j + 8), by omega⟩]
          dsimp only
          apply ditF2Block_congr (by omega) <;> exact array_get_congr (by omega)
        · by_cases h2 : p < j + 24
          · simp only [buf']
            rw [getElem_setArray8_out (by simp [size_setArray8]; exact hp) (by omega),
                getElem_setArray8_at (show j + 16 + 8 ≤ (setArray8 (setArray8 buf j v0) (j + 8) v1).size by simp [size_setArray8]; omega)
                  (by omega) h2 v2, hv2 ⟨p - (j + 16), by omega⟩]
            dsimp only
            apply ditF2Block_congr (by omega) <;> exact array_get_congr (by omega)
          · simp only [buf']
            rw [getElem_setArray8_at (show j + 24 + 8 ≤ (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2).size by simp [size_setArray8]; omega)
                  (by omega) (by omega) v3, hv3 ⟨p - (j + 24), by omega⟩]
            dsimp only
            apply ditF2Block_congr (by omega) <;> exact array_get_congr (by omega)
    · rw [dite_eq_right (by omega)]
      exact (hout p hp (by omega)).symm

/-! ## 2. Kernel 1: `ixmp_ntt_pointwise_mul_avx512` -/

/-- SysV ABI: `void ixmp_ntt_pointwise_mul_avx512(uint64_t* buf1, const uint64_t* buf2,
uint64_t rem, uint64_t q, uint64_t qInv)` — 8-wide ZMM sub-Montgomery product + scalar tail. -/
def pwMulAvxKernel : TwoLoopAvxKernel :=
  { entry := [
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r9, .reg .rdx],
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rdx],
      .scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64],
      .scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff],
      .ext (.vpbroadcastqGPR .zmm24 .r11),
      .ext (.vpbroadcastqGPR .zmm25 .rcx),
      .ext (.vpbroadcastqGPR .zmm26 .r8),
      .scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]
    ]
    body8 := [
      .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0)),
      .avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rsi 0))
    ] ++ mulMont_zmm .zmm0 .zmm0 .zmm1 .zmm25 .zmm26 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 .zmm22 ++ [
      .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rsi, .mem (Asm.mBase .rsi 64)],
      .scalar (Op.decM .w64) [.reg .r10]
    ]
    tailCheck := [
      .scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r9, .imm 7]
    ]
    body1 := liftScalar pwMulKernel.body
    done := [.avx512 .vzeroupper] }

def ixmp_ntt_pointwise_mul_avx512_prog : List FlatInstr := pwMulAvxKernel.prog
def ixmp_ntt_pointwise_mul_avx512_bytes : ByteArray := pwMulAvxKernel.bytes

private theorem pwMulAvx_valid : pwMulAvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem pwMulAvx_linE  : pwMulAvxKernel.entry.all isLinearFlat = true := by decide
private theorem pwMulAvx_linB8 : pwMulAvxKernel.body8.all isLinearFlat = true := by decide
private theorem pwMulAvx_linTC : pwMulAvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem pwMulAvx_linB1 : pwMulAvxKernel.body1.all isLinearFlat = true := by decide
private theorem pwMulAvx_linD  : pwMulAvxKernel.done.all isLinearFlat = true := by decide
private theorem pwMulAvx_lenE  : (encodeFlatList pwMulAvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem pwMulAvx_lenB8 : (encodeFlatList pwMulAvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem pwMulAvx_lenTC : (encodeFlatList pwMulAvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem pwMulAvx_lenB1 : (encodeFlatList pwMulAvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem pwMulAvx_lenD  : (encodeFlatList pwMulAvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_pwMulAvx_body8
    (b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i cnt remAll : Nat)
    (hi1 : i + 8 ≤ buf1.size) (hi2 : i + 8 ≤ buf2.size) (hcnt : 1 ≤ cnt)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st : Avx512State)
    (hm1 : MemArray st.core.memory b1Ptr buf1) (hw1 : MemWritable st.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st.core.memory b2Ptr buf2)
    (hrdi : st.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i))
    (hrcx : st.core.readReg .rcx = q) (hr8 : st.core.readReg .r8 = qInv)
    (hr9  : st.core.readReg .r9  = UInt64.ofNat remAll)
    (hr10 : st.core.readReg .r10 = UInt64.ofNat cnt)
    (hzM  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQI : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = qInv) :
    ∃ (st' : Avx512State) (vOut : Vec512),
      execFlatSeq pwMulAvxKernel.body8 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ k : Fin 8, lane64_512 vOut k = mulMont q qInv (buf1[i + k.val]'(by omega)) (buf2[i + k.val]'(by omega))) ∧
      MemArray st'.core.memory b1Ptr (setArray8 buf1 i vOut) ∧
      MemWritable st'.core.memory b1Ptr buf1.size ∧
      MemArray st'.core.memory b2Ptr buf2 ∧
      st'.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * (i + 8)) ∧
      st'.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * (i + 8)) ∧
      st'.core.readReg .rcx = q ∧ st'.core.readReg .r8 = qInv ∧
      st'.core.readReg .r9  = UInt64.ofNat remAll ∧
      st'.core.readReg .r10 = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm26) k = qInv) ∧
      (∀ addr v, (b1Ptr.toNat + 8 * buf1.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ b1Ptr.toNat) →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno1 := hm1.noWrap; have hno2 := hm2.noWrap
  let vA := ofLanes64_512 fun k : Fin 8 => buf1[i + k.val]'(by omega)
  let vB := ofLanes64_512 fun k : Fin 8 => buf2[i + k.val]'(by omega)
  let st1 : Avx512State := { st.setZmm .zmm0 vA with
    rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))).encode.length }
  let st2 : Avx512State := { st1.setZmm .zmm1 vB with
    rip := st1.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rsi 0))).encode.length }
  have hld : execFlatSeq [
      .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0)),
      .avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rsi 0))] st = .ok st2 := by
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm0 (Asm.mBase .rdi 0) vA st
      (by rw [mBase_eval_0, hrdi]; exact read512?_of_memArray hm1 hi1)) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm1 (Asm.mBase .rsi 0) vB st1
      (by rw [mBase_eval_0]; simpa [st1, hrsi] using read512?_of_memArray hm2 hi2)) (execFlatSeq_nil _)
  have hst2_z0 : st2.readZmm .zmm0 = vA :=
    (readZmm_setZmm_ne st1 (by decide) vB).trans (readZmm_setZmm_eq st .zmm0 vA)
  have hst2_z1 : st2.readZmm .zmm1 = vB := readZmm_setZmm_eq st1 .zmm1 vB
  have hst2_z24 : st2.readZmm .zmm24 = st.readZmm .zmm24 :=
    (readZmm_setZmm_ne st1 (by decide) vB).trans (readZmm_setZmm_ne st (by decide) vA)
  have hst2_z25 : st2.readZmm .zmm25 = st.readZmm .zmm25 :=
    (readZmm_setZmm_ne st1 (by decide) vB).trans (readZmm_setZmm_ne st (by decide) vA)
  have hst2_z26 : st2.readZmm .zmm26 = st.readZmm .zmm26 :=
    (readZmm_setZmm_ne st1 (by decide) vB).trans (readZmm_setZmm_ne st (by decide) vA)
  obtain ⟨st3, hmul, hreg3, hmem3, _, hout3, hpres3⟩ :=
    exec_mulMont_zmm .zmm0 .zmm0 .zmm1 .zmm25 .zmm26 .zmm24
      .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 .zmm22
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) st2
      (fun k => by rw [hst2_z24]; exact hzM k)
  let vOut := st3.readZmm .zmm0
  have hvOut : ∀ k : Fin 8, lane64_512 vOut k = mulMont q qInv (buf1[i + k.val]'(by omega)) (buf2[i + k.val]'(by omega)) := by
    intro k
    rw [hout3 k, hst2_z0, hst2_z1, hst2_z25, hst2_z26, hzQ k, hzQI k,
        lane64_512_ofLanes64_512, lane64_512_ofLanes64_512]
  have hcore3_reg : ∀ g, st3.core.readReg g = st.core.readReg g := fun g => by
    unfold Core.readReg; rw [hreg3]; simp [st2, st1]
  have hcore3_mem : st3.core.memory = st.core.memory := by rw [hmem3]; simp [st2, st1]
  let mem4 := Avx512.writeBytes64 st.core.memory (b1Ptr + UInt64.ofNat (8 * i)) vOut
  let st4 : Avx512State := { st3 with
    core := { st3.core with memory := mem4 }
    rip := st3.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0)).encode.length }
  let c5 := ({ st3.core with memory := mem4 } : Core).setReg .rdi (b1Ptr + UInt64.ofNat (8 * (i + 8)))
  let c6 := c5.setReg .rsi (b2Ptr + UInt64.ofNat (8 * (i + 8)))
  let c7 := c6.setReg .r10 (UInt64.ofNat (cnt - 1))
  let st5 : Avx512State := { st4 with core := c5, rip := st4.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)]).encode.length }
  let st6 : Avx512State := { st5 with core := c6, rip := st5.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .rsi, .mem (Asm.mBase .rsi 64)]).encode.length }
  let st7 : Avx512State := { st6 with
    core := c7
    rip := st6.rip + UInt64.ofNat (FlatInstr.scalar (Op.decM .w64) [.reg .r10]).encode.length
    flags := {
      carry := st6.flags.carry
      zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
      sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
      overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } }
  have htail : execFlatSeq [
      .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rsi, .mem (Asm.mBase .rsi 64)],
      .scalar (Op.decM .w64) [.reg .r10]] st3 = .ok st7 := by
    refine execFlatSeq_step (execFlat_vmovdqu64Store (Asm.mBase .rdi 0) .zmm0 mem4 st3 (by
      rw [mBase_eval_0, hcore3_reg .rdi, hrdi, hcore3_mem]; exact write512?_of_writable hno1 hw1 hi1)) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .rdi (Asm.mBase .rdi 64) st4
      rw [mBase_eval_disp, show st4.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i) by
            simpa [st4, readReg_withMem, hcore3_reg] using hrdi,
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 b1Ptr i 8 (by omega)] at hx
      exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .rsi (Asm.mBase .rsi 64) st5
      rw [mBase_eval_disp, show st5.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i) by
            simpa [st5, c5, st4, readReg_setReg, readReg_withMem, hcore3_reg] using hrsi,
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 b2Ptr i 8 (by omega)] at hx
      exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_dec64 .r10 st6
      rw [show st6.core.readReg .r10 = UInt64.ofNat cnt by
            simpa [st6, c6, c5, st5, st4, readReg_setReg, readReg_withMem, hcore3_reg] using hr10,
          u64_ofNat_sub_1 hcnt] at hx
      exact hx) (execFlatSeq_nil _)
  have hfull : execFlatSeq pwMulAvxKernel.body8 st = .ok st7 := by
    unfold pwMulAvxKernel; dsimp only
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ hld hmul) htail
  refine ⟨st7, vOut, hfull, by rw [show st7.flags.zero = (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero from rfl,
    aluFlags_sub_w64_zero, u64_ofNat_sub_1 hcnt], hvOut,
    memArray_write512 hm1 hi1 vOut, memWritable_write512 hw1 _ _,
    memArray_write512_disjoint hm2 hno1 hdisj hi1 vOut,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st7, c7, c6, c5, readReg_setReg]
  · simp [st7, c7, c6, readReg_setReg]
  · simp [st7, c7, c6, c5, readReg_setReg, readReg_withMem, hcore3_reg, hrcx]
  · simp [st7, c7, c6, c5, readReg_setReg, readReg_withMem, hcore3_reg, hr8]
  · simp [st7, c7, c6, c5, readReg_setReg, readReg_withMem, hcore3_reg, hr9]
  · simp [st7, c7, readReg_setReg]
  · simp [st7, c7, c6, c5, readReg_setReg, readReg_withMem, hcore3_reg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [st7, c7, c6, c5, readReg_setReg, readReg_withMem, hcore3_reg]
  · intro k; change lane64_512 (st3.readZmm .zmm24) k = mask32
    rw [hpres3 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst2_z24]; exact hzM k
  · intro k; change lane64_512 (st3.readZmm .zmm25) k = q
    rw [hpres3 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst2_z25]; exact hzQ k
  · intro k; change lane64_512 (st3.readZmm .zmm26) k = qInv
    rw [hpres3 .zmm26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst2_z26]; exact hzQI k
  · intro addr v hd hno hr
    exact read64?_writeBytes64_disjoint hno1 hd hno hi1 hr

/-- Body execution theorem for `ixmp_ntt_pointwise_mul_avx512` stopping at `pwMulAvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_pointwise_mul_avx512_body
    (textBase b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_pointwise_mul_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat pwMulAvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      MemArray stR.core.memory b2Ptr buf2 ∧
      (∀ r, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok r →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok r) := by
  have hno1 := hm1.noWrap
  let vecCnt := rem0 / 8
  let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf1.size) (hr : r ≤ vecCnt),
      let i := i0 + 8 * (vecCnt - r)
      pointwiseMulQLoop q qInv cur buf2 i (8 * r + tailCnt) (by omega) (by omega) = resArr ∧
      MemArray c.memory b1Ptr cur ∧ MemWritable c.memory b1Ptr buf1.size ∧ MemArray c.memory b2Ptr buf2 ∧
      c.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rcx = q ∧ c.readReg .r8 = qInv ∧
      c.readReg .r9 = UInt64.ofNat rem0 ∧ c.readReg .r10 = UInt64.ofNat r ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = qInv) ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf1.size),
      let i := i0 + 8 * vecCnt
      pointwiseMulQLoop q qInv cur buf2 i tailCnt (by omega) (by omega) = resArr ∧
      MemArray c.memory b1Ptr cur ∧ MemWritable c.memory b1Ptr buf1.size ∧ MemArray c.memory b2Ptr buf2 ∧
      c.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rcx = q ∧ c.readReg .r8 = qInv ∧ c.readReg .r9 = UInt64.ofNat rem0 ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf1.size) (hr : r ≤ tailCnt),
      let i := i0 + 8 * vecCnt + (tailCnt - r)
      pointwiseMulQLoop q qInv cur buf2 i r (by omega) (by omega) = resArr ∧
      MemArray c.memory b1Ptr cur ∧ MemWritable c.memory b1Ptr buf1.size ∧ MemArray c.memory b2Ptr buf2 ∧
      c.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i) ∧
      c.readReg .rcx = q ∧ c.readReg .r8 = qInv ∧ c.readReg .r9 = UInt64.ofNat r ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
    MemArray c.memory b1Ptr resArr ∧ MemArray c.memory b2Ptr buf2 ∧
    (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
      c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    pwMulAvxKernel.run_body_spec pwMulAvx_valid pwMulAvx_linE pwMulAvx_linB8 pwMulAvx_linTC pwMulAvx_linB1 pwMulAvx_linD
      pwMulAvx_lenE pwMulAvx_lenB8 pwMulAvx_lenTC pwMulAvx_lenB1 pwMulAvx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        let c1 := st0.core.setReg .r9 (UInt64.ofNat rem0)
        let c2 := c1.setReg .r10 (UInt64.ofNat rem0)
        let c3 := c2.setReg .r10 (UInt64.ofNat vecCnt)
        let c4 := c3.setReg .r11 mask32
        let s1 : Avx512State :=
          { st0 with
            core := c1
            rip := st0.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r9, .reg .rdx]).encode.length }
        let s2 : Avx512State :=
          { s1 with
            core := c2
            rip := s1.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rdx]).encode.length }
        let s3 : Avx512State :=
          { s2 with
            core := c3
            rip := s2.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64]).encode.length
            flags := s2.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut (ByteEval.shiftFlags .shr .w64 (UInt64.ofNat rem0) 3) }
        let s4 : Avx512State :=
          { s3 with
            core := c4
            rip := s3.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff]).encode.length }
        let s5 : Avx512State :=
          { s4.setZmm .zmm24 (vec512Broadcast64Word mask32) with
            rip := s4.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm24 .r11)).encode.length }
        let s6 : Avx512State :=
          { s5.setZmm .zmm25 (vec512Broadcast64Word q) with
            rip := s5.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm25 .rcx)).encode.length }
        let s7 : Avx512State :=
          { s6.setZmm .zmm26 (vec512Broadcast64Word qInv) with
            rip := s6.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm26 .r8)).encode.length }
        let s8 : Avx512State :=
          { s7 with
            rip := s7.rip + UInt64.ofNat (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]).encode.length
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt) }
        have hseq : execFlatSeq pwMulAvxKernel.entry st0 = .ok s8 := by
          unfold pwMulAvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_movRR .r9 .rdx st0; rw [hrdx] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_movRR .r10 .rdx s1
            rw [show s1.core.readReg .rdx = UInt64.ofNat rem0 by change c1.readReg .rdx = _; simp [c1, readReg_setReg, hrdx]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_shrImm .r10 3 (by decide) s2
            rw [show s2.core.readReg .r10 = UInt64.ofNat rem0 by change c2.readReg .r10 = _; simp [c2, readReg_setReg],
                u64_shr3_eq_div8 rem0 (by omega)] at hx; exact hx) ?_
          refine execFlatSeq_step (execFlat_movImm32_mask32 .r11 s3) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm24 .r11 s4
            rw [show s4.core.readReg .r11 = mask32 by change c4.readReg .r11 = _; simp [c4, readReg_setReg]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm25 .rcx s5
            rw [show s5.core.readReg .rcx = q by change c4.readReg .rcx = _; simp [c4, c3, c2, c1, readReg_setReg, hrcx]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm26 .r8 s6
            rw [show s6.core.readReg .r8 = qInv by change c4.readReg .r8 = _; simp [c4, c3, c2, c1, readReg_setReg, hr8]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_testRR .r10 .r10 s7
            rw [show s7.core.readReg .r10 = UInt64.ofNat vecCnt by change c4.readReg .r10 = _; simp [c4, c3, readReg_setReg]] at hx; exact hx)
            (execFlatSeq_nil _)
        have hzf : s8.flags.zero = some (UInt64.ofNat vecCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt)).zero = _
          rw [aluFlags_and_w64_zero, UInt64.and_self]
        have hcore8 : s8.core = c4 := rfl
        have hmem8 : s8.core.memory = st0.core.memory := rfl
        have hzmms8 : s8.zmms = ((st0.zmms.set .zmm24 (vec512Broadcast64Word mask32)).set .zmm25 (vec512Broadcast64Word q)).set .zmm26 (vec512Broadcast64Word qInv) := rfl
        refine ⟨s8, hseq, hzf, buf1, rfl, Nat.le_refl _, ?_, by rw [hmem8]; exact hm1,
          by rw [hmem8]; exact hw1, by rw [hmem8]; exact hm2,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun rv hrv => by rw [hmem8]; exact hrv⟩
        · exact pointwiseMulQLoop_congr rfl (by omega) hremEq
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrdi]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrsi]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrcx]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hr8]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg]
        · rw [hcore8]; simp [c4, c3, readReg_setReg]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg]
        · rw [hcore8]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c4, c3, c2, c1, readReg_setReg]
        · intro k; rw [hzmms8, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 mask32 k
        · intro k; rw [hzmms8, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 q k
        · intro k; rw [hzmms8, ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 qInv k)
      -- hvecBody
      (by
        intro r st hrle hinv
        rcases hinv with ⟨cur, hsz, _, hres, hm1c, hw1c, hm2c, hrdiC, hrsiC, hrcxC, hr8C, hr9C, hr10C, hrspC, hcsC, hzM, hzQ, hzQI, hretC⟩
        let i := i0 + 8 * (vecCnt - (r + 1))
        obtain ⟨st', vOut, hseq, hzf, hvOut, hm1', hw1', hm2', hrdi', hrsi', hrcx', hr8', hr9', hr10', hrsp', hcs', hzM', hzQ', hzQI', hretPres⟩ :=
          exec_pwMulAvx_body8 b1Ptr b2Ptr q qInv cur buf2 i (r + 1) rem0 (by omega) (by omega) (by omega)
            (by rw [hsz]; exact hdisj) st hm1c (by rw [hsz]; exact hw1c) hm2c hrdiC hrsiC hrcxC hr8C hr9C hr10C hzM hzQ hzQI
        have hiNext : i + 8 = i0 + 8 * (vecCnt - r) := by omega
        have hstep := pointwiseMulQLoop_step8 q qInv cur buf2 i (8 * r + tailCnt) vOut (by omega) (by omega) hvOut
        have hres' : pointwiseMulQLoop q qInv (setArray8 cur i vOut) buf2 (i0 + 8 * (vecCnt - r)) (8 * r + tailCnt)
            (by rw [size_setArray8]; omega) (by omega) = resArr := by
          rw [← hres]
          have h1e := pointwiseMulQLoop_congr (q := q) (qInv := qInv) (buf1 := cur) (buf1' := cur) (buf2 := buf2)
            (i := i) (i' := i) (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8)
            (h1 := by omega) (h2 := by omega) (h1' := by omega) (h2' := by omega) rfl rfl (by omega)
          rw [h1e, hstep]
          exact pointwiseMulQLoop_congr rfl hiNext.symm rfl
        refine ⟨st', hseq, by simpa using hzf, setArray8 cur i vOut, by rw [size_setArray8]; exact hsz, by omega,
          hres', hm1', by rw [← hsz]; exact hw1', hm2',
          by rw [hrdi', hiNext], by rw [hrsi', hiNext], hrcx', hr8', hr9', by simpa using hr10',
          hrsp'.trans hrspC, calleeSaved_trans hcsC hcs', hzM', hzQ', hzQI',
          fun rv hrv => hretPres _ rv (by rw [hsz]; exact hrspDisj) hrspNo (hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hm1c, hw1c, hm2c, hrdiC, hrsiC, hrcxC, hr8C, hr9C, _, hrspC, hcsC, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hm1c, hw1c, hm2c, by simpa using hrdiC, by simpa using hrsiC,
          hrcxC, hr8C, hr9C, hrspC, hcsC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hm1c, hw1c, hm2c, hrdiC, hrsiC, hrcxC, hr8C, hr9C, hrspC, hcsC, hretC⟩
        let c1 := st.core.setReg .r9 (UInt64.ofNat tailCnt)
        let st1 : Avx512State := { st with
          core := c1
          rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .r9, .imm 7]).encode.length
          flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq pwMulAvxKernel.tailCheck st = .ok st1 := by
          unfold pwMulAvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .r9 7 st
            rw [hr9C, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by simpa [st1, c1, Core.setReg] using hm1c, by simpa [st1, c1, Core.setReg] using hw1c,
          by simpa [st1, c1, Core.setReg] using hm2c,
          by simp [st1, c1, readReg_setReg, hrdiC], by simp [st1, c1, readReg_setReg, hrsiC],
          by simp [st1, c1, readReg_setReg, hrcxC], by simp [st1, c1, readReg_setReg, hr8C],
          by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg, hrspC],
          calleeSaved_trans hcsC ⟨by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg],
            by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg],
            by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg]⟩,
          by simpa [st1, c1, Core.setReg] using hretC⟩)
      -- htailBody (reuses NttScalar.exec_pwMul_body directly via execFlatSeq_liftScalar!)
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hm1c, hw1c, hm2c, hrdiC, hrsiC, hrcxC, hr8C, hr9C, hrspC, hcsC, hretC⟩
        let i := i0 + 8 * vecCnt + (tailCnt - (r + 1))
        obtain ⟨bs', hsc, hzf, hm1', hw1', hm2', hrdi', hrsi', hrcx', hr8', hr9', hrsp', hcs', hretPres⟩ :=
          exec_pwMul_body b1Ptr b2Ptr q qInv cur buf2 i (r + 1) (by omega) (by omega) (by omega)
            (by rw [hsz]; exact hdisj) ⟨st.core, st.rip, st.flags⟩ hm1c (by rw [hsz]; exact hw1c) hm2c
            hrdiC hrsiC hrcxC hr8C hr9C
        have hiNext : i + 1 = i0 + 8 * vecCnt + (tailCnt - r) := by omega
        have hres' : pointwiseMulQLoop q qInv (cur.set i (mulMont q qInv (cur[i]'(by omega)) (buf2[i]'(by omega))) (by omega))
            buf2 (i0 + 8 * vecCnt + (tailCnt - r)) r (by rw [Array.size_set]; omega) (by omega) = resArr := by
          rw [← hres, pointwiseMulQLoop_step1]
          exact pointwiseMulQLoop_congr rfl hiNext.symm rfl
        refine ⟨{ st with core := bs'.core, rip := bs'.rip, flags := bs'.flags },
          execFlatSeq_liftScalar pwMulKernel.body st bs' hsc, by simpa using hzf,
          cur.set i (mulMont q qInv (cur[i]'(by omega)) (buf2[i]'(by omega))) (by omega),
          by rw [Array.size_set]; exact hsz, by omega, hres', hm1', by rw [← hsz]; exact hw1', hm2',
          by rw [hrdi', hiNext], by rw [hrsi', hiNext], hrcx', hr8', by simpa using hr9',
          hrsp'.trans hrspC, calleeSaved_trans hcsC hcs',
          fun rv hrv => hretPres _ rv (by rw [hsz]; exact hrspDisj) hrspAl hrspNo (hretC rv hrv)⟩)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hm1c, _, hm2c, _, _, _, _, _, hrspC, hcsC, hretC⟩
        have hcurEq : cur = resArr := by simpa [pointwiseMulQLoop] using hres
        refine ⟨_, execFlatSeq_step (execFlat_vzeroupper stD) (execFlatSeq_nil _),
          hrspC, hcsC, hcurEq ▸ hm1c, hm2c, hretC⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2⟩

/-- **Theorem (`ixmp_ntt_pointwise_mul_avx512` refines `NttFast.pointwiseMulQLoop`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, unconditionally bit-exact for ALL `UInt64`! -/
theorem ixmp_ntt_pointwise_mul_avx512_refines
    (textBase retAddr b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_pointwise_mul_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      MemArray coreR.memory b2Ptr buf2 := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hm1R, hm2R, hretPres⟩ :=
    ixmp_ntt_pointwise_mul_avx512_body textBase b1Ptr b2Ptr q qInv buf1 buf2 i0 rem0 h1 h2 hdisj
      st0 hrip0 hm1 hw1 hm2 hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hrspDisj
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    pwMulAvxKernel.finish_ret pwMulAvx_valid pwMulAvx_lenE pwMulAvx_lenB8 pwMulAvx_lenTC pwMulAvx_lenB1 pwMulAvx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hm1R, hm2R⟩

theorem ixmp_ntt_pointwise_mul_avx512_refines_U32
    (textBase retAddr b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 : UInt32) (rem0 : Nat)
    (h1 : i0.toNat + rem0 ≤ buf1.size) (h2 : i0.toNat + rem0 ≤ buf2.size)
    (h1u : i0.toNat + rem0 < 2 ^ 32)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm1 : MemArray st0.core.memory b1Ptr buf1) (hw1 : MemWritable st0.core.memory b1Ptr buf1.size)
    (hm2 : MemArray st0.core.memory b2Ptr buf2)
    (hrdi : st0.core.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0.toNat))
    (hrsi : st0.core.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0.toNat))
    (hrdx : st0.core.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : st0.core.readReg .rcx = q) (hr8 : st0.core.readReg .r8 = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : b1Ptr.toNat + 8 * buf1.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ b1Ptr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_pointwise_mul_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory b1Ptr (pointwiseMulQLoopU32 q qInv buf1 buf2 i0 rem0 h1 h2 h1u) ∧
      MemArray coreR.memory b2Ptr buf2 := by
  rw [pointwiseMulQLoopU32_eq]
  exact ixmp_ntt_pointwise_mul_avx512_refines textBase retAddr b1Ptr b2Ptr q qInv buf1 buf2 i0.toNat rem0
    h1 h2 hdisj st0 hrip0 hm1 hw1 hm2 hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hrspDisj hret

/-! ## 3. Kernel 2: `ixmp_ntt_pointwise_sqr_avx512` -/

/-- SysV ABI: `void ixmp_ntt_pointwise_sqr_avx512(uint64_t* buf, uint64_t rem,
uint64_t q, uint64_t qInv)` — 8-wide ZMM sub-Montgomery squaring + scalar tail. -/
def pwSqrAvxKernel : TwoLoopAvxKernel :=
  { entry := [
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r8, .reg .rdx],
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi],
      .scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64],
      .scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff],
      .ext (.vpbroadcastqGPR .zmm24 .r11),
      .ext (.vpbroadcastqGPR .zmm25 .r8),
      .ext (.vpbroadcastqGPR .zmm26 .rcx),
      .scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]
    ]
    body8 := [
      .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))
    ] ++ mulMont_zmm .zmm0 .zmm0 .zmm0 .zmm25 .zmm26 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 .zmm22 ++ [
      .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
      .scalar (Op.decM .w64) [.reg .r10]
    ]
    tailCheck := [
      .scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]
    ]
    body1 := liftScalar pwSqrKernel.body
    done := [.avx512 .vzeroupper] }

def ixmp_ntt_pointwise_sqr_avx512_prog : List FlatInstr := pwSqrAvxKernel.prog
def ixmp_ntt_pointwise_sqr_avx512_bytes : ByteArray := pwSqrAvxKernel.bytes

private theorem pwSqrAvx_valid : pwSqrAvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem pwSqrAvx_linE  : pwSqrAvxKernel.entry.all isLinearFlat = true := by decide
private theorem pwSqrAvx_linB8 : pwSqrAvxKernel.body8.all isLinearFlat = true := by decide
private theorem pwSqrAvx_linTC : pwSqrAvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem pwSqrAvx_linB1 : pwSqrAvxKernel.body1.all isLinearFlat = true := by decide
private theorem pwSqrAvx_linD  : pwSqrAvxKernel.done.all isLinearFlat = true := by decide
private theorem pwSqrAvx_lenE  : (encodeFlatList pwSqrAvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem pwSqrAvx_lenB8 : (encodeFlatList pwSqrAvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem pwSqrAvx_lenTC : (encodeFlatList pwSqrAvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem pwSqrAvx_lenB1 : (encodeFlatList pwSqrAvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem pwSqrAvx_lenD  : (encodeFlatList pwSqrAvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_pwSqrAvx_body8
    (bPtr q qInv : Word) (buf : Array UInt64) (i cnt remAll : Nat)
    (hi : i + 8 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (st : Avx512State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i))
    (hrsi : st.core.readReg .rsi = UInt64.ofNat remAll)
    (hr8  : st.core.readReg .r8  = q) (hrcx : st.core.readReg .rcx = qInv)
    (hr10 : st.core.readReg .r10 = UInt64.ofNat cnt)
    (hzM  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ  : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQI : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = qInv) :
    ∃ (st' : Avx512State) (vOut : Vec512),
      execFlatSeq pwSqrAvxKernel.body8 st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ k : Fin 8, lane64_512 vOut k = mulMont q qInv (buf[i + k.val]'(by omega)) (buf[i + k.val]'(by omega))) ∧
      MemArray st'.core.memory bPtr (setArray8 buf i vOut) ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (i + 8)) ∧
      st'.core.readReg .rsi = UInt64.ofNat remAll ∧
      st'.core.readReg .r8  = q ∧ st'.core.readReg .rcx = qInv ∧
      st'.core.readReg .r10 = UInt64.ofNat (cnt - 1) ∧
      st'.core.readReg .rsp = st.core.readReg .rsp ∧
      CalleeSavedPreserved st.core st'.core ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm26) k = qInv) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  let vA := ofLanes64_512 fun k : Fin 8 => buf[i + k.val]'(by omega)
  let st1 : Avx512State := { st.setZmm .zmm0 vA with
    rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))).encode.length }
  have hld : execFlatSeq [.avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))] st = .ok st1 :=
    execFlatSeq_step (execFlat_vmovdqu64Load .zmm0 (Asm.mBase .rdi 0) vA st
      (by rw [mBase_eval_0, hrdi]; exact read512?_of_memArray hm hi)) (execFlatSeq_nil _)
  have hst1_z0  : st1.readZmm .zmm0  = vA := readZmm_setZmm_eq st .zmm0 vA
  have hst1_z24 : st1.readZmm .zmm24 = st.readZmm .zmm24 := readZmm_setZmm_ne st (by decide) vA
  have hst1_z25 : st1.readZmm .zmm25 = st.readZmm .zmm25 := readZmm_setZmm_ne st (by decide) vA
  have hst1_z26 : st1.readZmm .zmm26 = st.readZmm .zmm26 := readZmm_setZmm_ne st (by decide) vA
  obtain ⟨st2, hmul, hreg2, hmem2, _, hout2, hpres2⟩ :=
    exec_mulMont_zmm .zmm0 .zmm0 .zmm0 .zmm25 .zmm26 .zmm24
      .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 .zmm22
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) st1
      (fun k => by rw [hst1_z24]; exact hzM k)
  let vOut := st2.readZmm .zmm0
  have hvOut : ∀ k : Fin 8, lane64_512 vOut k = mulMont q qInv (buf[i + k.val]'(by omega)) (buf[i + k.val]'(by omega)) := by
    intro k
    rw [hout2 k, hst1_z0, hst1_z25, hst1_z26, hzQ k, hzQI k, lane64_512_ofLanes64_512]
  have hcore2_reg : ∀ g, st2.core.readReg g = st.core.readReg g := fun g => by
    unfold Core.readReg; rw [hreg2]; simp [st1]
  have hcore2_mem : st2.core.memory = st.core.memory := by rw [hmem2]; simp [st1]
  let mem3 := Avx512.writeBytes64 st.core.memory (bPtr + UInt64.ofNat (8 * i)) vOut
  let st3 : Avx512State := { st2 with
    core := { st2.core with memory := mem3 }
    rip := st2.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0)).encode.length }
  let c4 := ({ st2.core with memory := mem3 } : Core).setReg .rdi (bPtr + UInt64.ofNat (8 * (i + 8)))
  let c5 := c4.setReg .r10 (UInt64.ofNat (cnt - 1))
  let st4 : Avx512State := { st3 with core := c4, rip := st3.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)]).encode.length }
  let st5 : Avx512State := { st4 with
    core := c5
    rip := st4.rip + UInt64.ofNat (FlatInstr.scalar (Op.decM .w64) [.reg .r10]).encode.length
    flags := {
      carry := st4.flags.carry
      zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
      sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
      overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } }
  have htail : execFlatSeq [
      .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 64)],
      .scalar (Op.decM .w64) [.reg .r10]] st2 = .ok st5 := by
    refine execFlatSeq_step (execFlat_vmovdqu64Store (Asm.mBase .rdi 0) .zmm0 mem3 st2 (by
      rw [mBase_eval_0, hcore2_reg .rdi, hrdi, hcore2_mem]; exact write512?_of_writable hno hw hi)) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .rdi (Asm.mBase .rdi 64) st3
      rw [mBase_eval_disp, show st3.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i) by
            simpa [st3, readReg_withMem, hcore2_reg] using hrdi,
          show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
          addr_add_disp8 bPtr i 8 (by omega)] at hx
      exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_dec64 .r10 st4
      rw [show st4.core.readReg .r10 = UInt64.ofNat cnt by
            simpa [st4, c4, st3, readReg_setReg, readReg_withMem, hcore2_reg] using hr10,
          u64_ofNat_sub_1 hcnt] at hx
      exact hx) (execFlatSeq_nil _)
  have hfull : execFlatSeq pwSqrAvxKernel.body8 st = .ok st5 := by
    unfold pwSqrAvxKernel; dsimp only
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ hld hmul) htail
  refine ⟨st5, vOut, hfull, by rw [show st5.flags.zero = (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero from rfl,
    aluFlags_sub_w64_zero, u64_ofNat_sub_1 hcnt], hvOut,
    memArray_write512 hm hi vOut, memWritable_write512 hw _ _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st5, c5, c4, readReg_setReg]
  · simp [st5, c5, c4, readReg_setReg, readReg_withMem, hcore2_reg, hrsi]
  · simp [st5, c5, c4, readReg_setReg, readReg_withMem, hcore2_reg, hr8]
  · simp [st5, c5, c4, readReg_setReg, readReg_withMem, hcore2_reg, hrcx]
  · simp [st5, c5, readReg_setReg]
  · simp [st5, c5, c4, readReg_setReg, readReg_withMem, hcore2_reg]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [st5, c5, c4, readReg_setReg, readReg_withMem, hcore2_reg]
  · intro k; change lane64_512 (st2.readZmm .zmm24) k = mask32
    rw [hpres2 .zmm24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst1_z24]; exact hzM k
  · intro k; change lane64_512 (st2.readZmm .zmm25) k = q
    rw [hpres2 .zmm25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst1_z25]; exact hzQ k
  · intro k; change lane64_512 (st2.readZmm .zmm26) k = qInv
    rw [hpres2 .zmm26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hst1_z26]; exact hzQI k
  · intro addr v hd hno' hr
    exact read64?_writeBytes64_disjoint hno hd hno' hi hr

/-- Body execution theorem for `ixmp_ntt_pointwise_sqr_avx512` stopping at `pwSqrAvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_pointwise_sqr_avx512_body
    (textBase bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_pointwise_sqr_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat pwSqrAvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok rv) := by
  have hno := hm.noWrap
  let vecCnt := rem0 / 8
  let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := pointwiseSqrQLoop q qInv buf i0 rem0 h
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ vecCnt),
      let i := i0 + 8 * (vecCnt - r)
      pointwiseSqrQLoop q qInv cur i (8 * r + tailCnt) (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧
      c.readReg .r8 = q ∧ c.readReg .rcx = qInv ∧ c.readReg .r10 = UInt64.ofNat r ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = qInv) ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size),
      let i := i0 + 8 * vecCnt
      pointwiseSqrQLoop q qInv cur i tailCnt (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧ c.readReg .r8 = q ∧ c.readReg .rcx = qInv ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ tailCnt),
      let i := i0 + 8 * vecCnt + (tailCnt - r)
      pointwiseSqrQLoop q qInv cur i r (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * i) ∧
      c.readReg .rsi = UInt64.ofNat r ∧ c.readReg .r8 = q ∧ c.readReg .rcx = qInv ∧
      c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = st0.core.readReg .rsp ∧ CalleeSavedPreserved st0.core c ∧ MemArray c.memory bPtr resArr ∧
    (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
      c.memory.read64? (st0.core.readReg .rsp) = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    pwSqrAvxKernel.run_body_spec pwSqrAvx_valid pwSqrAvx_linE pwSqrAvx_linB8 pwSqrAvx_linTC pwSqrAvx_linB1 pwSqrAvx_linD
      pwSqrAvx_lenE pwSqrAvx_lenB8 pwSqrAvx_lenTC pwSqrAvx_lenB1 pwSqrAvx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        let c1 := st0.core.setReg .r8 q
        let c2 := c1.setReg .r10 (UInt64.ofNat rem0)
        let c3 := c2.setReg .r10 (UInt64.ofNat vecCnt)
        let c4 := c3.setReg .r11 mask32
        let s1 : Avx512State :=
          { st0 with
            core := c1
            rip := st0.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r8, .reg .rdx]).encode.length }
        let s2 : Avx512State :=
          { s1 with
            core := c2
            rip := s1.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi]).encode.length }
        let s3 : Avx512State :=
          { s2 with
            core := c3
            rip := s2.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64]).encode.length
            flags := s2.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut (ByteEval.shiftFlags .shr .w64 (UInt64.ofNat rem0) 3) }
        let s4 : Avx512State :=
          { s3 with
            core := c4
            rip := s3.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff]).encode.length }
        let s5 : Avx512State :=
          { s4.setZmm .zmm24 (vec512Broadcast64Word mask32) with
            rip := s4.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm24 .r11)).encode.length }
        let s6 : Avx512State :=
          { s5.setZmm .zmm25 (vec512Broadcast64Word q) with
            rip := s5.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm25 .r8)).encode.length }
        let s7 : Avx512State :=
          { s6.setZmm .zmm26 (vec512Broadcast64Word qInv) with
            rip := s6.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm26 .rcx)).encode.length }
        let s8 : Avx512State :=
          { s7 with
            rip := s7.rip + UInt64.ofNat (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]).encode.length
            flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt) }
        have hseq : execFlatSeq pwSqrAvxKernel.entry st0 = .ok s8 := by
          unfold pwSqrAvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_movRR .r8 .rdx st0; rw [hrdx] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_movRR .r10 .rsi s1
            rw [show s1.core.readReg .rsi = UInt64.ofNat rem0 by change c1.readReg .rsi = _; simp [c1, readReg_setReg, hrsi]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_shrImm .r10 3 (by decide) s2
            rw [show s2.core.readReg .r10 = UInt64.ofNat rem0 by change c2.readReg .r10 = _; simp [c2, readReg_setReg],
                u64_shr3_eq_div8 rem0 (by omega)] at hx; exact hx) ?_
          refine execFlatSeq_step (execFlat_movImm32_mask32 .r11 s3) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm24 .r11 s4
            rw [show s4.core.readReg .r11 = mask32 by change c4.readReg .r11 = _; simp [c4, readReg_setReg]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm25 .r8 s5
            rw [show s5.core.readReg .r8 = q by change c4.readReg .r8 = _; simp [c4, c3, c2, c1, readReg_setReg]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_vpbroadcastqGPR .zmm26 .rcx s6
            rw [show s6.core.readReg .rcx = qInv by change c4.readReg .rcx = _; simp [c4, c3, c2, c1, readReg_setReg, hrcx]] at hx; exact hx) ?_
          refine execFlatSeq_step (by
            have hx := execFlat_testRR .r10 .r10 s7
            rw [show s7.core.readReg .r10 = UInt64.ofNat vecCnt by change c4.readReg .r10 = _; simp [c4, c3, readReg_setReg]] at hx; exact hx)
            (execFlatSeq_nil _)
        have hzf : s8.flags.zero = some (UInt64.ofNat vecCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt)).zero = _
          rw [aluFlags_and_w64_zero, UInt64.and_self]
        have hcore8 : s8.core = c4 := rfl
        have hmem8 : s8.core.memory = st0.core.memory := rfl
        have hzmms8 : s8.zmms = ((st0.zmms.set .zmm24 (vec512Broadcast64Word mask32)).set .zmm25 (vec512Broadcast64Word q)).set .zmm26 (vec512Broadcast64Word qInv) := rfl
        refine ⟨s8, hseq, hzf, buf, rfl, Nat.le_refl _, ?_, by rw [hmem8]; exact hm,
          by rw [hmem8]; exact hw,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun rv hrv => by rw [hmem8]; exact hrv⟩
        · exact pointwiseSqrQLoop_congr rfl (by omega) hremEq
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrdi]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrsi]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg, hrcx]
        · rw [hcore8]; simp [c4, c3, readReg_setReg]
        · rw [hcore8]; simp [c4, c3, c2, c1, readReg_setReg]
        · rw [hcore8]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [c4, c3, c2, c1, readReg_setReg]
        · intro k; rw [hzmms8, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 mask32 k
        · intro k; rw [hzmms8, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 q k
        · intro k; rw [hzmms8, ZmmRegisters.read_set_eq]
          exact lane64_broadcast64 qInv k)
      -- hvecBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hrdiC, hrsiC, hr8C, hrcxC, hr10C, hrspC, hcsC, hzM, hzQ, hzQI, hretC⟩
        let i := i0 + 8 * (vecCnt - (r + 1))
        obtain ⟨st', vOut, hseq, hzf, hvOut, hm', hw', hrdi', hrsi', hr8', hrcx', hr10', hrsp', hcs', hzM', hzQ', hzQI', hretPres⟩ :=
          exec_pwSqrAvx_body8 bPtr q qInv cur i (r + 1) rem0 (by omega) (by omega)
            st hmc (by rw [hsz]; exact hwc) hrdiC hrsiC hr8C hrcxC hr10C hzM hzQ hzQI
        have hiNext : i + 8 = i0 + 8 * (vecCnt - r) := by omega
        have hstep := pointwiseSqrQLoop_step8 q qInv cur i (8 * r + tailCnt) vOut (by omega) hvOut
        have hres' : pointwiseSqrQLoop q qInv (setArray8 cur i vOut) (i0 + 8 * (vecCnt - r)) (8 * r + tailCnt)
            (by rw [size_setArray8]; omega) = resArr := by
          rw [← hres]
          have h1e := pointwiseSqrQLoop_congr (q := q) (qInv := qInv) (buf := cur) (buf' := cur)
            (i := i) (i' := i) (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8)
            (h := by omega) (h' := by omega) rfl rfl (by omega)
          rw [h1e, hstep]
          exact pointwiseSqrQLoop_congr rfl hiNext.symm rfl
        refine ⟨st', hseq, by simpa using hzf, setArray8 cur i vOut, by rw [size_setArray8]; exact hsz, by omega,
          hres', hm', by rw [← hsz]; exact hw', by rw [hrdi', hiNext], hrsi', hr8', hrcx',
          by simpa using hr10', hrsp'.trans hrspC, calleeSaved_trans hcsC hcs', hzM', hzQ', hzQI',
          fun rv hrv => hretPres _ rv (by rw [hsz]; exact hrspDisj) hrspNo (hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hmc, hwc, hrdiC, hrsiC, hr8C, hrcxC, _, hrspC, hcsC, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hmc, hwc, by simpa using hrdiC, hrsiC, hr8C, hrcxC, hrspC, hcsC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hmc, hwc, hrdiC, hrsiC, hr8C, hrcxC, hrspC, hcsC, hretC⟩
        let c1 := st.core.setReg .rsi (UInt64.ofNat tailCnt)
        let st1 : Avx512State := { st with
          core := c1
          rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]).encode.length
          flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq pwSqrAvxKernel.tailCheck st = .ok st1 := by
          unfold pwSqrAvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .rsi 7 st
            rw [hrsiC, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by simpa [st1, c1, Core.setReg] using hmc, by simpa [st1, c1, Core.setReg] using hwc,
          by simp [st1, c1, readReg_setReg, hrdiC], by simp [st1, c1, readReg_setReg],
          by simp [st1, c1, readReg_setReg, hr8C], by simp [st1, c1, readReg_setReg, hrcxC],
          by simp [st1, c1, readReg_setReg, hrspC],
          calleeSaved_trans hcsC ⟨by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg],
            by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg],
            by simp [st1, c1, readReg_setReg], by simp [st1, c1, readReg_setReg]⟩,
          by simpa [st1, c1, Core.setReg] using hretC⟩)
      -- htailBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hrdiC, hrsiC, hr8C, hrcxC, hrspC, hcsC, hretC⟩
        let i := i0 + 8 * vecCnt + (tailCnt - (r + 1))
        obtain ⟨bs', hsc, hzf, hm', hw', hrdi', hrsi', hr8', hrcx', hrsp', hcs', hretPres⟩ :=
          exec_pwSqr_body bPtr q qInv cur i (r + 1) (by omega) (by omega)
            ⟨st.core, st.rip, st.flags⟩ hmc (by rw [hsz]; exact hwc) hrdiC hrsiC hr8C hrcxC
        have hiNext : i + 1 = i0 + 8 * vecCnt + (tailCnt - r) := by omega
        have hres' : pointwiseSqrQLoop q qInv (cur.set i (mulMont q qInv (cur[i]'(by omega)) (cur[i]'(by omega))) (by omega))
            (i0 + 8 * vecCnt + (tailCnt - r)) r (by rw [Array.size_set]; omega) = resArr := by
          rw [← hres, pointwiseSqrQLoop_step1]
          exact pointwiseSqrQLoop_congr rfl hiNext.symm rfl
        refine ⟨{ st with core := bs'.core, rip := bs'.rip, flags := bs'.flags },
          execFlatSeq_liftScalar pwSqrKernel.body st bs' hsc, by simpa using hzf,
          cur.set i (mulMont q qInv (cur[i]'(by omega)) (cur[i]'(by omega))) (by omega),
          by rw [Array.size_set]; exact hsz, by omega, hres', hm', by rw [← hsz]; exact hw',
          by rw [hrdi', hiNext], by simpa using hrsi', hr8', hrcx',
          hrsp'.trans hrspC, calleeSaved_trans hcsC hcs',
          fun rv hrv => hretPres _ rv (by rw [hsz]; exact hrspDisj) hrspAl hrspNo (hretC rv hrv)⟩)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hmc, _, _, _, _, _, hrspC, hcsC, hretC⟩
        have hcurEq : cur = resArr := by simpa [pointwiseSqrQLoop] using hres
        refine ⟨_, execFlatSeq_step (execFlat_vzeroupper stD) (execFlatSeq_nil _),
          hrspC, hcsC, hcurEq ▸ hmc, hretC⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2⟩

/-- **Theorem (`ixmp_ntt_pointwise_sqr_avx512` refines `NttFast.pointwiseSqrQLoop`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, unconditionally bit-exact for ALL `UInt64`! -/
theorem ixmp_ntt_pointwise_sqr_avx512_refines
    (textBase retAddr bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_pointwise_sqr_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_pointwise_sqr_avx512_body textBase bPtr q qInv buf i0 rem0 h
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    pwSqrAvxKernel.finish_ret pwSqrAvx_valid pwSqrAvx_lenE pwSqrAvx_lenB8 pwSqrAvx_lenTC pwSqrAvx_lenB1 pwSqrAvx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hmR⟩

theorem ixmp_ntt_pointwise_sqr_avx512_refines_U32
    (textBase retAddr bPtr q qInv : Word) (buf : Array UInt64) (i0 : UInt32) (rem0 : Nat)
    (h : i0.toNat + rem0 ≤ buf.size) (hu : i0.toNat + rem0 < 2 ^ 32)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * i0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = qInv)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hrspDisj : bPtr.toNat + 8 * buf.size ≤ (st0.core.readReg .rsp).toNat ∨
                (st0.core.readReg .rsp).toNat + 8 ≤ bPtr.toNat)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_pointwise_sqr_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (pointwiseSqrQLoopU32 q qInv buf i0 rem0 h hu) := by
  rw [pointwiseSqrQLoopU32_eq]
  exact ixmp_ntt_pointwise_sqr_avx512_refines textBase retAddr bPtr q qInv buf i0.toNat rem0
    h st0 hrip0 hm hw hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj hret

/-! ## 4. Kernel 3: `ixmp_ntt_dif_last2_avx512` -/

def difL2Avx_loadTrans : List FlatInstr := [
  .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0)),
  .avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rdi 64)),
  .avx512 (.vmovdqu64Load .zmm2 (Asm.mBase .rdi 128)),
  .avx512 (.vmovdqu64Load .zmm3 (Asm.mBase .rdi 192))
] ++ transpose4x8_fwd_zmm .zmm0 .zmm1 .zmm2 .zmm3 .zmm4 .zmm5 .zmm6 .zmm7

def difL2Avx_math : List FlatInstr :=
  butterfly2_zmm .zmm4 .zmm5 .zmm0 .zmm2 .zmm26 .zmm16 .zmm17 ++
  add2Q_zmm .zmm6 .zmm1 .zmm3 .zmm26 .zmm16 .zmm17 ++
  [.avx512 (.vpaddq .zmm7 .zmm1 .zmm26),
   .avx512 (.vpsubq .zmm7 .zmm7 .zmm3)] ++
  mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++
  butterfly2_zmm .zmm0 .zmm1 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 ++
  butterfly2_zmm .zmm2 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17

def difL2Avx_transStore : List FlatInstr :=
  transpose4x8_inv_zmm .zmm0 .zmm1 .zmm2 .zmm3 .zmm4 .zmm5 .zmm6 .zmm7 ++ [
    .avx512 (.vmovdqu64Store (Asm.mBase .rdi 0) .zmm0),
    .avx512 (.vmovdqu64Store (Asm.mBase .rdi 64) .zmm1),
    .avx512 (.vmovdqu64Store (Asm.mBase .rdi 128) .zmm2),
    .avx512 (.vmovdqu64Store (Asm.mBase .rdi 192) .zmm3),
    .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 256)],
    .scalar (Op.decM .w64) [.reg .r10]
  ]

/-- SysV ABI: `void ixmp_ntt_dif_last2_avx512(uint64_t* buf, uint64_t rem, uint64_t q,
uint64_t q2, uint64_t J, uint64_t Jq)` — 8-wide fused 2-stage DIF butterfly + scalar tail. -/
def difL2AvxKernel : TwoLoopAvxKernel :=
  { entry := liftScalar push6_ops ++ [
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .rbx, .reg .rdx],
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi],
      .scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64],
      .scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff],
      .ext (.vpbroadcastqGPR .zmm24 .r11),
      .ext (.vpbroadcastqGPR .zmm25 .rbx),
      .ext (.vpbroadcastqGPR .zmm26 .rcx),
      .ext (.vpbroadcastqGPR .zmm27 .r8),
      .ext (.vpbroadcastqGPR .zmm28 .r9),
      .scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]
    ]
    body8 := difL2Avx_loadTrans ++ difL2Avx_math ++ difL2Avx_transStore
    tailCheck := [
      .scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]
    ]
    body1 := liftScalar difL2Kernel.body
    done := [.avx512 .vzeroupper] ++ liftScalar pop6_ops }

def ixmp_ntt_dif_last2_avx512_prog : List FlatInstr := difL2AvxKernel.prog
def ixmp_ntt_dif_last2_avx512_bytes : ByteArray := difL2AvxKernel.bytes

private theorem difL2Avx_valid : difL2AvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem difL2Avx_linE  : difL2AvxKernel.entry.all isLinearFlat = true := by decide
private theorem difL2Avx_linB8 : difL2AvxKernel.body8.all isLinearFlat = true := by decide
private theorem difL2Avx_linTC : difL2AvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem difL2Avx_linB1 : difL2AvxKernel.body1.all isLinearFlat = true := by decide
private theorem difL2Avx_linD  : difL2AvxKernel.done.all isLinearFlat = true := by decide
private theorem difL2Avx_lenE  : (encodeFlatList difL2AvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem difL2Avx_lenB8 : (encodeFlatList difL2AvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem difL2Avx_lenTC : (encodeFlatList difL2AvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem difL2Avx_lenB1 : (encodeFlatList difL2AvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem difL2Avx_lenD  : (encodeFlatList difL2AvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_load4_transpose_fwd
    (bPtr : Word) (buf : Array UInt64) (j : Nat) (hj : j + 32 ≤ buf.size)
    (st : Avx512State) (hm : MemArray st.core.memory bPtr buf)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j)) :
    ∃ st', execFlatSeq difL2Avx_loadTrans st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) ∧
      (∀ z, z ∉ [.zmm0, .zmm1, .zmm2, .zmm3, .zmm4, .zmm5, .zmm6, .zmm7] → st'.readZmm z = st.readZmm z) := by
  have hno := hm.noWrap
  let v0 := ofLanes64_512 fun k : Fin 8 => buf[j + k.val]'(by omega)
  let v1 := ofLanes64_512 fun k : Fin 8 => buf[j + 8 + k.val]'(by omega)
  let v2 := ofLanes64_512 fun k : Fin 8 => buf[j + 16 + k.val]'(by omega)
  let v3 := ofLanes64_512 fun k : Fin 8 => buf[j + 24 + k.val]'(by omega)
  let st1 : Avx512State :=
    { st.setZmm .zmm0 v0 with
      rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0))).encode.length }
  let st2 : Avx512State :=
    { st1.setZmm .zmm1 v1 with
      rip := st1.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rdi 64))).encode.length }
  let st3 : Avx512State :=
    { st2.setZmm .zmm2 v2 with
      rip := st2.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm2 (Asm.mBase .rdi 128))).encode.length }
  let st4 : Avx512State :=
    { st3.setZmm .zmm3 v3 with
      rip := st3.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load .zmm3 (Asm.mBase .rdi 192))).encode.length }
  have hlds : execFlatSeq [
      .avx512 (.vmovdqu64Load .zmm0 (Asm.mBase .rdi 0)),
      .avx512 (.vmovdqu64Load .zmm1 (Asm.mBase .rdi 64)),
      .avx512 (.vmovdqu64Load .zmm2 (Asm.mBase .rdi 128)),
      .avx512 (.vmovdqu64Load .zmm3 (Asm.mBase .rdi 192))] st = .ok st4 := by
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm0 (Asm.mBase .rdi 0) v0 st
      (by rw [mBase_eval_0, hrdi]; exact read512?_of_memArray hm (by omega))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm1 (Asm.mBase .rdi 64) v1 st1
      (by change read512? st.core.memory ((Asm.mBase .rdi 64).eval st.core) = .ok v1
          rw [mBase_eval_disp, hrdi, show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl,
              addr_add_disp8 bPtr j 8 (by omega)]
          exact read512?_of_memArray hm (show j + 8 + 8 ≤ buf.size by omega))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm2 (Asm.mBase .rdi 128) v2 st2
      (by change read512? st.core.memory ((Asm.mBase .rdi 128).eval st.core) = .ok v2
          rw [mBase_eval_disp, hrdi, show signExtend32 (128 : Int32).toUInt32 = UInt64.ofNat (8 * 16) from rfl,
              addr_add_disp8 bPtr j 16 (by omega)]
          exact read512?_of_memArray hm (show j + 16 + 8 ≤ buf.size by omega))) ?_
    refine execFlatSeq_step (execFlat_vmovdqu64Load .zmm3 (Asm.mBase .rdi 192) v3 st3
      (by change read512? st.core.memory ((Asm.mBase .rdi 192).eval st.core) = .ok v3
          rw [mBase_eval_disp, hrdi, show signExtend32 (192 : Int32).toUInt32 = UInt64.ofNat (8 * 24) from rfl,
              addr_add_disp8 bPtr j 24 (by omega)]
          exact read512?_of_memArray hm (show j + 24 + 8 ≤ buf.size by omega))) (execFlatSeq_nil _)
  obtain ⟨stT, htr, hregT, hmemT, hflT, hx0, hx1, hx2, hx3, hpresT⟩ :=
    exec_transpose4x8_fwd_zmm .zmm0 .zmm1 .zmm2 .zmm3 .zmm4 .zmm5 .zmm6 .zmm7 (by decide) buf j hj st4
      ((readZmm_setZmm_ne st3 (by decide) v3).trans ((readZmm_setZmm_ne st2 (by decide) v2).trans
        ((readZmm_setZmm_ne st1 (by decide) v1).trans (readZmm_setZmm_eq st .zmm0 v0))))
      ((readZmm_setZmm_ne st3 (by decide) v3).trans ((readZmm_setZmm_ne st2 (by decide) v2).trans (readZmm_setZmm_eq st1 .zmm1 v1)))
      ((readZmm_setZmm_ne st3 (by decide) v3).trans (readZmm_setZmm_eq st2 .zmm2 v2))
      (readZmm_setZmm_eq st3 .zmm3 v3)
  refine ⟨stT, execFlatSeq_append _ _ hlds htr, hregT, hmemT, hflT,
    hx0, hx1, hx2, hx3, fun z hz => ?_⟩
  rw [hpresT z hz]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  exact (readZmm_setZmm_ne st3 hz.2.2.2.1 v3).trans ((readZmm_setZmm_ne st2 hz.2.2.1 v2).trans
    ((readZmm_setZmm_ne st1 hz.2.1 v1).trans (readZmm_setZmm_ne st hz.1 v0)))

private theorem exec_transpose_inv_store4
    (bPtr : Word) (buf : Array UInt64) (j cnt : Nat) (hj : j + 32 ≤ buf.size) (hcnt : 1 ≤ cnt)
    (f : Nat → Nat → UInt64) (st : Avx512State)
    (hm : MemArray st.core.memory bPtr buf) (hw : MemWritable st.core.memory bPtr buf.size)
    (hrdi : st.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j))
    (hr10 : st.core.readReg .r10 = UInt64.ofNat cnt)
    (hy0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm0) k = f (perm4x8 k) 0)
    (hy1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm1) k = f (perm4x8 k) 1)
    (hy2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm2) k = f (perm4x8 k) 2)
    (hy3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm3) k = f (perm4x8 k) 3) :
    ∃ (st' : Avx512State) (v0 v1 v2 v3 : Vec512),
      execFlatSeq difL2Avx_transStore st = .ok st' ∧
      st'.flags.zero = some (UInt64.ofNat (cnt - 1) == 0) ∧
      (∀ k : Fin 8, lane64_512 v0 k = f (k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 v1 k = f (2 + k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 v2 k = f (4 + k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 v3 k = f (6 + k.val / 4) (k.val % 4)) ∧
      MemArray st'.core.memory bPtr (setArray8 (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2) (j + 24) v3) ∧
      MemWritable st'.core.memory bPtr buf.size ∧
      st'.core.readReg .rdi = bPtr + UInt64.ofNat (8 * (j + 32)) ∧
      st'.core.readReg .r10 = UInt64.ofNat (cnt - 1) ∧
      (∀ g, g ≠ .rdi → g ≠ .r10 → st'.core.readReg g = st.core.readReg g) ∧
      (∀ z, z ∉ [.zmm0, .zmm1, .zmm2, .zmm3, .zmm4, .zmm5, .zmm6, .zmm7] → st'.readZmm z = st.readZmm z) ∧
      (∀ base arr, DisjointRanges bPtr buf.size base arr.size →
        MemArray st.core.memory base arr → MemArray st'.core.memory base arr) ∧
      (∀ addr v, (bPtr.toNat + 8 * buf.size ≤ addr.toNat ∨ addr.toNat + 8 ≤ bPtr.toNat) →
        addr.toNat + 8 ≤ 2 ^ 64 → st.core.memory.read64? addr = .ok v → st'.core.memory.read64? addr = .ok v) := by
  have hno := hm.noWrap
  obtain ⟨stT, htr, hregT, hmemT, _, hv0, hv1, hv2, hv3, hpresT⟩ :=
    exec_transpose4x8_inv_zmm .zmm0 .zmm1 .zmm2 .zmm3 .zmm4 .zmm5 .zmm6 .zmm7 (by decide) f st hy0 hy1 hy2 hy3
  let v0 := stT.readZmm .zmm0; let v1 := stT.readZmm .zmm1
  let v2 := stT.readZmm .zmm2; let v3 := stT.readZmm .zmm3
  have hregT' : ∀ g, stT.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hregT]
  obtain ⟨s1, hs1, hreg1, hz1, _, hm1, hw1, hmp1, hoth1⟩ :=
    exec_store512_step .rdi 0 .zmm0 bPtr buf j (by omega) stT (by rw [hmemT]; exact hm) (by rw [hmemT]; exact hw)
      (by rw [mBase_eval_0, hregT' .rdi, hrdi])
  have hreg1' : ∀ g, s1.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg1, hregT]
  have hs1_sz : (setArray8 buf j v0).size = buf.size := size_setArray8 ..
  obtain ⟨s2, hs2, hreg2, hz2, _, hm2, hw2, hmp2, hoth2⟩ :=
    exec_store512_step .rdi 64 .zmm1 bPtr (setArray8 buf j v0) (j + 8) (by rw [hs1_sz]; omega) s1
      hm1 (by rw [hs1_sz]; exact hw1)
      (by rw [mBase_eval_disp, hreg1' .rdi, hrdi, show signExtend32 (64 : Int32).toUInt32 = UInt64.ofNat (8 * 8) from rfl, addr_add_disp8 bPtr j 8 (by omega)])
  rw [hs1_sz] at hw2
  have hreg2' : ∀ g, s2.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg2, hreg1, hregT]
  have hs2_sz : (setArray8 (setArray8 buf j v0) (j + 8) v1).size = buf.size := by simp [size_setArray8]
  have hv1Eq : s1.readZmm .zmm1 = v1 := by unfold Avx512State.readZmm; rw [hz1]; rfl
  rw [hv1Eq] at hm2
  obtain ⟨s3, hs3, hreg3, hz3, _, hm3, hw3, hmp3, hoth3⟩ :=
    exec_store512_step .rdi 128 .zmm2 bPtr (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) (by rw [hs2_sz]; omega) s2
      hm2 (by rw [hs2_sz]; exact hw2)
      (by rw [mBase_eval_disp, hreg2' .rdi, hrdi, show signExtend32 (128 : Int32).toUInt32 = UInt64.ofNat (8 * 16) from rfl, addr_add_disp8 bPtr j 16 (by omega)])
  rw [hs2_sz] at hw3
  have hreg3' : ∀ g, s3.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg3, hreg2, hreg1, hregT]
  have hs3_sz : (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2).size = buf.size := by simp [size_setArray8]
  have hv2Eq : s2.readZmm .zmm2 = v2 := by unfold Avx512State.readZmm; rw [hz2, hz1]; rfl
  rw [hv2Eq] at hm3
  obtain ⟨s4, hs4, hreg4, hz4, _, hm4, hw4, hmp4, hoth4⟩ :=
    exec_store512_step .rdi 192 .zmm3 bPtr (setArray8 (setArray8 (setArray8 buf j v0) (j + 8) v1) (j + 16) v2) (j + 24) (by rw [hs3_sz]; omega) s3
      hm3 (by rw [hs3_sz]; exact hw3)
      (by rw [mBase_eval_disp, hreg3' .rdi, hrdi, show signExtend32 (192 : Int32).toUInt32 = UInt64.ofNat (8 * 24) from rfl, addr_add_disp8 bPtr j 24 (by omega)])
  rw [hs3_sz] at hw4
  have hreg4' : ∀ g, s4.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg4, hreg3, hreg2, hreg1, hregT]
  have hv3Eq : s3.readZmm .zmm3 = v3 := by unfold Avx512State.readZmm; rw [hz3, hz2, hz1]; rfl
  rw [hv3Eq] at hm4
  let c5 := s4.core.setReg .rdi (bPtr + UInt64.ofNat (8 * (j + 32)))
  let c6 := c5.setReg .r10 (UInt64.ofNat (cnt - 1))
  let s5 : Avx512State := { s4 with core := c5, rip := s4.rip + UInt64.ofNat (FlatInstr.scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 256)]).encode.length }
  let s6 : Avx512State := { s5 with
    core := c6
    rip := s5.rip + UInt64.ofNat (FlatInstr.scalar (Op.decM .w64) [.reg .r10]).encode.length
    flags := {
      carry := s5.flags.carry
      zero := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero
      sign := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).sign
      overflow := (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).overflow } }
  have htail : execFlatSeq [
      .scalar { mn := .lea, w := .w64, form := .RM } [.reg .rdi, .mem (Asm.mBase .rdi 256)],
      .scalar (Op.decM .w64) [.reg .r10]] s4 = .ok s6 := by
    refine execFlatSeq_step (by
      have hx := execFlat_lea64 .rdi (Asm.mBase .rdi 256) s4
      rw [mBase_eval_disp, hreg4' .rdi, hrdi,
          show signExtend32 (256 : Int32).toUInt32 = UInt64.ofNat (8 * 32) from rfl, addr_add_disp8 bPtr j 32 (by omega)] at hx
      exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_dec64 .r10 s5
      rw [show s5.core.readReg .r10 = UInt64.ofNat cnt by
            change c5.readReg .r10 = _; simp [c5, readReg_setReg, hreg4' .r10, hr10],
          u64_ofNat_sub_1 hcnt] at hx
      exact hx) (execFlatSeq_nil _)
  have hst : execFlatSeq difL2Avx_transStore st = .ok s6 := by
    unfold difL2Avx_transStore
    exact execFlatSeq_append _ _ htr
      (execFlatSeq_append _ _ hs1 (execFlatSeq_append _ _ hs2 (execFlatSeq_append _ _ hs3 (execFlatSeq_append _ _ hs4 htail))))
  have hmem6 : s6.core.memory = s4.core.memory := rfl
  have hzmms6 : s6.zmms = stT.zmms := by change s4.zmms = stT.zmms; rw [hz4, hz3, hz2, hz1]
  refine ⟨s6, v0, v1, v2, v3, hst,
    by rw [show s6.flags.zero = (ByteEval.aluFlags .sub .w64 (UInt64.ofNat cnt) 1).zero from rfl,
           aluFlags_sub_w64_zero, u64_ofNat_sub_1 hcnt],
    hv0, hv1, hv2, hv3, by rw [hmem6]; exact hm4, by rw [hmem6]; exact hw4,
    by change c6.readReg .rdi = _; simp [c6, c5, readReg_setReg],
    by change c6.readReg .r10 = _; simp [c6, readReg_setReg],
    fun g hg1 hg2 => by
      change c6.readReg g = _; simp [c6, c5, readReg_setReg, hg1, hg2, hreg4' g],
    fun z hz => by unfold Avx512State.readZmm; rw [hzmms6]; exact hpresT z hz,
    fun base arr hd hmA => by
      rw [hmem6]
      exact hmp4 base arr (by rw [hs3_sz]; exact hd)
        (hmp3 base arr (by rw [hs2_sz]; exact hd)
          (hmp2 base arr (by rw [hs1_sz]; exact hd) (hmp1 base arr hd (by rw [hmemT]; exact hmA)))),
    fun addr v hd hno' hr => by
      rw [hmem6]
      exact hoth4 addr v (by rw [hs3_sz]; exact hd) hno'
        (hoth3 addr v (by rw [hs2_sz]; exact hd) hno'
          (hoth2 addr v (by rw [hs1_sz]; exact hd) hno'
            (hoth1 addr v hd hno' (by rw [hmemT]; exact hr))))⟩

private theorem exec_difL2Avx_math
    (q q2 J Jq : Word) (buf : Array UInt64) (j : Nat) (hj : j + 32 ≤ buf.size)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hx0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm0) k = buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega))
    (hx1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm1) k = buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega))
    (hx2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm2) k = buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega))
    (hx3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm3) k = buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega))
    (hzM : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hzJ : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = J)
    (hzJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = Jq) :
    ∃ st', execFlatSeq difL2Avx_math st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = difL2Block q q2 J Jq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 0) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = difL2Block q q2 J Jq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 1) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = difL2Block q q2 J Jq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 2) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = difL2Block q q2 J Jq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 3) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) := by
  -- Step 1: (zmm4, zmm5) = butterfly2(zmm0, zmm2) = (a0, d0)
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, ha0, hd0, hp1⟩ :=
    exec_butterfly2_zmm_uncond .zmm4 .zmm5 .zmm0 .zmm2 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos st hzQ2
  -- Step 2: zmm6 = add2Q(zmm1, zmm3) = a1
  have hs1_z1 : s1.readZmm .zmm1 = st.readZmm .zmm1 := hp1 .zmm1 (by decide) (by decide) (by decide) (by decide)
  have hs1_z3 : s1.readZmm .zmm3 = st.readZmm .zmm3 := hp1 .zmm3 (by decide) (by decide) (by decide) (by decide)
  have hs1_z26 : s1.readZmm .zmm26 = st.readZmm .zmm26 := hp1 .zmm26 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, ha1, hp2⟩ :=
    exec_add2Q_zmm_uncond .zmm6 .zmm1 .zmm3 .zmm26 .zmm16 .zmm17 q2 (by decide) (by decide) hq2Pos s1
      (fun k => by rw [hs1_z26]; exact hzQ2 k)
  -- Step 3: zmm7 = x1 + q2 - x3
  let vAdd := vec512Add64 (st.readZmm .zmm1) (st.readZmm .zmm26)
  let vDiff := vec512Sub64 vAdd (st.readZmm .zmm3)
  let s3a : Avx512State := { s2.setZmm .zmm7 vAdd with rip := s2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm7 .zmm1 .zmm26)).encode.length }
  let s3 : Avx512State := { s3a.setZmm .zmm7 vDiff with rip := s3a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm7 .zmm7 .zmm3)).encode.length }
  have hs3 : execFlatSeq [.avx512 (.vpaddq .zmm7 .zmm1 .zmm26), .avx512 (.vpsubq .zmm7 .zmm7 .zmm3)] s2 = .ok s3 := by
    refine execFlatSeq_step (by
      have h := execFlat_vpaddq .zmm7 .zmm1 .zmm26 s2
      rw [hp2 .zmm1 (by decide) (by decide) (by decide), hs1_z1,
          hp2 .zmm26 (by decide) (by decide) (by decide), hs1_z26] at h; exact h) ?_
    refine execFlatSeq_step (by
      have h := execFlat_vpsubq .zmm7 .zmm7 .zmm3 s3a
      rw [show s3a.readZmm .zmm7 = vAdd from readZmm_setZmm_eq s2 .zmm7 vAdd,
          show s3a.readZmm .zmm3 = st.readZmm .zmm3 from
            (readZmm_setZmm_ne s2 (by decide) vAdd).trans ((hp2 .zmm3 (by decide) (by decide) (by decide)).trans hs1_z3)] at h
      exact h) (execFlatSeq_nil _)
  -- Step 4: zmm7 = mulShoup(zmm7, J, Jq, q) = d1
  have hs3_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s3.readZmm z = st.readZmm z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans
        ((hp2 _ (by decide) (by decide) (by decide)).trans (hp1 _ (by decide) (by decide) (by decide) (by decide))))
  obtain ⟨s4, hs4, hreg4, hmem4, hfl4, hd1, hp4⟩ :=
    exec_mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s3
      (fun k => by rw [hs3_c .zmm24 (by decide)]; exact hzM k)
  -- Step 5: (zmm0, zmm1) = butterfly2(zmm4, zmm6) = (y0, y1)
  have hs4_z4 : s4.readZmm .zmm4 = s1.readZmm .zmm4 :=
    (hp4 .zmm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans (hp2 .zmm4 (by decide) (by decide) (by decide))))
  have hs4_z5 : s4.readZmm .zmm5 = s1.readZmm .zmm5 :=
    (hp4 .zmm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans (hp2 .zmm5 (by decide) (by decide) (by decide))))
  have hs4_z6 : s4.readZmm .zmm6 = s2.readZmm .zmm6 :=
    (hp4 .zmm6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans (readZmm_setZmm_ne s2 (by decide) _))
  have hs4_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s4.readZmm z = st.readZmm z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hs3_c _ (by decide))
  have ha0_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm4) k =
      add2Q q2 (buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z4, ha0 k, hx0 k, hx2 k]
  have hd0_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm5) k =
      sub2Q q2 (buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z5, hd0 k, hx0 k, hx2 k]
  have ha1_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm6) k =
      add2Q q2 (buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z6, ha1 k, hs1_z1, hs1_z3, hx1 k, hx3 k]
  have hd1_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm7) k =
      mulShoup q J Jq (buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega) + q2 -
        buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) := by
    intro k
    rw [hd1 k, hs3_c .zmm25 (by decide), hs3_c .zmm27 (by decide), hs3_c .zmm28 (by decide),
        hzQ k, hzJ k, hzJq k, show s3.readZmm .zmm7 = vDiff from readZmm_setZmm_eq s3a .zmm7 vDiff]
    simp only [vDiff, vAdd, lane64_vpsubq, lane64_vpaddq, hx1 k, hx3 k, hzQ2 k]
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hy0, hy1, hp5⟩ :=
    exec_butterfly2_zmm_uncond .zmm0 .zmm1 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s4
      (fun k => by rw [hs4_c .zmm26 (by decide)]; exact hzQ2 k)
  -- Step 6: (zmm2, zmm3) = butterfly2(zmm5, zmm7) = (y2, y3)
  have hs5_z5 : s5.readZmm .zmm5 = s4.readZmm .zmm5 := hp5 .zmm5 (by decide) (by decide) (by decide) (by decide)
  have hs5_z7 : s5.readZmm .zmm7 = s4.readZmm .zmm7 := hp5 .zmm7 (by decide) (by decide) (by decide) (by decide)
  have hs5_z26 : s5.readZmm .zmm26 = st.readZmm .zmm26 := (hp5 .zmm26 (by decide) (by decide) (by decide) (by decide)).trans (hs4_c .zmm26 (by decide))
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hy2, hy3, hp6⟩ :=
    exec_butterfly2_zmm_uncond .zmm2 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s5
      (fun k => by rw [hs5_z26]; exact hzQ2 k)
  have hfull : execFlatSeq difL2Avx_math st = .ok s6 := by
    unfold difL2Avx_math
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ hs1 hs2) hs3) hs4) hs5) hs6
  refine ⟨s6, hfull,
    by rw [hreg6, hreg5, hreg4]; simp [s3, s3a, hreg2, hreg1],
    by rw [hmem6, hmem5, hmem4]; simp [s3, s3a, hmem2, hmem1],
    by rw [hfl6, hfl5, hfl4]; simp [s3, s3a, hfl2, hfl1],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hp6 .zmm0 (by decide) (by decide) (by decide) (by decide), hy0 k, ha0_eq k, ha1_eq k]; rfl
  · intro k
    rw [hp6 .zmm1 (by decide) (by decide) (by decide) (by decide), hy1 k, ha0_eq k, ha1_eq k]; rfl
  · intro k
    rw [hy2 k, hs5_z5, hs5_z7, hd0_eq k, hd1_eq k]; rfl
  · intro k
    rw [hy3 k, hs5_z5, hs5_z7, hd0_eq k, hd1_eq k]; rfl
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp6 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hp5 _ (by decide) (by decide) (by decide) (by decide)).trans (hs4_c _ (by decide)))

private theorem exec_last2_entry
    (bPtr q q2 cJ cJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hremLt : rem0 < 2 ^ 64) (hszStk : stkInit.size = 6)
    (st0 : Avx512State)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = cJ) (hr9  : st0.core.readReg .r9  = cJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7) :
    let rsp0 := st0.core.readReg .rsp
    let stkBase := rsp0 - 48
    let saved : Array UInt64 := #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
      st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
    ∃ stE, execFlatSeq difL2AvxKernel.entry st0 = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat (rem0 / 8) == 0) ∧
      MemArray stE.core.memory bPtr buf ∧ MemWritable stE.core.memory bPtr buf.size ∧
      MemArray stE.core.memory stkBase saved ∧
      stE.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0) ∧
      stE.core.readReg .rsi = UInt64.ofNat rem0 ∧
      stE.core.readReg .rbx = q ∧ stE.core.readReg .rcx = q2 ∧
      stE.core.readReg .r8  = cJ ∧ stE.core.readReg .r9  = cJq ∧
      stE.core.readReg .r10 = UInt64.ofNat (rem0 / 8) ∧
      stE.core.readReg .rsp = stkBase ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm27) k = cJ) ∧
      (∀ k : Fin 8, lane64_512 (stE.zmms.read .zmm28) k = cJq) ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → stE.core.memory.read64? rsp0 = .ok rv) := by
  let rsp0 := st0.core.readReg .rsp
  let stkBase := rsp0 - 48
  have hrsp0_lo : 48 ≤ rsp0.toNat := hrspLo
  have hdisjStk' : DisjointRanges bPtr buf.size stkBase 7 := hdisjStk
  have hstkBase_toNat : stkBase.toNat = rsp0.toNat - 48 := sub_u64_exact rsp0 48 hrspLo
  have hdisjStkB6 : DisjointRanges stkBase 6 bPtr buf.size := by
    rcases hdisjStk' with h | h
    · exact Or.inr h
    · exact Or.inl (by change stkBase.toNat + 8 * 6 ≤ bPtr.toNat; omega)
  obtain ⟨ripP, mP, hpush, hstkP, hothP, hmArrP, hwArrP⟩ :=
    exec_push6_ops stkInit ⟨st0.core, st0.rip, st0.flags⟩ hszStk hrspLo hrspAl hrspNo hmStk hwStk
  let bsP : ByteEval.State := { core := { st0.core.setReg .rsp stkBase with memory := mP }, rip := ripP, flags := st0.flags }
  let stP : Avx512State := { st0 with core := bsP.core, rip := bsP.rip, flags := bsP.flags }
  have hseqP := execFlatSeq_liftScalar push6_ops st0 bsP hpush
  have hmP : MemArray stP.core.memory bPtr buf := hmArrP bPtr buf hdisjStkB6 hm
  have hwB : MemWritable stP.core.memory bPtr buf.size := hwArrP bPtr buf.size hw
  have hretP : ∀ rv, st0.core.memory.read64? rsp0 = .ok rv → stP.core.memory.read64? rsp0 = .ok rv :=
    fun rv hrv => hothP rsp0 rv (Or.inl (by change stkBase.toNat + 48 ≤ rsp0.toNat; omega)) hrspAl hrspNo hrv
  have hregP' : ∀ g, g ≠ .rsp → stP.core.readReg g = st0.core.readReg g := fun g hg => by
    simp [stP, bsP, readReg_withMem, readReg_setReg, hg]
  let vecCnt := rem0 / 8
  let c1 := stP.core.setReg .rbx q
  let c2 := c1.setReg .r10 (UInt64.ofNat rem0)
  let c3 := c2.setReg .r10 (UInt64.ofNat vecCnt)
  let c4 := c3.setReg .r11 mask32
  let s1 : Avx512State :=
    { stP with
      core := c1
      rip := stP.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .rbx, .reg .rdx]).encode.length }
  let s2 : Avx512State :=
    { s1 with
      core := c2
      rip := s1.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi]).encode.length }
  let s3 : Avx512State :=
    { s2 with
      core := c3
      rip := s2.rip + UInt64.ofNat (FlatInstr.scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64]).encode.length
      flags := s2.flags.merge (desc { mn := .shr, w := .w64, form := .MI }).flagsOut (ByteEval.shiftFlags .shr .w64 (UInt64.ofNat rem0) 3) }
  let s4 : Avx512State :=
    { s3 with
      core := c4
      rip := s3.rip + UInt64.ofNat (FlatInstr.scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff]).encode.length }
  let s5 : Avx512State :=
    { s4.setZmm .zmm24 (vec512Broadcast64Word mask32) with
      rip := s4.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm24 .r11)).encode.length }
  let s6 : Avx512State :=
    { s5.setZmm .zmm25 (vec512Broadcast64Word q) with
      rip := s5.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm25 .rbx)).encode.length }
  let s7 : Avx512State :=
    { s6.setZmm .zmm26 (vec512Broadcast64Word q2) with
      rip := s6.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm26 .rcx)).encode.length }
  let s8 : Avx512State :=
    { s7.setZmm .zmm27 (vec512Broadcast64Word cJ) with
      rip := s7.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm27 .r8)).encode.length }
  let s9 : Avx512State :=
    { s8.setZmm .zmm28 (vec512Broadcast64Word cJq) with
      rip := s8.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR .zmm28 .r9)).encode.length }
  let s10 : Avx512State :=
    { s9 with
      rip := s9.rip + UInt64.ofNat (FlatInstr.scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]).encode.length
      flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt) }
  have hseq2 : execFlatSeq [
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .rbx, .reg .rdx],
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi],
      .scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64],
      .scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff],
      .ext (.vpbroadcastqGPR .zmm24 .r11),
      .ext (.vpbroadcastqGPR .zmm25 .rbx),
      .ext (.vpbroadcastqGPR .zmm26 .rcx),
      .ext (.vpbroadcastqGPR .zmm27 .r8),
      .ext (.vpbroadcastqGPR .zmm28 .r9),
      .scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]] stP = .ok s10 := by
    refine execFlatSeq_step (by
      have hx := execFlat_movRR .rbx .rdx stP
      rw [hregP' .rdx (by decide), hrdx] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_movRR .r10 .rsi s1
      rw [show s1.core.readReg .rsi = UInt64.ofNat rem0 by change c1.readReg .rsi = _; simp [c1, readReg_setReg, hregP' .rsi (by decide), hrsi]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_shrImm .r10 3 (by decide) s2
      rw [show s2.core.readReg .r10 = UInt64.ofNat rem0 by change c2.readReg .r10 = _; simp [c2, readReg_setReg],
          u64_shr3_eq_div8 rem0 hremLt] at hx; exact hx) ?_
    refine execFlatSeq_step (execFlat_movImm32_mask32 .r11 s3) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm24 .r11 s4
      rw [show s4.core.readReg .r11 = mask32 by change c4.readReg .r11 = _; simp [c4, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm25 .rbx s5
      rw [show s5.core.readReg .rbx = q by change c4.readReg .rbx = _; simp [c4, c3, c2, c1, readReg_setReg]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm26 .rcx s6
      rw [show s6.core.readReg .rcx = q2 by change c4.readReg .rcx = _; simp [c4, c3, c2, c1, readReg_setReg, hregP' .rcx (by decide), hrcx]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm27 .r8 s7
      rw [show s7.core.readReg .r8 = cJ by change c4.readReg .r8 = _; simp [c4, c3, c2, c1, readReg_setReg, hregP' .r8 (by decide), hr8]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_vpbroadcastqGPR .zmm28 .r9 s8
      rw [show s8.core.readReg .r9 = cJq by change c4.readReg .r9 = _; simp [c4, c3, c2, c1, readReg_setReg, hregP' .r9 (by decide), hr9]] at hx; exact hx) ?_
    refine execFlatSeq_step (by
      have hx := execFlat_testRR .r10 .r10 s9
      rw [show s9.core.readReg .r10 = UInt64.ofNat vecCnt by change c4.readReg .r10 = _; simp [c4, c3, readReg_setReg]] at hx; exact hx)
      (execFlatSeq_nil _)
  have hzf : s10.flags.zero = some (UInt64.ofNat vecCnt == 0) := by
    change (ByteEval.aluFlags .and .w64 (UInt64.ofNat vecCnt) (UInt64.ofNat vecCnt)).zero = _
    rw [aluFlags_and_w64_zero, UInt64.and_self]
  have hcore10 : s10.core = c4 := rfl
  have hmem10 : s10.core.memory = stP.core.memory := rfl
  have hzmms10 : s10.zmms = ((((st0.zmms.set .zmm24 (vec512Broadcast64Word mask32)).set .zmm25 (vec512Broadcast64Word q)).set .zmm26 (vec512Broadcast64Word q2)).set .zmm27 (vec512Broadcast64Word cJ)).set .zmm28 (vec512Broadcast64Word cJq) := rfl
  refine ⟨s10, execFlatSeq_append _ _ hseqP hseq2, hzf,
    by rw [hmem10]; exact hmP, by rw [hmem10]; exact hwB, by rw [hmem10]; exact hstkP,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hmem10]; exact hretP⟩
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg, hregP' .rdi (by decide), hrdi]
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg, hregP' .rsi (by decide), hrsi]
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg]
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg, hregP' .rcx (by decide), hrcx]
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg, hregP' .r8 (by decide), hr8]
  · rw [hcore10]; simp [c4, c3, c2, c1, readReg_setReg, hregP' .r9 (by decide), hr9]
  · rw [hcore10]; simp [c4, c3, readReg_setReg, vecCnt]
  · rw [hcore10]; simp [c4, c3, c2, c1, stP, bsP, readReg_withMem, readReg_setReg, stkBase, rsp0]
  · intro k; rw [hzmms10, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
    exact lane64_broadcast64 mask32 k
  · intro k; rw [hzmms10, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
    exact lane64_broadcast64 q k
  · intro k; rw [hzmms10, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
    exact lane64_broadcast64 q2 k
  · intro k; rw [hzmms10, ZmmRegisters.read_set_ne _ (by decide), ZmmRegisters.read_set_eq]
    exact lane64_broadcast64 cJ k
  · intro k; rw [hzmms10, ZmmRegisters.read_set_eq]
    exact lane64_broadcast64 cJq k

theorem setArray8_lt (a : Array UInt64) (j : Nat) (v : Vec512) (B : Nat)
    (hj : j + 8 ≤ a.size)
    (ha : ∀ p (hp : p < a.size), (a[p]'hp).toNat < B)
    (hv : ∀ k : Fin 8, (lane64_512 v k).toNat < B) :
    ∀ p (hp : p < (setArray8 a j v).size), ((setArray8 a j v)[p]'hp).toNat < B := by
  intro p hp
  have hp0 : p < a.size := by rwa [size_setArray8] at hp
  by_cases h : j ≤ p ∧ p < j + 8
  · rw [getElem_setArray8_at hj h.1 h.2 v]; exact hv ⟨p - j, by omega⟩
  · rw [getElem_setArray8_out hp0 (by omega) v]; exact ha p hp0

theorem getElem_setArray8_4_out (a : Array UInt64) (j0 j1 j2 j3 p : Nat) (v0 v1 v2 v3 : Vec512)
    (hp : p < a.size)
    (h0 : p < j0 ∨ j0 + 8 ≤ p) (h1 : p < j1 ∨ j1 + 8 ≤ p)
    (h2 : p < j2 ∨ j2 + 8 ≤ p) (h3 : p < j3 ∨ j3 + 8 ≤ p) :
    let a1 := setArray8 a j0 v0
    let a2 := setArray8 a1 j1 v1
    let a3 := setArray8 a2 j2 v2
    let a4 := setArray8 a3 j3 v3
    a4[p]'(by simp [a4, a3, a2, a1, size_setArray8]; exact hp) = a[p]'hp := by
  intro a1 a2 a3 a4
  have hp1 : p < a1.size := by rw [size_setArray8]; exact hp
  have hp2 : p < a2.size := by rw [size_setArray8]; exact hp1
  have hp3 : p < a3.size := by rw [size_setArray8]; exact hp2
  have e4 : a4[p]'(by rw [size_setArray8]; exact hp3) = a3[p]'hp3 := getElem_setArray8_out hp3 h3 v3
  have e3 : a3[p]'hp3 = a2[p]'hp2 := getElem_setArray8_out hp2 h2 v2
  have e2 : a2[p]'hp2 = a1[p]'hp1 := getElem_setArray8_out hp1 h1 v1
  have e1 : a1[p]'hp1 = a[p]'hp := getElem_setArray8_out hp h0 v0
  exact e4.trans (e3.trans (e2.trans e1))

/-- Body execution theorem for `ixmp_ntt_dif_last2_avx512` stopping at `difL2AvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_dif_last2_avx512_body
    (textBase bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_dif_last2_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat difL2AvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok rv) := by
  have hno := hm.noWrap
  let rsp0 := st0.core.readReg .rsp
  let stkBase := rsp0 - 48
  let saved : Array UInt64 := #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
    st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  have hrsp0_lo : 48 ≤ rsp0.toNat := hrspLo
  have hdisjStk' : DisjointRanges bPtr buf.size stkBase 7 := hdisjStk
  have hstkBase_toNat : stkBase.toNat = rsp0.toNat - 48 := sub_u64_exact rsp0 48 hrspLo
  have hdisj6 : DisjointRanges bPtr buf.size stkBase 6 := by
    rcases hdisjStk' with h | h
    · exact Or.inl h
    · exact Or.inr (by change stkBase.toNat + 8 * 6 ≤ bPtr.toNat; omega)
  have hdisjRet : bPtr.toNat + 8 * buf.size ≤ rsp0.toNat ∨ rsp0.toNat + 8 ≤ bPtr.toNat := by
    rcases hdisjStk' with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let vecCnt := rem0 / 8
  let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := difFwdLast2 q q2 J Jq buf j0 rem0 hb
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ vecCnt),
      let j := j0 + 32 * (vecCnt - r)
      difFwdLast2 q q2 J Jq cur j (8 * r + tailCnt) (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = J ∧ c.readReg .r9 = Jq ∧
      c.readReg .r10 = UInt64.ofNat r ∧ c.readReg .rsp = stkBase ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm27) k = J) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm28) k = Jq) ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size),
      let j := j0 + 32 * vecCnt
      difFwdLast2 q q2 J Jq cur j tailCnt (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = J ∧ c.readReg .r9 = Jq ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ tailCnt),
      let j := j0 + 32 * vecCnt + 4 * (tailCnt - r)
      difFwdLast2 q q2 J Jq cur j r (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat r ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = J ∧ c.readReg .r9 = Jq ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core c ∧ MemArray c.memory bPtr resArr ∧
    (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    difL2AvxKernel.run_body_spec difL2Avx_valid difL2Avx_linE difL2Avx_linB8 difL2Avx_linTC difL2Avx_linB1 difL2Avx_linD
      difL2Avx_lenE difL2Avx_lenB8 difL2Avx_lenTC difL2Avx_lenB1 difL2Avx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        obtain ⟨stE, hseqE, hzfE, hmE, hwE, hstkE, hrdiE, hrsiE, hrbxE, hrcxE, hr8E, hr9E, hr10E, hrspE,
          hzM, hzQ, hzQ2, hzJ, hzJq, hretE⟩ :=
          exec_last2_entry bPtr q q2 J Jq buf stkInit j0 rem0 (by omega) hszStk st0
            hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
        exact ⟨stE, hseqE, hzfE, buf, rfl, Nat.le_refl _, difFwdLast2_congr rfl (by omega) hremEq,
          hmE, hwE, hstkE, by simpa using hrdiE, hrsiE, hrbxE, hrcxE, hr8E, hr9E, hr10E, hrspE,
          hzM, hzQ, hzQ2, hzJ, hzJq, hretE⟩)
      -- hvecBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hr10C, hrspC, hzM, hzQ, hzQ2, hzJ, hzJq, hretC⟩
        let j := j0 + 32 * (vecCnt - (r + 1))
        obtain ⟨s1, hs1, hreg1, hmem1, _, hx0, hx1, hx2, hx3, hp1⟩ :=
          exec_load4_transpose_fwd bPtr cur j (by omega) st hmc hrdiC
        have hs1_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s1.readZmm z = st.readZmm z :=
          fun z hz => hp1 z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
        obtain ⟨s2, hs2, hreg2, hmem2, _, hy0, hy1, hy2, hy3, hp2⟩ :=
          exec_difL2Avx_math q q2 J Jq cur j (by omega) hq2Pos s1
            hx0 hx1 hx2 hx3 (fun k => by rw [hs1_c .zmm24 (by decide)]; exact hzM k)
            (fun k => by rw [hs1_c .zmm25 (by decide)]; exact hzQ k)
            (fun k => by rw [hs1_c .zmm26 (by decide)]; exact hzQ2 k)
            (fun k => by rw [hs1_c .zmm27 (by decide)]; exact hzJ k)
            (fun k => by rw [hs1_c .zmm28 (by decide)]; exact hzJq k)
        have hreg2' : ∀ g, s2.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg2, hreg1]
        have hmem2' : s2.core.memory = st.core.memory := hmem2.trans hmem1
        let f : Nat → Nat → UInt64 := fun b c =>
          if hb' : j + 4 * b + 4 ≤ cur.size then difL2Block q q2 J Jq cur (j + 4 * b) hb' c else 0
        obtain ⟨s3, v0, v1, v2, v3, hs3, hzf, hv0, hv1, hv2, hv3, hm3, hw3, hrdi3, hr10_3, hoth3, hp3, hmp3, hretPres⟩ :=
          exec_transpose_inv_store4 bPtr cur j (r + 1) (by omega) (by omega) f s2
            (by rw [hmem2']; exact hmc) (by rw [hmem2', hsz]; exact hwc)
            (by rw [hreg2']; exact hrdiC) (by rw [hreg2']; exact hr10C)
            (fun k => by rw [hy0 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hy1 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hy2 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hy3 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
        let cur' := setArray8 (setArray8 (setArray8 (setArray8 cur j v0) (j + 8) v1) (j + 16) v2) (j + 24) v3
        have hsz' : cur'.size = buf.size := by simp [cur', size_setArray8, hsz]
        have hv0' : ∀ k : Fin 8, lane64_512 v0 k = difL2Block q q2 J Jq cur (j + 4 * (k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv0 k]; simp [f, show j + 4 * (k.val / 4) + 4 ≤ cur.size by omega]
        have hv1' : ∀ k : Fin 8, lane64_512 v1 k = difL2Block q q2 J Jq cur (j + 4 * (2 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv1 k]; simp [f, show j + 4 * (2 + k.val / 4) + 4 ≤ cur.size by omega]
        have hv2' : ∀ k : Fin 8, lane64_512 v2 k = difL2Block q q2 J Jq cur (j + 4 * (4 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv2 k]; simp [f, show j + 4 * (4 + k.val / 4) + 4 ≤ cur.size by omega]
        have hv3' : ∀ k : Fin 8, lane64_512 v3 k = difL2Block q q2 J Jq cur (j + 4 * (6 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv3 k]; simp [f, show j + 4 * (6 + k.val / 4) + 4 ≤ cur.size by omega]
        have hjNext : j + 32 = j0 + 32 * (vecCnt - r) := by omega
        have hres' : difFwdLast2 q q2 J Jq cur' (j0 + 32 * (vecCnt - r)) (8 * r + tailCnt) (by omega) = resArr := by
          rw [← hres]
          have h1e := difFwdLast2_congr (q := q) (q2 := q2) (J := J) (Jq := Jq) (buf := cur) (buf' := cur)
            (j := j) (j' := j) (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8)
            (hb := by omega) (hb' := by omega) rfl rfl (by omega)
          rw [h1e, difFwdLast2_step8 q q2 J Jq cur j (8 * r + tailCnt) v0 v1 v2 v3 (by omega) hv0' hv1' hv2' hv3']
          exact difFwdLast2_congr rfl hjNext.symm rfl
        have hstk3 : MemArray s3.core.memory stkBase saved :=
          hmp3 stkBase saved (by rw [hsz]; exact hdisj6) (by rw [hmem2']; exact hstkc)
        have hpresZ : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s3.zmms.read z = st.zmms.read z := by
          intro z hz
          have hnot8 : z ∉ [.zmm0, .zmm1, .zmm2, .zmm3, .zmm4, .zmm5, .zmm6, .zmm7] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hp3 z hnot8).trans ((hp2 z hz).trans (hs1_c z hz))
        refine ⟨s3, execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2) hs3, by simpa using hzf,
          cur', hsz', by omega, hres', hm3, by rw [← hsz]; exact hw3, hstk3,
          by rw [hrdi3, hjNext], by rw [hoth3 .rsi (by decide) (by decide), hreg2', hrsiC],
          by rw [hoth3 .rbx (by decide) (by decide), hreg2', hrbxC],
          by rw [hoth3 .rcx (by decide) (by decide), hreg2', hrcxC],
          by rw [hoth3 .r8 (by decide) (by decide), hreg2', hr8C],
          by rw [hoth3 .r9 (by decide) (by decide), hreg2', hr9C],
          by simpa using hr10_3, by rw [hoth3 .rsp (by decide) (by decide), hreg2', hrspC],
          fun k => by rw [hpresZ .zmm24 (by decide)]; exact hzM k,
          fun k => by rw [hpresZ .zmm25 (by decide)]; exact hzQ k,
          fun k => by rw [hpresZ .zmm26 (by decide)]; exact hzQ2 k,
          fun k => by rw [hpresZ .zmm27 (by decide)]; exact hzJ k,
          fun k => by rw [hpresZ .zmm28 (by decide)]; exact hzJq k,
          fun rv hrv => hretPres rsp0 rv (by rw [hsz]; exact hdisjRet) hrspNo (by rw [hmem2']; exact hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, _, hrspC, _, _, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hmc, hwc, hstkc, by simpa using hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩
        let c1 := st.core.setReg .rsi (UInt64.ofNat tailCnt)
        let st1 : Avx512State := { st with
          core := c1
          rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]).encode.length
          flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq difL2AvxKernel.tailCheck st = .ok st1 := by
          unfold difL2AvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .rsi 7 st
            rw [hrsiC, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by simpa [st1, c1, Core.setReg] using hmc, by simpa [st1, c1, Core.setReg] using hwc,
          by simpa [st1, c1, Core.setReg] using hstkc,
          by simp [st1, c1, readReg_setReg, hrdiC], by simp [st1, c1, readReg_setReg],
          by simp [st1, c1, readReg_setReg, hrbxC], by simp [st1, c1, readReg_setReg, hrcxC],
          by simp [st1, c1, readReg_setReg, hr8C], by simp [st1, c1, readReg_setReg, hr9C],
          by simp [st1, c1, readReg_setReg, hrspC], by simpa [st1, c1, Core.setReg] using hretC⟩)
      -- htailBody (reuses NttScalar.exec_difL2_body directly!)
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩
        let j := j0 + 32 * vecCnt + 4 * (tailCnt - (r + 1))
        obtain ⟨bs', hsc, hzf, hm', hw', hrdi', hrsi', hrbx', hrcx', hr8', hr9', hrsp', hmp', hretPres⟩ :=
          exec_difL2_body bPtr q q2 J Jq cur j (r + 1) (by omega) (by omega)
            ⟨st.core, st.rip, st.flags⟩ hmc (by rw [hsz]; exact hwc) hrdiC hrsiC hrbxC hrcxC hr8C hr9C
        have hjNext : j + 4 = j0 + 32 * vecCnt + 4 * (tailCnt - r) := by omega
        have hstk' : MemArray bs'.core.memory stkBase saved := hmp' stkBase saved (by rw [hsz]; exact hdisj6) hstkc
        refine ⟨{ st with core := bs'.core, rip := bs'.rip, flags := bs'.flags },
          execFlatSeq_liftScalar difL2Kernel.body st bs' hsc, by simpa using hzf,
          _, by simp [hsz], by omega, ?_, hm', by rw [← hsz]; exact hw', hstk',
          by rw [hrdi', hjNext], by simpa using hrsi', hrbx', hrcx', hr8', hr9', hrsp'.trans hrspC,
          fun rv hrv => hretPres rsp0 rv (by rw [hsz]; exact hdisjRet) hrspAl hrspNo (hretC rv hrv)⟩
        rw [← hres, difFwdLast2_step1_set]
        exact difFwdLast2_congr rfl hjNext.symm rfl)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hmc, _, hstkc, _, _, _, _, _, _, hrspC, hretC⟩
        have hcurEq : cur = resArr := by simpa [difFwdLast2] using hres
        obtain ⟨stR, hpop, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_vzeroupper_pop6 (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD hrspLo hrspNo hrspC hstkc
        refine ⟨stR, hpop, hrspR,
          ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR, ← hcurEq]; exact hmc,
          fun rv hrv => by rw [hmemR]; exact hretC rv hrv⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2⟩

/-- **Unconditional Theorem (`ixmp_ntt_dif_last2_avx512` refines `NttFast.difFwdLast2`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, bit-exact for ALL `UInt64` buffers whenever `q2 ≠ 0`! -/
theorem ixmp_ntt_dif_last2_avx512_refines_uncond
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_last2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_dif_last2_avx512_body textBase bPtr q q2 J Jq buf stkInit j0 rem0 hb hszStk hq2Pos
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    difL2AvxKernel.finish_ret difL2Avx_valid difL2Avx_lenE difL2Avx_lenB8 difL2Avx_lenTC difL2Avx_lenB1 difL2Avx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hmR⟩

theorem ixmp_ntt_dif_last2_avx512_refines_U32_uncond
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (hu : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_last2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdLast2U32 q q2 J Jq buf j0 rem0 hb hu) := by
  rw [difFwdLast2U32_eq]
  exact ixmp_ntt_dif_last2_avx512_refines_uncond textBase retAddr bPtr q q2 J Jq buf stkInit j0.toNat rem0
    hb hszStk hq2Pos st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

/-- **Theorem (`ixmp_ntt_dif_last2_avx512` refines `NttFast.difFwdLast2`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, bit-exact under the standard Harvey `< 2q` invariant! -/
theorem ixmp_ntt_dif_last2_avx512_refines
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (_hq4 : 4 * q.toNat < 2 ^ 64)
    (_hJ : J.toNat < q.toNat) (_hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (_hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_last2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) :=
  ixmp_ntt_dif_last2_avx512_refines_uncond textBase retAddr bPtr q q2 J Jq buf stkInit j0 rem0
    hb hszStk (by omega) st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

theorem ixmp_ntt_dif_last2_avx512_refines_U32
    (textBase retAddr bPtr q q2 J Jq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (hu : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hJ : J.toNat < q.toNat) (hJq : Jq.toNat = (J.toNat * 2 ^ 64) / q.toNat)
    (hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = J) (hr9  : st0.core.readReg .r9  = Jq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dif_last2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (difFwdLast2U32 q q2 J Jq buf j0 rem0 hb hu) := by
  rw [difFwdLast2U32_eq]
  exact ixmp_ntt_dif_last2_avx512_refines textBase retAddr bPtr q q2 J Jq buf stkInit j0.toNat rem0
    hb hszStk hqPos hq2 hq4 hJ hJq hbufLt st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

/-! ## 5. Kernel 4: `ixmp_ntt_dit_first2_avx512` -/

def ditF2Avx_math : List FlatInstr :=
  butterfly2_zmm .zmm4 .zmm5 .zmm0 .zmm1 .zmm26 .zmm16 .zmm17 ++
  add2Q_zmm .zmm6 .zmm2 .zmm3 .zmm26 .zmm16 .zmm17 ++
  [.avx512 (.vpaddq .zmm7 .zmm2 .zmm26),
   .avx512 (.vpsubq .zmm7 .zmm7 .zmm3)] ++
  mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21 ++
  butterfly2_zmm .zmm0 .zmm2 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 ++
  butterfly2_zmm .zmm1 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17

/-- SysV ABI: `void ixmp_ntt_dit_first2_avx512(uint64_t* buf, uint64_t rem, uint64_t q,
uint64_t q2, uint64_t iJ, uint64_t iJq)` — 8-wide fused 2-stage DIT butterfly + scalar tail. -/
def ditF2AvxKernel : TwoLoopAvxKernel :=
  { entry := liftScalar push6_ops ++ [
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .rbx, .reg .rdx],
      .scalar { mn := .mov, w := .w64, form := .MR } [.reg .r10, .reg .rsi],
      .scalar { mn := .shr, w := .w64, form := .MI } [.reg .r10, .imm (3 : UInt8).toUInt64],
      .scalar { mn := .mov, w := .w32, form := .OI } [.reg .r11, .imm 0xffffffffffffffff],
      .ext (.vpbroadcastqGPR .zmm24 .r11),
      .ext (.vpbroadcastqGPR .zmm25 .rbx),
      .ext (.vpbroadcastqGPR .zmm26 .rcx),
      .ext (.vpbroadcastqGPR .zmm27 .r8),
      .ext (.vpbroadcastqGPR .zmm28 .r9),
      .scalar { mn := .test, w := .w64, form := .MR } [.reg .r10, .reg .r10]
    ]
    body8 := difL2Avx_loadTrans ++ ditF2Avx_math ++ difL2Avx_transStore
    tailCheck := [
      .scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]
    ]
    body1 := liftScalar ditF2Kernel.body
    done := [.avx512 .vzeroupper] ++ liftScalar pop6_ops }

def ixmp_ntt_dit_first2_avx512_prog : List FlatInstr := ditF2AvxKernel.prog
def ixmp_ntt_dit_first2_avx512_bytes : ByteArray := ditF2AvxKernel.bytes

private theorem ditF2Avx_valid : ditF2AvxKernel.prog.all FlatInstr.valid = true := by decide +kernel
private theorem ditF2Avx_linE  : ditF2AvxKernel.entry.all isLinearFlat = true := by decide
private theorem ditF2Avx_linB8 : ditF2AvxKernel.body8.all isLinearFlat = true := by decide
private theorem ditF2Avx_linTC : ditF2AvxKernel.tailCheck.all isLinearFlat = true := by decide
private theorem ditF2Avx_linB1 : ditF2AvxKernel.body1.all isLinearFlat = true := by decide
private theorem ditF2Avx_linD  : ditF2AvxKernel.done.all isLinearFlat = true := by decide
private theorem ditF2Avx_lenE  : (encodeFlatList ditF2AvxKernel.entry).length < 2 ^ 26 := by decide +kernel
private theorem ditF2Avx_lenB8 : (encodeFlatList ditF2AvxKernel.body8).length < 2 ^ 26 := by decide +kernel
private theorem ditF2Avx_lenTC : (encodeFlatList ditF2AvxKernel.tailCheck).length < 2 ^ 26 := by decide +kernel
private theorem ditF2Avx_lenB1 : (encodeFlatList ditF2AvxKernel.body1).length < 2 ^ 26 := by decide +kernel
private theorem ditF2Avx_lenD  : (encodeFlatList ditF2AvxKernel.done).length < 2 ^ 26 := by decide +kernel

private theorem exec_ditF2Avx_math
    (q q2 iJ iJq : Word) (buf : Array UInt64) (j : Nat) (hj : j + 32 ≤ buf.size)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hy0 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm0) k = buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega))
    (hy1 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm1) k = buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega))
    (hy2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm2) k = buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega))
    (hy3 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm3) k = buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega))
    (hzM : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm24) k = mask32)
    (hzQ : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm25) k = q)
    (hzQ2 : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm26) k = q2)
    (hziJ : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm27) k = iJ)
    (hziJq : ∀ k : Fin 8, lane64_512 (st.readZmm .zmm28) k = iJq) :
    ∃ st', execFlatSeq ditF2Avx_math st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm0) k = ditF2Block q q2 iJ iJq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 0) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm1) k = ditF2Block q q2 iJ iJq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 1) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm2) k = ditF2Block q q2 iJ iJq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 2) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm .zmm3) k = ditF2Block q q2 iJ iJq buf (j + 4 * perm4x8 k) (by have := perm4x8_lt k; omega) 3) ∧
      (∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → st'.readZmm z = st.readZmm z) := by
  obtain ⟨s1, hs1, hreg1, hmem1, hfl1, ha0, ha1, hp1⟩ :=
    exec_butterfly2_zmm_uncond .zmm4 .zmm5 .zmm0 .zmm1 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos st hzQ2
  have hs1_z2 : s1.readZmm .zmm2 = st.readZmm .zmm2 := hp1 .zmm2 (by decide) (by decide) (by decide) (by decide)
  have hs1_z3 : s1.readZmm .zmm3 = st.readZmm .zmm3 := hp1 .zmm3 (by decide) (by decide) (by decide) (by decide)
  have hs1_z26 : s1.readZmm .zmm26 = st.readZmm .zmm26 := hp1 .zmm26 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s2, hs2, hreg2, hmem2, hfl2, hb0, hp2⟩ :=
    exec_add2Q_zmm_uncond .zmm6 .zmm2 .zmm3 .zmm26 .zmm16 .zmm17 q2 (by decide) (by decide) hq2Pos s1
      (fun k => by rw [hs1_z26]; exact hzQ2 k)
  let vAdd := vec512Add64 (st.readZmm .zmm2) (st.readZmm .zmm26)
  let vDiff := vec512Sub64 vAdd (st.readZmm .zmm3)
  let s3a : Avx512State := { s2.setZmm .zmm7 vAdd with rip := s2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq .zmm7 .zmm2 .zmm26)).encode.length }
  let s3 : Avx512State := { s3a.setZmm .zmm7 vDiff with rip := s3a.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq .zmm7 .zmm7 .zmm3)).encode.length }
  have hs3 : execFlatSeq [.avx512 (.vpaddq .zmm7 .zmm2 .zmm26), .avx512 (.vpsubq .zmm7 .zmm7 .zmm3)] s2 = .ok s3 := by
    refine execFlatSeq_step (by
      have h := execFlat_vpaddq .zmm7 .zmm2 .zmm26 s2
      rw [hp2 .zmm2 (by decide) (by decide) (by decide), hs1_z2,
          hp2 .zmm26 (by decide) (by decide) (by decide), hs1_z26] at h; exact h) ?_
    refine execFlatSeq_step (by
      have h := execFlat_vpsubq .zmm7 .zmm7 .zmm3 s3a
      rw [show s3a.readZmm .zmm7 = vAdd from readZmm_setZmm_eq s2 .zmm7 vAdd,
          show s3a.readZmm .zmm3 = st.readZmm .zmm3 from
            (readZmm_setZmm_ne s2 (by decide) vAdd).trans ((hp2 .zmm3 (by decide) (by decide) (by decide)).trans hs1_z3)] at h
      exact h) (execFlatSeq_nil _)
  have hs3_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s3.readZmm z = st.readZmm z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans
        ((hp2 _ (by decide) (by decide) (by decide)).trans (hp1 _ (by decide) (by decide) (by decide) (by decide))))
  obtain ⟨s4, hs4, hreg4, hmem4, hfl4, hb1, hp4⟩ :=
    exec_mulShoup_zmm .zmm7 .zmm7 .zmm27 .zmm28 .zmm25 .zmm24 .zmm16 .zmm17 .zmm18 .zmm19 .zmm20 .zmm21
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) s3
      (fun k => by rw [hs3_c .zmm24 (by decide)]; exact hzM k)
  have hs4_z4 : s4.readZmm .zmm4 = s1.readZmm .zmm4 :=
    (hp4 .zmm4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans (hp2 .zmm4 (by decide) (by decide) (by decide))))
  have hs4_z5 : s4.readZmm .zmm5 = s1.readZmm .zmm5 :=
    (hp4 .zmm5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans ((readZmm_setZmm_ne s2 (by decide) _).trans (hp2 .zmm5 (by decide) (by decide) (by decide))))
  have hs4_z6 : s4.readZmm .zmm6 = s2.readZmm .zmm6 :=
    (hp4 .zmm6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((readZmm_setZmm_ne s3a (by decide) _).trans (readZmm_setZmm_ne s2 (by decide) _))
  have hs4_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s4.readZmm z = st.readZmm z := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp4 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hs3_c _ (by decide))
  have ha0_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm4) k =
      add2Q q2 (buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z4, ha0 k, hy0 k, hy1 k]
  have ha1_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm5) k =
      sub2Q q2 (buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z5, ha1 k, hy0 k, hy1 k]
  have hb0_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm6) k =
      add2Q q2 (buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega)) (buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) := by
    intro k; rw [hs4_z6, hb0 k, hs1_z2, hs1_z3, hy2 k, hy3 k]
  have hb1_eq : ∀ k : Fin 8, lane64_512 (s4.readZmm .zmm7) k =
      mulShoup q iJ iJq (buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega) + q2 -
        buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) := by
    intro k
    rw [hb1 k, hs3_c .zmm25 (by decide), hs3_c .zmm27 (by decide), hs3_c .zmm28 (by decide),
        hzQ k, hziJ k, hziJq k, show s3.readZmm .zmm7 = vDiff from readZmm_setZmm_eq s3a .zmm7 vDiff]
    simp only [vDiff, vAdd, lane64_vpsubq, lane64_vpaddq, hy2 k, hy3 k, hzQ2 k]
  obtain ⟨s5, hs5, hreg5, hmem5, hfl5, hx0, hx2, hp5⟩ :=
    exec_butterfly2_zmm_uncond .zmm0 .zmm2 .zmm4 .zmm6 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s4
      (fun k => by rw [hs4_c .zmm26 (by decide)]; exact hzQ2 k)
  have hs5_z5 : s5.readZmm .zmm5 = s4.readZmm .zmm5 := hp5 .zmm5 (by decide) (by decide) (by decide) (by decide)
  have hs5_z7 : s5.readZmm .zmm7 = s4.readZmm .zmm7 := hp5 .zmm7 (by decide) (by decide) (by decide) (by decide)
  have hs5_z26 : s5.readZmm .zmm26 = st.readZmm .zmm26 := (hp5 .zmm26 (by decide) (by decide) (by decide) (by decide)).trans (hs4_c .zmm26 (by decide))
  obtain ⟨s6, hs6, hreg6, hmem6, hfl6, hx1, hx3, hp6⟩ :=
    exec_butterfly2_zmm_uncond .zmm1 .zmm3 .zmm5 .zmm7 .zmm26 .zmm16 .zmm17 q2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hq2Pos s5
      (fun k => by rw [hs5_z26]; exact hzQ2 k)
  have hfull : execFlatSeq ditF2Avx_math st = .ok s6 := by
    unfold ditF2Avx_math
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ hs1 hs2) hs3) hs4) hs5) hs6
  refine ⟨s6, hfull,
    by rw [hreg6, hreg5, hreg4]; simp [s3, s3a, hreg2, hreg1],
    by rw [hmem6, hmem5, hmem4]; simp [s3, s3a, hmem2, hmem1],
    by rw [hfl6, hfl5, hfl4]; simp [s3, s3a, hfl2, hfl1],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [hp6 .zmm0 (by decide) (by decide) (by decide) (by decide), hx0 k, ha0_eq k, hb0_eq k]; rfl
  · intro k
    rw [hx1 k, hs5_z5, hs5_z7, ha1_eq k, hb1_eq k]; rfl
  · intro k
    rw [hp6 .zmm2 (by decide) (by decide) (by decide) (by decide), hx2 k, ha0_eq k, hb0_eq k]; rfl
  · intro k
    rw [hx3 k, hs5_z5, hs5_z7, ha1_eq k, hb1_eq k]; rfl
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      exact (hp6 _ (by decide) (by decide) (by decide) (by decide)).trans
        ((hp5 _ (by decide) (by decide) (by decide) (by decide)).trans (hs4_c _ (by decide)))

/-- Body execution theorem for `ixmp_ntt_dit_first2_avx512` stopping at `ditF2AvxKernel.offRet` (no `ret` step, no `hret`). -/
theorem ixmp_ntt_dit_first2_avx512_body
    (textBase bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun ixmp_ntt_dit_first2_avx512_bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat ditF2AvxKernel.offRet ∧
      stR.core.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core stR.core ∧
      MemArray stR.core.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) ∧
      (∀ rv, st0.core.memory.read64? (st0.core.readReg .rsp) = .ok rv →
        stR.core.memory.read64? (st0.core.readReg .rsp) = .ok rv) := by
  have hno := hm.noWrap
  let rsp0 := st0.core.readReg .rsp
  let stkBase := rsp0 - 48
  let saved : Array UInt64 := #[st0.core.readReg .r15, st0.core.readReg .r14, st0.core.readReg .r13,
    st0.core.readReg .r12, st0.core.readReg .rbp, st0.core.readReg .rbx]
  have hrsp0_lo : 48 ≤ rsp0.toNat := hrspLo
  have hdisjStk' : DisjointRanges bPtr buf.size stkBase 7 := hdisjStk
  have hstkBase_toNat : stkBase.toNat = rsp0.toNat - 48 := sub_u64_exact rsp0 48 hrspLo
  have hdisj6 : DisjointRanges bPtr buf.size stkBase 6 := by
    rcases hdisjStk' with h | h
    · exact Or.inl h
    · exact Or.inr (by change stkBase.toNat + 8 * 6 ≤ bPtr.toNat; omega)
  have hdisjRet : bPtr.toNat + 8 * buf.size ≤ rsp0.toNat ∨ rsp0.toNat + 8 ≤ bPtr.toNat := by
    rcases hdisjStk' with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  let vecCnt := rem0 / 8
  let tailCnt := rem0 % 8
  have hremEq : 8 * vecCnt + tailCnt = rem0 := by omega
  let resArr := ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb
  let InvVec : Nat → Core → ZmmRegisters → Prop := fun r c z =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ vecCnt),
      let j := j0 + 32 * (vecCnt - r)
      ditInvFirst2 q q2 iJ iJq cur j (8 * r + tailCnt) (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = iJ ∧ c.readReg .r9 = iJq ∧
      c.readReg .r10 = UInt64.ofNat r ∧ c.readReg .rsp = stkBase ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm24) k = mask32) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm25) k = q) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm26) k = q2) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm27) k = iJ) ∧
      (∀ k : Fin 8, lane64_512 (z.read .zmm28) k = iJq) ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Mid : Core → Prop := fun c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size),
      let j := j0 + 32 * vecCnt
      ditInvFirst2 q q2 iJ iJq cur j tailCnt (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat rem0 ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = iJ ∧ c.readReg .r9 = iJq ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let InvTail : Nat → Core → Prop := fun r c =>
    ∃ (cur : Array UInt64) (hsz : cur.size = buf.size) (hr : r ≤ tailCnt),
      let j := j0 + 32 * vecCnt + 4 * (tailCnt - r)
      ditInvFirst2 q q2 iJ iJq cur j r (by omega) = resArr ∧
      MemArray c.memory bPtr cur ∧ MemWritable c.memory bPtr buf.size ∧ MemArray c.memory stkBase saved ∧
      c.readReg .rdi = bPtr + UInt64.ofNat (8 * j) ∧
      c.readReg .rsi = UInt64.ofNat r ∧
      c.readReg .rbx = q ∧ c.readReg .rcx = q2 ∧ c.readReg .r8 = iJ ∧ c.readReg .r9 = iJq ∧
      c.readReg .rsp = stkBase ∧
      (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  let Post : Core → Prop := fun c =>
    c.readReg .rsp = rsp0 ∧ CalleeSavedPreserved st0.core c ∧ MemArray c.memory bPtr resArr ∧
    (∀ rv, st0.core.memory.read64? rsp0 = .ok rv → c.memory.read64? rsp0 = .ok rv)
  obtain ⟨fuel, stR, hrun, hripR, hpost⟩ :=
    ditF2AvxKernel.run_body_spec ditF2Avx_valid ditF2Avx_linE ditF2Avx_linB8 ditF2Avx_linTC ditF2Avx_linB1 ditF2Avx_linD
      ditF2Avx_lenE ditF2Avx_lenB8 ditF2Avx_lenTC ditF2Avx_lenB1 ditF2Avx_lenD
      textBase st0 vecCnt tailCnt hrip0 (by omega) (by omega)
      InvVec Mid InvTail Post
      -- hentry
      (by
        obtain ⟨stE, hseqE, hzfE, hmE, hwE, hstkE, hrdiE, hrsiE, hrbxE, hrcxE, hr8E, hr9E, hr10E, hrspE,
          hzM, hzQ, hzQ2, hziJ, hziJq, hretE⟩ :=
          exec_last2_entry bPtr q q2 iJ iJq buf stkInit j0 rem0 (by omega) hszStk st0
            hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
        exact ⟨stE, hseqE, hzfE, buf, rfl, Nat.le_refl _, ditInvFirst2_congr rfl (by omega) hremEq,
          hmE, hwE, hstkE, by simpa using hrdiE, hrsiE, hrbxE, hrcxE, hr8E, hr9E, hr10E, hrspE,
          hzM, hzQ, hzQ2, hziJ, hziJq, hretE⟩)
      -- hvecBody
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hr10C, hrspC, hzM, hzQ, hzQ2, hziJ, hziJq, hretC⟩
        let j := j0 + 32 * (vecCnt - (r + 1))
        obtain ⟨s1, hs1, hreg1, hmem1, _, hy0, hy1, hy2, hy3, hp1⟩ :=
          exec_load4_transpose_fwd bPtr cur j (by omega) st hmc hrdiC
        have hs1_c : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s1.readZmm z = st.readZmm z :=
          fun z hz => hp1 z (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide)
        obtain ⟨s2, hs2, hreg2, hmem2, _, hx0, hx1, hx2, hx3, hp2⟩ :=
          exec_ditF2Avx_math q q2 iJ iJq cur j (by omega) hq2Pos s1
            hy0 hy1 hy2 hy3 (fun k => by rw [hs1_c .zmm24 (by decide)]; exact hzM k)
            (fun k => by rw [hs1_c .zmm25 (by decide)]; exact hzQ k)
            (fun k => by rw [hs1_c .zmm26 (by decide)]; exact hzQ2 k)
            (fun k => by rw [hs1_c .zmm27 (by decide)]; exact hziJ k)
            (fun k => by rw [hs1_c .zmm28 (by decide)]; exact hziJq k)
        have hreg2' : ∀ g, s2.core.readReg g = st.core.readReg g := fun g => by unfold Core.readReg; rw [hreg2, hreg1]
        have hmem2' : s2.core.memory = st.core.memory := hmem2.trans hmem1
        let f : Nat → Nat → UInt64 := fun b c =>
          if hb' : j + 4 * b + 4 ≤ cur.size then ditF2Block q q2 iJ iJq cur (j + 4 * b) hb' c else 0
        obtain ⟨s3, v0, v1, v2, v3, hs3, hzf, hv0, hv1, hv2, hv3, hm3, hw3, hrdi3, hr10_3, hoth3, hp3, hmp3, hretPres⟩ :=
          exec_transpose_inv_store4 bPtr cur j (r + 1) (by omega) (by omega) f s2
            (by rw [hmem2']; exact hmc) (by rw [hmem2', hsz]; exact hwc)
            (by rw [hreg2']; exact hrdiC) (by rw [hreg2']; exact hr10C)
            (fun k => by rw [hx0 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hx1 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hx2 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
            (fun k => by rw [hx3 k]; have := perm4x8_lt k; simp only [f, show j + 4 * perm4x8 k + 4 ≤ cur.size by omega, ↓reduceDIte])
        let cur' := setArray8 (setArray8 (setArray8 (setArray8 cur j v0) (j + 8) v1) (j + 16) v2) (j + 24) v3
        have hsz' : cur'.size = buf.size := by simp [cur', size_setArray8, hsz]
        have hv0' : ∀ k : Fin 8, lane64_512 v0 k = ditF2Block q q2 iJ iJq cur (j + 4 * (k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv0 k]; simp [f, show j + 4 * (k.val / 4) + 4 ≤ cur.size by omega]
        have hv1' : ∀ k : Fin 8, lane64_512 v1 k = ditF2Block q q2 iJ iJq cur (j + 4 * (2 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv1 k]; simp [f, show j + 4 * (2 + k.val / 4) + 4 ≤ cur.size by omega]
        have hv2' : ∀ k : Fin 8, lane64_512 v2 k = ditF2Block q q2 iJ iJq cur (j + 4 * (4 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv2 k]; simp [f, show j + 4 * (4 + k.val / 4) + 4 ≤ cur.size by omega]
        have hv3' : ∀ k : Fin 8, lane64_512 v3 k = ditF2Block q q2 iJ iJq cur (j + 4 * (6 + k.val / 4)) (by omega) (k.val % 4) := by
          intro k; rw [hv3 k]; simp [f, show j + 4 * (6 + k.val / 4) + 4 ≤ cur.size by omega]
        have hjNext : j + 32 = j0 + 32 * (vecCnt - r) := by omega
        have hres' : ditInvFirst2 q q2 iJ iJq cur' (j0 + 32 * (vecCnt - r)) (8 * r + tailCnt) (by omega) = resArr := by
          rw [← hres]
          have h1e := ditInvFirst2_congr (q := q) (q2 := q2) (iJ := iJ) (iJq := iJq) (buf := cur) (buf' := cur)
            (j := j) (j' := j) (rem := 8 * (r + 1) + tailCnt) (rem' := (8 * r + tailCnt) + 8)
            (hb := by omega) (hb' := by omega) rfl rfl (by omega)
          rw [h1e, ditInvFirst2_step8 q q2 iJ iJq cur j (8 * r + tailCnt) v0 v1 v2 v3 (by omega) hv0' hv1' hv2' hv3']
          exact ditInvFirst2_congr rfl hjNext.symm rfl
        have hstk3 : MemArray s3.core.memory stkBase saved :=
          hmp3 stkBase saved (by rw [hsz]; exact hdisj6) (by rw [hmem2']; exact hstkc)
        have hpresZ : ∀ z, z ∈ [.zmm24, .zmm25, .zmm26, .zmm27, .zmm28] → s3.zmms.read z = st.zmms.read z := by
          intro z hz
          have hnot8 : z ∉ [.zmm0, .zmm1, .zmm2, .zmm3, .zmm4, .zmm5, .zmm6, .zmm7] := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl | rfl | rfl <;> decide
          exact (hp3 z hnot8).trans ((hp2 z hz).trans (hs1_c z hz))
        refine ⟨s3, execFlatSeq_append _ _ (execFlatSeq_append _ _ hs1 hs2) hs3, by simpa using hzf,
          cur', hsz', by omega, hres', hm3, by rw [← hsz]; exact hw3, hstk3,
          by rw [hrdi3, hjNext], by rw [hoth3 .rsi (by decide) (by decide), hreg2', hrsiC],
          by rw [hoth3 .rbx (by decide) (by decide), hreg2', hrbxC],
          by rw [hoth3 .rcx (by decide) (by decide), hreg2', hrcxC],
          by rw [hoth3 .r8 (by decide) (by decide), hreg2', hr8C],
          by rw [hoth3 .r9 (by decide) (by decide), hreg2', hr9C],
          by simpa using hr10_3, by rw [hoth3 .rsp (by decide) (by decide), hreg2', hrspC],
          fun k => by rw [hpresZ .zmm24 (by decide)]; exact hzM k,
          fun k => by rw [hpresZ .zmm25 (by decide)]; exact hzQ k,
          fun k => by rw [hpresZ .zmm26 (by decide)]; exact hzQ2 k,
          fun k => by rw [hpresZ .zmm27 (by decide)]; exact hziJ k,
          fun k => by rw [hpresZ .zmm28 (by decide)]; exact hziJq k,
          fun rv hrv => hretPres rsp0 rv (by rw [hsz]; exact hdisjRet) hrspNo (by rw [hmem2']; exact hretC rv hrv)⟩)
      -- hvecMid
      (by
        intro c z ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, _, hrspC, _, _, _, _, _, hretC⟩
        exact ⟨cur, hsz, by simpa using hres, hmc, hwc, hstkc, by simpa using hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩)
      -- htailChk
      (by
        intro st ⟨cur, hsz, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩
        let c1 := st.core.setReg .rsi (UInt64.ofNat tailCnt)
        let st1 : Avx512State := { st with
          core := c1
          rip := st.rip + UInt64.ofNat (FlatInstr.scalar { mn := .and, w := .w64, form := .MI8 } [.reg .rsi, .imm 7]).encode.length
          flags := ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7 }
        have hseq : execFlatSeq ditF2AvxKernel.tailCheck st = .ok st1 := by
          unfold ditF2AvxKernel; dsimp only
          refine execFlatSeq_step (by
            have hx := execFlat_andImm8 .rsi 7 st
            rw [hrsiC, u64_and7_eq_mod8 rem0 (by omega)] at hx; exact hx) (execFlatSeq_nil _)
        have hzf : st1.flags.zero = some (UInt64.ofNat tailCnt == 0) := by
          change (ByteEval.aluFlags .and .w64 (UInt64.ofNat rem0) 7).zero = _
          rw [aluFlags_and_w64_zero, u64_and7_eq_mod8 rem0 (by omega)]
        refine ⟨st1, hseq, hzf, cur, hsz, Nat.le_refl _, by simpa using hres,
          by simpa [st1, c1, Core.setReg] using hmc, by simpa [st1, c1, Core.setReg] using hwc,
          by simpa [st1, c1, Core.setReg] using hstkc,
          by simp [st1, c1, readReg_setReg, hrdiC], by simp [st1, c1, readReg_setReg],
          by simp [st1, c1, readReg_setReg, hrbxC], by simp [st1, c1, readReg_setReg, hrcxC],
          by simp [st1, c1, readReg_setReg, hr8C], by simp [st1, c1, readReg_setReg, hr9C],
          by simp [st1, c1, readReg_setReg, hrspC], by simpa [st1, c1, Core.setReg] using hretC⟩)
      -- htailBody (reuses NttScalar.exec_ditF2_body directly!)
      (by
        intro r st hrle ⟨cur, hsz, _, hres, hmc, hwc, hstkc, hrdiC, hrsiC, hrbxC, hrcxC, hr8C, hr9C, hrspC, hretC⟩
        let j := j0 + 32 * vecCnt + 4 * (tailCnt - (r + 1))
        obtain ⟨bs', hsc, hzf, hm', hw', hrdi', hrsi', hrbx', hrcx', hr8', hr9', hrsp', hmp', hretPres⟩ :=
          exec_ditF2_body bPtr q q2 iJ iJq cur j (r + 1) (by omega) (by omega)
            ⟨st.core, st.rip, st.flags⟩ hmc (by rw [hsz]; exact hwc) hrdiC hrsiC hrbxC hrcxC hr8C hr9C
        have hjNext : j + 4 = j0 + 32 * vecCnt + 4 * (tailCnt - r) := by omega
        have hstk' : MemArray bs'.core.memory stkBase saved := hmp' stkBase saved (by rw [hsz]; exact hdisj6) hstkc
        refine ⟨{ st with core := bs'.core, rip := bs'.rip, flags := bs'.flags },
          execFlatSeq_liftScalar ditF2Kernel.body st bs' hsc, by simpa using hzf,
          _, by simp [hsz], by omega, ?_, hm', by rw [← hsz]; exact hw', hstk',
          by rw [hrdi', hjNext], by simpa using hrsi', hrbx', hrcx', hr8', hr9', hrsp'.trans hrspC,
          fun rv hrv => hretPres rsp0 rv (by rw [hsz]; exact hdisjRet) hrspAl hrspNo (hretC rv hrv)⟩
        rw [← hres, ditInvFirst2_step1_set]
        exact ditInvFirst2_congr rfl hjNext.symm rfl)
      -- hdone
      (by
        intro stD ⟨cur, _, _, hres, hmc, _, hstkc, _, _, _, _, _, _, hrspC, hretC⟩
        have hcurEq : cur = resArr := by simpa [ditInvFirst2] using hres
        obtain ⟨stR, hpop, hmemR, hrspR, hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩ :=
          exec_vzeroupper_pop6 (st0.core.readReg .r15) (st0.core.readReg .r14) (st0.core.readReg .r13)
            (st0.core.readReg .r12) (st0.core.readReg .rbp) (st0.core.readReg .rbx) rsp0 stD hrspLo hrspNo hrspC hstkc
        refine ⟨stR, hpop, hrspR,
          ⟨hrbxR, hrbpR, hr12R, hr13R, hr14R, hr15R⟩,
          by rw [hmemR, ← hcurEq]; exact hmc,
          fun rv hrv => by rw [hmemR]; exact hretC rv hrv⟩)
  exact ⟨fuel, stR, hrun, hripR, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2⟩

/-- **Unconditional Theorem (`ixmp_ntt_dit_first2_avx512` refines `NttFast.ditInvFirst2`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, bit-exact for ALL `UInt64` buffers whenever `q2 ≠ 0`! -/
theorem ixmp_ntt_dit_first2_avx512_refines_uncond
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_first2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) := by
  obtain ⟨fuelB, stR, hrunB, hripR, hrspR, hcsR, hmR, hretPres⟩ :=
    ixmp_ntt_dit_first2_avx512_body textBase bPtr q q2 iJ iJq buf stkInit j0 rem0 hb hszStk hq2Pos
      st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk hwStk hdisjStk
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    ditF2AvxKernel.finish_ret ditF2Avx_valid ditF2Avx_lenE ditF2Avx_lenB8 ditF2Avx_lenTC ditF2Avx_lenB1 ditF2Avx_lenD
      hrunB hripR (by rw [hrspR]; exact hretPres retAddr hret)
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hrspR, hcsR, hmR⟩

theorem ixmp_ntt_dit_first2_avx512_refines_U32_uncond
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (hu : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hq2Pos : 0 < q2.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_first2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvFirst2U32 q q2 iJ iJq buf j0 rem0 hb hu) := by
  rw [ditInvFirst2U32_eq]
  exact ixmp_ntt_dit_first2_avx512_refines_uncond textBase retAddr bPtr q q2 iJ iJq buf stkInit j0.toNat rem0
    hb hszStk hq2Pos st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

/-- **Theorem (`ixmp_ntt_dit_first2_avx512` refines `NttFast.ditInvFirst2`)**:
8-wide AVX-512 machine-code refinement over `mixedRun`, bit-exact under the standard Harvey `< 2q` invariant! -/
theorem ixmp_ntt_dit_first2_avx512_refines
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (_hq4 : 4 * q.toNat < 2 ^ 64)
    (_hiJ : iJ.toNat < q.toNat) (_hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (_hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_first2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) :=
  ixmp_ntt_dit_first2_avx512_refines_uncond textBase retAddr bPtr q q2 iJ iJq buf stkInit j0 rem0
    hb hszStk (by omega) st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

theorem ixmp_ntt_dit_first2_avx512_refines_U32
    (textBase retAddr bPtr q q2 iJ iJq : Word) (buf stkInit : Array UInt64) (j0 : UInt32) (rem0 : Nat)
    (hb : j0.toNat + 4 * rem0 ≤ buf.size) (hu : j0.toNat + 4 * rem0 < 2 ^ 32) (hszStk : stkInit.size = 6)
    (hqPos : 0 < q.toNat) (hq2 : q2.toNat = 2 * q.toNat) (hq4 : 4 * q.toNat < 2 ^ 64)
    (hiJ : iJ.toNat < q.toNat) (hiJq : iJq.toNat = (iJ.toNat * 2 ^ 64) / q.toNat)
    (hbufLt : ∀ k (hk : k < buf.size), (buf[k]'hk).toNat < 2 * q.toNat)
    (st0 : Avx512State) (hrip0 : st0.rip = textBase)
    (hm : MemArray st0.core.memory bPtr buf) (hw : MemWritable st0.core.memory bPtr buf.size)
    (hrdi : st0.core.readReg .rdi = bPtr + UInt64.ofNat (8 * j0.toNat))
    (hrsi : st0.core.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : st0.core.readReg .rdx = q) (hrcx : st0.core.readReg .rcx = q2)
    (hr8  : st0.core.readReg .r8  = iJ) (hr9  : st0.core.readReg .r9  = iJq)
    (hrspLo : 48 ≤ (st0.core.readReg .rsp).toNat)
    (hrspAl : (st0.core.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hmStk : MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit)
    (hwStk : MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (st0.core.readReg .rsp - 48) 7)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun ixmp_ntt_dit_first2_avx512_bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      coreR.readReg .rsp = st0.core.readReg .rsp ∧
      CalleeSavedPreserved st0.core coreR ∧
      MemArray coreR.memory bPtr (ditInvFirst2U32 q q2 iJ iJq buf j0 rem0 hb hu) := by
  rw [ditInvFirst2U32_eq]
  exact ixmp_ntt_dit_first2_avx512_refines textBase retAddr bPtr q q2 iJ iJq buf stkInit j0.toNat rem0
    hb hszStk hqPos hq2 hq4 hiJ hiJq hbufLt st0 hrip0 hm hw hrdi hrsi hrdx hrcx hr8 hr9
    hrspLo hrspAl hrspNo hmStk hwStk hdisjStk hret

end IxCC.X86.IxMP.NttAvx512
