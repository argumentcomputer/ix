import IxCC.X86.IxMP.LimbKernels
import IxMP.Mpn.Proof.NttFast

/-!
# Certified AVX-512 Macro Blocks & Two-Loop Kernel Driver (`IxCC.X86.IxMP.Avx512Macros`)

Reusable, formally proved AVX-512 building blocks over `IxCC.X86.IxMP.mixedRun` for all
6 certified 8-wide AVX-512 NTT kernels (`IxCC.X86.IxMP.NttAvx512Kernels`):

1. **`execFlatSeq_liftScalar`**: lifts any pure-scalar `execScalarSeq` proof directly into
   `execFlatSeq` (so AVX-512 kernels reuse the verified scalar tail loops with zero duplication).
2. **`TwoLoopAvxKernel.run_spec`**: generic two-loop (`8`-wide AVX-512 main loop + scalar
   tail loop + `vzeroupper; ret`) machine-code execution theorem over `mixedRun`.
3. **Single-instruction `execFlat` lemmas** for all EVEX.512 integer/shuffle/load/store ops.
4. **Verified 8-wide 62-bit Harvey/Shoup/Montgomery vector macros** (every block ≤ 18 insns):
   - `add2Q_zmm` (`vpaddq; vpsubq; vpminuq`, exact with `NttFast.add2Q`)
   - `sub2Q_zmm` (`vpsubq; vpaddq; vpminuq`, exact with `NttFast.sub2Q`)
   - `butterfly2_zmm` (6 insns, exact with `(add2Q, sub2Q)`)
   - `mulWideHiUDQ_zmm` (14 insns, unconditional bit-exact with `Word.mulWideHi`)
   - `mulShoup_zmm` (17 insns, unconditional bit-exact with `NttFast.mulShoup`)
   - `mulMont_zmm` (32 insns, unconditional bit-exact with `NttFast.mulMont`)
   - `transpose4x8_fwd_zmm` (8 insns) & `transpose4x8_inv_zmm` (12 insns) — zero index tables!
   - `load8Pairs_add_zmm` / `load8Pairs_sub_zmm` (18 insns) — zero index tables!
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.Avx512Macros

open IxCC.X86
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxCC.X86.IxMP
open IxCC.X86.IxMP.Algs
open IxMP.Word
open IxMP.Mpn.NttFast

/-! ## 1. State Framing, Scalar Lifting & Arithmetic Helpers -/

@[simp] theorem readZmm_setZmm_eq (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).readZmm r = v :=
  ZmmRegisters.read_set_eq st.zmms r v

theorem readZmm_setZmm_ne (st : Avx512State) {r1 r2 : Zmm} (hne : r2 ≠ r1) (v : Vec512) :
    (st.setZmm r1 v).readZmm r2 = st.readZmm r2 :=
  ZmmRegisters.read_set_ne st.zmms hne v

@[simp] theorem setZmm_core_registers (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).core.registers = st.core.registers := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

@[simp] theorem setZmm_core_memory (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).core.memory = st.core.memory := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

@[simp] theorem setZmm_readReg (st : Avx512State) (r : Zmm) (v : Vec512) (g : GPR) :
    (st.setZmm r v).core.readReg g = st.core.readReg g := by
  unfold Core.readReg; rw [setZmm_core_registers]

@[simp] theorem setZmm_flags (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).flags = st.flags := by
  unfold Avx512State.setZmm; rfl

@[simp] theorem setZmm_rip (st : Avx512State) (r : Zmm) (v : Vec512) :
    (st.setZmm r v).rip = st.rip := by
  unfold Avx512State.setZmm; rfl

theorem vec512_eq_of_lane64 {a b : Vec512}
    (h : ∀ k : Fin 8, lane64_512 a k = lane64_512 b k) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk : i / 64 < 8 := by omega
  have hr : i % 64 < 64 := Nat.mod_lt _ (by decide)
  have hbit := congrArg (fun x : UInt64 => x.toBitVec.getLsbD (i % 64)) (h ⟨i / 64, hk⟩)
  simpa [lane64_512, BitVec.getLsbD_extractLsb', hr, show 64 * (i / 64) + i % 64 = i by omega] using hbit

private theorem mod128_div64_mod64 (x : Nat) :
    (x % 2 ^ 128 / 2 ^ 64) % 2 ^ 64 = (x / 2 ^ 64) % 2 ^ 64 := by
  have h1 : x = 2 ^ 128 * (x / 2 ^ 128) + x % 2 ^ 128 := (Nat.div_add_mod x (2 ^ 128)).symm
  have h2 : (2 ^ 128 : Nat) = 2 ^ 64 * 2 ^ 64 := by decide
  have h3 : x / 2 ^ 64 = 2 ^ 64 * (x / 2 ^ 128) + x % 2 ^ 128 / 2 ^ 64 := by
    conv => lhs; rw [h1, h2, Nat.mul_assoc, Nat.mul_add_div (by decide : 0 < 2 ^ 64)]
  rw [h3, Nat.mul_add_mod]

private theorem bv_extractLsb'_toNat {n : Nat} (s l : Nat) (x : BitVec n) :
    (BitVec.extractLsb' s l x).toNat = (x.toNat / 2 ^ s) % 2 ^ l := by
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

theorem lane64_of_lane128 (v : Vec512) (k : Fin 8) :
    lane64_512 v k =
      if k.val % 2 = 0 then (lane128_512 v ⟨k.val / 2, by omega⟩).lo
      else (lane128_512 v ⟨k.val / 2, by omega⟩).hi := by
  apply UInt64.toNat_inj.mp
  by_cases hev : k.val % 2 = 0
  · simp only [hev, ↓reduceIte, lane64_512, lane128_512, Vec128.lo,
      UInt64.toNat_ofBitVec, UInt64.toNat_ofNat', bv_extractLsb'_toNat]
    rw [show 128 * (k.val / 2) = 64 * k.val by omega,
        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 128)]
  · simp only [hev, ↓reduceIte, lane64_512, lane128_512, Vec128.hi,
      UInt64.toNat_ofBitVec, UInt64.toNat_ofNat', bv_extractLsb'_toNat]
    rw [mod128_div64_mod64, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        show 128 * (k.val / 2) + 64 = 64 * k.val by omega]

theorem lane64_vinserti64x2_ofWords (src1 : Vec512) (lo hi : UInt64) (imm : UInt8)
    (k : Fin 8) :
    lane64_512 (vec512Insert128 src1 (Vec128.ofWords lo hi) imm) k =
      if k.val / 2 = imm.toNat % 4 then (if k.val % 2 = 0 then lo else hi)
      else lane64_512 src1 k := by
  rw [lane64_of_lane128, lane128_vinserti64x2]
  by_cases hq : k.val / 2 = imm.toNat % 4
  · simp only [hq, beq_self_eq_true, ↓reduceIte, Vec128.lo_ofWords, Vec128.hi_ofWords]
  · simp only [beq_false_of_ne hq, Bool.false_eq_true, ↓reduceIte, hq]
    exact (lane64_of_lane128 src1 k).symm

/-- Lift a scalar row list into `List FlatInstr`. -/
def liftScalar (rows : List (Op × List Arg)) : List FlatInstr :=
  rows.map fun (o, args) => .scalar o args

theorem encodeFlatList_liftScalar (rows : List (Op × List Arg)) :
    encodeFlatList (liftScalar rows) = Encode.encodeRowsList rows := by
  induction rows with
  | nil => rfl
  | cons p ps ih =>
      simp only [liftScalar, List.map_cons, encodeFlatList, List.flatMap_cons, FlatInstr.encode,
        Encode.encodeRowsList]
      exact congrArg (Encode.encodeList p.1 p.2 ++ ·) ih

theorem execFlatSeq_liftScalar (rows : List (Op × List Arg)) (st : Avx512State) (bs' : ByteEval.State)
    (h : execScalarSeq rows ⟨st.core, st.rip, st.flags⟩ = .ok bs') :
    execFlatSeq (liftScalar rows) st =
      .ok { st with core := bs'.core, rip := bs'.rip, flags := bs'.flags } := by
  induction rows generalizing st with
  | nil =>
      simp only [execScalarSeq, Except.ok.injEq] at h
      subst h; rfl
  | cons p ps ih =>
      simp only [execScalarSeq, bind, Except.bind] at h
      cases hx : ByteEval.execute ⟨.op p.1 p.2, (Encode.encodeList p.1 p.2).length⟩
          ⟨st.core, st.rip, st.flags⟩ with
      | error e => rw [hx] at h; cases h
      | ok mid =>
          rw [hx] at h
          simp only [liftScalar, List.map_cons, execFlatSeq, FlatInstr.encode, execFlat, hx,
            bind, Except.bind]
          exact ih { st with core := mid.core, rip := mid.rip, flags := mid.flags } h

/-! ## 2. Single-Instruction `execFlat` Lemmas for AVX-512 & Extended EVEX -/

theorem execFlat_vmovdqu64RR (dst src : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vmovdqu64RR dst src)) (FlatInstr.avx512 (.vmovdqu64RR dst src)).encode.length st =
      .ok { st.setZmm dst (st.readZmm src) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64RR dst src)).encode.length } := rfl

theorem execFlat_vmovdqu64Load (dst : Zmm) (addr : MemAddr) (v : Vec512) (st : Avx512State)
    (hread : read512? st.core.memory (addr.eval st.core) = .ok v) :
    execFlat (.avx512 (.vmovdqu64Load dst addr)) (FlatInstr.avx512 (.vmovdqu64Load dst addr)).encode.length st =
      .ok { st.setZmm dst v with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Load dst addr)).encode.length } := by
  simp [execFlat, Avx512State.execInstr, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem execFlat_vmovdqu64Store (addr : MemAddr) (src : Zmm) (m' : Memory) (st : Avx512State)
    (hwrite : write512? st.core.memory (addr.eval st.core) (st.readZmm src) = .ok m') :
    execFlat (.avx512 (.vmovdqu64Store addr src)) (FlatInstr.avx512 (.vmovdqu64Store addr src)).encode.length st =
      .ok { st with
            core := { st.core with memory := m' }
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vmovdqu64Store addr src)).encode.length } := by
  simp [execFlat, Avx512State.execInstr, hwrite, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem execFlat_vpaddq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vpaddq dst s1 s2)) (FlatInstr.avx512 (.vpaddq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512Add64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpsubq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vpsubq dst s1 s2)) (FlatInstr.avx512 (.vpsubq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512Sub64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpandq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vpandq dst s1 s2)) (FlatInstr.avx512 (.vpandq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512And (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpandq dst s1 s2)).encode.length } := rfl

theorem execFlat_vporq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vporq dst s1 s2)) (FlatInstr.avx512 (.vporq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512Or (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vporq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpsllqImm (dst src : Zmm) (imm : UInt8) (st : Avx512State) :
    execFlat (.avx512 (.vpsllqImm dst src imm)) (FlatInstr.avx512 (.vpsllqImm dst src imm)).encode.length st =
      .ok { st.setZmm dst (vec512Shl64 (st.readZmm src) imm) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsllqImm dst src imm)).encode.length } := rfl

theorem execFlat_vpsrlqImm (dst src : Zmm) (imm : UInt8) (st : Avx512State) :
    execFlat (.avx512 (.vpsrlqImm dst src imm)) (FlatInstr.avx512 (.vpsrlqImm dst src imm)).encode.length st =
      .ok { st.setZmm dst (vec512Shr64 (st.readZmm src) imm) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsrlqImm dst src imm)).encode.length } := rfl

theorem execFlat_vpmullq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.avx512 (.vpmullq dst s1 s2)) (FlatInstr.avx512 (.vpmullq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512Mul64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpmullq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpbroadcastqMem (dst : Zmm) (addr : MemAddr) (w : UInt64) (st : Avx512State)
    (hread : st.core.memory.read64? (addr.eval st.core) = .ok w) :
    execFlat (.avx512 (.vpbroadcastqMem dst addr)) (FlatInstr.avx512 (.vpbroadcastqMem dst addr)).encode.length st =
      .ok { st.setZmm dst (vec512Broadcast64Word w) with
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpbroadcastqMem dst addr)).encode.length } := by
  have hread' : read64U? st.core.memory (addr.eval st.core) = .ok w := hread
  simp [execFlat, Avx512State.execInstr, hread', Except.mapError, bind, Except.bind, pure, Except.pure]

theorem execFlat_vzeroupper (st : Avx512State) :
    execFlat (.avx512 .vzeroupper) (FlatInstr.avx512 .vzeroupper).encode.length st =
      .ok { st with
            zmms := st.zmms.zeroAllUpper128
            rip := st.rip + UInt64.ofNat (FlatInstr.avx512 .vzeroupper).encode.length } := rfl

theorem execFlat_vpmuludq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.ext (.vpmuludq dst s1 s2)) (FlatInstr.ext (.vpmuludq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512MulUDQ (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vpmuludq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpminuq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.ext (.vpminuq dst s1 s2)) (FlatInstr.ext (.vpminuq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512MinU64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vpminuq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpbroadcastqGPR (dst : Zmm) (src : GPR) (st : Avx512State) :
    execFlat (.ext (.vpbroadcastqGPR dst src)) (FlatInstr.ext (.vpbroadcastqGPR dst src)).encode.length st =
      .ok { st.setZmm dst (vec512Broadcast64Word (st.core.readReg src)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vpbroadcastqGPR dst src)).encode.length } := rfl

theorem execFlat_vpunpcklqdq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.ext (.vpunpcklqdq dst s1 s2)) (FlatInstr.ext (.vpunpcklqdq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512UnpckLo64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vpunpcklqdq dst s1 s2)).encode.length } := rfl

theorem execFlat_vpunpckhqdq (dst s1 s2 : Zmm) (st : Avx512State) :
    execFlat (.ext (.vpunpckhqdq dst s1 s2)) (FlatInstr.ext (.vpunpckhqdq dst s1 s2)).encode.length st =
      .ok { st.setZmm dst (vec512UnpckHi64 (st.readZmm s1) (st.readZmm s2)) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vpunpckhqdq dst s1 s2)).encode.length } := rfl

theorem execFlat_vshufi64x2 (dst s1 s2 : Zmm) (imm : UInt8) (st : Avx512State) :
    execFlat (.ext (.vshufi64x2 dst s1 s2 imm)) (FlatInstr.ext (.vshufi64x2 dst s1 s2 imm)).encode.length st =
      .ok { st.setZmm dst (vec512Shuf64x2 (st.readZmm s1) (st.readZmm s2) imm) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vshufi64x2 dst s1 s2 imm)).encode.length } := rfl

theorem execFlat_vinserti64x2Mem (dst s1 : Zmm) (addr : MemAddr) (imm : UInt8) (v128 : Vec128)
    (st : Avx512State) (hread : st.core.memory.read128? (addr.eval st.core) = .ok v128) :
    execFlat (.ext (.vinserti64x2Mem dst s1 addr imm))
        (FlatInstr.ext (.vinserti64x2Mem dst s1 addr imm)).encode.length st =
      .ok { st.setZmm dst (vec512Insert128 (st.readZmm s1) v128 imm) with
            rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vinserti64x2Mem dst s1 addr imm)).encode.length } := by
  simp [execFlat, execExtInstr, hread, Except.mapError, bind, Except.bind, pure, Except.pure]

/-! ## 3. Generic Two-Loop AVX-512 + Scalar-Tail Kernel Driver (`TwoLoopAvxKernel`) -/

def isLinearFlat : FlatInstr → Bool
  | .scalar o _ => LimbKernels.isLinearOp o
  | .avx512 _ => true
  | .ext _ => true

theorem isLinearFlat_rip {ins : FlatInstr} {len : Nat} {s s' : Avx512State}
    (hlin : isLinearFlat ins = true)
    (hex : execFlat ins len s = .ok s') :
    s'.rip = s.rip + UInt64.ofNat len := by
  cases ins with
  | scalar o args =>
      simp only [execFlat] at hex
      cases hb : ByteEval.execute ⟨.op o args, len⟩ ⟨s.core, s.rip, s.flags⟩ with
      | error e => rw [hb] at hex; cases hex
      | ok bs' =>
          rw [hb] at hex; cases hex
          exact LimbKernels.isLinearOp_rip hlin hb
  | avx512 i =>
      simp only [execFlat] at hex
      cases ha : Avx512State.execInstr i s with
      | error e => rw [ha] at hex; cases hex
      | ok st' => rw [ha] at hex; cases hex; rfl
  | ext i =>
      simp only [execFlat] at hex
      cases ha : execExtInstr i s with
      | error e => rw [ha] at hex; cases hex
      | ok st' => rw [ha] at hex; cases hex; rfl

theorem execFlatSeq_rip (prog : List FlatInstr) (hlin : ∀ ins ∈ prog, isLinearFlat ins = true)
    (st st' : Avx512State) (hseq : execFlatSeq prog st = .ok st') :
    st'.rip = st.rip + UInt64.ofNat (encodeFlatList prog).length := by
  induction prog generalizing st with
  | nil =>
      simp only [execFlatSeq, Except.ok.injEq] at hseq
      subst hseq; simp [encodeFlatList]
  | cons ins rest ih =>
      simp only [execFlatSeq, bind, Except.bind] at hseq
      cases hx : execFlat ins ins.encode.length st with
      | error e => rw [hx] at hseq; cases hseq
      | ok mid =>
          rw [hx] at hseq
          have h1 := isLinearFlat_rip (hlin ins List.mem_cons_self) hx
          have h2 := ih (fun x hx' => hlin x (List.mem_cons_of_mem _ hx')) mid hseq
          rw [h2, h1, UInt64.add_assoc]
          simp only [encodeFlatList, List.flatMap_cons, List.length_append]
          congr 1; apply UInt64.toNat_inj.mp
          simp [UInt64.toNat_add, UInt64.toNat_ofNat']

abbrev rel32Disp := LimbKernels.rel32Disp

private theorem rip_add_step (textBase : Word) (a b : Nat) (h : a + b < 2 ^ 64) :
    textBase + UInt64.ofNat a + UInt64.ofNat b = textBase + UInt64.ofNat (a + b) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

private theorem rip_add_rel32_lt (textBase : Word) (fromOff toOff : Nat)
    (hf : fromOff < 2 ^ 30) (ht : toOff < 2 ^ 30) :
    textBase + UInt64.ofNat fromOff + rel32Disp fromOff toOff = textBase + UInt64.ofNat toOff :=
  LimbKernels.rip_add_rel32_lt textBase fromOff toOff (by omega) (by omega)

private theorem u64_ofNat_ne_zero {n : Nat} (hpos : 0 < n) (hlt : n < 2 ^ 64) :
    UInt64.ofNat n ≠ 0 := by
  intro h; have htn := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt, show (0 : UInt64).toNat = 0 from rfl] at htn; omega

private theorem jccRel32_len (cc : Condition) (d : Word) :
    (FlatInstr.scalar (Op.jccRel32 cc) [.imm d]).encode.length = 6 := by
  cases cc <;> rfl

/-- Generic two-loop AVX-512 + scalar-tail kernel layout:
`entry ; jz .tailCheck ; .vecLoop: body8 ; jnz .vecLoop ; .tailCheck: tailCheck ;
jz .done ; .tailLoop: body1 ; jnz .tailLoop ; .done: done ; ret`. -/
structure TwoLoopAvxKernel where
  entry     : List FlatInstr
  body8     : List FlatInstr
  tailCheck : List FlatInstr
  body1     : List FlatInstr
  done      : List FlatInstr

namespace TwoLoopAvxKernel

def offVecLoop   (k : TwoLoopAvxKernel) : Nat := (encodeFlatList k.entry).length + 6
def offJnzVec    (k : TwoLoopAvxKernel) : Nat := k.offVecLoop + (encodeFlatList k.body8).length
def offTailCheck (k : TwoLoopAvxKernel) : Nat := k.offJnzVec + 6
def offTailLoop  (k : TwoLoopAvxKernel) : Nat := k.offTailCheck + (encodeFlatList k.tailCheck).length + 6
def offJnzTail   (k : TwoLoopAvxKernel) : Nat := k.offTailLoop + (encodeFlatList k.body1).length
def offDone      (k : TwoLoopAvxKernel) : Nat := k.offJnzTail + 6
def offRet       (k : TwoLoopAvxKernel) : Nat := k.offDone + (encodeFlatList k.done).length

def jzVec   (k : TwoLoopAvxKernel) : FlatInstr := .scalar (Op.jccRel32 .eq) [.imm (rel32Disp k.offVecLoop k.offTailCheck)]
def jnzVec  (k : TwoLoopAvxKernel) : FlatInstr := .scalar (Op.jccRel32 .ne) [.imm (rel32Disp k.offTailCheck k.offVecLoop)]
def jzTail  (k : TwoLoopAvxKernel) : FlatInstr := .scalar (Op.jccRel32 .eq) [.imm (rel32Disp k.offTailLoop k.offDone)]
def jnzTail (k : TwoLoopAvxKernel) : FlatInstr := .scalar (Op.jccRel32 .ne) [.imm (rel32Disp k.offDone k.offTailLoop)]
def retIns  : FlatInstr := .scalar Op.retZO []

def prog (k : TwoLoopAvxKernel) : List FlatInstr :=
  k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++
  k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns]

def bytes (k : TwoLoopAvxKernel) : ByteArray := encodeFlat k.prog

private theorem encodeFlatList_append (xs ys : List FlatInstr) :
    encodeFlatList (xs ++ ys) = encodeFlatList xs ++ encodeFlatList ys :=
  List.flatMap_append

private theorem encodeFlatList_singleton (x : FlatInstr) :
    encodeFlatList [x] = x.encode := by
  simp [encodeFlatList]

private theorem mixedRun_add1 {code : ByteArray} {textBase : Word} {n : Nat} {st st1 st2 : Avx512State}
    (h1 : mixedRun code textBase n st = .ok st1)
    (h2 : mixedStep code textBase st1 = .ok st2) :
    mixedRun code textBase (n + 1) st = .ok st2 := by
  rw [mixedRun_add, h1]; simp [bind, Except.bind, mixedRun, h2]

private theorem run_loop_aux (code : ByteArray) (textBase : Word)
    (pre suf : List UInt8) (body : List FlatInstr) (jnz : FlatInstr)
    (offLoop offJnz offAfter cnt : Nat)
    (hbytesBody : code = ⟨(pre ++ encodeFlatList body ++ (jnz.encode ++ suf)).toArray⟩)
    (hbytesJnz  : code = ⟨((pre ++ encodeFlatList body) ++ jnz.encode ++ suf).toArray⟩)
    (hvBody : ∀ x ∈ body, x.valid = true)
    (hlinBody : ∀ x ∈ body, isLinearFlat x = true)
    (hvJnz : jnz.valid = true)
    (hjnzEq : jnz = .scalar (Op.jccRel32 .ne) [.imm (rel32Disp offAfter offLoop)])
    (hpreLen : pre.length = offLoop)
    (hOffJnz : offJnz = offLoop + (encodeFlatList body).length)
    (hOffAfter : offAfter = offJnz + 6)
    (hbLoop : offLoop < 2 ^ 30) (hbAfter : offAfter < 2 ^ 30)
    (hcntLt : cnt < 2 ^ 64)
    (Inv : Nat → Avx512State → Prop)
    (hInvRip : ∀ r st r', Inv r st → Inv r { st with rip := r' })
    (hbody : ∀ r st, r + 1 ≤ cnt → Inv (r + 1) st →
      ∃ st', execFlatSeq body st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ Inv r st') :
    ∀ r st, 1 ≤ r → r ≤ cnt → st.rip = textBase + UInt64.ofNat offLoop → Inv r st →
      ∃ fuel stOut, mixedRun code textBase fuel st = .ok stOut ∧
        stOut.rip = textBase + UInt64.ofNat offAfter ∧ Inv 0 stOut := by
  have hlenJnz : jnz.encode.length = 6 := by rw [hjnzEq]; exact jccRel32_len .ne _
  have hlBody : ∀ x ∈ body, ∀ s s', execFlat x x.encode.length s = .ok s' →
      s'.rip = s.rip + UInt64.ofNat x.encode.length :=
    fun x hx _ _ hex => isLinearFlat_rip (hlinBody x hx) hex
  have hpreJnz : (pre ++ encodeFlatList body).length = offJnz := by
    rw [List.length_append, hpreLen, hOffJnz]
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ r' ih =>
      intro st _ hrle hrip hinv
      obtain ⟨st1, hseq1, hzf1, hinv1⟩ := hbody r' st hrle hinv
      have hrunB : mixedRun code textBase body.length st = .ok st1 := by
        rw [hbytesBody, mixedRun_seq _ _ body hvBody hlBody textBase st (by rw [hpreLen]; exact hrip) (by rw [hpreLen]; omega)]
        exact hseq1
      have hrip1 : st1.rip = textBase + UInt64.ofNat offJnz := by
        rw [execFlatSeq_rip body hlinBody st st1 hseq1, hrip, rip_add_step _ _ _ (by omega), ← hOffJnz]
      have hstepJnz : mixedStep code textBase st1 =
          .ok { st1 with rip := if !(UInt64.ofNat r' == 0)
            then textBase + UInt64.ofNat offLoop
            else textBase + UInt64.ofNat offAfter } := by
        rw [hbytesJnz, mixedStep_at _ _ jnz hvJnz textBase st1
            (by rw [hpreJnz]; exact hrip1) (by rw [hpreJnz]; omega), hlenJnz, hjnzEq]
        dsimp only [execFlat]
        rw [exec_jcc_ne _ _ 6 ⟨st1.core, st1.rip, st1.flags⟩ hzf1]
        have hfall : st1.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat offAfter := by
          rw [hrip1, rip_add_step _ _ _ (by omega), ← hOffAfter]
        have htake : st1.rip + UInt64.ofNat 6 + rel32Disp offAfter offLoop =
            textBase + UInt64.ofNat offLoop := by
          rw [hfall, rip_add_rel32_lt _ _ _ hbAfter hbLoop]
        rw [htake, hfall]
      have hrun1 : mixedRun code textBase (body.length + 1) st =
          .ok { st1 with rip := if !(UInt64.ofNat r' == 0)
            then textBase + UInt64.ofNat offLoop
            else textBase + UInt64.ofNat offAfter } :=
        mixedRun_add1 hrunB hstepJnz
      cases r' with
      | zero =>
          have hcond : (!(UInt64.ofNat 0 == 0)) = false := rfl
          rw [hcond] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          exact ⟨body.length + 1, _, hrun1, rfl, hInvRip _ _ _ hinv1⟩
      | succ r'' =>
          have hne := u64_ofNat_ne_zero (show 0 < r'' + 1 by omega) (by omega)
          have hcond : (!(UInt64.ofNat (r'' + 1) == 0)) = true := by
            simp only [Bool.not_eq_true', beq_eq_false_iff_ne]; exact hne
          rw [hcond] at hrun1; simp only [↓reduceIte] at hrun1
          obtain ⟨f2, stOut, hrun2, hripOut, hinvOut⟩ :=
            ih { st1 with rip := textBase + UInt64.ofNat offLoop } (by omega) (by omega) rfl (hInvRip _ _ _ hinv1)
          exact ⟨body.length + 1 + f2, stOut, by rw [mixedRun_add, hrun1]; exact hrun2, hripOut, hinvOut⟩

/-- Body execution theorem for any `TwoLoopAvxKernel` stopping at `k.offRet` (no `ret` step, no `hret`). -/
theorem run_body_spec (k : TwoLoopAvxKernel)
    (hvalid : k.prog.all FlatInstr.valid = true)
    (hlinE : k.entry.all isLinearFlat = true)
    (hlinB8 : k.body8.all isLinearFlat = true)
    (hlinTC : k.tailCheck.all isLinearFlat = true)
    (hlinB1 : k.body1.all isLinearFlat = true)
    (hlinD : k.done.all isLinearFlat = true)
    (hlenE  : (encodeFlatList k.entry).length < 2 ^ 26)
    (hlenB8 : (encodeFlatList k.body8).length < 2 ^ 26)
    (hlenTC : (encodeFlatList k.tailCheck).length < 2 ^ 26)
    (hlenB1 : (encodeFlatList k.body1).length < 2 ^ 26)
    (hlenD  : (encodeFlatList k.done).length < 2 ^ 26)
    (textBase : Word) (st0 : Avx512State) (vecCnt tailCnt : Nat)
    (hrip0 : st0.rip = textBase) (hvLt : vecCnt < 2 ^ 64) (htLt : tailCnt < 2 ^ 64)
    (InvVec : Nat → Core → ZmmRegisters → Prop)
    (Mid : Core → Prop)
    (InvTail : Nat → Core → Prop)
    (Post : Core → Prop)
    (hentry : ∃ stE, execFlatSeq k.entry st0 = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat vecCnt == 0) ∧ InvVec vecCnt stE.core stE.zmms)
    (hvecBody : ∀ r st, r + 1 ≤ vecCnt → InvVec (r + 1) st.core st.zmms →
      ∃ st', execFlatSeq k.body8 st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ InvVec r st'.core st'.zmms)
    (hvecMid : ∀ c z, InvVec 0 c z → Mid c)
    (htailChk : ∀ st, Mid st.core →
      ∃ stT, execFlatSeq k.tailCheck st = .ok stT ∧
        stT.flags.zero = some (UInt64.ofNat tailCnt == 0) ∧ InvTail tailCnt stT.core)
    (htailBody : ∀ r st, r + 1 ≤ tailCnt → InvTail (r + 1) st.core →
      ∃ st', execFlatSeq k.body1 st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ InvTail r st'.core)
    (hdone : ∀ stD, InvTail 0 stD.core →
      ∃ stR, execFlatSeq k.done stD = .ok stR ∧ Post stR.core) :
    ∃ (fuel : Nat) (stR : Avx512State),
      mixedRun k.bytes textBase fuel st0 = .ok stR ∧
      stR.rip = textBase + UInt64.ofNat k.offRet ∧
      Post stR.core := by
  have hvalMem : ∀ ins ∈ k.prog, ins.valid = true := List.all_eq_true.mp hvalid
  have hlenJzV  : k.jzVec.encode.length   = 6 := jccRel32_len .eq _
  have hlenJnzV : k.jnzVec.encode.length  = 6 := jccRel32_len .ne _
  have hlenJzT  : k.jzTail.encode.length  = 6 := jccRel32_len .eq _
  have hlenJnzT : k.jnzTail.encode.length = 6 := jccRel32_len .ne _
  have hbVL : k.offVecLoop   < 2 ^ 30 := by unfold offVecLoop; omega
  have hbTC : k.offTailCheck < 2 ^ 30 := by unfold offTailCheck offJnzVec offVecLoop; omega
  have hbTL : k.offTailLoop  < 2 ^ 30 := by unfold offTailLoop offTailCheck offJnzVec offVecLoop; omega
  have hbD  : k.offDone      < 2 ^ 30 := by unfold offDone offJnzTail offTailLoop offTailCheck offJnzVec offVecLoop; omega
  have hbR  : k.offRet       < 2 ^ 30 := by unfold offRet offDone offJnzTail offTailLoop offTailCheck offJnzVec offVecLoop; omega
  have hpreVL : (encodeFlatList (k.entry ++ [k.jzVec])).length = k.offVecLoop := by
    rw [encodeFlatList_append, encodeFlatList_singleton, List.length_append, hlenJzV]; rfl
  have hpreTC : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec])).length = k.offTailCheck := by
    rw [encodeFlatList_append, encodeFlatList_singleton, encodeFlatList_append,
        List.length_append, List.length_append, hpreVL, hlenJnzV]; rfl
  have hpreJzT : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck)).length =
      k.offTailCheck + (encodeFlatList k.tailCheck).length := by
    rw [encodeFlatList_append, List.length_append, hpreTC]
  have hpreTL : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail])).length =
      k.offTailLoop := by
    rw [encodeFlatList_append, encodeFlatList_singleton, List.length_append, hpreJzT, hlenJzT]; rfl
  have hpreD : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail])).length =
      k.offDone := by
    rw [encodeFlatList_append, encodeFlatList_singleton, encodeFlatList_append,
        List.length_append, List.length_append, hpreTL, hlenJnzT]; rfl
  have hpreR : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done)).length =
      k.offRet := by
    rw [encodeFlatList_append, List.length_append, hpreD]; rfl
  -- Phase 1: entry + jzVec
  obtain ⟨stE, hseqE, hzfE, hinvE⟩ := hentry
  have hripE : stE.rip = textBase + UInt64.ofNat (encodeFlatList k.entry).length := by
    rw [execFlatSeq_rip k.entry (fun x hx => List.all_eq_true.mp hlinE x hx) st0 stE hseqE, hrip0]
  have hbytesE : k.bytes =
      ⟨([] ++ encodeFlatList k.entry ++
        encodeFlatList ([k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++
          k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns])).toArray⟩ := by
    unfold bytes encodeFlat prog; simp only [encodeFlatList_append, List.nil_append, List.append_assoc]
  have hrunE : mixedRun k.bytes textBase k.entry.length st0 = .ok stE := by
    rw [hbytesE]
    rw [mixedRun_seq [] _ k.entry
      (fun x hx => hvalMem x (by simp only [prog, List.mem_append, hx, true_or]))
      (fun x hx _ _ hex => isLinearFlat_rip (List.all_eq_true.mp hlinE x hx) hex)
      textBase st0 (by simp [hrip0]) (by simp; omega)]
    exact hseqE
  have hbytesJzV : k.bytes =
      ⟨(encodeFlatList k.entry ++ k.jzVec.encode ++
        encodeFlatList (k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++
          k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns])).toArray⟩ := by
    unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc]
  have hvJzV : k.jzVec.valid = true :=
    hvalMem k.jzVec (by simp only [prog, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJzV : mixedStep k.bytes textBase stE =
      .ok { stE with rip := if UInt64.ofNat vecCnt == 0
        then textBase + UInt64.ofNat k.offTailCheck
        else textBase + UInt64.ofNat k.offVecLoop } := by
    rw [hbytesJzV, mixedStep_at _ _ k.jzVec hvJzV textBase stE hripE (by omega), hlenJzV]
    dsimp only [jzVec, execFlat]
    rw [exec_jcc_eq _ _ 6 ⟨stE.core, stE.rip, stE.flags⟩ hzfE]
    have hfall : stE.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat k.offVecLoop := by
      rw [hripE, rip_add_step _ _ _ (by omega)]; unfold offVecLoop; rfl
    have htake : stE.rip + UInt64.ofNat 6 + rel32Disp k.offVecLoop k.offTailCheck =
        textBase + UInt64.ofNat k.offTailCheck := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbVL hbTC]
    rw [htake, hfall]
  -- Phase 2: vector loop via run_loop_aux
  have hvecLoop := run_loop_aux k.bytes textBase
    (encodeFlatList (k.entry ++ [k.jzVec]))
    (encodeFlatList (k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns]))
    k.body8 k.jnzVec k.offVecLoop k.offJnzVec k.offTailCheck vecCnt
    (by unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc])
    (by unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc])
    (fun x hx => hvalMem x (by simp only [prog, List.mem_append, hx, true_or, or_true]))
    (fun x hx => List.all_eq_true.mp hlinB8 x hx)
    (hvalMem k.jnzVec (by simp only [prog, List.mem_append, List.mem_singleton, true_or, or_true]))
    rfl hpreVL rfl rfl hbVL hbTC hvLt
    (fun r st => InvVec r st.core st.zmms) (fun _ _ _ h => h) hvecBody
  have hreachM : ∃ (fuelM : Nat) (stM : Avx512State),
      mixedRun k.bytes textBase fuelM st0 = .ok stM ∧
      stM.rip = textBase + UInt64.ofNat k.offTailCheck ∧ Mid stM.core := by
    cases vecCnt with
    | zero =>
        have hrun : mixedRun k.bytes textBase (k.entry.length + 1) st0 =
            .ok { stE with rip := textBase + UInt64.ofNat k.offTailCheck } :=
          mixedRun_add1 hrunE (by rw [hstepJzV, show (UInt64.ofNat 0 == 0) = true from rfl]; rfl)
        exact ⟨k.entry.length + 1, _, hrun, rfl, hvecMid _ _ hinvE⟩
    | succ v0 =>
        have hbeq : (UInt64.ofNat (v0 + 1) == 0) = false :=
          beq_false_of_ne (u64_ofNat_ne_zero (show 0 < v0 + 1 by omega) hvLt)
        have hrun1 : mixedRun k.bytes textBase (k.entry.length + 1) st0 =
            .ok { stE with rip := textBase + UInt64.ofNat k.offVecLoop } :=
          mixedRun_add1 hrunE (by rw [hstepJzV, hbeq]; rfl)
        obtain ⟨fL, stM, hrunL, hripM, hinvM⟩ :=
          hvecLoop (v0 + 1) { stE with rip := textBase + UInt64.ofNat k.offVecLoop } (by omega) (by omega) rfl hinvE
        exact ⟨k.entry.length + 1 + fL, stM, by rw [mixedRun_add, hrun1]; exact hrunL, hripM, hvecMid _ _ hinvM⟩
  obtain ⟨fuelM, stM, hrunM, hripM, hmidM⟩ := hreachM
  -- Phase 3: tailCheck + jzTail
  obtain ⟨stT, hseqTC, hzfT, hinvT⟩ := htailChk stM hmidM
  have hbytesTC : k.bytes =
      ⟨(encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec]) ++ encodeFlatList k.tailCheck ++
        encodeFlatList ([k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns])).toArray⟩ := by
    unfold bytes encodeFlat prog; simp only [encodeFlatList_append, List.append_assoc]
  have hrunTC : mixedRun k.bytes textBase k.tailCheck.length stM = .ok stT := by
    rw [hbytesTC]
    rw [mixedRun_seq _ _ k.tailCheck
      (fun x hx => hvalMem x (by simp only [prog, List.mem_append, hx, true_or, or_true]))
      (fun x hx _ _ hex => isLinearFlat_rip (List.all_eq_true.mp hlinTC x hx) hex)
      textBase stM (by rw [hpreTC]; exact hripM) (by rw [hpreTC]; omega)]
    exact hseqTC
  have hripT : stT.rip = textBase + UInt64.ofNat (k.offTailCheck + (encodeFlatList k.tailCheck).length) := by
    rw [execFlatSeq_rip k.tailCheck (fun x hx => List.all_eq_true.mp hlinTC x hx) stM stT hseqTC,
        hripM, rip_add_step _ _ _ (by omega)]
  have hbytesJzT : k.bytes =
      ⟨(encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck) ++ k.jzTail.encode ++
        encodeFlatList (k.body1 ++ [k.jnzTail] ++ k.done ++ [retIns])).toArray⟩ := by
    unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc]
  have hvJzT : k.jzTail.valid = true :=
    hvalMem k.jzTail (by simp only [prog, List.mem_append, List.mem_singleton, true_or, or_true])
  have hstepJzT : mixedStep k.bytes textBase stT =
      .ok { stT with rip := if UInt64.ofNat tailCnt == 0
        then textBase + UInt64.ofNat k.offDone
        else textBase + UInt64.ofNat k.offTailLoop } := by
    rw [hbytesJzT, mixedStep_at _ _ k.jzTail hvJzT textBase stT (by rw [hpreJzT]; exact hripT) (by rw [hpreJzT]; omega), hlenJzT]
    dsimp only [jzTail, execFlat]
    rw [exec_jcc_eq _ _ 6 ⟨stT.core, stT.rip, stT.flags⟩ hzfT]
    have hfall : stT.rip + UInt64.ofNat 6 = textBase + UInt64.ofNat k.offTailLoop := by
      rw [hripT, rip_add_step _ _ _ (by omega)]; unfold offTailLoop; rfl
    have htake : stT.rip + UInt64.ofNat 6 + rel32Disp k.offTailLoop k.offDone =
        textBase + UInt64.ofNat k.offDone := by
      rw [hfall, rip_add_rel32_lt _ _ _ hbTL hbD]
    rw [htake, hfall]
  -- Phase 4: tail loop via run_loop_aux
  have htailLoop := run_loop_aux k.bytes textBase
    (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail]))
    (encodeFlatList (k.done ++ [retIns]))
    k.body1 k.jnzTail k.offTailLoop k.offJnzTail k.offDone tailCnt
    (by unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc])
    (by unfold bytes encodeFlat prog; simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_assoc])
    (fun x hx => hvalMem x (by simp only [prog, List.mem_append, hx, true_or, or_true]))
    (fun x hx => List.all_eq_true.mp hlinB1 x hx)
    (hvalMem k.jnzTail (by simp only [prog, List.mem_append, List.mem_singleton, true_or, or_true]))
    rfl hpreTL rfl rfl hbTL hbD htLt
    (fun r st => InvTail r st.core) (fun _ _ _ h => h) htailBody
  have hreachD : ∃ (fuelD : Nat) (stD : Avx512State),
      mixedRun k.bytes textBase fuelD stM = .ok stD ∧
      stD.rip = textBase + UInt64.ofNat k.offDone ∧ InvTail 0 stD.core := by
    cases tailCnt with
    | zero =>
        have hrun : mixedRun k.bytes textBase (k.tailCheck.length + 1) stM =
            .ok { stT with rip := textBase + UInt64.ofNat k.offDone } :=
          mixedRun_add1 hrunTC (by rw [hstepJzT, show (UInt64.ofNat 0 == 0) = true from rfl]; rfl)
        exact ⟨k.tailCheck.length + 1, _, hrun, rfl, hinvT⟩
    | succ t0 =>
        have hbeq : (UInt64.ofNat (t0 + 1) == 0) = false :=
          beq_false_of_ne (u64_ofNat_ne_zero (show 0 < t0 + 1 by omega) htLt)
        have hrun1 : mixedRun k.bytes textBase (k.tailCheck.length + 1) stM =
            .ok { stT with rip := textBase + UInt64.ofNat k.offTailLoop } :=
          mixedRun_add1 hrunTC (by rw [hstepJzT, hbeq]; rfl)
        obtain ⟨fL, stD, hrunL, hripD, hinvD⟩ :=
          htailLoop (t0 + 1) { stT with rip := textBase + UInt64.ofNat k.offTailLoop } (by omega) (by omega) rfl hinvT
        exact ⟨k.tailCheck.length + 1 + fL, stD, by rw [mixedRun_add, hrun1]; exact hrunL, hripD, hinvD⟩
  obtain ⟨fuelD, stD, hrunD, hripD, hinvD⟩ := hreachD
  -- Phase 5: done (stops at offRet)
  obtain ⟨stR, hseqD, hpost⟩ := hdone stD hinvD
  have hbytesD : k.bytes =
      ⟨(encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail]) ++
        encodeFlatList k.done ++ encodeFlatList [retIns]).toArray⟩ := by
    unfold bytes encodeFlat prog; simp only [encodeFlatList_append, List.append_assoc]
  have hrunDone : mixedRun k.bytes textBase k.done.length stD = .ok stR := by
    rw [hbytesD]
    rw [mixedRun_seq _ _ k.done
      (fun x hx => hvalMem x (by simp only [prog, List.mem_append, hx, true_or, or_true]))
      (fun x hx _ _ hex => isLinearFlat_rip (List.all_eq_true.mp hlinD x hx) hex)
      textBase stD (by rw [hpreD]; exact hripD) (by rw [hpreD]; omega)]
    exact hseqD
  have hripR : stR.rip = textBase + UInt64.ofNat k.offRet := by
    rw [execFlatSeq_rip k.done (fun x hx => List.all_eq_true.mp hlinD x hx) stD stR hseqD,
        hripD, rip_add_step _ _ _ (by omega)]; unfold offRet; rfl
  have hrunPre : mixedRun k.bytes textBase (fuelM + fuelD + k.done.length) st0 = .ok stR := by
    rw [mixedRun_add, mixedRun_add, hrunM]; simp [Except.bind, hrunD, hrunDone]
  exact ⟨fuelM + fuelD + k.done.length, stR, hrunPre, hripR, hpost⟩

/-- Append the final `ret` step to any `TwoLoopAvxKernel` body execution. -/
theorem finish_ret (k : TwoLoopAvxKernel)
    (hvalid : k.prog.all FlatInstr.valid = true)
    (hlenE  : (encodeFlatList k.entry).length < 2 ^ 26)
    (hlenB8 : (encodeFlatList k.body8).length < 2 ^ 26)
    (hlenTC : (encodeFlatList k.tailCheck).length < 2 ^ 26)
    (hlenB1 : (encodeFlatList k.body1).length < 2 ^ 26)
    (hlenD  : (encodeFlatList k.done).length < 2 ^ 26)
    {textBase retAddr : Word} {fuel : Nat} {st0 stR : Avx512State}
    (hrun : mixedRun k.bytes textBase fuel st0 = .ok stR)
    (hripR : stR.rip = textBase + UInt64.ofNat k.offRet)
    (hretR : stR.core.memory.read64? (stR.core.readReg .rsp) = .ok retAddr) :
    ∃ stF : Avx512State,
      mixedRun k.bytes textBase (fuel + 1) st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = stR.core.setReg .rsp (stR.core.readReg .rsp + 8) := by
  have hvalMem : ∀ ins ∈ k.prog, ins.valid = true := List.all_eq_true.mp hvalid
  have hlenJzV  : k.jzVec.encode.length   = 6 := jccRel32_len .eq _
  have hlenJnzV : k.jnzVec.encode.length  = 6 := jccRel32_len .ne _
  have hlenJzT  : k.jzTail.encode.length  = 6 := jccRel32_len .eq _
  have hlenJnzT : k.jnzTail.encode.length = 6 := jccRel32_len .ne _
  have hbR  : k.offRet < 2 ^ 30 := by unfold offRet offDone offJnzTail offTailLoop offTailCheck offJnzVec offVecLoop; omega
  have hpreR : (encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done)).length =
      k.offRet := by
    simp only [encodeFlatList_append, encodeFlatList_singleton, List.length_append,
      hlenJzV, hlenJnzV, hlenJzT, hlenJnzT]
    unfold offRet offDone offJnzTail offTailLoop offTailCheck offJnzVec offVecLoop; omega
  have hbytesRet : k.bytes =
      ⟨(encodeFlatList (k.entry ++ [k.jzVec] ++ k.body8 ++ [k.jnzVec] ++ k.tailCheck ++ [k.jzTail] ++ k.body1 ++ [k.jnzTail] ++ k.done) ++
        retIns.encode ++ []).toArray⟩ := by
    unfold bytes encodeFlat prog
    simp only [encodeFlatList_append, encodeFlatList_singleton, List.append_nil, List.append_assoc]
  have hvRet : retIns.valid = true :=
    hvalMem retIns (by simp only [prog, List.mem_append, List.mem_singleton, or_true])
  have hstepRet : mixedStep k.bytes textBase stR =
      .ok { stR with core := stR.core.setReg .rsp (stR.core.readReg .rsp + 8), rip := retAddr } := by
    rw [hbytesRet, mixedStep_at _ [] retIns hvRet textBase stR (by rw [hpreR]; exact hripR) (by rw [hpreR]; omega)]
    dsimp only [retIns, execFlat]
    rw [exec_ret retAddr _ ⟨stR.core, stR.rip, stR.flags⟩ hretR]
  exact ⟨_, mixedRun_add1 hrun hstepRet, rfl, rfl⟩

/-- Master execution theorem for any `TwoLoopAvxKernel` over `mixedRun`. -/
theorem run_spec (k : TwoLoopAvxKernel)
    (hvalid : k.prog.all FlatInstr.valid = true)
    (hlinE : k.entry.all isLinearFlat = true)
    (hlinB8 : k.body8.all isLinearFlat = true)
    (hlinTC : k.tailCheck.all isLinearFlat = true)
    (hlinB1 : k.body1.all isLinearFlat = true)
    (hlinD : k.done.all isLinearFlat = true)
    (hlenE  : (encodeFlatList k.entry).length < 2 ^ 26)
    (hlenB8 : (encodeFlatList k.body8).length < 2 ^ 26)
    (hlenTC : (encodeFlatList k.tailCheck).length < 2 ^ 26)
    (hlenB1 : (encodeFlatList k.body1).length < 2 ^ 26)
    (hlenD  : (encodeFlatList k.done).length < 2 ^ 26)
    (textBase retAddr : Word) (st0 : Avx512State) (vecCnt tailCnt : Nat)
    (hrip0 : st0.rip = textBase) (hvLt : vecCnt < 2 ^ 64) (htLt : tailCnt < 2 ^ 64)
    (InvVec : Nat → Core → ZmmRegisters → Prop)
    (Mid : Core → Prop)
    (InvTail : Nat → Core → Prop)
    (Post : Core → Prop)
    (hentry : ∃ stE, execFlatSeq k.entry st0 = .ok stE ∧
      stE.flags.zero = some (UInt64.ofNat vecCnt == 0) ∧ InvVec vecCnt stE.core stE.zmms)
    (hvecBody : ∀ r st, r + 1 ≤ vecCnt → InvVec (r + 1) st.core st.zmms →
      ∃ st', execFlatSeq k.body8 st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ InvVec r st'.core st'.zmms)
    (hvecMid : ∀ c z, InvVec 0 c z → Mid c)
    (htailChk : ∀ st, Mid st.core →
      ∃ stT, execFlatSeq k.tailCheck st = .ok stT ∧
        stT.flags.zero = some (UInt64.ofNat tailCnt == 0) ∧ InvTail tailCnt stT.core)
    (htailBody : ∀ r st, r + 1 ≤ tailCnt → InvTail (r + 1) st.core →
      ∃ st', execFlatSeq k.body1 st = .ok st' ∧
        st'.flags.zero = some (UInt64.ofNat r == 0) ∧ InvTail r st'.core)
    (hdone : ∀ stD, InvTail 0 stD.core →
      ∃ stR, execFlatSeq k.done stD = .ok stR ∧
        stR.core.memory.read64? (stR.core.readReg .rsp) = .ok retAddr ∧ Post stR.core) :
    ∃ (fuel : Nat) (stF : Avx512State) (coreR : Core),
      mixedRun k.bytes textBase fuel st0 = .ok stF ∧
      stF.rip = retAddr ∧
      stF.core = coreR.setReg .rsp (coreR.readReg .rsp + 8) ∧
      Post coreR := by
  obtain ⟨fuelB, stR, hrunB, hripR, hretR, hpost⟩ :=
    k.run_body_spec hvalid hlinE hlinB8 hlinTC hlinB1 hlinD hlenE hlenB8 hlenTC hlenB1 hlenD
      textBase st0 vecCnt tailCnt hrip0 hvLt htLt InvVec Mid InvTail
      (fun c => c.memory.read64? (c.readReg .rsp) = .ok retAddr ∧ Post c)
      hentry hvecBody hvecMid htailChk htailBody
      (fun stD hinv => let ⟨stR, hs, hr, hp⟩ := hdone stD hinv; ⟨stR, hs, hr, hp⟩)
  obtain ⟨stF, hrunF, hripF, hcoreF⟩ :=
    k.finish_ret hvalid hlenE hlenB8 hlenTC hlenB1 hlenD hrunB hripR hretR
  exact ⟨fuelB + 1, stF, stR.core, hrunF, hripF, hcoreF, hpost⟩

end TwoLoopAvxKernel

/-! ## 4. Verified 8-Wide 62-Bit Harvey / Shoup / Montgomery AVX-512 Macro Blocks -/

/-- 3-instruction branchless `add2Q` across 8 lanes (`vpaddq; vpsubq; vpminuq`). -/
def add2Q_zmm (dst a b zQ2 t0 t1 : Zmm) : List FlatInstr := [
  .avx512 (.vpaddq t0 a b),
  .avx512 (.vpsubq t1 t0 zQ2),
  .ext (.vpminuq dst t0 t1)
]

theorem exec_add2Q_zmm_uncond (dst a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (ht0q : t0 ≠ zQ2) (ht01 : t0 ≠ t1)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2) :
    ∃ st', execFlatSeq (add2Q_zmm dst a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        add2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) := by
  let va := st.readZmm a; let vb := st.readZmm b; let vq2 := st.readZmm zQ2
  let s := vec512Add64 va vb
  let d := vec512Sub64 s vq2
  let r := vec512MinU64 s d
  let st1 : Avx512State := { st.setZmm t0 s with rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq t0 a b)).encode.length }
  let st2 : Avx512State := { st1.setZmm t1 d with rip := st1.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq t1 t0 zQ2)).encode.length }
  let st3 : Avx512State := { st2.setZmm dst r with rip := st2.rip + UInt64.ofNat (FlatInstr.ext (.vpminuq dst t0 t1)).encode.length }
  have hseq : execFlatSeq (add2Q_zmm dst a b zQ2 t0 t1) st = .ok st3 := by
    unfold add2Q_zmm
    refine execFlatSeq_step (execFlat_vpaddq t0 a b st) ?_
    refine execFlatSeq_step (by
      have hr := execFlat_vpsubq t1 t0 zQ2 st1
      rw [show st1.readZmm t0 = s from readZmm_setZmm_eq st t0 s,
          show st1.readZmm zQ2 = vq2 from readZmm_setZmm_ne st ht0q.symm s] at hr
      exact hr) ?_
    refine execFlatSeq_step (by
      have hr := execFlat_vpminuq dst t0 t1 st2
      rw [show st2.readZmm t0 = s from (readZmm_setZmm_ne st1 ht01 d).trans (readZmm_setZmm_eq st t0 s),
          show st2.readZmm t1 = d from readZmm_setZmm_eq st1 t1 d] at hr
      exact hr) (execFlatSeq_nil _)
  refine ⟨st3, hseq, by simp [st3, st2, st1], by simp [st3, st2, st1], by simp [st3, st2, st1], ?_, ?_⟩
  · intro k
    have hlane : lane64_512 (st3.readZmm dst) k = lane64_512 r k := by
      rw [show st3.readZmm dst = r from readZmm_setZmm_eq st2 dst r]
    rw [hlane, lane64_vpminuq, lane64_vpsubq, lane64_vpaddq, hq2 k]
    exact add2Q_eq_min_uncond q2 (lane64_512 va k) (lane64_512 vb k) hq2Pos
  · intro z hz1 hz2 hz3
    change (((st.setZmm t0 s).setZmm t1 d).setZmm dst r).readZmm z = st.readZmm z
    rw [readZmm_setZmm_ne _ hz1, readZmm_setZmm_ne _ hz3, readZmm_setZmm_ne _ hz2]

theorem exec_add2Q_zmm (dst a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (ht0q : t0 ≠ zQ2) (ht01 : t0 ≠ t1)
    (_hq4 : 2 * q2.toNat < 2 ^ 64)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2)
    (ha  : ∀ k : Fin 8, (lane64_512 (st.readZmm a) k).toNat < q2.toNat)
    (_hb : ∀ k : Fin 8, (lane64_512 (st.readZmm b) k).toNat < q2.toNat) :
    ∃ st', execFlatSeq (add2Q_zmm dst a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        add2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) :=
  exec_add2Q_zmm_uncond dst a b zQ2 t0 t1 q2 ht0q ht01 (by have := ha 0; omega) st hq2

/-- 3-instruction branchless `sub2Q` across 8 lanes (`vpsubq; vpaddq; vpminuq`). -/
def sub2Q_zmm (dst a b zQ2 t0 t1 : Zmm) : List FlatInstr := [
  .avx512 (.vpsubq t0 a b),
  .avx512 (.vpaddq t1 t0 zQ2),
  .ext (.vpminuq dst t0 t1)
]

theorem exec_sub2Q_zmm_uncond (dst a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (ht0q : t0 ≠ zQ2) (ht01 : t0 ≠ t1)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2) :
    ∃ st', execFlatSeq (sub2Q_zmm dst a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        sub2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) := by
  let va := st.readZmm a; let vb := st.readZmm b; let vq2 := st.readZmm zQ2
  let t := vec512Sub64 va vb
  let t2 := vec512Add64 t vq2
  let r := vec512MinU64 t t2
  let st1 : Avx512State := { st.setZmm t0 t with rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpsubq t0 a b)).encode.length }
  let st2 : Avx512State := { st1.setZmm t1 t2 with rip := st1.rip + UInt64.ofNat (FlatInstr.avx512 (.vpaddq t1 t0 zQ2)).encode.length }
  let st3 : Avx512State := { st2.setZmm dst r with rip := st2.rip + UInt64.ofNat (FlatInstr.ext (.vpminuq dst t0 t1)).encode.length }
  have hseq : execFlatSeq (sub2Q_zmm dst a b zQ2 t0 t1) st = .ok st3 := by
    unfold sub2Q_zmm
    refine execFlatSeq_step (execFlat_vpsubq t0 a b st) ?_
    refine execFlatSeq_step (by
      have hr := execFlat_vpaddq t1 t0 zQ2 st1
      rw [show st1.readZmm t0 = t from readZmm_setZmm_eq st t0 t,
          show st1.readZmm zQ2 = vq2 from readZmm_setZmm_ne st ht0q.symm t] at hr
      exact hr) ?_
    refine execFlatSeq_step (by
      have hr := execFlat_vpminuq dst t0 t1 st2
      rw [show st2.readZmm t0 = t from (readZmm_setZmm_ne st1 ht01 t2).trans (readZmm_setZmm_eq st t0 t),
          show st2.readZmm t1 = t2 from readZmm_setZmm_eq st1 t1 t2] at hr
      exact hr) (execFlatSeq_nil _)
  refine ⟨st3, hseq, by simp [st3, st2, st1], by simp [st3, st2, st1], by simp [st3, st2, st1], ?_, ?_⟩
  · intro k
    have hlane : lane64_512 (st3.readZmm dst) k = lane64_512 r k := by
      rw [show st3.readZmm dst = r from readZmm_setZmm_eq st2 dst r]
    rw [hlane, lane64_vpminuq, lane64_vpaddq, lane64_vpsubq, hq2 k]
    exact sub2Q_eq_min_uncond q2 (lane64_512 va k) (lane64_512 vb k)
  · intro z hz1 hz2 hz3
    change (((st.setZmm t0 t).setZmm t1 t2).setZmm dst r).readZmm z = st.readZmm z
    rw [readZmm_setZmm_ne _ hz1, readZmm_setZmm_ne _ hz3, readZmm_setZmm_ne _ hz2]

theorem exec_sub2Q_zmm (dst a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (ht0q : t0 ≠ zQ2) (ht01 : t0 ≠ t1)
    (_hq4 : 2 * q2.toNat < 2 ^ 64)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2)
    (_ha : ∀ k : Fin 8, (lane64_512 (st.readZmm a) k).toNat < q2.toNat)
    (_hb : ∀ k : Fin 8, (lane64_512 (st.readZmm b) k).toNat < q2.toNat) :
    ∃ st', execFlatSeq (sub2Q_zmm dst a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        sub2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) :=
  exec_sub2Q_zmm_uncond dst a b zQ2 t0 t1 q2 ht0q ht01 st hq2

/-- 6-instruction branchless 8-wide radix-2 butterfly `(add2Q q2 a b, sub2Q q2 a b)`. -/
def butterfly2_zmm (dstAdd dstSub a b zQ2 t0 t1 : Zmm) : List FlatInstr :=
  add2Q_zmm dstAdd a b zQ2 t0 t1 ++ sub2Q_zmm dstSub a b zQ2 t0 t1

theorem exec_butterfly2_zmm_uncond (dstAdd dstSub a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (hdA_a : a ≠ dstAdd) (hdA_b : b ≠ dstAdd) (hdA_q : zQ2 ≠ dstAdd) (hdAS : dstAdd ≠ dstSub)
    (ht0a : a ≠ t0) (ht0b : b ≠ t0) (ht0q : zQ2 ≠ t0) (ht0dA : dstAdd ≠ t0)
    (ht1a : a ≠ t1) (ht1b : b ≠ t1) (ht1q : zQ2 ≠ t1) (ht1dA : dstAdd ≠ t1)
    (ht01 : t0 ≠ t1)
    (hq2Pos : 0 < q2.toNat)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2) :
    ∃ st', execFlatSeq (butterfly2_zmm dstAdd dstSub a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dstAdd) k =
        add2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dstSub) k =
        sub2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dstAdd → z ≠ dstSub → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) := by
  obtain ⟨st1, hs1, hreg1, hmem1, hfl1, hadd1, hpres1⟩ :=
    exec_add2Q_zmm_uncond dstAdd a b zQ2 t0 t1 q2 ht0q.symm ht01 hq2Pos st hq2
  obtain ⟨st2, hs2, hreg2, hmem2, hfl2, hsub2, hpres2⟩ :=
    exec_sub2Q_zmm_uncond dstSub a b zQ2 t0 t1 q2 ht0q.symm ht01 st1
      (fun k => by rw [hpres1 zQ2 hdA_q ht0q ht1q]; exact hq2 k)
  refine ⟨st2, execFlatSeq_append _ _ hs1 hs2, hreg2.trans hreg1, hmem2.trans hmem1, hfl2.trans hfl1,
    ?_, ?_, ?_⟩
  · intro k; rw [hpres2 dstAdd hdAS ht0dA ht1dA]; exact hadd1 k
  · intro k; rw [hsub2 k, hpres1 a hdA_a ht0a ht1a, hpres1 b hdA_b ht0b ht1b]
  · intro z hz1 hz2 hz3 hz4; rw [hpres2 z hz2 hz3 hz4, hpres1 z hz1 hz3 hz4]

theorem exec_butterfly2_zmm (dstAdd dstSub a b zQ2 t0 t1 : Zmm) (q2 : Word)
    (hdA_a : a ≠ dstAdd) (hdA_b : b ≠ dstAdd) (hdA_q : zQ2 ≠ dstAdd) (hdAS : dstAdd ≠ dstSub)
    (ht0a : a ≠ t0) (ht0b : b ≠ t0) (ht0q : zQ2 ≠ t0) (ht0dA : dstAdd ≠ t0)
    (ht1a : a ≠ t1) (ht1b : b ≠ t1) (ht1q : zQ2 ≠ t1) (ht1dA : dstAdd ≠ t1)
    (ht01 : t0 ≠ t1)
    (_hq4 : 2 * q2.toNat < 2 ^ 64)
    (st : Avx512State)
    (hq2 : ∀ k : Fin 8, lane64_512 (st.readZmm zQ2) k = q2)
    (ha  : ∀ k : Fin 8, (lane64_512 (st.readZmm a) k).toNat < q2.toNat)
    (_hb : ∀ k : Fin 8, (lane64_512 (st.readZmm b) k).toNat < q2.toNat) :
    ∃ st', execFlatSeq (butterfly2_zmm dstAdd dstSub a b zQ2 t0 t1) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dstAdd) k =
        add2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dstSub) k =
        sub2Q q2 (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dstAdd → z ≠ dstSub → z ≠ t0 → z ≠ t1 → st'.readZmm z = st.readZmm z) :=
  exec_butterfly2_zmm_uncond dstAdd dstSub a b zQ2 t0 t1 q2 hdA_a hdA_b hdA_q hdAS
    ht0a ht0b ht0q ht0dA ht1a ht1b ht1q ht1dA ht01 (by have := ha 0; omega) st hq2

/-- 14-instruction exact 8-wide 64×64 → high-64 product (`4 × vpmuludq`, zero branches,
unconditionally bit-exact for ALL `UInt64`, works even when `a = b` or `dst ∈ {a, b}`). -/
def mulWideHiUDQ_zmm (dst a b zMask t0 t1 t2 t3 t4 : Zmm) : List FlatInstr := [
  .avx512 (.vpsrlqImm t0 a 32),
  .avx512 (.vpsrlqImm t1 b 32),
  .ext (.vpmuludq t2 a b),
  .ext (.vpmuludq t3 a t1),
  .ext (.vpmuludq t4 t0 b),
  .ext (.vpmuludq t0 t0 t1),
  .avx512 (.vpsrlqImm t2 t2 32),
  .avx512 (.vpaddq t3 t3 t2),
  .avx512 (.vpandq t1 t3 zMask),
  .avx512 (.vpaddq t4 t4 t1),
  .avx512 (.vpsrlqImm t3 t3 32),
  .avx512 (.vpaddq dst t0 t3),
  .avx512 (.vpsrlqImm t4 t4 32),
  .avx512 (.vpaddq dst dst t4)
]

private theorem execFlatSeq_stepZ {ins : FlatInstr} {rest : List FlatInstr}
    {st stF : Avx512State} {r : Zmm} {v : Vec512}
    (h1 : execFlat ins ins.encode.length st =
          .ok { st.setZmm r v with rip := st.rip + UInt64.ofNat ins.encode.length })
    (hrest : ∀ rip', ∃ ripF, execFlatSeq rest { st.setZmm r v with rip := rip' } = .ok { stF with rip := ripF }) :
    ∃ ripF, execFlatSeq (ins :: rest) st = .ok { stF with rip := ripF } := by
  obtain ⟨ripF, h2⟩ := hrest _
  exact ⟨ripF, execFlatSeq_step h1 h2⟩

private theorem execFlatSeq_nilZ (st : Avx512State) (r : Word) :
    ∃ ripF, execFlatSeq [] { st with rip := r } = .ok { st with rip := ripF } :=
  ⟨r, execFlatSeq_nil _⟩

private theorem setZmm_withRip (st : Avx512State) (r : Zmm) (v : Vec512) (rip1 rip2 : Word) :
    { ({ st with rip := rip1 }).setZmm r v with rip := rip2 } = { st.setZmm r v with rip := rip2 } := by
  unfold Avx512State.setZmm; cases r.toXmm? <;> rfl

theorem exec_mulWideHiUDQ_zmm (dst a b zMask t0 t1 t2 t3 t4 : Zmm)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3) (h04 : t0 ≠ t4)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h34 : t3 ≠ t4)
    (ha0 : a ≠ t0) (ha1 : a ≠ t1) (ha2 : a ≠ t2)
    (hb0 : b ≠ t0) (hb1 : b ≠ t1) (hb2 : b ≠ t2) (hb3 : b ≠ t3)
    (hm0 : zMask ≠ t0) (hm1 : zMask ≠ t1) (hm2 : zMask ≠ t2) (hm3 : zMask ≠ t3) (hm4 : zMask ≠ t4)
    (hd4 : dst ≠ t4)
    (st : Avx512State)
    (hmask : ∀ k : Fin 8, lane64_512 (st.readZmm zMask) k = mask32) :
    ∃ st', execFlatSeq (mulWideHiUDQ_zmm dst a b zMask t0 t1 t2 t3 t4) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        mulWideHi (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → z ≠ t2 → z ≠ t3 → z ≠ t4 → st'.readZmm z = st.readZmm z) := by
  let va := st.readZmm a; let vb := st.readZmm b; let vm := st.readZmm zMask
  let aHi := vec512Shr64 va 32
  let bHi := vec512Shr64 vb 32
  let p00 := vec512MulUDQ va vb
  let p01 := vec512MulUDQ va bHi
  let p10 := vec512MulUDQ aHi vb
  let p11 := vec512MulUDQ aHi bHi
  let p00Hi := vec512Shr64 p00 32
  let w1 := vec512Add64 p01 p00Hi
  let w1Lo := vec512And w1 vm
  let w2 := vec512Add64 p10 w1Lo
  let w1Hi := vec512Shr64 w1 32
  let h1 := vec512Add64 p11 w1Hi
  let w2Hi := vec512Shr64 w2 32
  let h2 := vec512Add64 h1 w2Hi
  let s1 := st.setZmm t0 aHi
  let s2 := s1.setZmm t1 bHi
  let s3 := s2.setZmm t2 p00
  let s4 := s3.setZmm t3 p01
  let s5 := s4.setZmm t4 p10
  let s6 := s5.setZmm t0 p11
  let s7 := s6.setZmm t2 p00Hi
  let s8 := s7.setZmm t3 w1
  let s9 := s8.setZmm t1 w1Lo
  let s10 := s9.setZmm t4 w2
  let s11 := s10.setZmm t3 w1Hi
  let s12 := s11.setZmm dst h1
  let s13 := s12.setZmm t4 w2Hi
  let s14 := s13.setZmm dst h2
  have hseq : ∃ ripF, execFlatSeq (mulWideHiUDQ_zmm dst a b zMask t0 t1 t2 t3 t4) st = .ok { s14 with rip := ripF } := by
    unfold mulWideHiUDQ_zmm
    refine execFlatSeq_stepZ (execFlat_vpsrlqImm t0 a 32 st) fun r1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsrlqImm t1 b 32 { s1 with rip := r1 }
      rw [show ({ s1 with rip := r1 } : Avx512State).readZmm b = vb from readZmm_setZmm_ne st hb0 aHi] at h; exact h) fun r2 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmuludq t2 a b { s2 with rip := r2 }
      rw [show ({ s2 with rip := r2 } : Avx512State).readZmm a = va from
            (readZmm_setZmm_ne s1 ha1 bHi).trans (readZmm_setZmm_ne st ha0 aHi),
          show ({ s2 with rip := r2 } : Avx512State).readZmm b = vb from
            (readZmm_setZmm_ne s1 hb1 bHi).trans (readZmm_setZmm_ne st hb0 aHi)] at h; exact h) fun r3 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmuludq t3 a t1 { s3 with rip := r3 }
      rw [show ({ s3 with rip := r3 } : Avx512State).readZmm a = va from
            (readZmm_setZmm_ne s2 ha2 p00).trans ((readZmm_setZmm_ne s1 ha1 bHi).trans (readZmm_setZmm_ne st ha0 aHi)),
          show ({ s3 with rip := r3 } : Avx512State).readZmm t1 = bHi from
            (readZmm_setZmm_ne s2 h12 p00).trans (readZmm_setZmm_eq s1 t1 bHi)] at h; exact h) fun r4 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmuludq t4 t0 b { s4 with rip := r4 }
      rw [show ({ s4 with rip := r4 } : Avx512State).readZmm t0 = aHi from
            (readZmm_setZmm_ne s3 h03 p01).trans ((readZmm_setZmm_ne s2 h02 p00).trans
              ((readZmm_setZmm_ne s1 h01 bHi).trans (readZmm_setZmm_eq st t0 aHi))),
          show ({ s4 with rip := r4 } : Avx512State).readZmm b = vb from
            (readZmm_setZmm_ne s3 hb3 p01).trans ((readZmm_setZmm_ne s2 hb2 p00).trans
              ((readZmm_setZmm_ne s1 hb1 bHi).trans (readZmm_setZmm_ne st hb0 aHi)))] at h; exact h) fun r5 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmuludq t0 t0 t1 { s5 with rip := r5 }
      rw [show ({ s5 with rip := r5 } : Avx512State).readZmm t0 = aHi from
            (readZmm_setZmm_ne s4 h04 p10).trans ((readZmm_setZmm_ne s3 h03 p01).trans
              ((readZmm_setZmm_ne s2 h02 p00).trans ((readZmm_setZmm_ne s1 h01 bHi).trans (readZmm_setZmm_eq st t0 aHi)))),
          show ({ s5 with rip := r5 } : Avx512State).readZmm t1 = bHi from
            (readZmm_setZmm_ne s4 h14 p10).trans ((readZmm_setZmm_ne s3 h13 p01).trans
              ((readZmm_setZmm_ne s2 h12 p00).trans (readZmm_setZmm_eq s1 t1 bHi)))] at h; exact h) fun r6 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsrlqImm t2 t2 32 { s6 with rip := r6 }
      rw [show ({ s6 with rip := r6 } : Avx512State).readZmm t2 = p00 from
            (readZmm_setZmm_ne s5 h02.symm p11).trans ((readZmm_setZmm_ne s4 h24 p10).trans
              ((readZmm_setZmm_ne s3 h23 p01).trans (readZmm_setZmm_eq s2 t2 p00)))] at h; exact h) fun r7 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpaddq t3 t3 t2 { s7 with rip := r7 }
      rw [show ({ s7 with rip := r7 } : Avx512State).readZmm t3 = p01 from
            (readZmm_setZmm_ne s6 h23.symm p00Hi).trans ((readZmm_setZmm_ne s5 h03.symm p11).trans
              ((readZmm_setZmm_ne s4 h34 p10).trans (readZmm_setZmm_eq s3 t3 p01))),
          show ({ s7 with rip := r7 } : Avx512State).readZmm t2 = p00Hi from
            readZmm_setZmm_eq s6 t2 p00Hi] at h; exact h) fun r8 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpandq t1 t3 zMask { s8 with rip := r8 }
      rw [show ({ s8 with rip := r8 } : Avx512State).readZmm t3 = w1 from readZmm_setZmm_eq s7 t3 w1,
          show ({ s8 with rip := r8 } : Avx512State).readZmm zMask = vm from
            (readZmm_setZmm_ne s7 hm3 w1).trans ((readZmm_setZmm_ne s6 hm2 p00Hi).trans
              ((readZmm_setZmm_ne s5 hm0 p11).trans ((readZmm_setZmm_ne s4 hm4 p10).trans
                ((readZmm_setZmm_ne s3 hm3 p01).trans ((readZmm_setZmm_ne s2 hm2 p00).trans
                  ((readZmm_setZmm_ne s1 hm1 bHi).trans (readZmm_setZmm_ne st hm0 aHi)))))))] at h; exact h) fun r9 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpaddq t4 t4 t1 { s9 with rip := r9 }
      rw [show ({ s9 with rip := r9 } : Avx512State).readZmm t4 = p10 from
            (readZmm_setZmm_ne s8 h14.symm w1Lo).trans ((readZmm_setZmm_ne s7 h34.symm w1).trans
              ((readZmm_setZmm_ne s6 h24.symm p00Hi).trans ((readZmm_setZmm_ne s5 h04.symm p11).trans
                (readZmm_setZmm_eq s4 t4 p10)))),
          show ({ s9 with rip := r9 } : Avx512State).readZmm t1 = w1Lo from readZmm_setZmm_eq s8 t1 w1Lo] at h; exact h) fun r10 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsrlqImm t3 t3 32 { s10 with rip := r10 }
      rw [show ({ s10 with rip := r10 } : Avx512State).readZmm t3 = w1 from
            (readZmm_setZmm_ne s9 h34 w2).trans ((readZmm_setZmm_ne s8 h13.symm w1Lo).trans
              (readZmm_setZmm_eq s7 t3 w1))] at h; exact h) fun r11 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpaddq dst t0 t3 { s11 with rip := r11 }
      rw [show ({ s11 with rip := r11 } : Avx512State).readZmm t0 = p11 from
            (readZmm_setZmm_ne s10 h03 w1Hi).trans ((readZmm_setZmm_ne s9 h04 w2).trans
              ((readZmm_setZmm_ne s8 h01 w1Lo).trans ((readZmm_setZmm_ne s7 h03 w1).trans
                ((readZmm_setZmm_ne s6 h02 p00Hi).trans (readZmm_setZmm_eq s5 t0 p11))))),
          show ({ s11 with rip := r11 } : Avx512State).readZmm t3 = w1Hi from readZmm_setZmm_eq s10 t3 w1Hi] at h; exact h) fun r12 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsrlqImm t4 t4 32 { s12 with rip := r12 }
      rw [show ({ s12 with rip := r12 } : Avx512State).readZmm t4 = w2 from
            (readZmm_setZmm_ne s11 hd4.symm h1).trans ((readZmm_setZmm_ne s10 h34.symm w1Hi).trans
              (readZmm_setZmm_eq s9 t4 w2))] at h; exact h) fun r13 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpaddq dst dst t4 { s13 with rip := r13 }
      rw [show ({ s13 with rip := r13 } : Avx512State).readZmm dst = h1 from
            (readZmm_setZmm_ne s12 hd4 w2Hi).trans (readZmm_setZmm_eq s11 dst h1),
          show ({ s13 with rip := r13 } : Avx512State).readZmm t4 = w2Hi from readZmm_setZmm_eq s12 t4 w2Hi] at h; exact h) fun r14 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ s14 r14
  obtain ⟨ripF, hseq⟩ := hseq
  refine ⟨_, hseq, by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
    by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1],
    by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1], ?_, ?_⟩
  · intro k
    have hl : lane64_512 (({ s14 with rip := ripF } : Avx512State).readZmm dst) k = lane64_512 h2 k := by
      rw [show ({ s14 with rip := ripF } : Avx512State).readZmm dst = h2 from readZmm_setZmm_eq s13 dst h2]
    rw [hl, ← mulWideHiUDQ_eq]
    unfold mulWideHiUDQ mulWideUDQ
    simp only [h2, h1, w2Hi, w2, w1Hi, w1Lo, w1, p00Hi, p11, p10, p01, p00, aHi, bHi, va, vb, vm,
      lane64_vpaddq, lane64_vpsrlq, lane64_vpandq, lane64_vpmuludq, hmask k, mask32]
  · intro z hzd hz0 hz1 hz2 hz3 hz4
    exact (readZmm_setZmm_ne s13 hzd h2).trans ((readZmm_setZmm_ne s12 hz4 w2Hi).trans
      ((readZmm_setZmm_ne s11 hzd h1).trans ((readZmm_setZmm_ne s10 hz3 w1Hi).trans
      ((readZmm_setZmm_ne s9 hz4 w2).trans ((readZmm_setZmm_ne s8 hz1 w1Lo).trans
      ((readZmm_setZmm_ne s7 hz3 w1).trans ((readZmm_setZmm_ne s6 hz2 p00Hi).trans
      ((readZmm_setZmm_ne s5 hz0 p11).trans ((readZmm_setZmm_ne s4 hz4 p10).trans
      ((readZmm_setZmm_ne s3 hz3 p01).trans ((readZmm_setZmm_ne s2 hz2 p00).trans
      ((readZmm_setZmm_ne s1 hz1 bHi).trans (readZmm_setZmm_ne st hz0 aHi)))))))))))))

/-- 17-instruction exact 8-wide Shoup multiplication (`mulWideHiUDQ_zmm` + 2×`vpmullq` + `vpsubq`),
unconditionally bit-exact with `NttFast.mulShoup` across all `UInt64`. -/
def mulShoup_zmm (dst v w wq zQ zMask t0 t1 t2 t3 t4 t5 : Zmm) : List FlatInstr :=
  mulWideHiUDQ_zmm t5 v wq zMask t0 t1 t2 t3 t4 ++ [
    .avx512 (.vpmullq t0 v w),
    .avx512 (.vpmullq t5 t5 zQ),
    .avx512 (.vpsubq dst t0 t5)
  ]

theorem exec_mulShoup_zmm (dst v w wq zQ zMask t0 t1 t2 t3 t4 t5 : Zmm)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3) (h04 : t0 ≠ t4) (h05 : t0 ≠ t5)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (_h15 : t1 ≠ t5)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (_h25 : t2 ≠ t5)
    (h34 : t3 ≠ t4) (_h35 : t3 ≠ t5) (h45 : t4 ≠ t5)
    (hv : v ≠ t0 ∧ v ≠ t1 ∧ v ≠ t2 ∧ v ≠ t3 ∧ v ≠ t4 ∧ v ≠ t5)
    (hw : w ≠ t0 ∧ w ≠ t1 ∧ w ≠ t2 ∧ w ≠ t3 ∧ w ≠ t4 ∧ w ≠ t5)
    (hwq : wq ≠ t0 ∧ wq ≠ t1 ∧ wq ≠ t2 ∧ wq ≠ t3 ∧ wq ≠ t4 ∧ wq ≠ t5)
    (hq : zQ ≠ t0 ∧ zQ ≠ t1 ∧ zQ ≠ t2 ∧ zQ ≠ t3 ∧ zQ ≠ t4 ∧ zQ ≠ t5)
    (hm : zMask ≠ t0 ∧ zMask ≠ t1 ∧ zMask ≠ t2 ∧ zMask ≠ t3 ∧ zMask ≠ t4 ∧ zMask ≠ t5)
    (st : Avx512State)
    (hmask : ∀ k : Fin 8, lane64_512 (st.readZmm zMask) k = mask32) :
    ∃ st', execFlatSeq (mulShoup_zmm dst v w wq zQ zMask t0 t1 t2 t3 t4 t5) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        mulShoup (lane64_512 (st.readZmm zQ) k) (lane64_512 (st.readZmm w) k)
          (lane64_512 (st.readZmm wq) k) (lane64_512 (st.readZmm v) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → z ≠ t2 → z ≠ t3 → z ≠ t4 → z ≠ t5 → st'.readZmm z = st.readZmm z) := by
  obtain ⟨st1, hs1, hreg1, hmem1, hfl1, hquo, hpres1⟩ :=
    exec_mulWideHiUDQ_zmm t5 v wq zMask t0 t1 t2 t3 t4
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      hv.1 hv.2.1 hv.2.2.1 hwq.1 hwq.2.1 hwq.2.2.1 hwq.2.2.2.1
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 h45.symm st hmask
  let vw := vec512Mul64 (st.readZmm v) (st.readZmm w)
  let qq := vec512Mul64 (st1.readZmm t5) (st.readZmm zQ)
  let res := vec512Sub64 vw qq
  let s1 := st1.setZmm t0 vw
  let s2 := s1.setZmm t5 qq
  let s3 := s2.setZmm dst res
  have hs2 : ∃ ripF, execFlatSeq [
      .avx512 (.vpmullq t0 v w),
      .avx512 (.vpmullq t5 t5 zQ),
      .avx512 (.vpsubq dst t0 t5)] st1 = .ok { s3 with rip := ripF } := by
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmullq t0 v w st1
      rw [hpres1 v hv.2.2.2.2.2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.1,
          hpres1 w hw.2.2.2.2.2 hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1] at h; exact h) fun r1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpmullq t5 t5 zQ { s1 with rip := r1 }
      rw [show ({ s1 with rip := r1 } : Avx512State).readZmm t5 = st1.readZmm t5 from readZmm_setZmm_ne st1 h05.symm vw,
          show ({ s1 with rip := r1 } : Avx512State).readZmm zQ = st.readZmm zQ from
            (readZmm_setZmm_ne st1 hq.1 vw).trans
              (hpres1 zQ hq.2.2.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1)] at h; exact h) fun r2 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsubq dst t0 t5 { s2 with rip := r2 }
      rw [show ({ s2 with rip := r2 } : Avx512State).readZmm t0 = vw from
            (readZmm_setZmm_ne s1 h05 qq).trans (readZmm_setZmm_eq st1 t0 vw),
          show ({ s2 with rip := r2 } : Avx512State).readZmm t5 = qq from readZmm_setZmm_eq s1 t5 qq] at h; exact h) fun r3 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ s3 r3
  obtain ⟨ripF, hs2⟩ := hs2
  refine ⟨_, execFlatSeq_append _ _ hs1 hs2,
    by simp [s3, s2, s1, hreg1], by simp [s3, s2, s1, hmem1], by simp [s3, s2, s1, hfl1], ?_, ?_⟩
  · intro k
    have hl : lane64_512 (({ s3 with rip := ripF } : Avx512State).readZmm dst) k = lane64_512 res k := by
      rw [show ({ s3 with rip := ripF } : Avx512State).readZmm dst = res from readZmm_setZmm_eq s2 dst res]
    rw [hl]; unfold mulShoup
    simp only [res, vw, qq, lane64_vpsubq, lane64_vpmullq, hquo k]
  · intro z hzd hz0 hz1 hz2 hz3 hz4 hz5
    exact (readZmm_setZmm_ne s2 hzd res).trans ((readZmm_setZmm_ne s1 hz5 qq).trans
      ((readZmm_setZmm_ne st1 hz0 vw).trans (hpres1 z hz5 hz0 hz1 hz2 hz3 hz4)))

/-- 32-instruction exact 8-wide sub-Montgomery multiplication (`2 × mulWideHiUDQ_zmm + 2 × vpmullq + vpaddq + vpsubq`),
unconditionally bit-exact with `NttFast.mulMont` across all `UInt64` (works for `a = b` too!). -/
def mulMont_zmm (dst a b zQ zQInv zMask t0 t1 t2 t3 t4 t5 t6 : Zmm) : List FlatInstr :=
  [.avx512 (.vpmullq t5 a b)] ++
  mulWideHiUDQ_zmm t6 a b zMask t0 t1 t2 t3 t4 ++
  [.avx512 (.vpmullq t5 t5 zQInv)] ++
  mulWideHiUDQ_zmm t5 t5 zQ zMask t0 t1 t2 t3 t4 ++
  [.avx512 (.vpaddq t6 t6 zQ),
   .avx512 (.vpsubq dst t6 t5)]

theorem exec_mulMont_zmm (dst a b zQ zQInv zMask t0 t1 t2 t3 t4 t5 t6 : Zmm)
    (h01 : t0 ≠ t1) (h02 : t0 ≠ t2) (h03 : t0 ≠ t3) (h04 : t0 ≠ t4) (h05 : t0 ≠ t5) (h06 : t0 ≠ t6)
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h14 : t1 ≠ t4) (h15 : t1 ≠ t5) (h16 : t1 ≠ t6)
    (h23 : t2 ≠ t3) (h24 : t2 ≠ t4) (h25 : t2 ≠ t5) (h26 : t2 ≠ t6)
    (h34 : t3 ≠ t4) (h35 : t3 ≠ t5) (h36 : t3 ≠ t6)
    (h45 : t4 ≠ t5) (h46 : t4 ≠ t6) (h56 : t5 ≠ t6)
    (ha : a ≠ t0 ∧ a ≠ t1 ∧ a ≠ t2 ∧ a ≠ t3 ∧ a ≠ t4 ∧ a ≠ t5 ∧ a ≠ t6)
    (hb : b ≠ t0 ∧ b ≠ t1 ∧ b ≠ t2 ∧ b ≠ t3 ∧ b ≠ t4 ∧ b ≠ t5 ∧ b ≠ t6)
    (hq : zQ ≠ t0 ∧ zQ ≠ t1 ∧ zQ ≠ t2 ∧ zQ ≠ t3 ∧ zQ ≠ t4 ∧ zQ ≠ t5 ∧ zQ ≠ t6)
    (hqi : zQInv ≠ t0 ∧ zQInv ≠ t1 ∧ zQInv ≠ t2 ∧ zQInv ≠ t3 ∧ zQInv ≠ t4 ∧ zQInv ≠ t5 ∧ zQInv ≠ t6)
    (hm : zMask ≠ t0 ∧ zMask ≠ t1 ∧ zMask ≠ t2 ∧ zMask ≠ t3 ∧ zMask ≠ t4 ∧ zMask ≠ t5 ∧ zMask ≠ t6)
    (st : Avx512State)
    (hmask : ∀ k : Fin 8, lane64_512 (st.readZmm zMask) k = mask32) :
    ∃ st', execFlatSeq (mulMont_zmm dst a b zQ zQInv zMask t0 t1 t2 t3 t4 t5 t6) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm dst) k =
        mulMont (lane64_512 (st.readZmm zQ) k) (lane64_512 (st.readZmm zQInv) k)
          (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k)) ∧
      (∀ z, z ≠ dst → z ≠ t0 → z ≠ t1 → z ≠ t2 → z ≠ t3 → z ≠ t4 → z ≠ t5 → z ≠ t6 →
        st'.readZmm z = st.readZmm z) := by
  -- Step 1: t5 := a * b = mulWideLo a b
  let lo := vec512Mul64 (st.readZmm a) (st.readZmm b)
  let st1 : Avx512State := { st.setZmm t5 lo with rip := st.rip + UInt64.ofNat (FlatInstr.avx512 (.vpmullq t5 a b)).encode.length }
  have hs1 : execFlatSeq [.avx512 (.vpmullq t5 a b)] st = .ok st1 :=
    execFlatSeq_step (execFlat_vpmullq t5 a b st) (execFlatSeq_nil _)
  -- Step 2: t6 := mulWideHi a b
  obtain ⟨st2, hs2, hreg2, hmem2, hfl2, hhi2, hpres2⟩ :=
    exec_mulWideHiUDQ_zmm t6 a b zMask t0 t1 t2 t3 t4
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      ha.1 ha.2.1 ha.2.2.1 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 h46.symm st1
      (fun k => by rw [show st1.readZmm zMask = st.readZmm zMask from readZmm_setZmm_ne st hm.2.2.2.2.2.1 lo]; exact hmask k)
  -- Step 3: t5 := lo * qInv = m
  let vm := vec512Mul64 lo (st.readZmm zQInv)
  let st3 : Avx512State := { st2.setZmm t5 vm with rip := st2.rip + UInt64.ofNat (FlatInstr.avx512 (.vpmullq t5 t5 zQInv)).encode.length }
  have hs3 : execFlatSeq [.avx512 (.vpmullq t5 t5 zQInv)] st2 = .ok st3 := by
    refine execFlatSeq_step ?_ (execFlatSeq_nil _)
    have h := execFlat_vpmullq t5 t5 zQInv st2
    rw [hpres2 t5 h56 h05.symm h15.symm h25.symm h35.symm h45.symm,
        show st1.readZmm t5 = lo from readZmm_setZmm_eq st t5 lo,
        hpres2 zQInv hqi.2.2.2.2.2.2 hqi.1 hqi.2.1 hqi.2.2.1 hqi.2.2.2.1 hqi.2.2.2.2.1,
        show st1.readZmm zQInv = st.readZmm zQInv from readZmm_setZmm_ne st hqi.2.2.2.2.2.1 lo] at h
    exact h
  -- Step 4: t5 := mulWideHi m q = t
  obtain ⟨st4, hs4, hreg4, hmem4, hfl4, ht4, hpres4⟩ :=
    exec_mulWideHiUDQ_zmm t5 t5 zQ zMask t0 t1 t2 t3 t4
      h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      h05.symm h15.symm h25.symm hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1
      hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 h45.symm st3
      (fun k => by
        rw [show st3.readZmm zMask = st2.readZmm zMask from readZmm_setZmm_ne st2 hm.2.2.2.2.2.1 vm,
            hpres2 zMask hm.2.2.2.2.2.2 hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1,
            show st1.readZmm zMask = st.readZmm zMask from readZmm_setZmm_ne st hm.2.2.2.2.2.1 lo]
        exact hmask k)
  -- Step 5: t6 := hi + q ; dst := t6 - t
  have hst4_hi : st4.readZmm t6 = st2.readZmm t6 := by
    rw [hpres4 t6 h56.symm h06.symm h16.symm h26.symm h36.symm h46.symm]
    exact readZmm_setZmm_ne st2 h56.symm vm
  have hst4_q : st4.readZmm zQ = st.readZmm zQ := by
    rw [hpres4 zQ hq.2.2.2.2.2.1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1,
        show st3.readZmm zQ = st2.readZmm zQ from readZmm_setZmm_ne st2 hq.2.2.2.2.2.1 vm,
        hpres2 zQ hq.2.2.2.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1]
    exact readZmm_setZmm_ne st hq.2.2.2.2.2.1 lo
  let hiQ := vec512Add64 (st2.readZmm t6) (st.readZmm zQ)
  let res := vec512Sub64 hiQ (st4.readZmm t5)
  let s5 := st4.setZmm t6 hiQ
  let s6 := s5.setZmm dst res
  have hs5 : ∃ ripF, execFlatSeq [.avx512 (.vpaddq t6 t6 zQ), .avx512 (.vpsubq dst t6 t5)] st4 =
      .ok { s6 with rip := ripF } := by
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpaddq t6 t6 zQ st4
      rw [hst4_hi, hst4_q] at h; exact h) fun r1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpsubq dst t6 t5 { s5 with rip := r1 }
      rw [show ({ s5 with rip := r1 } : Avx512State).readZmm t6 = hiQ from readZmm_setZmm_eq st4 t6 hiQ,
          show ({ s5 with rip := r1 } : Avx512State).readZmm t5 = st4.readZmm t5 from readZmm_setZmm_ne st4 h56 hiQ] at h; exact h) fun r2 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ s6 r2
  obtain ⟨ripF, hs5⟩ := hs5
  have hall : execFlatSeq (mulMont_zmm dst a b zQ zQInv zMask t0 t1 t2 t3 t4 t5 t6) st = .ok { s6 with rip := ripF } := by
    unfold mulMont_zmm
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ hs1 hs2) hs3) hs4) hs5
  refine ⟨_, hall,
    by simp [s6, s5, hreg4, hreg2, st3, st1],
    by simp [s6, s5, hmem4, hmem2, st3, st1],
    by simp [s6, s5, hfl4, hfl2, st3, st1], ?_, ?_⟩
  · intro k
    have hl : lane64_512 (({ s6 with rip := ripF } : Avx512State).readZmm dst) k = lane64_512 res k := by
      rw [show ({ s6 with rip := ripF } : Avx512State).readZmm dst = res from readZmm_setZmm_eq s5 dst res]
    have hhi_k : lane64_512 (st2.readZmm t6) k = mulWideHi (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k) := by
      rw [hhi2 k, show st1.readZmm a = st.readZmm a from readZmm_setZmm_ne st ha.2.2.2.2.2.1 lo,
          show st1.readZmm b = st.readZmm b from readZmm_setZmm_ne st hb.2.2.2.2.2.1 lo]
    have ht_k : lane64_512 (st4.readZmm t5) k =
        mulWideHi (mulWideLo (lane64_512 (st.readZmm a) k) (lane64_512 (st.readZmm b) k) *
          lane64_512 (st.readZmm zQInv) k) (lane64_512 (st.readZmm zQ) k) := by
      rw [ht4 k,
          show st3.readZmm t5 = vm from readZmm_setZmm_eq st2 t5 vm,
          show st3.readZmm zQ = st.readZmm zQ from
            (readZmm_setZmm_ne st2 hq.2.2.2.2.2.1 vm).trans
              ((hpres2 zQ hq.2.2.2.2.2.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1).trans
                (readZmm_setZmm_ne st hq.2.2.2.2.2.1 lo))]
      simp only [vm, lo, lane64_vpmullq, mulWideLo]
    rw [hl]; unfold mulMont
    simp only [res, hiQ, lane64_vpsubq, lane64_vpaddq, hhi_k, ht_k]
  · intro z hzd hz0 hz1 hz2 hz3 hz4 hz5 hz6
    exact (readZmm_setZmm_ne s5 hzd res).trans ((readZmm_setZmm_ne st4 hz6 hiQ).trans
      ((hpres4 z hz5 hz0 hz1 hz2 hz3 hz4).trans
        ((readZmm_setZmm_ne st2 hz5 vm).trans
          ((hpres2 z hz6 hz0 hz1 hz2 hz3 hz4).trans (readZmm_setZmm_ne st hz5 lo)))))

/-! ## 5. Zero-Table 4×8 Transpose & 8-Pair Twiddle De-Interleave Macros -/

/-- Lane permutation `[0, 4, 1, 5, 2, 6, 3, 7]` used by `transpose4x8_fwd_zmm` / `transpose4x8_inv_zmm`. -/
def perm4x8 (k : Fin 8) : Nat := (k.val / 2) + 4 * (k.val % 2)

theorem perm4x8_lt (k : Fin 8) : perm4x8 k < 8 := by
  unfold perm4x8; have := k.isLt; omega

/-- 8-instruction zero-table forward 4×8 transpose (`4 × vshufi64x2 + 4 × vpunpck{l,h}qdq`):
maps 4 contiguous 8-element vectors `r0..r3` (`32` elements = `8` blocks of `4`) to
`(x0, x1, x2, x3)` where lane `k` holds block `perm4x8 k`'s element `{0,1,2,3}`. -/
def transpose4x8_fwd_zmm (r0 r1 r2 r3 s0 s1 s2 s3 : Zmm) : List FlatInstr := [
  .ext (.vshufi64x2 s0 r0 r1 0x88),
  .ext (.vshufi64x2 s1 r0 r1 0xDD),
  .ext (.vshufi64x2 s2 r2 r3 0x88),
  .ext (.vshufi64x2 s3 r2 r3 0xDD),
  .ext (.vpunpcklqdq r0 s0 s2),
  .ext (.vpunpckhqdq r1 s0 s2),
  .ext (.vpunpcklqdq r2 s1 s3),
  .ext (.vpunpckhqdq r3 s1 s3)
]

theorem exec_transpose4x8_fwd_zmm (r0 r1 r2 r3 s0 s1 s2 s3 : Zmm)
    (hnd : [r0, r1, r2, r3, s0, s1, s2, s3].Nodup)
    (buf : Array UInt64) (j : Nat) (hj : j + 32 ≤ buf.size)
    (st : Avx512State)
    (hr0 : st.readZmm r0 = ofLanes64_512 fun k : Fin 8 => buf[j + k.val]'(by omega))
    (hr1 : st.readZmm r1 = ofLanes64_512 fun k : Fin 8 => buf[j + 8 + k.val]'(by omega))
    (hr2 : st.readZmm r2 = ofLanes64_512 fun k : Fin 8 => buf[j + 16 + k.val]'(by omega))
    (hr3 : st.readZmm r3 = ofLanes64_512 fun k : Fin 8 => buf[j + 24 + k.val]'(by omega)) :
    ∃ st', execFlatSeq (transpose4x8_fwd_zmm r0 r1 r2 r3 s0 s1 s2 s3) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm r0) k = buf[j + 4 * perm4x8 k]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm r1) k = buf[j + 4 * perm4x8 k + 1]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm r2) k = buf[j + 4 * perm4x8 k + 2]'(by have := perm4x8_lt k; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm r3) k = buf[j + 4 * perm4x8 k + 3]'(by have := perm4x8_lt k; omega)) ∧
      (∀ z, z ∉ [r0, r1, r2, r3, s0, s1, s2, s3] → st'.readZmm z = st.readZmm z) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
          ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩,
          ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67, _⟩ := hnd
  let v0 := st.readZmm r0; let v1 := st.readZmm r1
  let v2 := st.readZmm r2; let v3 := st.readZmm r3
  let u0 := vec512Shuf64x2 v0 v1 0x88; let u1 := vec512Shuf64x2 v0 v1 0xDD
  let u2 := vec512Shuf64x2 v2 v3 0x88; let u3 := vec512Shuf64x2 v2 v3 0xDD
  let x0 := vec512UnpckLo64 u0 u2; let x1 := vec512UnpckHi64 u0 u2
  let x2 := vec512UnpckLo64 u1 u3; let x3 := vec512UnpckHi64 u1 u3
  let t1 := st.setZmm s0 u0
  let t2 := t1.setZmm s1 u1
  let t3 := t2.setZmm s2 u2
  let t4 := t3.setZmm s3 u3
  let t5 := t4.setZmm r0 x0
  let t6 := t5.setZmm r1 x1
  let t7 := t6.setZmm r2 x2
  let t8 := t7.setZmm r3 x3
  have hseq : ∃ ripF, execFlatSeq (transpose4x8_fwd_zmm r0 r1 r2 r3 s0 s1 s2 s3) st = .ok { t8 with rip := ripF } := by
    unfold transpose4x8_fwd_zmm
    refine execFlatSeq_stepZ (execFlat_vshufi64x2 s0 r0 r1 0x88 st) fun q1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 s1 r0 r1 0xDD { t1 with rip := q1 }
      rw [show ({ t1 with rip := q1 } : Avx512State).readZmm r0 = v0 from readZmm_setZmm_ne st h04 u0,
          show ({ t1 with rip := q1 } : Avx512State).readZmm r1 = v1 from readZmm_setZmm_ne st h14 u0] at h; exact h) fun q2 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 s2 r2 r3 0x88 { t2 with rip := q2 }
      rw [show ({ t2 with rip := q2 } : Avx512State).readZmm r2 = v2 from
            (readZmm_setZmm_ne t1 h25 u1).trans (readZmm_setZmm_ne st h24 u0),
          show ({ t2 with rip := q2 } : Avx512State).readZmm r3 = v3 from
            (readZmm_setZmm_ne t1 h35 u1).trans (readZmm_setZmm_ne st h34 u0)] at h; exact h) fun q3 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 s3 r2 r3 0xDD { t3 with rip := q3 }
      rw [show ({ t3 with rip := q3 } : Avx512State).readZmm r2 = v2 from
            (readZmm_setZmm_ne t2 h26 u2).trans ((readZmm_setZmm_ne t1 h25 u1).trans (readZmm_setZmm_ne st h24 u0)),
          show ({ t3 with rip := q3 } : Avx512State).readZmm r3 = v3 from
            (readZmm_setZmm_ne t2 h36 u2).trans ((readZmm_setZmm_ne t1 h35 u1).trans (readZmm_setZmm_ne st h34 u0))] at h; exact h) fun q4 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpcklqdq r0 s0 s2 { t4 with rip := q4 }
      rw [show ({ t4 with rip := q4 } : Avx512State).readZmm s0 = u0 from
            (readZmm_setZmm_ne t3 h47 u3).trans ((readZmm_setZmm_ne t2 h46 u2).trans
              ((readZmm_setZmm_ne t1 h45 u1).trans (readZmm_setZmm_eq st s0 u0))),
          show ({ t4 with rip := q4 } : Avx512State).readZmm s2 = u2 from
            (readZmm_setZmm_ne t3 h67 u3).trans (readZmm_setZmm_eq t2 s2 u2)] at h; exact h) fun q5 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq r1 s0 s2 { t5 with rip := q5 }
      rw [show ({ t5 with rip := q5 } : Avx512State).readZmm s0 = u0 from
            (readZmm_setZmm_ne t4 (Ne.symm h04) x0).trans ((readZmm_setZmm_ne t3 h47 u3).trans
              ((readZmm_setZmm_ne t2 h46 u2).trans ((readZmm_setZmm_ne t1 h45 u1).trans (readZmm_setZmm_eq st s0 u0)))),
          show ({ t5 with rip := q5 } : Avx512State).readZmm s2 = u2 from
            (readZmm_setZmm_ne t4 (Ne.symm h06) x0).trans ((readZmm_setZmm_ne t3 h67 u3).trans
              (readZmm_setZmm_eq t2 s2 u2))] at h; exact h) fun q6 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpcklqdq r2 s1 s3 { t6 with rip := q6 }
      rw [show ({ t6 with rip := q6 } : Avx512State).readZmm s1 = u1 from
            (readZmm_setZmm_ne t5 (Ne.symm h15) x1).trans ((readZmm_setZmm_ne t4 (Ne.symm h05) x0).trans
              ((readZmm_setZmm_ne t3 h57 u3).trans ((readZmm_setZmm_ne t2 h56 u2).trans (readZmm_setZmm_eq t1 s1 u1)))),
          show ({ t6 with rip := q6 } : Avx512State).readZmm s3 = u3 from
            (readZmm_setZmm_ne t5 (Ne.symm h17) x1).trans ((readZmm_setZmm_ne t4 (Ne.symm h07) x0).trans
              (readZmm_setZmm_eq t3 s3 u3))] at h; exact h) fun q7 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq r3 s1 s3 { t7 with rip := q7 }
      rw [show ({ t7 with rip := q7 } : Avx512State).readZmm s1 = u1 from
            (readZmm_setZmm_ne t6 (Ne.symm h25) x2).trans ((readZmm_setZmm_ne t5 (Ne.symm h15) x1).trans
              ((readZmm_setZmm_ne t4 (Ne.symm h05) x0).trans ((readZmm_setZmm_ne t3 h57 u3).trans
                ((readZmm_setZmm_ne t2 h56 u2).trans (readZmm_setZmm_eq t1 s1 u1))))),
          show ({ t7 with rip := q7 } : Avx512State).readZmm s3 = u3 from
            (readZmm_setZmm_ne t6 (Ne.symm h27) x2).trans ((readZmm_setZmm_ne t5 (Ne.symm h17) x1).trans
              ((readZmm_setZmm_ne t4 (Ne.symm h07) x0).trans (readZmm_setZmm_eq t3 s3 u3)))] at h; exact h) fun q8 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ t8 q8
  obtain ⟨ripF, hseq⟩ := hseq
  refine ⟨_, hseq, by simp [t8, t7, t6, t5, t4, t3, t2, t1],
    by simp [t8, t7, t6, t5, t4, t3, t2, t1], by simp [t8, t7, t6, t5, t4, t3, t2, t1],
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hread : ({ t8 with rip := ripF } : Avx512State).readZmm r0 = x0 :=
      (readZmm_setZmm_ne t7 h03 x3).trans ((readZmm_setZmm_ne t6 h02 x2).trans
        ((readZmm_setZmm_ne t5 h01 x1).trans (readZmm_setZmm_eq t4 r0 x0)))
    rw [hread]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [x0, u0, u2, v0, v1, v2, v3, hr0, hr1, hr2, hr3, perm4x8,
          lane64_vpunpcklqdq, lane64_vshufi64x2, lane64_512_ofLanes64_512, Nat.add_assoc]; try rfl
  · intro k
    have hread : ({ t8 with rip := ripF } : Avx512State).readZmm r1 = x1 :=
      (readZmm_setZmm_ne t7 h13 x3).trans ((readZmm_setZmm_ne t6 h12 x2).trans (readZmm_setZmm_eq t5 r1 x1))
    rw [hread]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [x1, u0, u2, v0, v1, v2, v3, hr0, hr1, hr2, hr3, perm4x8,
          lane64_vpunpckhqdq, lane64_vshufi64x2, lane64_512_ofLanes64_512, Nat.add_assoc]; try rfl
  · intro k
    have hread : ({ t8 with rip := ripF } : Avx512State).readZmm r2 = x2 :=
      (readZmm_setZmm_ne t7 h23 x3).trans (readZmm_setZmm_eq t6 r2 x2)
    rw [hread]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [x2, u1, u3, v0, v1, v2, v3, hr0, hr1, hr2, hr3, perm4x8,
          lane64_vpunpcklqdq, lane64_vshufi64x2, lane64_512_ofLanes64_512, Nat.add_assoc]; try rfl
  · intro k
    have hread : ({ t8 with rip := ripF } : Avx512State).readZmm r3 = x3 :=
      readZmm_setZmm_eq t7 r3 x3
    rw [hread]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [x3, u1, u3, v0, v1, v2, v3, hr0, hr1, hr2, hr3, perm4x8,
          lane64_vpunpckhqdq, lane64_vshufi64x2, lane64_512_ofLanes64_512, Nat.add_assoc]; try rfl
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ := hz
    exact (readZmm_setZmm_ne t7 hz3 x3).trans ((readZmm_setZmm_ne t6 hz2 x2).trans
      ((readZmm_setZmm_ne t5 hz1 x1).trans ((readZmm_setZmm_ne t4 hz0 x0).trans
      ((readZmm_setZmm_ne t3 hz7 u3).trans ((readZmm_setZmm_ne t2 hz6 u2).trans
      ((readZmm_setZmm_ne t1 hz5 u1).trans (readZmm_setZmm_ne st hz4 u0)))))))

/-- 12-instruction zero-table inverse 4×8 transpose (`4 × vpunpck{l,h}qdq + 8 × vshufi64x2`):
maps `(y0, y1, y2, y3)` in `perm4x8` lane order back to 4 contiguous 8-element memory vectors
`out0..out3` (`32` elements = `8` blocks of `4` in exact order `0..7`). -/
def transpose4x8_inv_zmm (y0 y1 y2 y3 s0 s1 s2 s3 : Zmm) : List FlatInstr := [
  .ext (.vpunpcklqdq s0 y0 y1),
  .ext (.vpunpckhqdq s1 y0 y1),
  .ext (.vpunpcklqdq s2 y2 y3),
  .ext (.vpunpckhqdq s3 y2 y3),
  .ext (.vshufi64x2 y0 s0 s2 0x44),
  .ext (.vshufi64x2 y1 s0 s2 0xEE),
  .ext (.vshufi64x2 y2 s1 s3 0x44),
  .ext (.vshufi64x2 y3 s1 s3 0xEE),
  .ext (.vshufi64x2 y0 y0 y0 0xD8),
  .ext (.vshufi64x2 y1 y1 y1 0xD8),
  .ext (.vshufi64x2 y2 y2 y2 0xD8),
  .ext (.vshufi64x2 y3 y3 y3 0xD8)
]

theorem exec_transpose4x8_inv_zmm (y0 y1 y2 y3 s0 s1 s2 s3 : Zmm)
    (hnd : [y0, y1, y2, y3, s0, s1, s2, s3].Nodup)
    (f : Nat → Nat → UInt64) (st : Avx512State)
    (hy0 : ∀ k : Fin 8, lane64_512 (st.readZmm y0) k = f (perm4x8 k) 0)
    (hy1 : ∀ k : Fin 8, lane64_512 (st.readZmm y1) k = f (perm4x8 k) 1)
    (hy2 : ∀ k : Fin 8, lane64_512 (st.readZmm y2) k = f (perm4x8 k) 2)
    (hy3 : ∀ k : Fin 8, lane64_512 (st.readZmm y3) k = f (perm4x8 k) 3) :
    ∃ st', execFlatSeq (transpose4x8_inv_zmm y0 y1 y2 y3 s0 s1 s2 s3) st = .ok st' ∧
      st'.core.registers = st.core.registers ∧ st'.core.memory = st.core.memory ∧ st'.flags = st.flags ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm y0) k = f (k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm y1) k = f (2 + k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm y2) k = f (4 + k.val / 4) (k.val % 4)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm y3) k = f (6 + k.val / 4) (k.val % 4)) ∧
      (∀ z, z ∉ [y0, y1, y2, y3, s0, s1, s2, s3] → st'.readZmm z = st.readZmm z) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩, ⟨h12, h13, h14, h15, h16, h17⟩,
          ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩,
          ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67, _⟩ := hnd
  let v0 := st.readZmm y0; let v1 := st.readZmm y1
  let v2 := st.readZmm y2; let v3 := st.readZmm y3
  let u0 := vec512UnpckLo64 v0 v1; let u1 := vec512UnpckHi64 v0 v1
  let u2 := vec512UnpckLo64 v2 v3; let u3 := vec512UnpckHi64 v2 v3
  let m0 := vec512Shuf64x2 u0 u2 0x44; let m1 := vec512Shuf64x2 u0 u2 0xEE
  let m2 := vec512Shuf64x2 u1 u3 0x44; let m3 := vec512Shuf64x2 u1 u3 0xEE
  let o0 := vec512Shuf64x2 m0 m0 0xD8; let o1 := vec512Shuf64x2 m1 m1 0xD8
  let o2 := vec512Shuf64x2 m2 m2 0xD8; let o3 := vec512Shuf64x2 m3 m3 0xD8
  let t1 := st.setZmm s0 u0
  let t2 := t1.setZmm s1 u1
  let t3 := t2.setZmm s2 u2
  let t4 := t3.setZmm s3 u3
  let t5 := t4.setZmm y0 m0
  let t6 := t5.setZmm y1 m1
  let t7 := t6.setZmm y2 m2
  let t8 := t7.setZmm y3 m3
  let t9 := t8.setZmm y0 o0
  let t10 := t9.setZmm y1 o1
  let t11 := t10.setZmm y2 o2
  let t12 := t11.setZmm y3 o3
  have hseq : ∃ ripF, execFlatSeq (transpose4x8_inv_zmm y0 y1 y2 y3 s0 s1 s2 s3) st = .ok { t12 with rip := ripF } := by
    unfold transpose4x8_inv_zmm
    refine execFlatSeq_stepZ (execFlat_vpunpcklqdq s0 y0 y1 st) fun q1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq s1 y0 y1 { t1 with rip := q1 }
      rw [show ({ t1 with rip := q1 } : Avx512State).readZmm y0 = v0 from readZmm_setZmm_ne st h04 u0,
          show ({ t1 with rip := q1 } : Avx512State).readZmm y1 = v1 from readZmm_setZmm_ne st h14 u0] at h; exact h) fun q2 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpcklqdq s2 y2 y3 { t2 with rip := q2 }
      rw [show ({ t2 with rip := q2 } : Avx512State).readZmm y2 = v2 from
            (readZmm_setZmm_ne t1 h25 u1).trans (readZmm_setZmm_ne st h24 u0),
          show ({ t2 with rip := q2 } : Avx512State).readZmm y3 = v3 from
            (readZmm_setZmm_ne t1 h35 u1).trans (readZmm_setZmm_ne st h34 u0)] at h; exact h) fun q3 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq s3 y2 y3 { t3 with rip := q3 }
      rw [show ({ t3 with rip := q3 } : Avx512State).readZmm y2 = v2 from
            (readZmm_setZmm_ne t2 h26 u2).trans ((readZmm_setZmm_ne t1 h25 u1).trans (readZmm_setZmm_ne st h24 u0)),
          show ({ t3 with rip := q3 } : Avx512State).readZmm y3 = v3 from
            (readZmm_setZmm_ne t2 h36 u2).trans ((readZmm_setZmm_ne t1 h35 u1).trans (readZmm_setZmm_ne st h34 u0))] at h; exact h) fun q4 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y0 s0 s2 0x44 { t4 with rip := q4 }
      rw [show ({ t4 with rip := q4 } : Avx512State).readZmm s0 = u0 from
            (readZmm_setZmm_ne t3 h47 u3).trans ((readZmm_setZmm_ne t2 h46 u2).trans
              ((readZmm_setZmm_ne t1 h45 u1).trans (readZmm_setZmm_eq st s0 u0))),
          show ({ t4 with rip := q4 } : Avx512State).readZmm s2 = u2 from
            (readZmm_setZmm_ne t3 h67 u3).trans (readZmm_setZmm_eq t2 s2 u2)] at h; exact h) fun q5 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y1 s0 s2 0xEE { t5 with rip := q5 }
      rw [show ({ t5 with rip := q5 } : Avx512State).readZmm s0 = u0 from
            (readZmm_setZmm_ne t4 (Ne.symm h04) m0).trans ((readZmm_setZmm_ne t3 h47 u3).trans
              ((readZmm_setZmm_ne t2 h46 u2).trans ((readZmm_setZmm_ne t1 h45 u1).trans (readZmm_setZmm_eq st s0 u0)))),
          show ({ t5 with rip := q5 } : Avx512State).readZmm s2 = u2 from
            (readZmm_setZmm_ne t4 (Ne.symm h06) m0).trans ((readZmm_setZmm_ne t3 h67 u3).trans
              (readZmm_setZmm_eq t2 s2 u2))] at h; exact h) fun q6 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y2 s1 s3 0x44 { t6 with rip := q6 }
      rw [show ({ t6 with rip := q6 } : Avx512State).readZmm s1 = u1 from
            (readZmm_setZmm_ne t5 (Ne.symm h15) m1).trans ((readZmm_setZmm_ne t4 (Ne.symm h05) m0).trans
              ((readZmm_setZmm_ne t3 h57 u3).trans ((readZmm_setZmm_ne t2 h56 u2).trans (readZmm_setZmm_eq t1 s1 u1)))),
          show ({ t6 with rip := q6 } : Avx512State).readZmm s3 = u3 from
            (readZmm_setZmm_ne t5 (Ne.symm h17) m1).trans ((readZmm_setZmm_ne t4 (Ne.symm h07) m0).trans
              (readZmm_setZmm_eq t3 s3 u3))] at h; exact h) fun q7 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y3 s1 s3 0xEE { t7 with rip := q7 }
      rw [show ({ t7 with rip := q7 } : Avx512State).readZmm s1 = u1 from
            (readZmm_setZmm_ne t6 (Ne.symm h25) m2).trans ((readZmm_setZmm_ne t5 (Ne.symm h15) m1).trans
              ((readZmm_setZmm_ne t4 (Ne.symm h05) m0).trans ((readZmm_setZmm_ne t3 h57 u3).trans
                ((readZmm_setZmm_ne t2 h56 u2).trans (readZmm_setZmm_eq t1 s1 u1))))),
          show ({ t7 with rip := q7 } : Avx512State).readZmm s3 = u3 from
            (readZmm_setZmm_ne t6 (Ne.symm h27) m2).trans ((readZmm_setZmm_ne t5 (Ne.symm h17) m1).trans
              ((readZmm_setZmm_ne t4 (Ne.symm h07) m0).trans (readZmm_setZmm_eq t3 s3 u3)))] at h; exact h) fun q8 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y0 y0 y0 0xD8 { t8 with rip := q8 }
      rw [show ({ t8 with rip := q8 } : Avx512State).readZmm y0 = m0 from
            (readZmm_setZmm_ne t7 h03 m3).trans ((readZmm_setZmm_ne t6 h02 m2).trans
              ((readZmm_setZmm_ne t5 h01 m1).trans (readZmm_setZmm_eq t4 y0 m0)))] at h; exact h) fun q9 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y1 y1 y1 0xD8 { t9 with rip := q9 }
      rw [show ({ t9 with rip := q9 } : Avx512State).readZmm y1 = m1 from
            (readZmm_setZmm_ne t8 (Ne.symm h01) o0).trans ((readZmm_setZmm_ne t7 h13 m3).trans
              ((readZmm_setZmm_ne t6 h12 m2).trans (readZmm_setZmm_eq t5 y1 m1)))] at h; exact h) fun q10 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y2 y2 y2 0xD8 { t10 with rip := q10 }
      rw [show ({ t10 with rip := q10 } : Avx512State).readZmm y2 = m2 from
            (readZmm_setZmm_ne t9 (Ne.symm h12) o1).trans ((readZmm_setZmm_ne t8 (Ne.symm h02) o0).trans
              ((readZmm_setZmm_ne t7 h23 m3).trans (readZmm_setZmm_eq t6 y2 m2)))] at h; exact h) fun q11 => ?_
    rw [setZmm_withRip]
    refine execFlatSeq_stepZ (by
      have h := execFlat_vshufi64x2 y3 y3 y3 0xD8 { t11 with rip := q11 }
      rw [show ({ t11 with rip := q11 } : Avx512State).readZmm y3 = m3 from
            (readZmm_setZmm_ne t10 (Ne.symm h23) o2).trans ((readZmm_setZmm_ne t9 (Ne.symm h13) o1).trans
              ((readZmm_setZmm_ne t8 (Ne.symm h03) o0).trans (readZmm_setZmm_eq t7 y3 m3)))] at h; exact h) fun q12 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ t12 q12
  obtain ⟨ripF, hseq⟩ := hseq
  refine ⟨_, hseq, by simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1],
    by simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1],
    by simp [t12, t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1], ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hread : ({ t12 with rip := ripF } : Avx512State).readZmm y0 = o0 :=
      (readZmm_setZmm_ne t11 h03 o3).trans ((readZmm_setZmm_ne t10 h02 o2).trans
        ((readZmm_setZmm_ne t9 h01 o1).trans (readZmm_setZmm_eq t8 y0 o0)))
    rw [hread]; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [o0, m0, u0, u2, lane64_vshufi64x2, lane64_vpunpcklqdq, v0, v1, v2, v3, hy0, hy1, hy2, hy3, perm4x8]; try rfl
  · intro k
    have hread : ({ t12 with rip := ripF } : Avx512State).readZmm y1 = o1 :=
      (readZmm_setZmm_ne t11 h13 o3).trans ((readZmm_setZmm_ne t10 h12 o2).trans (readZmm_setZmm_eq t9 y1 o1))
    rw [hread]; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [o1, m1, u0, u2, lane64_vshufi64x2, lane64_vpunpcklqdq, v0, v1, v2, v3, hy0, hy1, hy2, hy3, perm4x8]; try rfl
  · intro k
    have hread : ({ t12 with rip := ripF } : Avx512State).readZmm y2 = o2 :=
      (readZmm_setZmm_ne t11 h23 o3).trans (readZmm_setZmm_eq t10 y2 o2)
    rw [hread]; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [o2, m2, u1, u3, lane64_vshufi64x2, lane64_vpunpckhqdq, v0, v1, v2, v3, hy0, hy1, hy2, hy3, perm4x8]; try rfl
  · intro k
    have hread : ({ t12 with rip := ripF } : Avx512State).readZmm y3 = o3 :=
      readZmm_setZmm_eq t11 y3 o3
    rw [hread]; rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
        simp [o3, m3, u1, u3, lane64_vshufi64x2, lane64_vpunpckhqdq, v0, v1, v2, v3, hy0, hy1, hy2, hy3, perm4x8]; try rfl
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    obtain ⟨hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ := hz
    exact (readZmm_setZmm_ne t11 hz3 o3).trans ((readZmm_setZmm_ne t10 hz2 o2).trans
      ((readZmm_setZmm_ne t9 hz1 o1).trans ((readZmm_setZmm_ne t8 hz0 o0).trans
      ((readZmm_setZmm_ne t7 hz3 m3).trans ((readZmm_setZmm_ne t6 hz2 m2).trans
      ((readZmm_setZmm_ne t5 hz1 m1).trans ((readZmm_setZmm_ne t4 hz0 m0).trans
      ((readZmm_setZmm_ne t3 hz7 u3).trans ((readZmm_setZmm_ne t2 hz6 u2).trans
      ((readZmm_setZmm_ne t1 hz5 u1).trans (readZmm_setZmm_ne st hz4 u0)))))))))))

private theorem u64_add_sub_cancel (x y : UInt64) : (x + y) - y = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have hx := x.toBitVec.isLt; have hy := y.toBitVec.isLt
  simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add, BitVec.toNat_sub, BitVec.toNat_add]
  omega

private theorem u8_toNat_1 : (1 : UInt8).toNat = 1 := rfl
private theorem u8_toNat_2 : (2 : UInt8).toNat = 2 := rfl
private theorem u8_toNat_3 : (3 : UInt8).toNat = 3 := rfl

private theorem array_getElem_congr {a : Array UInt64} {i j : Nat} {hi : i < a.size} {hj : j < a.size}
    (h : i = j) : a[i]'hi = a[j]'hj := by subst h; rfl

private theorem addr_add_stride (base : Word) (a s : Nat) (h : 8 * (a + s) < 2 ^ 64) :
    base + UInt64.ofNat (8 * a) + UInt64.ofNat (8 * s) = base + UInt64.ofNat (8 * (a + s)) := by
  rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 8 * a < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * s < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem addr_sub_stride (base : Word) (a s : Nat) (hle : s ≤ a) (ha : 8 * a < 2 ^ 64) :
    base + UInt64.ofNat (8 * a) - UInt64.ofNat (8 * s) = base + UInt64.ofNat (8 * (a - s)) := by
  have h1 : UInt64.ofNat (8 * a) = UInt64.ofNat (8 * (a - s)) + UInt64.ofNat (8 * s) := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show 8 * a < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * (a - s) < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 * s < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [h1, ← UInt64.add_assoc, u64_add_sub_cancel]

private theorem mBase0_eval (r : GPR) (c : Core) : (Asm.mBase r 0).eval c = c.readReg r := by
  simp [Asm.mBase, MemAddr.eval, show signExtend32 (0 : Int32).toUInt32 = 0 from rfl]

/-- 18-instruction zero-table 8-pair strided twiddle loader (forward `add ptr, strideReg`),
de-interleaving `pows[idx + k*stride]` into `wDst` and `pows[idx + k*stride + 1]` into `wqDst`,
and advancing `ptr` by `8 * stride` limbs! -/
def load8Pairs_add_zmm (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR) : List FlatInstr := [
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 0),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 0),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 1),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 1),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 2),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 2),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 3),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 3),
  .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vpunpcklqdq wDst pEven pOdd),
  .ext (.vpunpckhqdq wqDst pEven pOdd)
]

private theorem exec_pairStep_add {Pr : Nat → Prop} (zDst : Zmm) (imm : UInt8) (ptr strideReg : GPR)
    (pPtr : Word) (pows : Array UInt64) (idx stride : Nat)
    (hidx : idx + 2 ≤ pows.size) (hno : 8 * (idx + stride) < 2 ^ 64)
    (hp0 : Pr idx) (hp1 : Pr (idx + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows Pr)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * idx))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq [
        .ext (.vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm),
        .scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg]] st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (idx + stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      st'.readZmm zDst = vec512Insert128 (st.readZmm zDst)
        (Vec128.ofWords (pows[idx]'(by omega)) (pows[idx + 1]'(by omega))) imm ∧
      (∀ z, z ≠ zDst → st'.readZmm z = st.readZmm z) := by
  let v128 := Vec128.ofWords (pows[idx]'(by omega)) (pows[idx + 1]'(by omega))
  let st1 : Avx512State := { st.setZmm zDst (vec512Insert128 (st.readZmm zDst) v128 imm) with
    rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm)).encode.length }
  let c2 := st1.core.setReg ptr (pPtr + UInt64.ofNat (8 * (idx + stride)))
  let st2 : Avx512State := { st1 with
    core := c2
    rip := st1.rip + UInt64.ofNat (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length
    flags := ByteEval.aluFlags .add .w64 (pPtr + UInt64.ofNat (8 * idx)) (UInt64.ofNat (8 * stride)) }
  have h1 := execFlat_vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm v128 st
    (by rw [mBase0_eval, hptr]; exact read128?_of_memArrayS hmP hidx hp0 hp1)
  have h2 : execFlat (.scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg])
      (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length st1 = .ok st2 := by
    have hx := exec_addRR ptr strideReg
      (FlatInstr.scalar { mn := .add, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length
      ⟨st1.core, st1.rip, st1.flags⟩
    rw [show st1.core.readReg ptr = pPtr + UInt64.ofNat (8 * idx) by simpa [st1] using hptr,
        show st1.core.readReg strideReg = UInt64.ofNat (8 * stride) by simpa [st1] using hstr,
        addr_add_stride pPtr idx stride hno] at hx
    exact execFlat_scalar_of_byte hx
  refine ⟨st2, execFlatSeq_step h1 (execFlatSeq_step h2 (execFlatSeq_nil _)),
    by simp [st2, c2, st1, Core.setReg], by simp [st2, c2, LimbKernels.readReg_setReg], ?_, ?_, ?_⟩
  · intro g hg; simp [st2, c2, st1, LimbKernels.readReg_setReg, hg]
  · change st1.readZmm zDst = _; exact readZmm_setZmm_eq st zDst _
  · intro z hz; change st1.readZmm z = st.readZmm z; exact readZmm_setZmm_ne st hz _

theorem exec_load8Pairs_add_zmm_S {Pr : Nat → Prop} (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR)
    (hptrNe : ptr ≠ strideReg) (hEO : pEven ≠ pOdd) (hwE : wDst ≠ pEven) (hwO : wDst ≠ pOdd)
    (hwq : wDst ≠ wqDst)
    (pPtr : Word) (pows : Array UInt64) (idx stride : Nat)
    (hs2 : 2 ≤ stride) (hp : idx + 8 * stride ≤ pows.size)
    (hPr : ∀ k < 8, Pr (idx + k * stride) ∧ Pr (idx + k * stride + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows Pr)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * idx))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq (load8Pairs_add_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (idx + 8 * stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wDst) k =
        pows[idx + k.val * stride]'(by have := k.isLt; have := Nat.mul_le_mul_right stride (show k.val ≤ 7 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wqDst) k =
        pows[idx + k.val * stride + 1]'(by have := k.isLt; have := Nat.mul_le_mul_right stride (show k.val ≤ 7 by omega); omega)) ∧
      (∀ z, z ≠ wDst → z ≠ wqDst → z ≠ pEven → z ≠ pOdd → st'.readZmm z = st.readZmm z) := by
  have hnoP := hmP.noWrap
  have hpAt : ∀ k < 8, ∀ a, a = idx + k * stride → Pr a ∧ Pr (a + 1) := fun k hk a ha => ha ▸ hPr k hk
  obtain ⟨s1, hs1, hm1, hp1, hg1, he1, hz1⟩ :=
    exec_pairStep_add pEven 0 ptr strideReg pPtr pows idx stride (by omega) (by omega)
      (hpAt 0 (by omega) _ (by omega)).1 (hpAt 0 (by omega) _ (by omega)).2 st hmP hptr hstr
  obtain ⟨s2, hs2', hm2, hp2, hg2, ho2, hz2⟩ :=
    exec_pairStep_add pOdd 0 ptr strideReg pPtr pows (idx + stride) stride (by omega) (by omega)
      (hpAt 1 (by omega) _ (by omega)).1 (hpAt 1 (by omega) _ (by omega)).2
      s1 (by rw [hm1]; exact hmP) hp1 (by rw [hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s3, hs3, hm3, hp3, hg3, he3, hz3⟩ :=
    exec_pairStep_add pEven 1 ptr strideReg pPtr pows (idx + stride + stride) stride (by omega) (by omega)
      (hpAt 2 (by omega) _ (by omega)).1 (hpAt 2 (by omega) _ (by omega)).2
      s2 (by rw [hm2, hm1]; exact hmP) hp2 (by rw [hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s4, hs4, hm4, hp4, hg4, ho4, hz4⟩ :=
    exec_pairStep_add pOdd 1 ptr strideReg pPtr pows (idx + stride + stride + stride) stride (by omega) (by omega)
      (hpAt 3 (by omega) _ (by omega)).1 (hpAt 3 (by omega) _ (by omega)).2
      s3 (by rw [hm3, hm2, hm1]; exact hmP) hp3 (by rw [hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s5, hs5, hm5, hp5, hg5, he5, hz5⟩ :=
    exec_pairStep_add pEven 2 ptr strideReg pPtr pows (idx + stride + stride + stride + stride) stride (by omega) (by omega)
      (hpAt 4 (by omega) _ (by omega)).1 (hpAt 4 (by omega) _ (by omega)).2
      s4 (by rw [hm4, hm3, hm2, hm1]; exact hmP) hp4 (by rw [hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s6, hs6, hm6, hp6, hg6, ho6, hz6⟩ :=
    exec_pairStep_add pOdd 2 ptr strideReg pPtr pows (idx + stride + stride + stride + stride + stride) stride (by omega) (by omega)
      (hpAt 5 (by omega) _ (by omega)).1 (hpAt 5 (by omega) _ (by omega)).2
      s5 (by rw [hm5, hm4, hm3, hm2, hm1]; exact hmP) hp5 (by rw [hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s7, hs7, hm7, hp7, hg7, he7, hz7⟩ :=
    exec_pairStep_add pEven 3 ptr strideReg pPtr pows (idx + stride + stride + stride + stride + stride + stride) stride (by omega) (by omega)
      (hpAt 6 (by omega) _ (by omega)).1 (hpAt 6 (by omega) _ (by omega)).2
      s6 (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hmP) hp6 (by rw [hg6 _ hptrNe.symm, hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s8, hs8, hm8, hp8, hg8, ho8, hz8⟩ :=
    exec_pairStep_add pOdd 3 ptr strideReg pPtr pows (idx + stride + stride + stride + stride + stride + stride + stride) stride (by omega) (by omega)
      (hpAt 7 (by omega) _ (by omega)).1 (hpAt 7 (by omega) _ (by omega)).2
      s7 (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hmP) hp7 (by rw [hg7 _ hptrNe.symm, hg6 _ hptrNe.symm, hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  let vw := vec512UnpckLo64 (s8.readZmm pEven) (s8.readZmm pOdd)
  let vwq := vec512UnpckHi64 (s8.readZmm pEven) (s8.readZmm pOdd)
  let s9 := s8.setZmm wDst vw
  let s10 := s9.setZmm wqDst vwq
  have hs9 : ∃ ripF, execFlatSeq [.ext (.vpunpcklqdq wDst pEven pOdd), .ext (.vpunpckhqdq wqDst pEven pOdd)] s8 =
      .ok { s10 with rip := ripF } := by
    refine execFlatSeq_stepZ (execFlat_vpunpcklqdq wDst pEven pOdd s8) fun r1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq wqDst pEven pOdd { s9 with rip := r1 }
      rw [show ({ s9 with rip := r1 } : Avx512State).readZmm pEven = s8.readZmm pEven from readZmm_setZmm_ne s8 hwE.symm vw,
          show ({ s9 with rip := r1 } : Avx512State).readZmm pOdd  = s8.readZmm pOdd  from readZmm_setZmm_ne s8 hwO.symm vw] at h
      exact h) fun r2 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ s10 r2
  obtain ⟨ripF, hs9⟩ := hs9
  have hall : execFlatSeq (load8Pairs_add_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok { s10 with rip := ripF } := by
    unfold load8Pairs_add_zmm
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
        hs1 hs2') hs3) hs4) hs5) hs6) hs7) hs8) hs9
  have hEven8 : s8.readZmm pEven = s7.readZmm pEven := hz8 pEven hEO
  have hEven6 : s6.readZmm pEven = s5.readZmm pEven := hz6 pEven hEO
  have hEven4 : s4.readZmm pEven = s3.readZmm pEven := hz4 pEven hEO
  have hEven2 : s2.readZmm pEven = s1.readZmm pEven := hz2 pEven hEO
  have hOdd7  : s7.readZmm pOdd  = s6.readZmm pOdd  := hz7 pOdd hEO.symm
  have hOdd5  : s5.readZmm pOdd  = s4.readZmm pOdd  := hz5 pOdd hEO.symm
  have hOdd3  : s3.readZmm pOdd  = s2.readZmm pOdd  := hz3 pOdd hEO.symm
  refine ⟨_, hall,
    by simp [s10, s9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by simp only [s10, s9, setZmm_readReg, hp8]; congr 2; omega,
    fun g hg => by simp [s10, s9, hg8 _ hg, hg7 _ hg, hg6 _ hg, hg5 _ hg, hg4 _ hg, hg3 _ hg, hg2 _ hg, hg1 _ hg],
    ?_, ?_, ?_⟩
  · intro k
    have hl : ({ s10 with rip := ripF } : Avx512State).readZmm wDst = vw :=
      (readZmm_setZmm_ne s9 hwq vwq).trans (readZmm_setZmm_eq s8 wDst vw)
    rw [hl, lane64_vpunpcklqdq]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [hEven8, he7, hEven6, he5, hEven4, he3, hEven2, he1, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 1 => simp [ho8, hOdd7, ho6, hOdd5, ho4, hOdd3, ho2, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 2 => simp [hEven8, he7, hEven6, he5, hEven4, he3, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 3 => simp [ho8, hOdd7, ho6, hOdd5, ho4, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 4 => simp [hEven8, he7, hEven6, he5, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 5 => simp [ho8, hOdd7, ho6, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 6 => simp [hEven8, he7, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 7 => simp [ho8, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
  · intro k
    have hl : ({ s10 with rip := ripF } : Avx512State).readZmm wqDst = vwq :=
      readZmm_setZmm_eq s9 wqDst vwq
    rw [hl, lane64_vpunpckhqdq]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [hEven8, he7, hEven6, he5, hEven4, he3, hEven2, he1, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 1 => simp [ho8, hOdd7, ho6, hOdd5, ho4, hOdd3, ho2, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 2 => simp [hEven8, he7, hEven6, he5, hEven4, he3, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 3 => simp [ho8, hOdd7, ho6, hOdd5, ho4, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 4 => simp [hEven8, he7, hEven6, he5, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 5 => simp [ho8, hOdd7, ho6, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 6 => simp [hEven8, he7, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 7 => simp [ho8, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
  · intro z hzw hzwq hze hzo
    exact (readZmm_setZmm_ne s9 hzwq vwq).trans ((readZmm_setZmm_ne s8 hzw vw).trans
      ((hz8 z hzo).trans ((hz7 z hze).trans ((hz6 z hzo).trans ((hz5 z hze).trans
        ((hz4 z hzo).trans ((hz3 z hze).trans ((hz2 z hzo).trans (hz1 z hze)))))))))

theorem exec_load8Pairs_add_zmm (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR)
    (hptrNe : ptr ≠ strideReg) (hEO : pEven ≠ pOdd) (hwE : wDst ≠ pEven) (hwO : wDst ≠ pOdd)
    (hwq : wDst ≠ wqDst)
    (pPtr : Word) (pows : Array UInt64) (idx stride : Nat)
    (hs2 : 2 ≤ stride) (hp : idx + 8 * stride ≤ pows.size)
    (st : Avx512State) (hmP : MemArray st.core.memory pPtr pows)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * idx))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq (load8Pairs_add_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (idx + 8 * stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wDst) k =
        pows[idx + k.val * stride]'(by have := k.isLt; have := Nat.mul_le_mul_right stride (show k.val ≤ 7 by omega); omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wqDst) k =
        pows[idx + k.val * stride + 1]'(by have := k.isLt; have := Nat.mul_le_mul_right stride (show k.val ≤ 7 by omega); omega)) ∧
      (∀ z, z ≠ wDst → z ≠ wqDst → z ≠ pEven → z ≠ pOdd → st'.readZmm z = st.readZmm z) :=
  exec_load8Pairs_add_zmm_S (Pr := fun _ => True) wDst wqDst pEven pOdd ptr strideReg
    hptrNe hEO hwE hwO hwq pPtr pows idx stride hs2 hp (fun _ _ => ⟨trivial, trivial⟩) st hmP.toS hptr hstr

/-- 18-instruction zero-table 8-pair reverse strided twiddle loader (`sub ptr, strideReg`),
de-interleaving `pows[pos - k*stride]` into `wDst` and `pows[pos - k*stride + 1]` into `wqDst`,
and decrementing `ptr` by `8 * stride` limbs (for DIT)! -/
def load8Pairs_sub_zmm (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR) : List FlatInstr := [
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 0),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 0),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 1),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 1),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 2),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 2),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pEven pEven (Asm.mBase ptr 0) 3),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vinserti64x2Mem pOdd pOdd (Asm.mBase ptr 0) 3),
  .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg],
  .ext (.vpunpcklqdq wDst pEven pOdd),
  .ext (.vpunpckhqdq wqDst pEven pOdd)
]

private theorem exec_pairStep_sub {Pr : Nat → Prop} (zDst : Zmm) (imm : UInt8) (ptr strideReg : GPR)
    (pPtr : Word) (pows : Array UInt64) (pos stride : Nat)
    (hpos : pos + 2 ≤ pows.size) (hle : stride ≤ pos) (hno : 8 * pos < 2 ^ 64)
    (hp0 : Pr pos) (hp1 : Pr (pos + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows Pr)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * pos))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq [
        .ext (.vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm),
        .scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg]] st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (pos - stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      st'.readZmm zDst = vec512Insert128 (st.readZmm zDst)
        (Vec128.ofWords (pows[pos]'(by omega)) (pows[pos + 1]'(by omega))) imm ∧
      (∀ z, z ≠ zDst → st'.readZmm z = st.readZmm z) := by
  let v128 := Vec128.ofWords (pows[pos]'(by omega)) (pows[pos + 1]'(by omega))
  let st1 : Avx512State := { st.setZmm zDst (vec512Insert128 (st.readZmm zDst) v128 imm) with
    rip := st.rip + UInt64.ofNat (FlatInstr.ext (.vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm)).encode.length }
  let c2 := st1.core.setReg ptr (pPtr + UInt64.ofNat (8 * (pos - stride)))
  let st2 : Avx512State := { st1 with
    core := c2
    rip := st1.rip + UInt64.ofNat (FlatInstr.scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length
    flags := ByteEval.aluFlags .sub .w64 (pPtr + UInt64.ofNat (8 * pos)) (UInt64.ofNat (8 * stride)) }
  have h1 := execFlat_vinserti64x2Mem zDst zDst (Asm.mBase ptr 0) imm v128 st
    (by rw [mBase0_eval, hptr]; exact read128?_of_memArrayS hmP hpos hp0 hp1)
  have h2 : execFlat (.scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg])
      (FlatInstr.scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length st1 = .ok st2 := by
    have hx := exec_subRR ptr strideReg
      (FlatInstr.scalar { mn := .sub, w := .w64, form := .MR } [.reg ptr, .reg strideReg]).encode.length
      ⟨st1.core, st1.rip, st1.flags⟩
    rw [show st1.core.readReg ptr = pPtr + UInt64.ofNat (8 * pos) by simpa [st1] using hptr,
        show st1.core.readReg strideReg = UInt64.ofNat (8 * stride) by simpa [st1] using hstr,
        addr_sub_stride pPtr pos stride hle hno] at hx
    exact execFlat_scalar_of_byte hx
  refine ⟨st2, execFlatSeq_step h1 (execFlatSeq_step h2 (execFlatSeq_nil _)),
    by simp [st2, c2, st1, Core.setReg], by simp [st2, c2, LimbKernels.readReg_setReg], ?_, ?_, ?_⟩
  · intro g hg; simp [st2, c2, st1, LimbKernels.readReg_setReg, hg]
  · change st1.readZmm zDst = _; exact readZmm_setZmm_eq st zDst _
  · intro z hz; change st1.readZmm z = st.readZmm z; exact readZmm_setZmm_ne st hz _

theorem exec_load8Pairs_sub_zmm_S {Pr : Nat → Prop} (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR)
    (hptrNe : ptr ≠ strideReg) (hEO : pEven ≠ pOdd) (hwE : wDst ≠ pEven) (hwO : wDst ≠ pOdd)
    (hwq : wDst ≠ wqDst)
    (pPtr : Word) (pows : Array UInt64) (pos stride : Nat)
    (hposHi : pos + 2 ≤ pows.size) (hposLo : 8 * stride ≤ pos)
    (hPr : ∀ k < 8, Pr (pos - k * stride) ∧ Pr (pos - k * stride + 1))
    (st : Avx512State) (hmP : MemArrayS st.core.memory pPtr pows Pr)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * pos))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq (load8Pairs_sub_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (pos - 8 * stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wDst) k =
        pows[pos - k.val * stride]'(by have := k.isLt; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wqDst) k =
        pows[pos - k.val * stride + 1]'(by have := k.isLt; omega)) ∧
      (∀ z, z ≠ wDst → z ≠ wqDst → z ≠ pEven → z ≠ pOdd → st'.readZmm z = st.readZmm z) := by
  have hnoP := hmP.noWrap
  have hpAt : ∀ k < 8, ∀ a, a = pos - k * stride → Pr a ∧ Pr (a + 1) := fun k hk a ha => ha ▸ hPr k hk
  obtain ⟨s1, hs1, hm1, hp1, hg1, he1, hz1⟩ :=
    exec_pairStep_sub pEven 0 ptr strideReg pPtr pows pos stride (by omega) (by omega) (by omega)
      (hpAt 0 (by omega) _ (by omega)).1 (hpAt 0 (by omega) _ (by omega)).2 st hmP hptr hstr
  obtain ⟨s2, hs2', hm2, hp2, hg2, ho2, hz2⟩ :=
    exec_pairStep_sub pOdd 0 ptr strideReg pPtr pows (pos - stride) stride (by omega) (by omega) (by omega)
      (hpAt 1 (by omega) _ (by omega)).1 (hpAt 1 (by omega) _ (by omega)).2
      s1 (by rw [hm1]; exact hmP) hp1 (by rw [hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s3, hs3, hm3, hp3, hg3, he3, hz3⟩ :=
    exec_pairStep_sub pEven 1 ptr strideReg pPtr pows (pos - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 2 (by omega) _ (by omega)).1 (hpAt 2 (by omega) _ (by omega)).2
      s2 (by rw [hm2, hm1]; exact hmP) hp2 (by rw [hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s4, hs4, hm4, hp4, hg4, ho4, hz4⟩ :=
    exec_pairStep_sub pOdd 1 ptr strideReg pPtr pows (pos - stride - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 3 (by omega) _ (by omega)).1 (hpAt 3 (by omega) _ (by omega)).2
      s3 (by rw [hm3, hm2, hm1]; exact hmP) hp3 (by rw [hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s5, hs5, hm5, hp5, hg5, he5, hz5⟩ :=
    exec_pairStep_sub pEven 2 ptr strideReg pPtr pows (pos - stride - stride - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 4 (by omega) _ (by omega)).1 (hpAt 4 (by omega) _ (by omega)).2
      s4 (by rw [hm4, hm3, hm2, hm1]; exact hmP) hp4 (by rw [hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s6, hs6, hm6, hp6, hg6, ho6, hz6⟩ :=
    exec_pairStep_sub pOdd 2 ptr strideReg pPtr pows (pos - stride - stride - stride - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 5 (by omega) _ (by omega)).1 (hpAt 5 (by omega) _ (by omega)).2
      s5 (by rw [hm5, hm4, hm3, hm2, hm1]; exact hmP) hp5 (by rw [hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s7, hs7, hm7, hp7, hg7, he7, hz7⟩ :=
    exec_pairStep_sub pEven 3 ptr strideReg pPtr pows (pos - stride - stride - stride - stride - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 6 (by omega) _ (by omega)).1 (hpAt 6 (by omega) _ (by omega)).2
      s6 (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hmP) hp6 (by rw [hg6 _ hptrNe.symm, hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  obtain ⟨s8, hs8, hm8, hp8, hg8, ho8, hz8⟩ :=
    exec_pairStep_sub pOdd 3 ptr strideReg pPtr pows (pos - stride - stride - stride - stride - stride - stride - stride) stride (by omega) (by omega) (by omega)
      (hpAt 7 (by omega) _ (by omega)).1 (hpAt 7 (by omega) _ (by omega)).2
      s7 (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hmP) hp7 (by rw [hg7 _ hptrNe.symm, hg6 _ hptrNe.symm, hg5 _ hptrNe.symm, hg4 _ hptrNe.symm, hg3 _ hptrNe.symm, hg2 _ hptrNe.symm, hg1 _ hptrNe.symm]; exact hstr)
  let vw := vec512UnpckLo64 (s8.readZmm pEven) (s8.readZmm pOdd)
  let vwq := vec512UnpckHi64 (s8.readZmm pEven) (s8.readZmm pOdd)
  let s9 := s8.setZmm wDst vw
  let s10 := s9.setZmm wqDst vwq
  have hs9 : ∃ ripF, execFlatSeq [.ext (.vpunpcklqdq wDst pEven pOdd), .ext (.vpunpckhqdq wqDst pEven pOdd)] s8 =
      .ok { s10 with rip := ripF } := by
    refine execFlatSeq_stepZ (execFlat_vpunpcklqdq wDst pEven pOdd s8) fun r1 => ?_
    refine execFlatSeq_stepZ (by
      have h := execFlat_vpunpckhqdq wqDst pEven pOdd { s9 with rip := r1 }
      rw [show ({ s9 with rip := r1 } : Avx512State).readZmm pEven = s8.readZmm pEven from readZmm_setZmm_ne s8 hwE.symm vw,
          show ({ s9 with rip := r1 } : Avx512State).readZmm pOdd  = s8.readZmm pOdd  from readZmm_setZmm_ne s8 hwO.symm vw] at h
      exact h) fun r2 => ?_
    rw [setZmm_withRip]; exact execFlatSeq_nilZ s10 r2
  obtain ⟨ripF, hs9⟩ := hs9
  have hall : execFlatSeq (load8Pairs_sub_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok { s10 with rip := ripF } := by
    unfold load8Pairs_sub_zmm
    exact execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
      (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _ (execFlatSeq_append _ _
        hs1 hs2') hs3) hs4) hs5) hs6) hs7) hs8) hs9
  have hEven8 : s8.readZmm pEven = s7.readZmm pEven := hz8 pEven hEO
  have hEven6 : s6.readZmm pEven = s5.readZmm pEven := hz6 pEven hEO
  have hEven4 : s4.readZmm pEven = s3.readZmm pEven := hz4 pEven hEO
  have hEven2 : s2.readZmm pEven = s1.readZmm pEven := hz2 pEven hEO
  have hOdd7  : s7.readZmm pOdd  = s6.readZmm pOdd  := hz7 pOdd hEO.symm
  have hOdd5  : s5.readZmm pOdd  = s4.readZmm pOdd  := hz5 pOdd hEO.symm
  have hOdd3  : s3.readZmm pOdd  = s2.readZmm pOdd  := hz3 pOdd hEO.symm
  refine ⟨_, hall,
    by simp [s10, s9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1],
    by simp only [s10, s9, setZmm_readReg, hp8]; congr 2; omega,
    fun g hg => by simp [s10, s9, hg8 _ hg, hg7 _ hg, hg6 _ hg, hg5 _ hg, hg4 _ hg, hg3 _ hg, hg2 _ hg, hg1 _ hg],
    ?_, ?_, ?_⟩
  · intro k
    have hl : ({ s10 with rip := ripF } : Avx512State).readZmm wDst = vw :=
      (readZmm_setZmm_ne s9 hwq vwq).trans (readZmm_setZmm_eq s8 wDst vw)
    rw [hl, lane64_vpunpcklqdq]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [hEven8, he7, hEven6, he5, hEven4, he3, hEven2, he1, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 1 => simp [ho8, hOdd7, ho6, hOdd5, ho4, hOdd3, ho2, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 2 => simp [hEven8, he7, hEven6, he5, hEven4, he3, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 3 => simp [ho8, hOdd7, ho6, hOdd5, ho4, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 4 => simp [hEven8, he7, hEven6, he5, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 5 => simp [ho8, hOdd7, ho6, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 6 => simp [hEven8, he7, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 7 => simp [ho8, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
  · intro k
    have hl : ({ s10 with rip := ripF } : Avx512State).readZmm wqDst = vwq :=
      readZmm_setZmm_eq s9 wqDst vwq
    rw [hl, lane64_vpunpckhqdq]
    rcases k with ⟨kv, hkv⟩
    match kv with
    | 0 => simp [hEven8, he7, hEven6, he5, hEven4, he3, hEven2, he1, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 1 => simp [ho8, hOdd7, ho6, hOdd5, ho4, hOdd3, ho2, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]
    | 2 => simp [hEven8, he7, hEven6, he5, hEven4, he3, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 3 => simp [ho8, hOdd7, ho6, hOdd5, ho4, lane64_vinserti64x2_ofWords, u8_toNat_1, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 4 => simp [hEven8, he7, hEven6, he5, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 5 => simp [ho8, hOdd7, ho6, lane64_vinserti64x2_ofWords, u8_toNat_2, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 6 => simp [hEven8, he7, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
    | 7 => simp [ho8, lane64_vinserti64x2_ofWords, u8_toNat_3]; exact array_getElem_congr (by omega)
  · intro z hzw hzwq hze hzo
    exact (readZmm_setZmm_ne s9 hzwq vwq).trans ((readZmm_setZmm_ne s8 hzw vw).trans
      ((hz8 z hzo).trans ((hz7 z hze).trans ((hz6 z hzo).trans ((hz5 z hze).trans
        ((hz4 z hzo).trans ((hz3 z hze).trans ((hz2 z hzo).trans (hz1 z hze)))))))))

theorem exec_load8Pairs_sub_zmm (wDst wqDst pEven pOdd : Zmm) (ptr strideReg : GPR)
    (hptrNe : ptr ≠ strideReg) (hEO : pEven ≠ pOdd) (hwE : wDst ≠ pEven) (hwO : wDst ≠ pOdd)
    (hwq : wDst ≠ wqDst)
    (pPtr : Word) (pows : Array UInt64) (pos stride : Nat)
    (hposHi : pos + 2 ≤ pows.size) (hposLo : 8 * stride ≤ pos)
    (st : Avx512State) (hmP : MemArray st.core.memory pPtr pows)
    (hptr : st.core.readReg ptr = pPtr + UInt64.ofNat (8 * pos))
    (hstr : st.core.readReg strideReg = UInt64.ofNat (8 * stride)) :
    ∃ st', execFlatSeq (load8Pairs_sub_zmm wDst wqDst pEven pOdd ptr strideReg) st = .ok st' ∧
      st'.core.memory = st.core.memory ∧
      st'.core.readReg ptr = pPtr + UInt64.ofNat (8 * (pos - 8 * stride)) ∧
      (∀ g, g ≠ ptr → st'.core.readReg g = st.core.readReg g) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wDst) k =
        pows[pos - k.val * stride]'(by have := k.isLt; omega)) ∧
      (∀ k : Fin 8, lane64_512 (st'.readZmm wqDst) k =
        pows[pos - k.val * stride + 1]'(by have := k.isLt; omega)) ∧
      (∀ z, z ≠ wDst → z ≠ wqDst → z ≠ pEven → z ≠ pOdd → st'.readZmm z = st.readZmm z) :=
  exec_load8Pairs_sub_zmm_S (Pr := fun _ => True) wDst wqDst pEven pOdd ptr strideReg
    hptrNe hEO hwE hwO hwq pPtr pows pos stride hposHi hposLo (fun _ _ => ⟨trivial, trivial⟩) st hmP.toS hptr hstr

end IxCC.X86.IxMP.Avx512Macros
