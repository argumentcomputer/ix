import IxCCArgument.AccFfi.SafeStepsBridge
import IxCCArgument.AccFfi.StaticCheck
import IxCC.X86.IxMP.LimbKernels
import IxCC.X86.IxMP.AddMulKernels

/-!
# Concrete `AccFfi` Instantiation on Stage-1 Certified `IxMP` Kernels (`IxCCArgument.AccFfi.IxmpWitness`)

Instantiates the generic `SafeStepsExternContract` and proves kernel-checked
`checkCodeSafe = true` (`decide +kernel`, zero `native_decide`, zero `bv_decide`,
zero `sorry`) directly on ALL FOUR real hand-written Stage-1 x86-64 `IxMP` kernels
already certified in `IxCC.X86.IxMP.{LimbKernels, AddMulKernels}`:

1. **`ixmp_add_n`** (`isaMaskBase`, `maxStackBytes = 0`, refining `IxMP.Mpn.addW`);
2. **`ixmp_sub_n`** (`isaMaskBase`, `maxStackBytes = 0`, refining `IxMP.Mpn.subW`);
3. **`ixmp_addmul1_adx`** (`isaMaskAdxBmi2`, `maxStackBytes = 0`, refining `IxMP.Mpn.addMulRow`);
4. **`ixmp_addmul2_adx`** (`isaMaskAdxBmi2`, `maxStackBytes = 48`, refining `IxMP.Mpn.addMul2Row`).

Also proves negative `checkCodeSafe` controls (ISA gating rejects `ixmp_addmul1_adx` under
`isaMaskBase`; stack depth gating rejects `ixmp_addmul2_adx` under `maxStackBytes = 40`),
demonstrating concretely that existing hand-written assembly refinement proofs plug straight
into the generic `SafeStepsExternContract` with zero loop matcher and zero kernel enum!
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi.IxmpWitness

open IxCC.X86
open IxCC.X86.IxMP
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.AddMulKernels
open IxMP.Spec

/-- Convert `IxMP.LimbKernels.CalleeSavedPreserved` directly to generic `CalleeSavedOk`. -/
theorem calleeSavedOk_of_ixmp {c0 cF : Core} (h : CalleeSavedPreserved c0 cF) :
    CalleeSavedOk c0 cF :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Byte-range predicate `[base, base + n)` in 64-bit address space. -/
def inByteWindow (base : Word) (n : Nat) (a : Word) : Prop :=
  ∃ i < n, a = base + UInt64.ofNat i

/-! ## 1. `ixmp_add_n` (`isaMaskBase`, 0-byte stack frame, `IxMP.Mpn.addW`) -/

def ixmpAddNAbi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskBase
    ctRequired := true }

theorem ixmpAddNAbi_wf : ixmpAddNAbi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_add_n_bytes`! -/
theorem ixmp_add_n_codeSafe :
    checkCodeSafe ixmpAddNAbi addN_offRet ixmp_add_n_bytes = true := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_add_n`. -/
def ixmpAddNSpec (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    b.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    DisjointRanges dstPtr a.size bPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    MemArray st0.core.memory bPtr b ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = bPtr ∧
    st0.core.readReg .rcx = UInt64.ofNat a.size ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow bPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_add_n_bytes`!** -/
theorem ixmp_add_n_safeStepsContract (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) :
    SafeStepsExternContract (ixmpAddNSpec dstPtr aPtr bPtr dst a b) ixmp_add_n_bytes ixmpAddNAbi := by
  refine ⟨ixmpAddNAbi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszB, hdisjA, hdisjB, hmD, hwD, hmA, hmB,
    hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩ :=
    ixmp_add_n_spec textBase dstPtr aPtr bPtr retAddr dst a b st0
      hszD hszB hdisjA hdisjB hrip0 hmD hwD hmA hmB hrdi hrsi hrdx hrcx
      hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩⟩

/-- Canonical alias for `ixmp_add_n_safeStepsContract`. -/
abbrev ixmpAddNContract := @ixmp_add_n_safeStepsContract

/-! ## 1b. Concrete Non-Vacuity Witness for `linked_extern_elf_sound` (`P1-1` Closure) -/

private def nonvacDstPtr : Word := 0x500000
private def nonvacAPtr   : Word := 0x501000
private def nonvacBPtr   : Word := 0x502000
private def nonvacRspCall : Word := 0x600008
private def nonvacDst : Array UInt64 := #[0]
private def nonvacA   : Array UInt64 := #[3]
private def nonvacB   : Array UInt64 := #[4]

/-- Concrete caller memory with `a = #[3]` at `0x501000`, `b = #[4]` at `0x502000`,
`dst = #[0]` at `0x500000`, readable everywhere, and writable strictly on
`[dstPtr, dstPtr + 8) ∪ [rspCall - 8, rspCall)`. -/
private def nonvacMemCall : Memory :=
  let base : Memory :=
    { bytes := fun _ => 0
      readable := fun _ => true
      writable := fun addr =>
        decide ((addr - nonvacDstPtr).toNat < 8) ||
        decide ((addr - (nonvacRspCall - 8)).toNat < 8) }
  ((base.write64 nonvacDstPtr 0).write64 nonvacAPtr 3).write64 nonvacBPtr 4

private def nonvacStCall (ripCall : Word) : ByteEval.State :=
  let regs := ((((Registers.zero.set .rdi nonvacDstPtr).set .rsi nonvacAPtr).set .rdx nonvacBPtr).set
    .rcx 1).set .rsp nonvacRspCall
  { core := { registers := regs, memory := nonvacMemCall, xmms := XMMRegisters.zero }
    rip := ripCall
    flags := {} }

private theorem read64_eq_of_bytes_eq {m₁ m₂ : Memory} (hb : m₁.bytes = m₂.bytes) (p : Word) :
    m₁.read64 p = m₂.read64 p := by
  unfold Memory.read64 Memory.read Width.bytes
  have go : ∀ n, m₁.readLittle p n = m₂.readLittle p n := by
    intro n; induction n with
    | zero => rfl
    | succ k ih => simp only [Memory.readLittle, ih, hb]
  exact go 8

private theorem memArray_of_writableSub {m₁ m₂ : Memory} {base : Word} {arr : Array UInt64}
    (hsub : MemWritableSub m₁ m₂) (hm : MemArray m₁ base arr) :
    MemArray m₂ base arr := by
  refine ⟨hm.aligned, hm.noWrap, ?_, ?_⟩
  · intro k hk; rw [← hsub.2.1]; exact hm.readable k hk
  · intro i hi
    rw [read64_eq_of_bytes_eq hsub.1.symm]
    exact hm.matchesLimbs i hi

private theorem nonvac_bytes_write64_disjoint (m : Memory) (p q : Word) (v : Word)
    (hsep : ∀ i < 8, ∀ j < 8, p + UInt64.ofNat i ≠ q + UInt64.ofNat j) :
    (m.write64 q v).read64 p = m.read64 p := by
  unfold Memory.read64 Memory.read Width.bytes
  have go : ∀ n, n ≤ 8 → (m.write64 q v).readLittle p n = m.readLittle p n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ k ih =>
        simp only [Memory.readLittle, ih (by omega)]
        rw [Memory.write64_bytes_outside m q v (p + UInt64.ofNat k) (fun j hj => hsep k (by omega) j hj)]
  exact go 8 (Nat.le_refl _)

private theorem nonvac_window_sep (p q : Word)
    (hlo : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 < 2 ^ 64) :
    ∀ i < 8, ∀ j < 8, p + UInt64.ofNat i ≠ q + UInt64.ofNat j := by
  intro i hi j hj heq
  have htn := congrArg UInt64.toNat heq
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show q.toNat + j < 2 ^ 64 by omega)] at htn
  omega

/-- **Zero-hypothesis return-slot satisfiability lemma (`P1-1`)**:
proves concretely on `nonvacStCall` that `hwPush`, `hrPush`, `ixmpAddNSpec.pre` on
`stMasked`, `FootprintPermOk` on `stMasked`, and `post` monotonicity ALL hold simultaneously,
mechanically ruling out any return-slot footprint contradiction! -/
theorem ixmp_add_n_return_slot_satisfiable (textBase ripCall : Word) :
    let stCall := nonvacStCall ripCall
    Memory.rangeAllowed stCall.core.memory.writable (stCall.core.readReg .rsp - 8) 8 = true ∧
    Memory.rangeAllowed stCall.core.memory.readable (stCall.core.readReg .rsp - 8) 8 = true ∧
    ∀ memPush,
      stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memPush →
      let stCalleeEntry : ByteEval.State :=
        { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memPush }
          rip := textBase
          flags := stCall.flags }
      let stMasked : ByteEval.State :=
        maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)
      (ixmpAddNSpec nonvacDstPtr nonvacAPtr nonvacBPtr nonvacDst nonvacA nonvacB).pre
        textBase (stCall.rip + 5) stMasked ∧
      FootprintPermOk (ixmpAddNSpec nonvacDstPtr nonvacAPtr nonvacBPtr nonvacDst nonvacA nonvacB) stMasked ∧
      (∀ sF₁ sF₂, StateWritableSub sF₁ sF₂ →
        (ixmpAddNSpec nonvacDstPtr nonvacAPtr nonvacBPtr nonvacDst nonvacA nonvacB).post stMasked sF₁ →
        (ixmpAddNSpec nonvacDstPtr nonvacAPtr nonvacBPtr nonvacDst nonvacA nonvacB).post stCalleeEntry sF₂) := by
  dsimp only
  have hrspEq : (nonvacStCall ripCall).core.readReg .rsp = nonvacRspCall := by
    simp [nonvacStCall, Core.readReg, Registers.set]
  have hmemWritable : (nonvacStCall ripCall).core.memory.writable =
      fun addr => decide ((addr - nonvacDstPtr).toNat < 8) ||
        decide ((addr - (nonvacRspCall - 8)).toNat < 8) := by
    simp only [nonvacStCall, nonvacMemCall, Memory.write64, Memory.write, Stream.writeLittle_writable]
  have hmemReadable : (nonvacStCall ripCall).core.memory.readable = fun _ => true := by
    simp only [nonvacStCall, nonvacMemCall, Memory.write64, Memory.write, Stream.writeLittle_readable]
  have hwPush : Memory.rangeAllowed (nonvacStCall ripCall).core.memory.writable
      ((nonvacStCall ripCall).core.readReg .rsp - 8) 8 = true := by
    rw [hrspEq, hmemWritable]
    decide +kernel
  have hrPush : Memory.rangeAllowed (nonvacStCall ripCall).core.memory.readable
      ((nonvacStCall ripCall).core.readReg .rsp - 8) 8 = true := by
    rw [hrspEq, hmemReadable]
    decide +kernel
  refine ⟨hwPush, hrPush, ?_⟩
  intro memPush hpushOk
  have hpushEq : memPush = (nonvacStCall ripCall).core.memory.write64 (nonvacRspCall - 8) (ripCall + 5) := by
    unfold Memory.write64? Memory.write? at hpushOk
    rw [hrspEq] at hpushOk
    have hwPush' : Memory.rangeAllowed (nonvacStCall ripCall).core.memory.writable
        (nonvacRspCall - 8) Width.w64.bytes = true := by
      simpa [hrspEq, Width.bytes] using hwPush
    simp only [hwPush', ↓reduceIte, Except.ok.injEq] at hpushOk
    exact hpushOk.symm
  have hmpReadable : memPush.readable = fun _ => true := by
    rw [hpushEq, Memory.write64_readable, hmemReadable]
  have hmpWritable : memPush.writable =
      fun addr => decide ((addr - nonvacDstPtr).toNat < 8) ||
        decide ((addr - (nonvacRspCall - 8)).toNat < 8) := by
    rw [hpushEq, Memory.write64_writable, hmemWritable]
  -- Check `read64` values on `memPush` for dst, a, b (all disjoint from each other and from rspCall - 8)
  have hsep_d_a := nonvac_window_sep nonvacDstPtr nonvacAPtr (by decide) (by decide) (by decide)
  have hsep_d_b := nonvac_window_sep nonvacDstPtr nonvacBPtr (by decide) (by decide) (by decide)
  have hsep_a_b := nonvac_window_sep nonvacAPtr nonvacBPtr (by decide) (by decide) (by decide)
  have hsep_d_r := nonvac_window_sep nonvacDstPtr (nonvacRspCall - 8) (by decide) (by decide) (by decide)
  have hsep_a_r := nonvac_window_sep nonvacAPtr (nonvacRspCall - 8) (by decide) (by decide) (by decide)
  have hsep_b_r := nonvac_window_sep nonvacBPtr (nonvacRspCall - 8) (by decide) (by decide) (by decide)
  have hreadD : memPush.read64 nonvacDstPtr = 0 := by
    rw [hpushEq]
    change (nonvacMemCall.write64 (nonvacRspCall - 8) (ripCall + 5)).read64 nonvacDstPtr = 0
    rw [nonvac_bytes_write64_disjoint _ _ _ _ hsep_d_r]
    unfold nonvacMemCall
    rw [nonvac_bytes_write64_disjoint _ _ _ _ hsep_d_b,
        nonvac_bytes_write64_disjoint _ _ _ _ hsep_d_a,
        Memory.read64_write64]
  have hreadA : memPush.read64 nonvacAPtr = 3 := by
    rw [hpushEq]
    change (nonvacMemCall.write64 (nonvacRspCall - 8) (ripCall + 5)).read64 nonvacAPtr = 3
    rw [nonvac_bytes_write64_disjoint _ _ _ _ hsep_a_r]
    unfold nonvacMemCall
    rw [nonvac_bytes_write64_disjoint _ _ _ _ hsep_a_b,
        Memory.read64_write64]
  have hreadB : memPush.read64 nonvacBPtr = 4 := by
    rw [hpushEq]
    change (nonvacMemCall.write64 (nonvacRspCall - 8) (ripCall + 5)).read64 nonvacBPtr = 4
    rw [nonvac_bytes_write64_disjoint _ _ _ _ hsep_b_r]
    unfold nonvacMemCall
    rw [Memory.read64_write64]
  have hmaD : MemArray (maskReturnSlotMem memPush (nonvacRspCall - 8)) nonvacDstPtr nonvacDst := by
    refine ⟨by decide, by decide, fun _ _ => by simp [maskReturnSlotMem, hmpReadable], fun i hi => ?_⟩
    have hi0 : i = 0 := by simp [nonvacDst] at hi; omega
    subst hi0
    rw [read64_eq_of_bytes_eq (m₁ := maskReturnSlotMem memPush (nonvacRspCall - 8)) (m₂ := memPush) rfl]
    simpa [nonvacDst] using hreadD
  have hmaA : MemArray (maskReturnSlotMem memPush (nonvacRspCall - 8)) nonvacAPtr nonvacA := by
    refine ⟨by decide, by decide, fun _ _ => by simp [maskReturnSlotMem, hmpReadable], fun i hi => ?_⟩
    have hi0 : i = 0 := by simp [nonvacA] at hi; omega
    subst hi0
    rw [read64_eq_of_bytes_eq (m₁ := maskReturnSlotMem memPush (nonvacRspCall - 8)) (m₂ := memPush) rfl]
    simpa [nonvacA] using hreadA
  have hmaB : MemArray (maskReturnSlotMem memPush (nonvacRspCall - 8)) nonvacBPtr nonvacB := by
    refine ⟨by decide, by decide, fun _ _ => by simp [maskReturnSlotMem, hmpReadable], fun i hi => ?_⟩
    have hi0 : i = 0 := by simp [nonvacB] at hi; omega
    subst hi0
    rw [read64_eq_of_bytes_eq (m₁ := maskReturnSlotMem memPush (nonvacRspCall - 8)) (m₂ := memPush) rfl]
    simpa [nonvacB] using hreadB
  have hmwD : MemWritable (maskReturnSlotMem memPush (nonvacRspCall - 8)) nonvacDstPtr nonvacA.size := by
    intro k hk
    have hk8 : k < 8 := by simp [nonvacA] at hk; omega
    have hnotSlot : inReturnSlotBool (nonvacRspCall - 8) (nonvacDstPtr + UInt64.ofNat k) = false := by
      cases hb : inReturnSlotBool (nonvacRspCall - 8) (nonvacDstPtr + UInt64.ofNat k)
      · rfl
      · exfalso
        obtain ⟨j, hj, heq⟩ := (inReturnSlotBool_eq_true_iff _ _).mp hb
        exact hsep_d_r k hk8 j hj heq
    have hinDst : ((nonvacDstPtr + UInt64.ofNat k) - nonvacDstPtr).toNat < 8 := by
      have hsub : nonvacDstPtr + UInt64.ofNat k - nonvacDstPtr = UInt64.ofNat k := by
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
        grind
      rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hk8
    simp [maskReturnSlotMem, hnotSlot, hmpWritable, hinDst]
  refine ⟨?_, ?_, ?_⟩
  · -- `ixmpAddNSpec.pre ... stMasked`
    refine ⟨rfl, rfl, Or.inl (by decide), Or.inl (by decide), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [maskReturnSlotState, hrspEq] using hmaD
    · simpa [maskReturnSlotState, hrspEq] using hmwD
    · simpa [maskReturnSlotState, hrspEq] using hmaA
    · simpa [maskReturnSlotState, hrspEq] using hmaB
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set]
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set]
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set]
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set, nonvacA]
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set, nonvacRspCall]
    · simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set, nonvacRspCall]
    · left
      simp [maskReturnSlotState, nonvacStCall, Core.readReg, Core.setReg, Registers.set,
        nonvacDstPtr, nonvacRspCall, nonvacA]
  · -- `FootprintPermOk ... stMasked` (return slot `[rspEntry, rspEntry+8)` is masked unwritable!)
    refine ⟨fun a _ => by simp [maskReturnSlotState, maskReturnSlotMem, hmpReadable], fun a hw => ?_⟩
    simp only [maskReturnSlotState, maskReturnSlotMem, hrspEq, hmpWritable] at hw
    by_cases hslot : inReturnSlotBool (nonvacRspCall - 8) a = true
    · simp [hslot] at hw
    · simp only [hslot, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hw
      rcases hw with hdst | hr
      · refine ⟨(a - nonvacDstPtr).toNat, by simp [nonvacA]; omega, ?_⟩
        rw [UInt64.ofNat_toNat]
        apply UInt64.toBitVec_inj.mp
        simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
        grind
      · exfalso
        exact hslot (by unfold inReturnSlotBool; simp [hr])
  · -- `post` monotonicity under `StateWritableSub`
    intro sF₁ sF₂ hsub ⟨dst', hsz, hrax, hnat, hmD, hmA, hmB⟩
    have hraxEq : sF₂.core.readReg .rax = sF₁.core.readReg .rax :=
      (congrFun hsub.1.1 .rax).symm
    exact ⟨dst', hsz, by rwa [hraxEq], by rwa [hraxEq],
      memArray_of_writableSub hsub.1.2.2 hmD,
      memArray_of_writableSub hsub.1.2.2 hmA,
      memArray_of_writableSub hsub.1.2.2 hmB⟩

/-- **Concrete Non-Vacuity Witness (`ixmp_add_n_linked_extern_nonvac`, closes `P1-1`)**:
directly instantiates `linked_extern_elf_sound` on `IxmpWitness.ixmpAddNContract` for real
`ixmp_add_n_bytes` with concrete inputs `a = #[3], b = #[4], dst = #[0]`, proving that
the execution obligation of `linked_extern_elf_sound` is genuinely satisfiable (zero
return-slot footprint contradiction!) and produces `natOfWindow dst' 0 1 + rax * 2^64 = 7`,
`rsp = 0x600008`, preserved callee-saved regs, and untouched return slot! -/
theorem ixmp_add_n_linked_extern_nonvac
    {input : Exe.LinkedInput} {cert : Exe.CertifiedLinked input}
    (hcert : Exe.writeLinkedChecked input = .ok cert)
    {targetOff : Nat} {r : ELFRead.Relocation}
    (hsym : cert.unit.symbols.lookup "ixmp_add_n" = some targetOff)
    (hblobSlice : ELFRead.slice cert.unit.mergedText targetOff ixmp_add_n_bytes.size = some ixmp_add_n_bytes)
    (hblobBound : targetOff + ixmp_add_n_bytes.size < 2 ^ 64)
    (hrMem : r ∈ cert.unit.relocations)
    (hrSym : ("ixmp_add_n").toUTF8 = r.symbolName)
    (hrAdd : r.addend = -4) (hrPos : 0 < r.offset)
    (hcallOpcode : cert.unit.mergedText[r.offset - 1]? = some 0xE8)
    (hcallBound : r.offset + 4 < 2 ^ 64) :
    ∃ (calleeFuel : Nat) (stCall stCalleeEntry stAfter : ByteEval.State) (dst' : Array UInt64),
      ByteEval.step cert.unit.mergedText 0x400000 stCall = .ok stCalleeEntry ∧
      ByteEval.run cert.unit.mergedText 0x400000 (1 + calleeFuel) stCall = .ok stAfter ∧
      Spec.specRun cert.unit.mergedText 0x400000 (1 + calleeFuel) (Spec.SpecState.ofByte stCall) =
        .ok (Spec.SpecState.ofByte stAfter) ∧
      stAfter.rip = stCall.rip + 5 ∧
      stAfter.core.readReg .rsp = nonvacRspCall ∧
      CalleeSavedOk stCall.core stAfter.core ∧
      (∀ i < 8, stAfter.core.memory.bytes ((nonvacRspCall - 8) + UInt64.ofNat i) =
        stCalleeEntry.core.memory.bytes ((nonvacRspCall - 8) + UInt64.ofNat i)) ∧
      dst'.size = 1 ∧
      (stAfter.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 1 + (stAfter.core.readReg .rax).toNat * (2 ^ 64) ^ 1 = 7 ∧
      MemArray stAfter.core.memory nonvacDstPtr dst' := by
  have hlink :=
    linked_extern_elf_sound hcert hsym hblobSlice hblobBound
      (ixmpAddNContract nonvacDstPtr nonvacAPtr nonvacBPtr nonvacDst nonvacA nonvacB)
      hrMem hrSym hrAdd hrPos hcallOpcode hcallBound
  let ripCall : Word := (0x400000 : Word) + UInt64.ofNat (r.offset - 1)
  let stCall := nonvacStCall ripCall
  obtain ⟨hwPush, hrPush, hobl⟩ :=
    ixmp_add_n_return_slot_satisfiable ((0x400000 : Word) + UInt64.ofNat targetOff) ripCall
  obtain ⟨calleeFuel, stCalleeEntry, stAfter, hstep, hrun, hspec, hripF, hrspF, hcsF,
    _, _, _, hretSlot, dst', hszF, hraxLe, hnat, hmDF, _, _⟩ :=
    hlink.2.2.2.2 0x400000 stCall rfl hwPush hrPush hobl
  have hrspCall : stCall.core.readReg .rsp = nonvacRspCall := by
    simp [stCall, nonvacStCall, Core.readReg, Registers.set]
  have hsum7 : natOfWindow nonvacA 0 nonvacA.size + natOfWindow nonvacB 0 nonvacA.size = 7 := by
    decide +kernel
  rw [hrspCall] at hrspF hretSlot
  rw [hsum7] at hnat
  exact ⟨calleeFuel, stCall, stCalleeEntry, stAfter, dst', hstep, hrun, hspec, hripF,
    hrspF, hcsF, hretSlot, hszF, hraxLe, hnat, hmDF⟩

/-! ## 2. `ixmp_sub_n` (`isaMaskBase`, 0-byte stack frame, `IxMP.Mpn.subW`) -/

def ixmpSubNAbi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskBase
    ctRequired := true }

theorem ixmpSubNAbi_wf : ixmpSubNAbi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_sub_n_bytes`! -/
theorem ixmp_sub_n_codeSafe :
    checkCodeSafe ixmpSubNAbi subN_offRet ixmp_sub_n_bytes = true := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_sub_n`. -/
def ixmpSubNSpec (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    b.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    DisjointRanges dstPtr a.size bPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    MemArray st0.core.memory bPtr b ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = bPtr ∧
    st0.core.readReg .rcx = UInt64.ofNat a.size ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow bPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      (stF.core.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a ∧
      MemArray stF.core.memory bPtr b

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_sub_n_bytes`!** -/
theorem ixmp_sub_n_safeStepsContract (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64) :
    SafeStepsExternContract (ixmpSubNSpec dstPtr aPtr bPtr dst a b) ixmp_sub_n_bytes ixmpSubNAbi := by
  refine ⟨ixmpSubNAbi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszB, hdisjA, hdisjB, hmD, hwD, hmA, hmB,
    hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩ :=
    ixmp_sub_n_spec textBase dstPtr aPtr bPtr retAddr dst a b st0
      hszD hszB hdisjA hdisjB hrip0 hmD hwD hmA hmB hrdi hrsi hrdx hrcx
      hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hraxLe, hnat, hmDF, hmAF, hmBF⟩⟩

/-! ## 3. `ixmp_addmul1_adx` (`isaMaskAdxBmi2`, 0-byte stack frame, `IxMP.Mpn.addMulRow`) -/

def ixmpAddMul1Abi : ExternAbi :=
  { regArity := 4
    argRegMask := 0x0F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := isaMaskAdxBmi2
    ctRequired := true }

theorem ixmpAddMul1Abi_wf : ixmpAddMul1Abi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_addmul1_adx_bytes`! -/
theorem ixmp_addmul1_adx_codeSafe :
    checkCodeSafe ixmpAddMul1Abi am1_offRet ixmp_addmul1_adx_bytes = true := by
  decide +kernel

/-- Negative ISA-gating control: `ixmp_addmul1_adx_bytes` (uses BMI2 `mulx` + ADX `adcx`/`adox`)
is rejected fail-closed under `isaMaskBase`! -/
theorem ixmp_addmul1_adx_rejected_on_base_isa :
    checkCodeSafe { ixmpAddMul1Abi with isaFeatureMask := isaMaskBase }
      am1_offRet ixmp_addmul1_adx_bytes = false := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_addmul1_adx`. -/
def ixmpAddMul1Spec (dstPtr aPtr m : Word) (dst a : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size ∧
    DisjointRanges dstPtr a.size aPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr a.size ∧
    MemArray st0.core.memory aPtr a ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = UInt64.ofNat a.size ∧
    st0.core.readReg .rcx = m ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    (dstPtr.toNat + 8 * a.size ≤ (st0.core.readReg .rsp).toNat ∨
     (st0.core.readReg .rsp).toNat + 8 ≤ dstPtr.toNat)
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp) 8 addr
  writeFootprint _st0 addr :=
    inByteWindow dstPtr (8 * a.size) addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size ∧
      natOfWindow dst' 0 a.size + (stF.core.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_addmul1_adx_bytes`!** -/
theorem ixmp_addmul1_adx_safeStepsContract (dstPtr aPtr m : Word) (dst a : Array UInt64) :
    SafeStepsExternContract (ixmpAddMul1Spec dstPtr aPtr m dst a)
      ixmp_addmul1_adx_bytes ixmpAddMul1Abi := by
  refine ⟨ixmpAddMul1Abi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hdisj, hmD, hwD, hmA, hrdi, hrsi, hrdx, hrcx, hrspAl, hrspNo, hrspDisj⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hnat, hmDF, hmAF⟩ :=
    ixmp_addmul1_adx_spec textBase dstPtr aPtr m retAddr dst a st0
      hszD hdisj hrip0 hmD hwD hmA hrdi hrsi hrdx hrcx hrspAl hrspNo hrspDisj hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hnat, hmDF, hmAF⟩⟩

/-! ## 4. `ixmp_addmul2_adx` (`isaMaskAdxBmi2`, 48-byte stack frame, `IxMP.Mpn.addMul2Row`) -/

def ixmpAddMul2Abi : ExternAbi :=
  { regArity := 5
    argRegMask := 0x1F
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 48
    isaFeatureMask := isaMaskAdxBmi2
    ctRequired := true }

theorem ixmpAddMul2Abi_wf : ixmpAddMul2Abi.wfBool = true := by decide +kernel

/-- Kernel-checked `checkCodeSafe = true` directly on real `ixmp_addmul2_adx_bytes`
(6 callee-saved pushes = 48 B peak depth, balanced to 0 at `am2_offRet`)! -/
theorem ixmp_addmul2_adx_codeSafe :
    checkCodeSafe ixmpAddMul2Abi am2_offRet ixmp_addmul2_adx_bytes = true := by
  decide +kernel

/-- Negative stack-bound control: `ixmp_addmul2_adx_bytes` (requires 48 B for 6 callee-saved
pushes) is rejected fail-closed under `maxStackBytes = 40`! -/
theorem ixmp_addmul2_adx_rejected_under_40B_stack :
    checkCodeSafe { ixmpAddMul2Abi with maxStackBytes := 40 }
      am2_offRet ixmp_addmul2_adx_bytes = false := by
  decide +kernel

/-- Generic `ExternSpec` for `ixmp_addmul2_adx`. -/
def ixmpAddMul2Spec (dstPtr aPtr m0 m1 : Word) (dst a stkInit : Array UInt64) : ExternSpec where
  pre _textBase _retAddr st0 :=
    dst.size = a.size + 2 ∧
    stkInit.size = 6 ∧
    DisjointRanges dstPtr (a.size + 2) aPtr a.size ∧
    MemArray st0.core.memory dstPtr dst ∧
    MemWritable st0.core.memory dstPtr (a.size + 2) ∧
    MemArray st0.core.memory aPtr a ∧
    st0.core.readReg .rdi = dstPtr ∧
    st0.core.readReg .rsi = aPtr ∧
    st0.core.readReg .rdx = UInt64.ofNat a.size ∧
    st0.core.readReg .rcx = m0 ∧
    st0.core.readReg .r8 = m1 ∧
    48 ≤ (st0.core.readReg .rsp).toNat ∧
    (st0.core.readReg .rsp).toNat % 8 = 0 ∧
    (st0.core.readReg .rsp).toNat + 8 ≤ 2 ^ 64 ∧
    MemArray st0.core.memory (st0.core.readReg .rsp - 48) stkInit ∧
    MemWritable st0.core.memory (st0.core.readReg .rsp - 48) 6 ∧
    DisjointRanges dstPtr (a.size + 2) (st0.core.readReg .rsp - 48) 7 ∧
    DisjointRanges (st0.core.readReg .rsp - 48) 6 aPtr a.size
  readFootprint st0 addr :=
    inByteWindow dstPtr (8 * (a.size + 2)) addr ∨
    inByteWindow aPtr (8 * a.size) addr ∨
    inByteWindow (st0.core.readReg .rsp - 48) 56 addr
  writeFootprint st0 addr :=
    inByteWindow dstPtr (8 * (a.size + 2)) addr ∨
    inByteWindow (st0.core.readReg .rsp - 48) 48 addr
  post _st0 stF :=
    ∃ dst' : Array UInt64,
      dst'.size = a.size + 2 ∧
      natOfWindow dst' 0 (a.size + 2) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      stF.core.readReg .rax = limbAt dst' (a.size + 1) ∧
      MemArray stF.core.memory dstPtr dst' ∧
      MemArray stF.core.memory aPtr a

/-- **Generic `SafeStepsExternContract` instantiation for real `ixmp_addmul2_adx_bytes`!** -/
theorem ixmp_addmul2_adx_safeStepsContract (dstPtr aPtr m0 m1 : Word)
    (dst a stkInit : Array UInt64) :
    SafeStepsExternContract (ixmpAddMul2Spec dstPtr aPtr m0 m1 dst a stkInit)
      ixmp_addmul2_adx_bytes ixmpAddMul2Abi := by
  refine ⟨ixmpAddMul2Abi_wf, by decide +kernel, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre
  obtain ⟨hszD, hszStk, hdisj, hmD, hwD, hmA, hrdi, hrsi, hrdx, hrcx, hr8,
    hrspLo, hrspAl, hrspNo, hmStk, hwStk, hdisjStkD, hdisjStkA⟩ := hpre
  obtain ⟨fuel, stF, dst', hspec, hripF, hrspF, hcsF, hszF, hnat, hrax, hmDF, hmAF⟩ :=
    ixmp_addmul2_adx_spec textBase dstPtr aPtr m0 m1 retAddr dst a stkInit st0
      hszD hszStk hdisj hrip0 hmD hwD hmA hrdi hrsi hrdx hrcx hr8
      hrspLo hrspAl hrspNo hmStk hwStk hdisjStkD hdisjStkA hret0
  exact ⟨fuel, stF, hspec, hripF, hrspF, calleeSavedOk_of_ixmp hcsF,
    ⟨dst', hszF, hnat, hrax, hmDF, hmAF⟩⟩

/-! ## 5. Canonical `AccFfiClaim` Constructors for the 4 Proved `IxMP` Kernels -/

/-- Domain-tagged 64-byte `B2M16` address helper for deterministic spec/theorem commitments. -/
def domainAddr64 (tag : String) : Address :=
  ⟨(IxCC.Crypto.B2M16.AddressV1.b2m16Pure tag.toUTF8).hash⟩

theorem domainAddr64_size (tag : String) : (domainAddr64 tag).hash.size = 64 :=
  IxCC.Crypto.B2M16.AddressV1.b2m16Pure_size tag.toUTF8

def mkIxmpAddNClaim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addW"
    symbolName := "ixmp_add_n"
    codeHash64 := codeHash64Of ixmp_add_n_bytes
    retOffset := addN_offRet
    abi := ixmpAddNAbi
    specDigest := domainAddr64 "ixmp.contract.ixmp_add_n_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.LimbKernels.ixmp_add_n_spec" }

def mkIxmpSubNClaim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.subW"
    symbolName := "ixmp_sub_n"
    codeHash64 := codeHash64Of ixmp_sub_n_bytes
    retOffset := subN_offRet
    abi := ixmpSubNAbi
    specDigest := domainAddr64 "ixmp.contract.ixmp_sub_n_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.LimbKernels.ixmp_sub_n_spec" }

def mkIxmpAddMul1Claim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addMulRow"
    symbolName := "ixmp_addmul1_adx"
    codeHash64 := codeHash64Of ixmp_addmul1_adx_bytes
    retOffset := am1_offRet
    abi := ixmpAddMul1Abi
    specDigest := domainAddr64 "ixmp.contract.ixmp_addmul1_adx_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.AddMulKernels.ixmp_addmul1_adx_spec" }

def mkIxmpAddMul2Claim : AccFfiClaim :=
  { specConstAddr := domainAddr64 "ixmp.spec.IxMP.Mpn.addMul2Row"
    symbolName := "ixmp_addmul2_adx"
    codeHash64 := codeHash64Of ixmp_addmul2_adx_bytes
    retOffset := am2_offRet
    abi := ixmpAddMul2Abi
    specDigest := domainAddr64 "ixmp.contract.ixmp_addmul2_adx_safeStepsContract"
    roleBinding := domainAddr64 "ixmp.roleBinding.v0.6"
    refinementTheoremAddr := domainAddr64 "IxCC.X86.IxMP.AddMulKernels.ixmp_addmul2_adx_spec" }

theorem mkIxmpAddNClaim_wf : mkIxmpAddNClaim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddNAbi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpSubNClaim_wf : mkIxmpSubNClaim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpSubNAbi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpAddMul1Claim_wf : mkIxmpAddMul1Claim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddMul1Abi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

theorem mkIxmpAddMul2Claim_wf : mkIxmpAddMul2Claim.wf := by
  refine ⟨domainAddr64_size _, by decide +kernel, codeHash64Of_size _, by decide +kernel,
    (externAbi_wfBool_eq_true_iff _).mp ixmpAddMul2Abi_wf,
    domainAddr64_size _, domainAddr64_size _, domainAddr64_size _⟩

end IxCC.Argument.AccFfi.IxmpWitness
