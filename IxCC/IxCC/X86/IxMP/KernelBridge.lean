import IxCC.X86.SafeSteps
import IxCC.X86.IxMP.CertBlobs
import IxCC.X86.IxMP.LimbKernels
import IxCC.X86.IxMP.AddMulKernels
import IxCC.X86.IxMP.NttScalarKernels
import IxCC.X86.IxMP.NttAvx512Pointwise
import IxCC.X86.IxMP.NttAvx512Kernels

/-!
# Certified `SafeSteps` Bridge for All 16 `IxMP` Assembly Kernels (`IxCC.X86.IxMP.KernelBridge`)

Connects the 16 machine-code-proved `IxCC.X86.IxMP` body theorems (`LimbKernels`,
`AddMulKernels`, `NttScalarKernels`, `NttAvx512Pointwise`, `NttAvx512Kernels`) directly
to `IxCC.X86.Stream.SafeSteps` for leaf blocks `{ instructions := #[], terminator := .externBlob blob }`.

Design:
1. **Byte & `retOffset` Identity**: kernel-checked `decide +kernel` equalities connecting
   every `CertBlobs.blob*.bytes` and `blob.retOffset` to its proved `ixmp_*_bytes` and `offRet`.
2. **Permission-Mask Footprint Soundness**: any successful `ByteEval.step` only accesses
   bytes permitted by `memory.readable` / `memory.writable` (`byteStep_reads_writes_allowed`).
3. **Static CFG & `rsp`-Depth Checker**: a single pure `decide +kernel` check per kernel
   verifies every instruction before `retOffset` is non-`call`/non-`ret`, has length `≤ 15`,
   keeps control inside the kernel's decoded offsets (or lands at `retOffset`), and tracks
   exact `rsp` depth (`0` for zero-stack kernels; `push6` entry / body `-48` / `pop6` exit
   for the 9 callee-saving kernels).
4. **Generic Lifting Theorem (`byteRun_body_to_safeSteps`)**: runs `*_body` on a
   permission-masked copy `mMask` of `core0.memory` (hiding all `holes0` outside the 48B
   push scratch and hiding writes outside `writeOK`), lifts the entire execution to
   `core0.memory` via `byteStep_mask_lift`, establishes `ByteStepSafe` at every step,
   discharges exact frame preservation outside `writeOK` via `byteRun_perms`, and executes
   the final `Terminator.externBlob` return step back to `frame.continuation`.
5. **16 Instantiated Whole-Kernel `SafeSteps` Theorems**: ready for 1-step consumption in
   `IxCC.Xv.Stacking.Proof`.
-/

set_option autoImplicit false

namespace IxCC.X86.IxMP.KernelBridge

open IxCC.X86
open IxCC.X86.Stream
open IxCC.X86.Avx2
open IxCC.X86.Avx2.Avx512
open IxCC.X86.Avx2.Avx512.Ext
open IxCC.X86.IxMP
open IxCC.X86.IxMP.CertBlobs
open IxCC.X86.IxMP.Algs
open IxMP.Spec
open IxCC.X86.IxMP.LimbKernels
open IxCC.X86.IxMP.AddMulKernels
open IxCC.X86.IxMP.NttScalarKernels
open IxCC.X86.IxMP.Avx512Macros
open IxCC.X86.IxMP.NttAvx512
open IxMP.Mpn
open IxMP.Mpn.NttFast

/-! ## 1. Byte-Array and `retOffset` Equalities (16 Kernels) -/

private theorem byteArray_eq_of_toList {a b : ByteArray} (h : a.data.toList = b.data.toList) :
    a = b := by
  cases a; cases b; simp only at h; congr 1; exact Array.ext' h

theorem bytes_eq_add_n : blobAddN.bytes = ixmp_add_n_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_sub_n : blobSubN.bytes = ixmp_sub_n_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_addmul1_adx : blobAddMul1Adx.bytes = ixmp_addmul1_adx_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_addmul2_adx : blobAddMul2Adx.bytes = ixmp_addmul2_adx_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_pointwise_mul_scalar :
    blobPointwiseMulScalar.bytes = ixmp_ntt_pointwise_mul_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_pointwise_sqr_scalar :
    blobPointwiseSqrScalar.bytes = ixmp_ntt_pointwise_sqr_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dif_last2_scalar :
    blobDifLast2Scalar.bytes = ixmp_ntt_dif_last2_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dit_first2_scalar :
    blobDitFirst2Scalar.bytes = ixmp_ntt_dit_first2_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dif_r4_scalar :
    blobDifR4Scalar.bytes = ixmp_ntt_dif_r4_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dit_r4_scalar :
    blobDitR4Scalar.bytes = ixmp_ntt_dit_r4_scalar_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_pointwise_mul_avx512 :
    blobPointwiseMulAvx512.bytes = ixmp_ntt_pointwise_mul_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_pointwise_sqr_avx512 :
    blobPointwiseSqrAvx512.bytes = ixmp_ntt_pointwise_sqr_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dif_last2_avx512 :
    blobDifLast2Avx512.bytes = ixmp_ntt_dif_last2_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dit_first2_avx512 :
    blobDitFirst2Avx512.bytes = ixmp_ntt_dit_first2_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dif_r4_avx512 :
    blobDifR4Avx512.bytes = ixmp_ntt_dif_r4_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)
theorem bytes_eq_dit_r4_avx512 :
    blobDitR4Avx512.bytes = ixmp_ntt_dit_r4_avx512_bytes :=
  byteArray_eq_of_toList (by decide +kernel)

theorem retOffset_eq_add_n : blobAddN.retOffset = addN_offRet := by decide +kernel
theorem retOffset_eq_sub_n : blobSubN.retOffset = subN_offRet := by decide +kernel
theorem retOffset_eq_addmul1_adx : blobAddMul1Adx.retOffset = am1_offRet := by decide +kernel
theorem retOffset_eq_addmul2_adx : blobAddMul2Adx.retOffset = am2_offRet := by decide +kernel
theorem retOffset_eq_pointwise_mul_scalar :
    blobPointwiseMulScalar.retOffset = pwMulKernel.offRet := by decide +kernel
theorem retOffset_eq_pointwise_sqr_scalar :
    blobPointwiseSqrScalar.retOffset = pwSqrKernel.offRet := by decide +kernel
theorem retOffset_eq_dif_last2_scalar :
    blobDifLast2Scalar.retOffset = difL2Kernel.offRet := by decide +kernel
theorem retOffset_eq_dit_first2_scalar :
    blobDitFirst2Scalar.retOffset = ditF2Kernel.offRet := by decide +kernel
theorem retOffset_eq_dif_r4_scalar :
    blobDifR4Scalar.retOffset = difR4Kernel.offRet := by decide +kernel
theorem retOffset_eq_dit_r4_scalar :
    blobDitR4Scalar.retOffset = ditR4Kernel.offRet := by decide +kernel
theorem retOffset_eq_pointwise_mul_avx512 :
    blobPointwiseMulAvx512.retOffset = pwMulAvxKernel.offRet := by decide +kernel
theorem retOffset_eq_pointwise_sqr_avx512 :
    blobPointwiseSqrAvx512.retOffset = pwSqrAvxKernel.offRet := by decide +kernel
theorem retOffset_eq_dif_last2_avx512 :
    blobDifLast2Avx512.retOffset = difL2AvxKernel.offRet := by decide +kernel
theorem retOffset_eq_dit_first2_avx512 :
    blobDitFirst2Avx512.retOffset = ditF2AvxKernel.offRet := by decide +kernel
theorem retOffset_eq_dif_r4_avx512 :
    blobDifR4Avx512.retOffset = difR4AvxKernel.offRet := by decide +kernel
theorem retOffset_eq_dit_r4_avx512 :
    blobDitR4Avx512.retOffset = ditR4AvxKernel.offRet := by decide +kernel

/-! ## 2. Permission-Check Extraction From Successful `ByteEval.step` -/

private theorem rangeAllowed_elim {p : Word → Bool} {addr : Word} :
    ∀ {n : Nat}, Memory.rangeAllowed p addr n = true →
      ∀ i < n, p (addr + UInt64.ofNat i) = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      by_cases hlt : i < n
      · exact rangeAllowed_elim h.1 i hlt
      · have heq : i = n := by omega
        subst heq; exact h.2

private theorem writeLittle_writable_eq (m : Memory) (addr v : Word) :
    ∀ n, (m.writeLittle addr v n).writable = m.writable
  | 0 => rfl
  | n + 1 => writeLittle_writable_eq m addr v n

private theorem store_writable_eq {b c c' : Core} {w : Width} {v : Word} {a : Arg}
    (h : a.store b w v c = .ok c') : c'.memory.writable = c.memory.writable := by
  cases a with
  | reg _ => cases h; cases w <;> rfl
  | xmm _ | imm _ => cases h; rfl
  | mem addr =>
      simp only [Arg.store, Memory.write?, bind, Except.bind, pure, Except.pure] at h
      cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) w.bytes with
      | true =>
          simp only [hall, ↓reduceIte, Except.ok.injEq] at h
          subst h; exact writeLittle_writable_eq c.memory _ v w.bytes
      | false =>
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem storeVec_writable_eq {b c c' : Core} {s : Slot} {v : RegVal} {a : Arg}
    (h : a.storeVec b s v c = .ok c') : c'.memory.writable = c.memory.writable := by
  cases a with
  | reg _ => cases h; cases s.width <;> rfl
  | xmm _ | imm _ => cases h; rfl
  | mem addr =>
      simp only [Arg.storeVec] at h
      cases hv : s.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [Memory.write?, bind, Except.bind, pure, Except.pure] at h
        cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) s.width.bytes with
        | true =>
            simp only [hall, ↓reduceIte, Except.ok.injEq] at h
            subst h; exact writeLittle_writable_eq c.memory _ _ s.width.bytes
        | false =>
            simp only [hall, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [Memory.write128?, bind, Except.bind, pure, Except.pure] at h
        cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) 16 with
        | true =>
            simp only [hall, ↓reduceIte, Except.ok.injEq] at h
            subst h
            change ((c.memory.writeLittle _ _ 8).writeLittle _ _ 8).writable = c.memory.writable
            rw [writeLittle_writable_eq, writeLittle_writable_eq]
        | false =>
            simp only [hall, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem readSlots_allowed {c : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vs : List Word},
      (∀ s ∈ slots, s.vec = false) →
      readSlots c slots args = .ok vs →
      ∀ acc ∈ slotReads c slots args, ∀ i < acc.bytes, c.memory.readable (acc.address + UInt64.ofNat i) = true
  | [], _, _, _, _, acc, hacc => by cases ‹List Arg› <;> simp [slotReads] at hacc
  | _ :: _, [], _, _, _, acc, hacc => by simp [slotReads] at hacc
  | s :: ss, a :: rest, vs, hnv, hr, acc, hacc => by
      simp only [slotReads, List.mem_append] at hacc
      have hnv0 : s.vec = false := hnv s List.mem_cons_self
      have hnvR : ∀ x ∈ ss, x.vec = false := fun x hx => hnv x (List.mem_cons_of_mem _ hx)
      unfold readSlots at hr
      cases hrole : s.role with
      | write =>
          simp only [hrole] at hr hacc
          rcases hacc with h0 | h1
          · cases h0
          · exact readSlots_allowed hnvR hr acc h1
      | address =>
          simp only [hrole, bind, Except.bind, pure, Except.pure] at hr hacc
          cases hr' : readSlots c ss rest with
          | error _ => rw [hr'] at hr; cases hr
          | ok _ =>
              rcases hacc with h0 | h1
              · cases h0
              · exact readSlots_allowed hnvR hr' acc h1
      | read | readWrite =>
          simp only [hrole, bind, Except.bind, pure, Except.pure] at hr hacc
          cases hl : a.load c s.width with
          | error _ => rw [hl] at hr; cases hr
          | ok _ =>
              rw [hl] at hr
              cases hr' : readSlots c ss rest with
              | error _ => rw [hr'] at hr; cases hr
              | ok _ =>
                  rcases hacc with h0 | h1
                  · cases a with
                    | reg _ | xmm _ | imm _ => simp [Arg.accessBytes] at h0
                    | mem addr =>
                        simp only [Arg.accessBytes, List.mem_singleton] at h0
                        subst h0
                        simp only [Arg.load, Memory.read?] at hl
                        cases hall : Memory.rangeAllowed c.memory.readable (addr.eval c) s.width.bytes with
                        | true =>
                            have hsb : s.bytes = s.width.bytes := by simp [Slot.bytes, hnv0]
                            rw [hsb]; exact rangeAllowed_elim hall
                        | false =>
                            simp only [hall, Bool.false_eq_true, ↓reduceIte] at hl; cases hl
                  · exact readSlots_allowed hnvR hr' acc h1

private theorem readVecSlots_allowed {c : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vs : List RegVal},
      readVecSlots c slots args = .ok vs →
      ∀ acc ∈ slotReads c slots args, ∀ i < acc.bytes, c.memory.readable (acc.address + UInt64.ofNat i) = true
  | [], _, _, _, acc, hacc => by cases ‹List Arg› <;> simp [slotReads] at hacc
  | _ :: _, [], _, _, acc, hacc => by simp [slotReads] at hacc
  | s :: ss, a :: rest, vs, hr, acc, hacc => by
      simp only [slotReads, List.mem_append] at hacc
      unfold readVecSlots at hr
      cases hrole : s.role with
      | write =>
          simp only [hrole] at hr hacc
          rcases hacc with h0 | h1
          · cases h0
          · exact readVecSlots_allowed hr acc h1
      | address =>
          simp only [hrole, bind, Except.bind, pure, Except.pure] at hr hacc
          cases hr' : readVecSlots c ss rest with
          | error _ => rw [hr'] at hr; cases hr
          | ok _ =>
              rcases hacc with h0 | h1
              · cases h0
              · exact readVecSlots_allowed hr' acc h1
      | read | readWrite =>
          simp only [hrole, bind, Except.bind, pure, Except.pure] at hr hacc
          cases hl : a.loadVec c s with
          | error _ => rw [hl] at hr; cases hr
          | ok _ =>
              rw [hl] at hr
              cases hr' : readVecSlots c ss rest with
              | error _ => rw [hr'] at hr; cases hr
              | ok _ =>
                  rcases hacc with h0 | h1
                  · cases a with
                    | reg _ | xmm _ | imm _ => simp [Arg.accessBytes] at h0
                    | mem addr =>
                        simp only [Arg.accessBytes, List.mem_singleton] at h0
                        subst h0
                        simp only [Arg.loadVec] at hl
                        cases hv : s.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hl
                        · cases hr0 : c.memory.read? s.width (addr.eval c) with
                          | error _ => rw [hr0] at hl; cases hl
                          | ok _ =>
                              simp only [Memory.read?] at hr0
                              cases hall : Memory.rangeAllowed c.memory.readable (addr.eval c) s.width.bytes with
                              | true =>
                                  simp only [Slot.bytes, hv, Bool.false_eq_true, ↓reduceIte]
                                  exact rangeAllowed_elim hall
                              | false =>
                                  simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr0; cases hr0
                        · cases hr0 : c.memory.read128? (addr.eval c) with
                          | error _ => rw [hr0] at hl; cases hl
                          | ok _ =>
                              simp only [Memory.read128?] at hr0
                              cases hall : Memory.rangeAllowed c.memory.readable (addr.eval c) 16 with
                              | true =>
                                  simp only [Slot.bytes, hv, ↓reduceIte]
                                  exact rangeAllowed_elim hall
                              | false =>
                                  simp only [hall, Bool.false_eq_true, ↓reduceIte] at hr0; cases hr0
                  · exact readVecSlots_allowed hr' acc h1

private theorem writeSlots_allowed {b : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vals : List Word} {c c' : Core},
      (∀ s ∈ slots, s.vec = false) →
      writeSlots b c slots args vals = .ok c' →
      ∀ acc ∈ slotWrites b slots args, ∀ i < acc.bytes, c.memory.writable (acc.address + UInt64.ofNat i) = true
  | [], _, _, _, _, _, _, acc, hacc => by cases ‹List Arg› <;> simp [slotWrites] at hacc
  | _ :: _, [], _, _, _, _, _, acc, hacc => by simp [slotWrites] at hacc
  | s :: ss, a :: rest, vals, c, c', hnv, hw, acc, hacc => by
      simp only [slotWrites, List.mem_append] at hacc
      have hnv0 : s.vec = false := hnv s List.mem_cons_self
      have hnvR : ∀ x ∈ ss, x.vec = false := fun x hx => hnv x (List.mem_cons_of_mem _ hx)
      unfold writeSlots at hw
      cases hrole : s.role with
      | read | address =>
          simp only [hrole] at hw hacc
          rcases hacc with h0 | h1
          · cases h0
          · exact writeSlots_allowed hnvR hw acc h1
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at hw hacc
          cases hs : a.store b s.width (vals.headD 0) c with
          | error _ => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              rcases hacc with h0 | h1
              · cases a with
                | reg _ | xmm _ | imm _ => simp [Arg.accessBytes] at h0
                | mem addr =>
                    simp only [Arg.accessBytes, List.mem_singleton] at h0
                    subst h0
                    simp only [Arg.store, Memory.write?, bind, Except.bind, pure, Except.pure] at hs
                    cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) s.width.bytes with
                    | true =>
                        have hsb : s.bytes = s.width.bytes := by simp [Slot.bytes, hnv0]
                        rw [hsb]; exact rangeAllowed_elim hall
                    | false =>
                        simp only [hall, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
              · intro i hi
                rw [← store_writable_eq hs]
                exact writeSlots_allowed hnvR hw acc h1 i hi

private theorem writeVecSlots_allowed {b : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vals : List RegVal} {c c' : Core},
      writeVecSlots b c slots args vals = .ok c' →
      ∀ acc ∈ slotWrites b slots args, ∀ i < acc.bytes, c.memory.writable (acc.address + UInt64.ofNat i) = true
  | [], _, _, _, _, _, acc, hacc => by cases ‹List Arg› <;> simp [slotWrites] at hacc
  | _ :: _, [], _, _, _, _, acc, hacc => by simp [slotWrites] at hacc
  | s :: ss, a :: rest, vals, c, c', hw, acc, hacc => by
      simp only [slotWrites, List.mem_append] at hacc
      unfold writeVecSlots at hw
      cases hrole : s.role with
      | read | address =>
          simp only [hrole] at hw hacc
          rcases hacc with h0 | h1
          · cases h0
          · exact writeVecSlots_allowed hw acc h1
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at hw hacc
          cases hs : a.storeVec b s (vals.headD (.vec 0)) c with
          | error _ => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              rcases hacc with h0 | h1
              · cases a with
                | reg _ | xmm _ | imm _ => simp [Arg.accessBytes] at h0
                | mem addr =>
                    simp only [Arg.accessBytes, List.mem_singleton] at h0
                    subst h0
                    simp only [Arg.storeVec] at hs
                    cases hv : s.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hs
                    · cases hw0 : c.memory.write? s.width (addr.eval b) _ with
                      | error _ => rw [hw0] at hs; cases hs
                      | ok _ =>
                          simp only [Memory.write?] at hw0
                          cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) s.width.bytes with
                          | true =>
                              simp only [Slot.bytes, hv, Bool.false_eq_true, ↓reduceIte]
                              exact rangeAllowed_elim hall
                          | false =>
                              simp only [hall, Bool.false_eq_true, ↓reduceIte] at hw0; cases hw0
                    · cases hw0 : c.memory.write128? (addr.eval b) _ with
                      | error _ => rw [hw0] at hs; cases hs
                      | ok _ =>
                          simp only [Memory.write128?] at hw0
                          cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) 16 with
                          | true =>
                              simp only [Slot.bytes, hv, ↓reduceIte]
                              exact rangeAllowed_elim hall
                          | false =>
                              simp only [hall, Bool.false_eq_true, ↓reduceIte] at hw0; cases hw0
              · intro i hi
                rw [← storeVec_writable_eq hs]
                exact writeVecSlots_allowed hw acc h1 i hi

private theorem op_exec_reads_writes_allowed {o : Op} {args : List Arg} {c c' : Core} {fl fl' : ByteEval.Flags}
    (hnv : (desc o).vecSem.isNone = true → ∀ s ∈ (desc o).slots, s.vec = false)
    (h : o.exec args c fl = .ok (c', fl')) :
    (∀ acc ∈ o.reads args c, ∀ i < acc.bytes, c.memory.readable (acc.address + UInt64.ofNat i) = true) ∧
    (∀ acc ∈ o.writes args c, ∀ i < acc.bytes, c.memory.writable (acc.address + UInt64.ofNat i) = true) := by
  unfold Op.exec Op.run at h
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : readVecSlots c (desc o).slots args with
      | error _ => rw [hr] at h; cases h
      | ok vs =>
          rw [hr] at h
          dsimp only at h
          cases hw : writeVecSlots c c (desc o).slots args (f vs) with
          | error _ => rw [hw] at h; cases h
          | ok fin =>
              have hst : (desc o).stack = .none := by
                rcases o with ⟨mn, w, form, src⟩
                cases mn <;> cases form <;> simp [desc, Table.vecBinDesc, Table.vecShift32Desc,
                  Table.pshufdDesc, Table.pmovmskbDesc, Table.pshufbDesc, Table.movdqaDesc,
                  Table.movdquDesc, Table.movdDesc, Table.movqDesc, Table.aesBinDesc,
                  Table.aesImcDesc, Table.aesKeygenAssistDesc, Table.pclmulqdqDesc,
                  Table.arithDesc, Table.carryArithDesc, Table.adcDesc, Table.sbbDesc,
                  Table.adcxDesc, Table.adoxDesc, Table.notDesc, Table.negDesc, Table.decDesc,
                  Table.movDesc, Table.movzxDesc, Table.movsxDesc, Table.movsxdDesc, Table.leaDesc,
                  Table.imulDesc, Table.umulDesc, Table.testDesc, Table.shiftDesc, Table.rotateDesc,
                  Table.bswapDesc, Table.bsrDesc, Table.lzcntDesc, Table.tzcntDesc, Table.divDesc,
                  Table.idivDesc, Table.cdqDesc, Table.cqoDesc, Table.setccDesc, Table.cmovDesc,
                  Table.pushDesc, Table.popDesc, Table.callDesc, Table.jmpDesc, Table.jccDesc,
                  Table.retDesc, Table.popcntDesc, Table.rorxDesc, Table.vexShiftDesc, Table.mulxDesc] at hv ⊢
              refine ⟨fun acc hacc => ?_, fun acc hacc => ?_⟩
              · simp only [Op.reads, Op.pops, hst, List.append_nil] at hacc
                exact readVecSlots_allowed hr acc hacc
              · simp only [Op.writes, Op.pushes, hst, List.nil_append] at hacc
                exact writeVecSlots_allowed hw acc hacc
  | none =>
      have hnv' := hnv (by simp [hv])
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hi : o.inputs args c with
      | error _ => rw [hi] at h; cases h
      | ok ins =>
          rw [hi] at h
          dsimp only at h
          cases hs : (desc o).sem ⟨ins, fl.restrict (desc o).flagsIn⟩ with
          | error _ => rw [hs] at h; cases h
          | ok out =>
              rw [hs] at h
              dsimp only at h
              cases hst : o.stage c out with
              | error _ => rw [hst] at h; cases h
              | ok staged =>
                  rw [hst] at h
                  dsimp only at h
                  cases hw : writeSlots c staged (desc o).slots args out.results with
                  | error _ => rw [hw] at h; cases h
                  | ok fin =>
                      have hreads : ∀ acc ∈ o.reads args c, ∀ i < acc.bytes, c.memory.readable (acc.address + UInt64.ofNat i) = true := by
                        unfold Op.inputs at hi
                        simp only [bind, Except.bind, pure, Except.pure] at hi
                        cases hrs : readSlots c (desc o).slots args with
                        | error _ => rw [hrs] at hi; cases hi
                        | ok _ =>
                            rw [hrs] at hi
                            dsimp only at hi
                            intro acc hacc
                            simp only [Op.reads, List.mem_append] at hacc
                            rcases hacc with h0 | h1
                            · exact readSlots_allowed hnv' hrs acc h0
                            · cases hsk : (desc o).stack with
                              | none | push => simp [Op.pops, hsk] at h1
                              | pop =>
                                  simp only [Op.pops, hsk, List.mem_singleton] at h1
                                  subst h1
                                  simp only [hsk, Memory.read64?, Memory.read?, Width.bytes] at hi
                                  cases hall : Memory.rangeAllowed c.memory.readable (c.readReg .rsp) 8 with
                                  | true => exact rangeAllowed_elim hall
                                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hi; cases hi
                      have hstageW : staged.memory.writable = c.memory.writable ∧
                          (∀ acc ∈ o.pushes c, ∀ i < acc.bytes, c.memory.writable (acc.address + UInt64.ofNat i) = true) := by
                        unfold Op.stage at hst
                        cases hsk : (desc o).stack with
                        | none =>
                            simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst
                            subst hst; exact ⟨rfl, fun acc h0 => by simp [Op.pushes, hsk] at h0⟩
                        | pop =>
                            simp only [hsk, pure, Except.pure, Except.ok.injEq] at hst
                            subst hst; exact ⟨rfl, fun acc h0 => by simp [Op.pushes, hsk] at h0⟩
                        | push =>
                            simp only [hsk, Memory.write64?, Memory.write?, Width.bytes, bind, Except.bind, pure, Except.pure] at hst
                            cases hall : Memory.rangeAllowed c.memory.writable (c.readReg .rsp - 8) 8 with
                            | true =>
                                simp only [hall, ↓reduceIte, Except.ok.injEq] at hst
                                subst hst
                                refine ⟨writeLittle_writable_eq c.memory _ _ 8, fun acc h0 => ?_⟩
                                simp only [Op.pushes, hsk, List.mem_singleton] at h0
                                subst h0; exact rangeAllowed_elim hall
                            | false =>
                                simp only [hall, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
                      refine ⟨hreads, fun acc hacc i hi' => ?_⟩
                      simp only [Op.writes, List.mem_append] at hacc
                      rcases hacc with h0 | h1
                      · exact hstageW.2 acc h0 i hi'
                      · rw [← hstageW.1]
                        exact writeSlots_allowed hnv' hw acc h1 i hi'

private theorem jmp_reads_writes_empty {o : Op} (hmn : o.mn = .jmp) (disp : Word) (c : Core) :
    o.reads [.imm disp] c = [] ∧ o.writes [.imm disp] c = [] := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  cases w <;> cases src <;>
    simp [Op.reads, Op.pops, Op.writes, Op.pushes, desc, Table.jmpDesc, slotReads, slotWrites,
      Table.relSlot, Table.rel8Slot, Table.rmSlot, Arg.accessBytes]

private theorem jcc_reads_writes_empty {o : Op} {cond : Condition} (hmn : o.mn = .jcc cond)
    (disp : Word) (c : Core) :
    o.reads [.imm disp] c = [] ∧ o.writes [.imm disp] c = [] := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  cases w <;>
    simp [Op.reads, Op.pops, Op.writes, Op.pushes, desc, Table.jccDesc, slotReads, slotWrites,
      Table.relSlot, Table.rel8Slot, Arg.accessBytes]

theorem byteStep_reads_writes_allowed {bytes : ByteArray} {st st' : ByteEval.State}
    (hok : ∀ d, Decode.decodeAt bytes st.rip.toNat = some d →
      match d.operation with
      | .op o _ => o.mn ≠ .call ∧ o.mn ≠ .ret ∧
          ((desc o).vecSem.isNone = true → ∀ s ∈ (desc o).slots, s.vec = false))
    (hstep : ByteEval.step bytes 0 st = .ok st') :
    (∀ acc ∈ byteStepReads bytes st.rip st.core,
      ∀ i < acc.bytes, st.core.memory.readable (acc.address + UInt64.ofNat i) = true) ∧
    (∀ acc ∈ byteStepWrites bytes st.rip st.core,
      ∀ i < acc.bytes, st.core.memory.writable (acc.address + UInt64.ofNat i) = true) := by
  have hsub : (st.rip - 0).toNat = st.rip.toNat := by simp
  unfold ByteEval.step at hstep
  dsimp only at hstep
  rw [hsub] at hstep
  unfold byteStepReads byteStepWrites
  cases hd : Decode.decodeAt bytes st.rip.toNat with
  | some d =>
      rw [hd] at hstep
      have hprop := hok d hd
      cases d with
      | mk op len =>
          cases op with
          | op o args =>
              dsimp only at hprop hstep ⊢
              have handleDef :
                  (do
                    let (core, flags) ← (o.exec args st.core st.flags).mapError ByteEval.Fault.ofExec
                    return ({ core, rip := st.rip + UInt64.ofNat len, flags } : ByteEval.State)) = .ok st' →
                  (∀ acc ∈ o.reads args st.core, ∀ i < acc.bytes, st.core.memory.readable (acc.address + UInt64.ofNat i) = true) ∧
                  (∀ acc ∈ o.writes args st.core, ∀ i < acc.bytes, st.core.memory.writable (acc.address + UInt64.ofNat i) = true) := by
                intro hdo
                simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hdo
                cases hx : o.exec args st.core st.flags with
                | error _ => rw [hx] at hdo; cases hdo
                | ok res => exact op_exec_reads_writes_allowed hprop.2.2 hx
              unfold ByteEval.execute at hstep
              dsimp only at hstep
              cases hmn : o.mn with
              | call => exact absurd hmn hprop.1
              | ret => exact absurd hmn hprop.2.1
              | jmp =>
                  rw [hmn] at hstep
                  cases args with
                  | cons a rest =>
                      cases a with
                      | imm disp =>
                          cases rest with
                          | nil =>
                              have he := jmp_reads_writes_empty hmn disp st.core
                              exact ⟨fun _ ha => by simp [he.1] at ha, fun _ ha => by simp [he.2] at ha⟩
                          | cons _ _ => exact handleDef hstep
                      | _ => exact handleDef hstep
                  | nil => exact handleDef hstep
              | jcc cond =>
                  rw [hmn] at hstep
                  cases args with
                  | cons a rest =>
                      cases a with
                      | imm disp =>
                          cases rest with
                          | nil =>
                              have he := jcc_reads_writes_empty hmn disp st.core
                              exact ⟨fun _ ha => by simp [he.1] at ha, fun _ ha => by simp [he.2] at ha⟩
                          | cons _ _ => exact handleDef hstep
                      | _ => exact handleDef hstep
                  | nil => exact handleDef hstep
              | _ =>
                  rw [hmn] at hstep
                  exact handleDef hstep
  | none =>
      rw [hd] at hstep
      cases h512 : ByteEval.decodeAvx512At bytes st.rip.toNat with
      | none => rw [h512] at hstep; cases hstep
      | some d512 =>
          rw [h512] at hstep
          unfold ByteEval.executeAvx512 at hstep
          cases d512 with
          | core instr len =>
              cases instr with
              | vmovdqu64Load _ addr =>
                  simp only [Avx512State.execInstr, Avx512.read512?, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 64 with
                  | true =>
                      refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                      simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vmovdqa64Load _ addr =>
                  simp only [Avx512State.execInstr] at hstep
                  cases hal : ((addr.eval st.core).toNat % 64 != 0) with
                  | true => simp only [hal, ↓reduceIte] at hstep; cases hstep
                  | false =>
                      simp only [hal, Bool.false_eq_true, ↓reduceIte, Avx512.read512?, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                      cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 64 with
                      | true =>
                          refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                          simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                          exact rangeAllowed_elim hall
                      | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vmovdqu64Store addr _ =>
                  simp only [Avx512State.execInstr, Avx512.write512?, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.writable (addr.eval st.core) 64 with
                  | true =>
                      refine ⟨fun _ ha => by simp [avx512Reads] at ha, fun acc ha => ?_⟩
                      simp only [avx512Writes, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vmovdqa64Store addr _ =>
                  simp only [Avx512State.execInstr] at hstep
                  cases hal : ((addr.eval st.core).toNat % 64 != 0) with
                  | true => simp only [hal, ↓reduceIte] at hstep; cases hstep
                  | false =>
                      simp only [hal, Bool.false_eq_true, ↓reduceIte, Avx512.write512?, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                      cases hall : Memory.rangeAllowed st.core.memory.writable (addr.eval st.core) 64 with
                      | true =>
                          refine ⟨fun _ ha => by simp [avx512Reads] at ha, fun acc ha => ?_⟩
                          simp only [avx512Writes, List.mem_singleton] at ha; subst ha
                          exact rangeAllowed_elim hall
                      | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vpbroadcastqMem _ addr =>
                  simp only [Avx512State.execInstr, Avx512.read64U?, Memory.read?, Width.bytes,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 8 with
                  | true =>
                      refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                      simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vpbroadcastdMem _ addr =>
                  simp only [Avx512State.execInstr, Avx2.read32U?, Memory.read?, Width.bytes,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 4 with
                  | true =>
                      refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                      simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | vpbroadcastbMem _ addr =>
                  simp only [Avx512State.execInstr, Avx2.read8U?, Memory.read?, Width.bytes,
                    bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 1 with
                  | true =>
                      refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                      simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | _ =>
                  exact ⟨fun _ ha => by simp [avx512Reads] at ha, fun _ ha => by simp [avx512Writes] at ha⟩
          | ext instr len =>
              cases instr with
              | vinserti64x2Mem _ _ addr _ =>
                  simp only [Ext.execExtInstr, Memory.read128?, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                  cases hall : Memory.rangeAllowed st.core.memory.readable (addr.eval st.core) 16 with
                  | true =>
                      refine ⟨fun acc ha => ?_, fun _ ha => by simp [avx512Writes] at ha⟩
                      simp only [avx512Reads, List.mem_singleton] at ha; subst ha
                      exact rangeAllowed_elim hall
                  | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
              | _ =>
                  exact ⟨fun _ ha => by simp [avx512Reads] at ha, fun _ ha => by simp [avx512Writes] at ha⟩

/-! ## 3. Static Kernel CFG & `rsp`-Depth Checker (Shared from `IxCC.X86.ExternStep`) -/

private theorem ba_toList_loop_eq (bs : ByteArray) :
    ∀ (k i : Nat) (r : List UInt8), i + k = bs.size →
      ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i
  | 0, i, r, h => by
      have hge : ¬ (i < bs.size) := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_right hge]
      rw [List.drop_eq_nil_of_le (by rw [Array.length_toList]; change bs.size ≤ i; omega),
        List.append_nil]
  | k + 1, i, r, h => by
      have hi : i < bs.size := by omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left hi, ba_toList_loop_eq bs k (i + 1) _ (by omega),
        List.drop_eq_getElem_cons (i := i) (by rw [Array.length_toList]; exact hi)]
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      congr 2
      simp [ByteArray.get!, getElem!_pos bs.data i hi]

private theorem ba_extract_drop (b : ByteArray) {off : Nat} (hle : off ≤ b.size) :
    (b.extract off b.size).toList = b.data.toList.drop off := by
  have htoList : (b.extract off b.size).toList = (b.extract off b.size).data.toList := by
    unfold ByteArray.toList
    rw [ba_toList_loop_eq (b.extract off b.size) (b.extract off b.size).size 0 [] (Nat.zero_add _)]
    simp
  rw [htoList]
  have hempty : (ByteArray.emptyWithCapacity 0).data = #[] := rfl
  have hlen1 : (b.extract off b.size).data.size = b.size - off := by
    simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
      Array.extract_empty, Array.empty_append, Array.append_empty, Array.size_extract]
    have hsz : b.data.size = b.size := rfl; omega
  have hlen2 : (b.data.toList.drop off).length = b.size - off := by
    simp only [List.length_drop, Array.length_toList]; rfl
  apply List.ext_getElem (by rw [Array.length_toList, hlen1, hlen2])
  intro i h1 h2
  simp only [Array.getElem_toList, List.getElem_drop]
  simp only [ByteArray.extract, ByteArray.copySlice, ByteArray.empty, hempty,
    Array.extract_empty, Array.empty_append, Array.append_empty, Array.getElem_extract]

private theorem encodeFlatList_map_scalar (rows : List (Op × List Arg)) :
    encodeFlatList (rows.map fun (o, a) => FlatInstr.scalar o a) = rowsBytes rows := by
  induction rows with
  | nil => rfl
  | cons p rest ih =>
      unfold encodeFlatList rowsBytes at ih ⊢
      simp [List.flatMap_cons, Encode.encodeRowsList, FlatInstr.encode, ih]

def flatEntryInfo (off : Nat) (ins : FlatInstr) : Option (Nat × List Nat × StepKind) :=
  if !ins.valid then none
  else
    let len := ins.encode.length
    match ins with
    | .scalar o args =>
        if !isNonCallRet o || len == 0 then none
        else if (desc o).vecSem.isNone && !((desc o).slots.all fun s => !s.vec) then none
        else
          match o.mn, args with
          | .push, [.reg r] => if r == .rsp then none else some (len, [off + len], .pushReg r)
          | .pop, [.reg r] => if r == .rsp then none else some (len, [off + len], .popReg r)
          | .jmp, [.imm d] => some (len, [((UInt64.ofNat off + UInt64.ofNat len) + d).toNat], .normal)
          | .jcc _, [.imm d] => some (len, [off + len, ((UInt64.ofNat off + UInt64.ofNat len) + d).toNat], .normal)
          | _, _ => if opWritesRsp o args then none else some (len, [off + len], .normal)
    | .avx512 _ | .ext _ =>
        if len == 0 then none else some (len, [off + len], .normal)

private theorem flatEntryInfo_eq_decodeEntry (pre suf : List UInt8) (ins : FlatInstr)
    {info : Nat × List Nat × StepKind}
    (h : flatEntryInfo pre.length ins = some info) :
    decodeEntry ⟨(pre ++ ins.encode ++ suf).toArray⟩ pre.length = some info := by
  have hv : ins.valid = true := by
    unfold flatEntryInfo at h
    cases hvl : ins.valid with
    | true => rfl
    | false => simp [hvl] at h
  unfold flatEntryInfo at h
  simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases ins with
  | scalar o args =>
      simp only [FlatInstr.valid, Bool.and_eq_true, List.contains_iff_mem] at hv
      have hd := decodeAt_scalar_prefix pre suf hv.1 hv.2
      unfold decodeEntry
      simp only [FlatInstr.encode] at h ⊢
      rw [hd]
      exact h
  | avx512 instr =>
      have hle : pre.length ≤ (⟨(pre ++ Avx512.encode instr ++ suf).toArray⟩ : ByteArray).size := by
        simp [ByteArray.size]
      have hex : ((⟨(pre ++ Avx512.encode instr ++ suf).toArray⟩ : ByteArray).extract pre.length
          (⟨(pre ++ Avx512.encode instr ++ suf).toArray⟩ : ByteArray).size).toList = Avx512.encode instr ++ suf := by
        rw [ba_extract_drop _ hle]
        change (pre ++ Avx512.encode instr ++ suf).drop pre.length = Avx512.encode instr ++ suf
        rw [List.append_assoc, List.drop_left]
      have h512 : ByteEval.decodeAvx512At ⟨(pre ++ Avx512.encode instr ++ suf).toArray⟩ pre.length =
          some (.core instr (Avx512.encode instr).length) := by
        unfold ByteEval.decodeAvx512At Avx512.decodeAt
        simp only [hle, ↓reduceIte, hex, Avx512.decode_encode instr hv suf,
          bind, Option.bind_some, pure, List.length_append, Nat.add_sub_cancel]
      have hnone := ByteEval.decodeAt_none_of_avx512 h512
      unfold decodeEntry
      simp only [FlatInstr.encode] at h ⊢
      rw [hnone, h512]
      exact h
  | ext instr =>
      have hle : pre.length ≤ (⟨(pre ++ encodeExt instr ++ suf).toArray⟩ : ByteArray).size := by
        simp [ByteArray.size]
      have hex : ((⟨(pre ++ encodeExt instr ++ suf).toArray⟩ : ByteArray).extract pre.length
          (⟨(pre ++ encodeExt instr ++ suf).toArray⟩ : ByteArray).size).toList = encodeExt instr ++ suf := by
        rw [ba_extract_drop _ hle]
        change (pre ++ encodeExt instr ++ suf).drop pre.length = encodeExt instr ++ suf
        rw [List.append_assoc, List.drop_left]
      have h512 : ByteEval.decodeAvx512At ⟨(pre ++ encodeExt instr ++ suf).toArray⟩ pre.length =
          some (.ext instr (encodeExt instr).length) := by
        unfold ByteEval.decodeAvx512At Avx512.decodeAt decodeExtAt
        simp only [hle, ↓reduceIte, hex, avx512_decode_none_of_ext instr hv suf,
          decodeExt_encodeExt instr hv suf, bind, Option.bind_none, Option.bind_some, pure,
          List.length_append, Nat.add_sub_cancel]
      have hnone := ByteEval.decodeAt_none_of_avx512 h512
      unfold decodeEntry
      simp only [FlatInstr.encode] at h ⊢
      rw [hnone, h512]
      exact h

def collectFlatEntries (retOff : Nat) : List FlatInstr → Nat →
    List (Nat × Nat × List Nat × StepKind) → Option (List (Nat × Nat × List Nat × StepKind))
  | [], off, acc => if off == retOff then some acc else none
  | ins :: rest, off, acc =>
      if off == retOff then some acc
      else if off > retOff then none
      else
        match flatEntryInfo off ins with
        | some (len, nexts, kind) =>
            if off + len > retOff then none
            else collectFlatEntries retOff rest (off + len) ((off, len, nexts, kind) :: acc)
        | none => none

private theorem flatEntryInfo_len_eq {off : Nat} {ins : FlatInstr} {len : Nat}
    {nexts : List Nat} {kind : StepKind}
    (h : flatEntryInfo off ins = some (len, nexts, kind)) :
    len = ins.encode.length := by
  unfold flatEntryInfo at h
  cases hvl : ins.valid with
  | false => simp [hvl] at h
  | true =>
      simp only [hvl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases ins with
      | avx512 instr =>
          dsimp only at h
          cases h0 : ((FlatInstr.avx512 instr).encode.length == 0) with
          | true => simp [h0] at h
          | false => simp [h0] at h; exact h.1.symm
      | ext instr =>
          dsimp only at h
          cases h0 : ((FlatInstr.ext instr).encode.length == 0) with
          | true => simp [h0] at h
          | false => simp [h0] at h; exact h.1.symm
      | scalar o args =>
          dsimp only at h
          cases h1 : (!isNonCallRet o || (FlatInstr.scalar o args).encode.length == 0) with
          | true => simp [h1] at h
          | false =>
              simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
              cases h2 : ((desc o).vecSem.isNone && !((desc o).slots.all fun s => !s.vec)) with
              | true => simp [h2] at h
              | false =>
                  simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
                  split at h
                  · simp at h; exact h.2.1.symm
                  · simp at h; exact h.2.1.symm
                  · simp at h; exact h.1.symm
                  · simp at h; exact h.1.symm
                  · simp at h; exact h.2.1.symm

private theorem collectFlatEntries_sound (retOff : Nat) :
    ∀ (rest : List FlatInstr) (pre : List UInt8) (acc entries : List (Nat × Nat × List Nat × StepKind)),
      (∀ e ∈ acc, e.1 < retOff ∧ e.1 + e.2.1 ≤ retOff ∧
        decodeEntry ⟨(pre ++ encodeFlatList rest).toArray⟩ e.1 = some e.2) →
      collectFlatEntries retOff rest pre.length acc = some entries →
      ∀ e ∈ entries, e.1 < retOff ∧ e.1 + e.2.1 ≤ retOff ∧
        decodeEntry ⟨(pre ++ encodeFlatList rest).toArray⟩ e.1 = some e.2
  | [], pre, acc, entries, hacc, hcol => by
      unfold collectFlatEntries at hcol
      cases heq : (pre.length == retOff) with
      | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at hcol
          subst hcol; exact hacc
      | false => simp only [heq, Bool.false_eq_true, ↓reduceIte] at hcol; cases hcol
  | ins :: rest, pre, acc, entries, hacc, hcol => by
      unfold collectFlatEntries at hcol
      cases heq : (pre.length == retOff) with
      | true =>
          simp only [heq, ↓reduceIte, Option.some.injEq] at hcol
          subst hcol; exact hacc
      | false =>
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at hcol
          by_cases hgt : pre.length > retOff
          · simp [hgt] at hcol
          · simp only [hgt, ↓reduceIte] at hcol
            cases hfi : flatEntryInfo pre.length ins with
            | none => rw [hfi] at hcol; cases hcol
            | some info =>
                obtain ⟨len, nexts, kind⟩ := info
                rw [hfi] at hcol
                by_cases hgt2 : pre.length + len > retOff
                · simp [hgt2] at hcol
                · simp only [hgt2, ↓reduceIte] at hcol
                  have hlenEq : len = ins.encode.length := flatEntryInfo_len_eq hfi
                  have hne : pre.length ≠ retOff := by intro hc; simp [hc] at heq
                  have hlt : pre.length < retOff := by omega
                  have hcat : pre ++ encodeFlatList (ins :: rest) = (pre ++ ins.encode) ++ encodeFlatList rest := by
                    simp [encodeFlatList, List.append_assoc]
                  have hdecNew : decodeEntry ⟨((pre ++ ins.encode) ++ encodeFlatList rest).toArray⟩ pre.length =
                      some (len, nexts, kind) := flatEntryInfo_eq_decodeEntry pre (encodeFlatList rest) ins hfi
                  rw [hcat]
                  apply collectFlatEntries_sound retOff rest (pre ++ ins.encode)
                    ((pre.length, len, nexts, kind) :: acc) entries
                  · intro e he
                    rcases List.mem_cons.mp he with rfl | hold
                    · exact ⟨hlt, by simp only; omega, hdecNew⟩
                    · rw [← hcat]; exact hacc e hold
                  · rw [List.length_append, ← hlenEq]; exact hcol

def checkFlatEntry (retOff : Nat) (push6 : Bool) (validSet : List Nat)
    (e : Nat × Nat × List Nat × StepKind) : Bool :=
  let (off, len, nexts, kind) := e
  off < retOff && off + len ≤ retOff &&
  let d := expectedDepth retOff push6 off
  let u := unclearBytes push6 off
  nexts.all (fun nxt =>
    (nxt == retOff || validSet.contains nxt) &&
    match kind with
    | .pushReg _ =>
        push6 && u ≥ 8 && unclearBytes push6 nxt + 8 == u &&
        d + 8 == expectedDepth retOff push6 nxt && 48 - d == u
    | .popReg _ =>
        push6 && u == 0 && unclearBytes push6 nxt == 0 &&
        expectedDepth retOff push6 nxt + 8 == d
    | .normal =>
        u == 0 && unclearBytes push6 nxt == 0 &&
        expectedDepth retOff push6 nxt == d)

def checkFlatCfg (retOff : Nat) (push6 : Bool) (flat : List FlatInstr) : Bool :=
  match collectFlatEntries retOff flat 0 [] with
  | none => false
  | some entries =>
      let offs := entries.map (·.1)
      (!push6 || 20 ≤ retOff) &&
      offs.contains 0 &&
      entries.all (checkFlatEntry retOff push6 offs)

theorem blobCfgOk_of_flat {blob : ExternBlob} {flat : List FlatInstr}
    (hbytes : blob.bytes = ⟨(encodeFlatList flat).toArray⟩)
    (hcfg : checkFlatCfg blob.retOffset blob.usesPush6 flat = true) :
    BlobCfgOk blob := by
  unfold checkFlatCfg at hcfg
  cases hcol : collectFlatEntries blob.retOffset flat 0 [] with
  | none => rw [hcol] at hcfg; cases hcfg
  | some entries =>
      rw [hcol] at hcfg
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at hcfg
      obtain ⟨⟨h20, hhas0⟩, hall⟩ := hcfg
      have hsound := collectFlatEntries_sound blob.retOffset flat [] [] entries
        (fun _ h => nomatch h) hcol
      refine ⟨entries.map (·.1), fun hp => by simp [hp] at h20; exact h20, hhas0, fun off hoff => ?_⟩
      obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hoff)
      obtain ⟨hlt, hle, hdec⟩ := hsound e heMem
      have hfe := hall e heMem
      rw [hbytes]
      unfold checkEntry
      simp only [checkFlatEntry] at hfe
      obtain ⟨off0, len0, nexts0, kind0⟩ := e
      simp only at hlt hle hdec hfe ⊢
      rw [List.nil_append] at hdec
      simp only [hdec, Bool.and_eq_true, decide_eq_true_eq] at hfe ⊢
      exact ⟨hlt, hle, hfe.2⟩

theorem blobCfgOk_add_n : BlobCfgOk blobAddN :=
  blobCfgOk_of_flat (flat := ixmp_add_n_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_add_n]; simp [encodeFlatList_map_scalar, ixmp_add_n_bytes])
    (by decide +kernel)
theorem blobCfgOk_sub_n : BlobCfgOk blobSubN :=
  blobCfgOk_of_flat (flat := ixmp_sub_n_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_sub_n]; simp [encodeFlatList_map_scalar, ixmp_sub_n_bytes])
    (by decide +kernel)
theorem blobCfgOk_addmul1_adx : BlobCfgOk blobAddMul1Adx :=
  blobCfgOk_of_flat (flat := ixmp_addmul1_adx_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_addmul1_adx]; simp [encodeFlatList_map_scalar, ixmp_addmul1_adx_bytes])
    (by decide +kernel)
theorem blobCfgOk_addmul2_adx : BlobCfgOk blobAddMul2Adx :=
  blobCfgOk_of_flat (flat := ixmp_addmul2_adx_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_addmul2_adx]; simp [encodeFlatList_map_scalar, ixmp_addmul2_adx_bytes])
    (by decide +kernel)
theorem blobCfgOk_pointwise_mul_scalar : BlobCfgOk blobPointwiseMulScalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_pointwise_mul_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_pointwise_mul_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_pointwise_mul_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_pointwise_mul_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_pointwise_sqr_scalar : BlobCfgOk blobPointwiseSqrScalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_pointwise_sqr_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_pointwise_sqr_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_pointwise_sqr_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_pointwise_sqr_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_dif_last2_scalar : BlobCfgOk blobDifLast2Scalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dif_last2_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_dif_last2_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_dif_last2_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_dif_last2_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_dit_first2_scalar : BlobCfgOk blobDitFirst2Scalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dit_first2_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_dit_first2_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_dit_first2_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_dit_first2_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_dif_r4_scalar : BlobCfgOk blobDifR4Scalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dif_r4_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_dif_r4_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_dif_r4_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_dif_r4_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_dit_r4_scalar : BlobCfgOk blobDitR4Scalar :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dit_r4_scalar_rows.map fun (o, a) => .scalar o a)
    (by rw [bytes_eq_dit_r4_scalar]; simp [encodeFlatList_map_scalar, ixmp_ntt_dit_r4_scalar_bytes, SingleLoopKernel.bytes, ixmp_ntt_dit_r4_scalar_rows])
    (by decide +kernel)
theorem blobCfgOk_pointwise_mul_avx512 : BlobCfgOk blobPointwiseMulAvx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_pointwise_mul_avx512_prog)
    (by rw [bytes_eq_pointwise_mul_avx512]; rfl)
    (by decide +kernel)
theorem blobCfgOk_pointwise_sqr_avx512 : BlobCfgOk blobPointwiseSqrAvx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_pointwise_sqr_avx512_prog)
    (by rw [bytes_eq_pointwise_sqr_avx512]; rfl)
    (by decide +kernel)
theorem blobCfgOk_dif_last2_avx512 : BlobCfgOk blobDifLast2Avx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dif_last2_avx512_prog)
    (by rw [bytes_eq_dif_last2_avx512]; rfl)
    (by decide +kernel)
theorem blobCfgOk_dit_first2_avx512 : BlobCfgOk blobDitFirst2Avx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dit_first2_avx512_prog)
    (by rw [bytes_eq_dit_first2_avx512]; rfl)
    (by decide +kernel)
theorem blobCfgOk_dif_r4_avx512 : BlobCfgOk blobDifR4Avx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dif_r4_avx512_prog)
    (by rw [bytes_eq_dif_r4_avx512]; rfl)
    (by decide +kernel)
theorem blobCfgOk_dit_r4_avx512 : BlobCfgOk blobDitR4Avx512 :=
  blobCfgOk_of_flat (flat := ixmp_ntt_dit_r4_avx512_prog)
    (by rw [bytes_eq_dit_r4_avx512]; rfl)
    (by decide +kernel)

private theorem expectedDepth_retOffset {blob : ExternBlob} (hcfg : BlobCfgOk blob) :
    expectedDepth blob.retOffset blob.usesPush6 blob.retOffset = 0 := by
  obtain ⟨_, h20, _, _⟩ := hcfg
  unfold expectedDepth
  cases hp : blob.usesPush6 with
  | false => simp
  | true =>
      have hge := h20 hp
      have hne0 : (blob.retOffset == 0) = false := beq_false_of_ne (by omega)
      have hne1 : (blob.retOffset == 1) = false := beq_false_of_ne (by omega)
      have hne2 : (blob.retOffset == 2) = false := beq_false_of_ne (by omega)
      have hne4 : (blob.retOffset == 4) = false := beq_false_of_ne (by omega)
      have hne6 : (blob.retOffset == 6) = false := beq_false_of_ne (by omega)
      have hne8 : (blob.retOffset == 8) = false := beq_false_of_ne (by omega)
      have hnem8 : (blob.retOffset == blob.retOffset - 8) = false := beq_false_of_ne (by omega)
      have hnem6 : (blob.retOffset == blob.retOffset - 6) = false := beq_false_of_ne (by omega)
      have hnem4 : (blob.retOffset == blob.retOffset - 4) = false := beq_false_of_ne (by omega)
      have hnem2 : (blob.retOffset == blob.retOffset - 2) = false := beq_false_of_ne (by omega)
      have hnem1 : (blob.retOffset == blob.retOffset - 1) = false := beq_false_of_ne (by omega)
      simp [hne0, hne1, hne2, hne4, hne6, hne8, hnem8, hnem6, hnem4, hnem2, hnem1]

/-! ## 4. `rsp`-Preservation and Transition Lemmas for `checkEntry` -/

private theorem writeSlots_preserves_rsp {b : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vals : List Word} {c c' : Core},
      slotWritesRsp slots args = false →
      writeSlots b c slots args vals = .ok c' →
      c'.readReg .rsp = c.readReg .rsp
  | [], _, _, _, _, _, hw => by cases ‹List Arg› <;> (cases hw; rfl)
  | _ :: _, [], _, _, _, _, hw => by cases hw; rfl
  | s :: ss, a :: rest, vals, c, c', hnw, hw => by
      simp only [slotWritesRsp, Bool.or_eq_false_iff] at hnw
      unfold writeSlots at hw
      cases hrole : s.role with
      | read | address =>
          simp only [hrole] at hw
          exact writeSlots_preserves_rsp hnw.2 hw
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at hw
          cases hs : a.store b s.width (vals.headD 0) c with
          | error _ => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              have hmid : mid.readReg .rsp = c.readReg .rsp := by
                cases a with
                | reg r =>
                    have hne : r ≠ .rsp := by
                      intro heq; subst heq; simp [hrole] at hnw
                    cases hs
                    cases s.width <;> simp [Core.writeReg, Core.setReg, Core.readReg, Registers.set, hne.symm]
                | xmm _ | imm _ => cases hs; rfl
                | mem addr =>
                    simp only [Arg.store, Memory.write?, bind, Except.bind, pure, Except.pure] at hs
                    cases hall : Memory.rangeAllowed c.memory.writable (addr.eval b) s.width.bytes with
                    | true => simp only [hall, ↓reduceIte, Except.ok.injEq] at hs; subst hs; rfl
                    | false => simp only [hall, Bool.false_eq_true, ↓reduceIte] at hs; cases hs
              exact (writeSlots_preserves_rsp hnw.2 hw).trans hmid

private theorem writeVecSlots_preserves_rsp {b : Core} :
    ∀ {slots : List Slot} {args : List Arg} {vals : List RegVal} {c c' : Core},
      slotWritesRsp slots args = false →
      writeVecSlots b c slots args vals = .ok c' →
      c'.readReg .rsp = c.readReg .rsp
  | [], _, _, _, _, _, hw => by cases ‹List Arg› <;> (cases hw; rfl)
  | _ :: _, [], _, _, _, _, hw => by cases hw; rfl
  | s :: ss, a :: rest, vals, c, c', hnw, hw => by
      simp only [slotWritesRsp, Bool.or_eq_false_iff] at hnw
      unfold writeVecSlots at hw
      cases hrole : s.role with
      | read | address =>
          simp only [hrole] at hw
          exact writeVecSlots_preserves_rsp hnw.2 hw
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at hw
          cases hs : a.storeVec b s (vals.headD (.vec 0)) c with
          | error _ => rw [hs] at hw; cases hw
          | ok mid =>
              rw [hs] at hw
              have hmid : mid.readReg .rsp = c.readReg .rsp := by
                cases a with
                | reg r =>
                    have hne : r ≠ .rsp := by
                      intro heq; subst heq; simp [hrole] at hnw
                    cases hs
                    cases s.width <;> simp [Core.writeReg, Core.setReg, Core.readReg, Registers.set, hne.symm]
                | xmm _ | imm _ => cases hs; rfl
                | mem addr =>
                    simp only [Arg.storeVec] at hs
                    cases hv : s.vec <;> simp only [hv, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hs
                    · cases hw0 : c.memory.write? s.width _ _ with
                      | error _ => rw [hw0] at hs; cases hs
                      | ok _ => rw [hw0] at hs; cases hs; rfl
                    · cases hw0 : c.memory.write128? _ _ with
                      | error _ => rw [hw0] at hs; cases hs
                      | ok _ => rw [hw0] at hs; cases hs; rfl
              exact (writeVecSlots_preserves_rsp hnw.2 hw).trans hmid

private theorem writeImplicits_preserves_rsp :
    ∀ {imps : List Implicit} {vals : List Word} {c : Core},
      imps.any (fun imp => imp.role.writes && match imp.reg with | .rsp => true | _ => false) = false →
      (writeImplicits c imps vals).readReg .rsp = c.readReg .rsp
  | [], _, _, _ => rfl
  | imp :: rest, vals, c, h => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at h
      simp only [writeImplicits]
      split
      · rename_i hw
        have hne : imp.reg ≠ .rsp := by
          intro heq; rw [heq, hw] at h; simp at h
        have h1 : (c.writeReg imp.width imp.reg (vals.headD 0)).readReg .rsp = c.readReg .rsp := by
          cases imp.width <;> simp [Core.writeReg, Core.setReg, Core.readReg, Registers.set, hne.symm]
        exact (writeImplicits_preserves_rsp h.2).trans h1
      · exact writeImplicits_preserves_rsp h.2

private theorem op_exec_preserves_rsp {o : Op} {args : List Arg} {c c' : Core} {fl fl' : ByteEval.Flags}
    (hnw : opWritesRsp o args = false) (h : o.exec args c fl = .ok (c', fl')) :
    c'.readReg .rsp = c.readReg .rsp := by
  simp only [opWritesRsp, Bool.or_eq_false_iff] at hnw
  rcases hnw with ⟨⟨hstack, hslots⟩, himps⟩
  have hstNone : (desc o).stack = .none := by
    cases hs : (desc o).stack with
    | none => rfl
    | push | pop => rw [hs] at hstack; cases hstack
  unfold Op.exec Op.run at h
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : readVecSlots c (desc o).slots args with
      | error _ => rw [hr] at h; cases h
      | ok vs =>
          rw [hr] at h
          dsimp only at h
          cases hw : writeVecSlots c c (desc o).slots args (f vs) with
          | error _ => rw [hw] at h; cases h
          | ok fin =>
              rw [hw] at h; cases h
              exact writeVecSlots_preserves_rsp hslots hw
  | none =>
      simp only [hv, bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hi : o.inputs args c with
      | error _ => rw [hi] at h; cases h
      | ok ins =>
          rw [hi] at h
          dsimp only at h
          cases hs : (desc o).sem ⟨ins, fl.restrict (desc o).flagsIn⟩ with
          | error _ => rw [hs] at h; cases h
          | ok out =>
              rw [hs] at h
              dsimp only at h
              simp only [Op.stage, hstNone, pure, Except.pure] at h
              cases hw : writeSlots c c (desc o).slots args out.results with
              | error _ => rw [hw] at h; cases h
              | ok fin =>
                  rw [hw] at h; cases h
                  rw [writeImplicits_preserves_rsp himps]
                  exact writeSlots_preserves_rsp hslots hw

private theorem executeAvx512_preserves_rsp {d : ByteEval.DecodedAvx512} {st st' : ByteEval.State}
    (h : ByteEval.executeAvx512 d st = .ok st') :
    st'.core.readReg .rsp = st.core.readReg .rsp ∧
    st'.rip = st.rip + UInt64.ofNat (match d with | .core _ l => l | .ext _ l => l) := by
  have hsetZ : ∀ (r : Zmm) (v : Vec512) (s : Avx512State),
      (s.setZmm r v).core.readReg .rsp = s.core.readReg .rsp := fun r v s => by
    simp only [Avx512State.setZmm]; cases r.toXmm? <;> rfl
  unfold ByteEval.executeAvx512 at h
  cases d with
  | core instr len =>
      cases instr with
      | vmovdqu64Store _ _ =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hw : Avx512.write512? st.core.memory _ _ with
          | error _ => rw [hw] at h; cases h
          | ok _ => rw [hw] at h; cases h; exact ⟨rfl, rfl⟩
      | vmovdqa64Store addr _ =>
          simp only [Avx512State.execInstr] at h
          cases hal : ((addr.eval st.core).toNat % 64 != 0) with
          | true => simp only [hal, ↓reduceIte] at h; cases h
          | false =>
              simp only [hal, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.mapError] at h
              cases hw : Avx512.write512? st.core.memory _ _ with
              | error _ => rw [hw] at h; cases h
              | ok _ => rw [hw] at h; cases h; exact ⟨rfl, rfl⟩
      | vmovdqu64Load dst _ =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : Avx512.read512? st.core.memory _ with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | vmovdqa64Load dst addr =>
          simp only [Avx512State.execInstr] at h
          cases hal : ((addr.eval st.core).toNat % 64 != 0) with
          | true => simp only [hal, ↓reduceIte] at h; cases h
          | false =>
              simp only [hal, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, Except.mapError] at h
              cases hr : Avx512.read512? st.core.memory _ with
              | error _ => rw [hr] at h; cases h
              | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | vpbroadcastqMem dst _ =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : Avx512.read64U? st.core.memory _ with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | vpbroadcastdMem dst _ =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : Avx2.read32U? st.core.memory _ with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | vpbroadcastbMem dst _ =>
          simp only [Avx512State.execInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : Avx2.read8U? st.core.memory _ with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | vzeroupper => cases h; exact ⟨rfl, rfl⟩
      | _ => cases h; exact ⟨hsetZ _ _ _, rfl⟩
  | ext instr len =>
      cases instr with
      | vinserti64x2Mem dst _ _ _ =>
          simp only [Ext.execExtInstr, bind, Except.bind, pure, Except.pure, Except.mapError] at h
          cases hr : st.core.memory.read128? _ with
          | error _ => rw [hr] at h; cases h
          | ok _ => rw [hr] at h; cases h; exact ⟨hsetZ dst _ _, rfl⟩
      | _ => cases h; exact ⟨hsetZ _ _ _, rfl⟩

private theorem exec_push_reg_step {o : Op} (hmn : o.mn = .push) {r : GPR} (_hne : r ≠ .rsp)
    {len : Nat} {st st' : ByteEval.State}
    (h : ByteEval.execute ⟨.op o [.reg r], len⟩ st = .ok st') :
    st'.core.readReg .rsp = st.core.readReg .rsp - 8 ∧
    st'.rip = st.rip + UInt64.ofNat len ∧
    o.reads [.reg r] st.core = [] ∧
    o.writes [.reg r] st.core = [⟨st.core.readReg .rsp - 8, 8⟩] := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  have hr : ({ mn := .push, w, form, src } : Op).reads [.reg r] st.core = [] := by
    simp [Op.reads, Op.pops, desc, Table.pushDesc, slotReads, Table.regSlot, Arg.accessBytes]
  have hw : ({ mn := .push, w, form, src } : Op).writes [.reg r] st.core = [⟨st.core.readReg .rsp - 8, 8⟩] := by
    simp [Op.writes, Op.pushes, desc, Table.pushDesc, slotWrites, Table.regSlot]
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.pushDesc,
    Table.regSlot, Table.moveSem, readSlots, readImplicits, writeSlots, writeImplicits,
    Arg.load, List.headD, List.filterMap_nil, List.append_nil,
    bind, Except.bind, pure, Except.pure, Except.mapError] at h
  cases hw64 : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.core.readReg r) with
  | error _ => rw [hw64] at h; cases h
  | ok m' =>
      rw [hw64] at h; cases h
      exact ⟨by simp [Core.setReg, Core.readReg, Registers.set], rfl, hr, hw⟩

private theorem exec_pop_reg_step {o : Op} (hmn : o.mn = .pop) {r : GPR} (hne : r ≠ .rsp)
    {len : Nat} {st st' : ByteEval.State}
    (h : ByteEval.execute ⟨.op o [.reg r], len⟩ st = .ok st') :
    st'.core.readReg .rsp = st.core.readReg .rsp + 8 ∧
    st'.rip = st.rip + UInt64.ofNat len := by
  rcases o with ⟨mn, w, form, src⟩; subst hmn
  simp only [ByteEval.execute, Op.exec, Op.run, Op.inputs, Op.stage, desc, Table.popDesc,
    Table.regSlot, Table.moveSem, readSlots, readImplicits, writeSlots, writeImplicits,
    Arg.store, List.headD, List.nil_append,
    bind, Except.bind, pure, Except.pure, Except.mapError] at h
  cases hr64 : st.core.memory.read64? (st.core.readReg .rsp) with
  | error _ => rw [hr64] at h; cases h
  | ok v =>
      rw [hr64] at h; cases h
      exact ⟨by simp [Core.writeReg, Core.setReg, Core.readReg, Registers.set, hne.symm], rfl⟩

private theorem clearRange_mono {holes : Holes} {addr : Word} {n : Nat} {a : Word}
    (h : clearRange holes addr n a) : holes a := h.1

private theorem clearAccesses_mono {holes : Holes} :
    ∀ {ws : List Access} {a : Word}, clearAccesses holes ws a → holes a
  | [], _, h => h
  | _ :: _, _, h => clearRange_mono (clearAccesses_mono h)

private theorem u64_ofNat_bv (n : Nat) : (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl

private theorem u64_sub_sub8 (rsp0 : Word) (d : Nat) :
    rsp0 - UInt64.ofNat d - 8 = rsp0 - UInt64.ofNat (d + 8) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_sub, u64_ofNat_bv]
  rw [BitVec.sub_sub, show (8 : UInt64).toBitVec = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

private theorem u64_sub_add8 (rsp0 : Word) (d : Nat) :
    rsp0 - UInt64.ofNat (d + 8) + 8 = rsp0 - UInt64.ofNat d := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, u64_ofNat_bv]
  rw [show (8 : UInt64).toBitVec = BitVec.ofNat 64 8 from rfl, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem u64_stk_slot (rsp0 : Word) {d : Nat} (hd : d + 8 ≤ 48) :
    rsp0 - UInt64.ofNat (d + 8) = (rsp0 - 48) + UInt64.ofNat (48 - (d + 8)) := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, u64_ofNat_bv]
  have h48 : (48 : UInt64).toBitVec = BitVec.ofNat 64 (d + 8) + BitVec.ofNat 64 (48 - (d + 8)) := by
    rw [← BitVec.ofNat_add, show d + 8 + (48 - (d + 8)) = 48 by omega]; rfl
  rw [h48, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem inRange_clear_top8 {base : Word} {u : Nat} (hu : 8 ≤ u) {a : Word}
    (hin : inRange base u a) (hnot : ¬ inRange (base + UInt64.ofNat (u - 8)) 8 a) :
    inRange base (u - 8) a := by
  obtain ⟨i, hi, rfl⟩ := hin
  by_cases hlt : i < u - 8
  · exact ⟨i, hlt, rfl⟩
  · exfalso
    apply hnot
    refine ⟨i - (u - 8), by omega, ?_⟩
    rw [UInt64.add_assoc, ← UInt64.ofNat_add, show (u - 8) + (i - (u - 8)) = i by omega]

private theorem inRange_zero_false {base a : Word} (h : inRange base 0 a) : False := by
  obtain ⟨_, hi, _⟩ := h; omega

private theorem decodeStep_info_sound {blob : ExternBlob} (hwf : blob.wellFormed = true) {validSet : List Nat}
    {off : Nat} {st st' : ByteEval.State} {rsp0 : Word}
    (hce : checkEntry blob.bytes blob.retOffset (blob.usesPush6) validSet off = true)
    (hrip : st.rip.toNat = off)
    (hrsp : st.core.readReg .rsp = rsp0 - UInt64.ofNat (expectedDepth blob.retOffset (blob.usesPush6) off))
    (hstep : ByteEval.step blob.bytes 0 st = .ok st') :
    let nxt := st'.rip.toNat
    (nxt = blob.retOffset ∨ validSet.contains nxt = true) ∧
    st'.core.readReg .rsp = rsp0 - UInt64.ofNat (expectedDepth blob.retOffset (blob.usesPush6) nxt) ∧
    (∀ d, Decode.decodeAt blob.bytes off = some d →
      match d.operation with
      | .op o _ => o.mn ≠ .call ∧ o.mn ≠ .ret ∧
          ((desc o).vecSem.isNone = true → ∀ s ∈ (desc o).slots, s.vec = false)) ∧
    (unclearBytes (blob.usesPush6) off = 0 → unclearBytes (blob.usesPush6) nxt = 0) ∧
    (unclearBytes (blob.usesPush6) off ≠ 0 →
      byteStepReads blob.bytes st.rip st.core = [] ∧
      byteStepWrites blob.bytes st.rip st.core =
        [⟨(rsp0 - 48) + UInt64.ofNat (unclearBytes (blob.usesPush6) nxt), 8⟩] ∧
      unclearBytes (blob.usesPush6) nxt + 8 = unclearBytes (blob.usesPush6) off) := by
  have hkLt : blob.size < 2 ^ 64 := by
    have hlt := ExternBlob.size_lt_of_wf hwf
    unfold externBlobMaxBytes at hlt
    omega
  have hretLt : blob.retOffset < blob.size := ExternBlob.retOffset_lt_of_wf hwf
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hce
  obtain ⟨hoffLt, hce2⟩ := hce
  have hripEq : st.rip = UInt64.ofNat off := by rw [← hrip, UInt64.ofNat_toNat]
  have hsub0 : (st.rip - 0).toNat = off := by simp [hrip]
  cases hde : decodeEntry blob.bytes off with
  | none => rw [hde] at hce2; cases hce2
  | some info =>
      obtain ⟨len, nexts, kind⟩ := info
      rw [hde] at hce2
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hce2
      obtain ⟨hlenBound, hnextsOk⟩ := hce2
      have haddLt : (st.rip + UInt64.ofNat len).toNat = off + len := by
        rw [hripEq, UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      unfold decodeEntry at hde
      unfold ByteEval.step at hstep; dsimp only at hstep; rw [hsub0] at hstep
      cases hd : Decode.decodeAt blob.bytes off with
      | some d =>
          rw [hd] at hde hstep
          cases d with
          | mk op dlen =>
              cases op with
              | op o args =>
                  dsimp only at hde hstep
                  have hncr : isNonCallRet o = true := by
                    cases hc : isNonCallRet o with
                    | true => rfl
                    | false => simp [hc] at hde
                  have hmnNe : o.mn ≠ .call ∧ o.mn ≠ .ret := by
                    cases hm : o.mn <;> simp [isNonCallRet, hm] at hncr ⊢
                  have hnv : (desc o).vecSem.isNone = true → ∀ s ∈ (desc o).slots, s.vec = false := by
                    intro hisNone s hs
                    cases hall : ((desc o).slots.all fun s => !s.vec) with
                    | true =>
                        have := List.all_eq_true.mp hall s hs
                        simpa using this
                    | false => simp [hncr, hisNone, hall] at hde
                  have hlenNz : (dlen == 0) = false := by
                    cases hc : (dlen == 0) with
                    | false => rfl
                    | true => simp [hncr, hc] at hde
                  have hcond2 : ((desc o).vecSem.isNone && !((desc o).slots.all fun s => !s.vec)) = false := by
                    cases h1 : (desc o).vecSem.isNone with
                    | false => rfl
                    | true =>
                        have hallT : ((desc o).slots.all fun s => !s.vec) = true :=
                          List.all_eq_true.mpr (fun s hs => by simp [hnv h1 s hs])
                        simp [hallT]
                  simp only [hncr, Bool.not_true, hlenNz, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hcond2] at hde
                  have handleNormal : opWritesRsp o args = false →
                      dlen = len → nexts = [off + dlen] → kind = .normal →
                      (o.mn ≠ .jmp ∨ ∀ disp, args ≠ [.imm disp]) →
                      (∀ cond disp, o.mn = .jcc cond → args ≠ [.imm disp]) →
                      (st'.rip.toNat = blob.retOffset ∨ validSet.contains st'.rip.toNat = true) ∧
                      st'.core.readReg .rsp = rsp0 - UInt64.ofNat (expectedDepth blob.retOffset (blob.usesPush6) st'.rip.toNat) ∧
                      (∀ d : Decode.Decoded, some { operation := Decode.Operation.op o args, length := dlen } = some d →
                        match d.operation with
                        | .op o _ => o.mn ≠ .call ∧ o.mn ≠ .ret ∧
                            ((desc o).vecSem.isNone = true → ∀ s ∈ (desc o).slots, s.vec = false)) ∧
                      (unclearBytes (blob.usesPush6) off = 0 → unclearBytes (blob.usesPush6) st'.rip.toNat = 0) ∧
                      (unclearBytes (blob.usesPush6) off ≠ 0 →
                        byteStepReads blob.bytes st.rip st.core = [] ∧
                        byteStepWrites blob.bytes st.rip st.core =
                          [⟨(rsp0 - 48) + UInt64.ofNat (unclearBytes (blob.usesPush6) st'.rip.toNat), 8⟩] ∧
                        unclearBytes (blob.usesPush6) st'.rip.toNat + 8 = unclearBytes (blob.usesPush6) off) := by
                    intro hnw hlenEq hnextEq hkindEq hnjmp hnjcc
                    have hmem : off + dlen ∈ nexts := by simp [hnextEq]
                    have hok := hnextsOk (off + dlen) hmem
                    simp only [hkindEq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                    have hdo : (do
                        let (core, flags) ← (o.exec args st.core st.flags).mapError ByteEval.Fault.ofExec
                        return ({ core, rip := st.rip + UInt64.ofNat dlen, flags } : ByteEval.State)) = .ok st' := by
                      unfold ByteEval.execute at hstep; dsimp only at hstep
                      cases hmn : o.mn with
                      | call => exact absurd hmn hmnNe.1
                      | ret => exact absurd hmn hmnNe.2
                      | jmp =>
                          rw [hmn] at hstep
                          cases args with
                          | cons a rest =>
                              cases a with
                              | imm disp =>
                                  cases rest with
                                  | nil => exact absurd rfl (hnjmp.resolve_left (by simp [hmn]) disp)
                                  | cons _ _ => exact hstep
                              | _ => exact hstep
                          | nil => exact hstep
                      | jcc cond =>
                          rw [hmn] at hstep
                          cases args with
                          | cons a rest =>
                              cases a with
                              | imm disp =>
                                  cases rest with
                                  | nil => exact absurd rfl (hnjcc cond disp hmn)
                                  | cons _ _ => exact hstep
                              | _ => exact hstep
                          | nil => exact hstep
                      | _ => rw [hmn] at hstep; exact hstep
                    simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at hdo
                    cases hx : o.exec args st.core st.flags with
                    | error _ => rw [hx] at hdo; cases hdo
                    | ok res =>
                        rw [hx] at hdo; cases hdo
                        have hripN : (st.rip + UInt64.ofNat dlen).toNat = off + dlen := by
                          rw [hlenEq]; exact haddLt
                        refine ⟨by rw [hripN]; exact hok.1, ?_, fun d0 hd0 => ?_, fun _ => by rw [hripN]; exact hok.2.1.2, fun hne => absurd hok.2.1.1 hne⟩
                        · rw [hripN, op_exec_preserves_rsp hnw hx, hrsp, hok.2.2]
                        · cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩
                  -- Case split on the exact match inside `decodeEntry`
                  cases hmn : o.mn with
                  | call => exact absurd hmn hmnNe.1
                  | ret => exact absurd hmn hmnNe.2
                  | push =>
                      cases args with
                      | cons a rest =>
                          cases a with
                          | reg r =>
                              cases rest with
                              | nil =>
                                  simp only [hmn] at hde
                                  split at hde
                                  · cases hde
                                  · rename_i hrne
                                    have hne : r ≠ .rsp := by intro heq; subst heq; simp at hrne
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                    obtain ⟨rfl, rfl, rfl⟩ := hde
                                    obtain ⟨hrsp', hrip', hreads, hwrites⟩ := exec_push_reg_step hmn hne hstep
                                    have hok := hnextsOk (off + dlen) List.mem_cons_self
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
                                    obtain ⟨htgt, ⟨⟨⟨⟨hpush6, hu8⟩, huSub⟩, hdAdd⟩, h48⟩⟩ := hok
                                    have hripN : st'.rip.toNat = off + dlen := by rw [hrip', haddLt]
                                    refine ⟨by rw [hripN]; exact htgt, ?_, fun d0 hd0 => ?_, fun hu0 => by omega, fun _ => ?_⟩
                                    · rw [hripN, hrsp', hrsp, u64_sub_sub8, hdAdd]
                                    · cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩
                                    · refine ⟨by simp [byteStepReads, hrip, hd, hreads], ?_, by rw [hripN]; exact huSub⟩
                                      simp only [byteStepWrites, hrip, hd, hwrites, hrsp, hripN]
                                      rw [u64_sub_sub8, u64_stk_slot rsp0 (by omega),
                                        show 48 - (expectedDepth blob.retOffset (blob.usesPush6) off + 8) =
                                          unclearBytes (blob.usesPush6) (off + dlen) by omega]
                              | cons _ _ =>
                                  simp only [hmn] at hde; split at hde; · cases hde
                                  rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                          | _ =>
                              simp only [hmn] at hde; split at hde; · cases hde
                              rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                              simp only [Option.some.injEq, Prod.mk.injEq] at hde
                              obtain ⟨rfl, rfl, rfl⟩ := hde
                              exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                      | nil =>
                          simp only [hmn] at hde; split at hde; · cases hde
                          rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                          simp only [Option.some.injEq, Prod.mk.injEq] at hde
                          obtain ⟨rfl, rfl, rfl⟩ := hde
                          exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                  | pop =>
                      cases args with
                      | cons a rest =>
                          cases a with
                          | reg r =>
                              cases rest with
                              | nil =>
                                  simp only [hmn] at hde
                                  split at hde
                                  · cases hde
                                  · rename_i hrne
                                    have hne : r ≠ .rsp := by intro heq; subst heq; simp at hrne
                                    simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                    obtain ⟨rfl, rfl, rfl⟩ := hde
                                    obtain ⟨hrsp', hrip'⟩ := exec_pop_reg_step hmn hne hstep
                                    have hok := hnextsOk (off + dlen) List.mem_cons_self
                                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                                    obtain ⟨htgt, ⟨⟨⟨_, hu0⟩, huN0⟩, hdEq⟩⟩ := hok
                                    have hripN : st'.rip.toNat = off + dlen := by rw [hrip', haddLt]
                                    refine ⟨by rw [hripN]; exact htgt, ?_, fun d0 hd0 => ?_, fun _ => by rw [hripN]; exact huN0, fun hne0 => absurd hu0 hne0⟩
                                    · rw [hripN, hrsp', hrsp, ← hdEq, u64_sub_add8]
                                    · cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩
                              | cons _ _ =>
                                  simp only [hmn] at hde; split at hde; · cases hde
                                  rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                          | _ =>
                              simp only [hmn] at hde; split at hde; · cases hde
                              rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                              simp only [Option.some.injEq, Prod.mk.injEq] at hde
                              obtain ⟨rfl, rfl, rfl⟩ := hde
                              exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                      | nil =>
                          simp only [hmn] at hde; split at hde; · cases hde
                          rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                          simp only [Option.some.injEq, Prod.mk.injEq] at hde
                          obtain ⟨rfl, rfl, rfl⟩ := hde
                          exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
                  | jmp =>
                      cases args with
                      | cons a rest =>
                          cases a with
                          | imm disp =>
                              cases rest with
                              | nil =>
                                  simp only [hmn, Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  unfold ByteEval.execute at hstep; simp only [hmn] at hstep
                                  cases hstep
                                  let nxt := ((UInt64.ofNat off + UInt64.ofNat dlen) + disp).toNat
                                  have hripN : (st.rip + UInt64.ofNat dlen + disp).toNat = nxt := by rw [hripEq]
                                  have hok := hnextsOk nxt List.mem_cons_self
                                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                                  refine ⟨by rw [hripN]; exact hok.1, by rw [hripN, hrsp, hok.2.2],
                                    fun d0 hd0 => by cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩,
                                    fun _ => by rw [hripN]; exact hok.2.1.2,
                                    fun hne => absurd hok.2.1.1 hne⟩
                              | cons _ _ =>
                                  simp only [hmn] at hde; split at hde; · cases hde
                                  rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  exact handleNormal hnw rfl rfl rfl (.inr (fun _ hc => by cases hc)) (fun _ _ h => by simp [hmn] at h)
                          | _ =>
                              simp only [hmn] at hde; split at hde; · cases hde
                              rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                              simp only [Option.some.injEq, Prod.mk.injEq] at hde
                              obtain ⟨rfl, rfl, rfl⟩ := hde
                              exact handleNormal hnw rfl rfl rfl (.inr (fun _ hc => by cases hc)) (fun _ _ h => by simp [hmn] at h)
                      | nil =>
                          simp only [hmn] at hde; split at hde; · cases hde
                          rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                          simp only [Option.some.injEq, Prod.mk.injEq] at hde
                          obtain ⟨rfl, rfl, rfl⟩ := hde
                          exact handleNormal hnw rfl rfl rfl (.inr (fun _ hc => by cases hc)) (fun _ _ h => by simp [hmn] at h)
                  | jcc cond =>
                      cases args with
                      | cons a rest =>
                          cases a with
                          | imm disp =>
                              cases rest with
                              | nil =>
                                  simp only [hmn, Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  unfold ByteEval.execute at hstep
                                  simp only [hmn, bind, Except.bind, pure, Except.pure, Except.mapError] at hstep
                                  cases hsem : (desc o).sem ⟨[disp], st.flags.restrict (desc o).flagsIn⟩ with
                                  | error _ => rw [hsem] at hstep; cases hstep
                                  | ok out =>
                                      rw [hsem] at hstep; cases hstep
                                      by_cases htk : out.taken = some true
                                      · have hbr : (if (out.taken == some true) = true then st.rip + UInt64.ofNat dlen + disp else st.rip + UInt64.ofNat dlen) =
                                            st.rip + UInt64.ofNat dlen + disp := by simp [htk]
                                        let nxt := ((UInt64.ofNat off + UInt64.ofNat dlen) + disp).toNat
                                        have hripN : (if (out.taken == some true) = true then st.rip + UInt64.ofNat dlen + disp else st.rip + UInt64.ofNat dlen).toNat = nxt := by
                                          rw [hbr, hripEq]
                                        have hok := hnextsOk nxt (by simp [nxt])
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                                        refine ⟨by rw [hripN]; exact hok.1, by rw [hripN, hrsp, hok.2.2],
                                          fun d0 hd0 => by cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩,
                                          fun _ => by rw [hripN]; exact hok.2.1.2,
                                          fun hne => absurd hok.2.1.1 hne⟩
                                      · have hbr : (if (out.taken == some true) = true then st.rip + UInt64.ofNat dlen + disp else st.rip + UInt64.ofNat dlen) =
                                            st.rip + UInt64.ofNat dlen := by simp [htk]
                                        have hripN : (if (out.taken == some true) = true then st.rip + UInt64.ofNat dlen + disp else st.rip + UInt64.ofNat dlen).toNat = off + dlen := by
                                          rw [hbr, haddLt]
                                        have hok := hnextsOk (off + dlen) (by simp)
                                        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                                        refine ⟨by rw [hripN]; exact hok.1, by rw [hripN, hrsp, hok.2.2],
                                          fun d0 hd0 => by cases hd0; exact ⟨hmnNe.1, hmnNe.2, hnv⟩,
                                          fun _ => by rw [hripN]; exact hok.2.1.2,
                                          fun hne => absurd hok.2.1.1 hne⟩
                              | cons _ _ =>
                                  simp only [hmn] at hde; split at hde; · cases hde
                                  rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hde
                                  obtain ⟨rfl, rfl, rfl⟩ := hde
                                  exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ _ hc => by cases hc)
                          | _ =>
                              simp only [hmn] at hde; split at hde; · cases hde
                              rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                              simp only [Option.some.injEq, Prod.mk.injEq] at hde
                              obtain ⟨rfl, rfl, rfl⟩ := hde
                              exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ _ hc => by cases hc)
                      | nil =>
                          simp only [hmn] at hde; split at hde; · cases hde
                          rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                          simp only [Option.some.injEq, Prod.mk.injEq] at hde
                          obtain ⟨rfl, rfl, rfl⟩ := hde
                          exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ _ hc => by cases hc)
                  | _ =>
                      simp only [hmn] at hde
                      split at hde
                      · cases hde
                      · rename_i hnw; replace hnw := Bool.eq_false_iff.mpr hnw
                        simp only [Option.some.injEq, Prod.mk.injEq] at hde
                        obtain ⟨rfl, rfl, rfl⟩ := hde
                        exact handleNormal hnw rfl rfl rfl (.inl (by simp [hmn])) (fun _ _ h => by simp [hmn] at h)
      | none =>
          rw [hd] at hde hstep
          cases h512 : ByteEval.decodeAvx512At blob.bytes off with
          | none => rw [h512] at hde; cases hde
          | some d512 =>
              rw [h512] at hde hstep
              obtain ⟨hrsp', hrip'⟩ := executeAvx512_preserves_rsp hstep
              cases d512 with
              | core instr dlen =>
                  dsimp only at hde hrsp' hrip'
                  cases hlen0 : (dlen == 0) with
                  | true => simp only [hlen0, ↓reduceIte] at hde; cases hde
                  | false =>
                      simp only [hlen0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hde
                      obtain ⟨rfl, rfl, rfl⟩ := hde
                      have hripN : st'.rip.toNat = off + dlen := by rw [hrip', haddLt]
                      have hok := hnextsOk (off + dlen) List.mem_cons_self
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                      refine ⟨by rw [hripN]; exact hok.1, by rw [hripN, hrsp', hrsp, hok.2.2],
                        (fun d0 hd0 => by cases hd0),
                        (fun _ => by rw [hripN]; exact hok.2.1.2),
                        (fun hne => absurd hok.2.1.1 hne)⟩
              | ext instr dlen =>
                  dsimp only at hde hrsp' hrip'
                  cases hlen0 : (dlen == 0) with
                  | true => simp only [hlen0, ↓reduceIte] at hde; cases hde
                  | false =>
                      simp only [hlen0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hde
                      obtain ⟨rfl, rfl, rfl⟩ := hde
                      have hripN : st'.rip.toNat = off + dlen := by rw [hrip', haddLt]
                      have hok := hnextsOk (off + dlen) List.mem_cons_self
                      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
                      refine ⟨by rw [hripN]; exact hok.1, by rw [hripN, hrsp', hrsp, hok.2.2],
                        (fun d0 hd0 => by cases hd0),
                        (fun _ => by rw [hripN]; exact hok.2.1.2),
                        (fun hne => absurd hok.2.1.1 hne)⟩

/-! ## 5. Generic Masked-Body → `SafeSteps` Lifting Theorem -/

/-- Build the permission-masked memory hiding `holes0` (outside the 48B scratch when `push6`)
and forbidding writes outside `writeOK`. -/
noncomputable def mkMaskedMem (m0 : Memory) (holes0 : Holes) (writeOK : Word → Prop)
    (rsp0 : Word) (push6 : Bool) : Memory :=
  open Classical in
  { bytes := m0.bytes
    readable := fun a => m0.readable a &&
      (if (push6 = true ∧ inRange (rsp0 - 48) 48 a) ∨ ¬ holes0 a then true else false)
    writable := fun a => m0.writable a && (if writeOK a then true else false) }

theorem mkMaskedMem_mask (m0 : Memory) (holes0 : Holes) (writeOK : Word → Prop)
    (rsp0 : Word) (push6 : Bool) :
    MemMask (mkMaskedMem m0 holes0 writeOK rsp0 push6) m0 := by
  refine ⟨rfl, fun a ha => ?_, fun a ha => ?_⟩
  · unfold mkMaskedMem at ha; simp only [Bool.and_eq_true] at ha; exact ha.1
  · unfold mkMaskedMem at ha; simp only [Bool.and_eq_true] at ha; exact ha.1

theorem mkMaskedMem_readable_spec {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 : Word} {push6 : Bool} {a : Word}
    (h : (mkMaskedMem m0 holes0 writeOK rsp0 push6).readable a = true) :
    (push6 = true ∧ inRange (rsp0 - 48) 48 a) ∨ ¬ holes0 a := by
  open Classical in
  exact Classical.byContradiction fun hc => by
    unfold mkMaskedMem at h
    simp only [Bool.and_eq_true, hc, ↓reduceIte, Bool.false_eq_true, and_false] at h

theorem mkMaskedMem_writable_spec {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 : Word} {push6 : Bool} {a : Word}
    (h : (mkMaskedMem m0 holes0 writeOK rsp0 push6).writable a = true) :
    writeOK a := by
  open Classical in
  exact Classical.byContradiction fun hc => by
    unfold mkMaskedMem at h
    simp only [Bool.and_eq_true, hc, ↓reduceIte, Bool.false_eq_true, and_false] at h

theorem mkMaskedMem_writable_false {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 : Word} {push6 : Bool} {a : Word} (h : ¬ writeOK a) :
    (mkMaskedMem m0 holes0 writeOK rsp0 push6).writable a = false := by
  open Classical in
  unfold mkMaskedMem
  simp [h]

theorem mkMaskedMem_rsp0_unreadable {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 : Word} {push6 : Bool} (hhole : holes0 rsp0) :
    (mkMaskedMem m0 holes0 writeOK rsp0 push6).readable rsp0 = false := by
  open Classical in
  unfold mkMaskedMem
  have hnotIn : ¬ inRange (rsp0 - 48) 48 rsp0 := by
    intro ⟨i, hi, heq⟩
    have hbv := congrArg UInt64.toBitVec heq
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub, u64_ofNat_bv] at hbv
    have h48 : (BitVec.ofNat 64 48 : BitVec 64) = BitVec.ofNat 64 i := by
      have h1 : rsp0.toBitVec - BitVec.ofNat 64 48 + BitVec.ofNat 64 48 = rsp0.toBitVec :=
        BitVec.sub_add_cancel _ _
      have h2 := congrArg (fun x => x - (rsp0.toBitVec - BitVec.ofNat 64 48)) (h1.trans hbv)
      have hsubL : ∀ a b : BitVec 64, a + b - a = b := fun a b => by rw [BitVec.add_comm, BitVec.add_sub_cancel]
      simpa only [show (48 : UInt64).toBitVec = BitVec.ofNat 64 48 from rfl, hsubL] using h2
    have hnat := congrArg BitVec.toNat h48
    simp only [BitVec.toNat_ofNat] at hnat
    omega
  simp [hhole, hnotIn]

theorem memArray_mkMaskedMem {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 base : Word} {push6 : Bool} {arr : Array UInt64}
    (hm : MemArray m0 base arr) (hr : ReadableData holes0 base (8 * arr.size)) :
    MemArray (mkMaskedMem m0 holes0 writeOK rsp0 push6) base arr := by
  open Classical in
  refine ⟨hm.aligned, hm.noWrap, fun off hoff => ?_, hm.matchesLimbs⟩
  unfold mkMaskedMem
  simp only [Bool.and_eq_true, hm.readable off hoff, true_and]
  have hnh : ¬ holes0 (base + UInt64.ofNat off) := hr off hoff
  simp [hnh]

theorem memArray_mkMaskedMem_stk {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 : Word} (hrspLo : 48 ≤ rsp0.toNat) (hrspAl : rsp0.toNat % 8 = 0)
    (hread : ∀ off < 48, m0.readable (rsp0 - 48 + UInt64.ofNat off) = true) :
    let stkInit : Array UInt64 := Array.ofFn fun i : Fin 6 => m0.read64 (rsp0 - 48 + UInt64.ofNat (8 * i.val))
    stkInit.size = 6 ∧
    MemArray (mkMaskedMem m0 holes0 writeOK rsp0 true) (rsp0 - 48) stkInit := by
  open Classical in
  have hsub : (rsp0 - 48).toNat = rsp0.toNat - 48 := by
    simpa only [show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo
  have hrlt : rsp0.toNat < 2 ^ 64 := UInt64.toNat_lt rsp0
  refine ⟨by simp, ⟨by omega, by simp; omega, fun off hoff => ?_, fun j hj => ?_⟩⟩
  · simp only [Array.size_ofFn] at hoff
    unfold mkMaskedMem
    simp only [Bool.and_eq_true, hread off (by omega), true_and]
    have hin : inRange (rsp0 - 48) 48 (rsp0 - 48 + UInt64.ofNat off) := ⟨off, by omega, rfl⟩
    simp [hin]
  · simp only [Array.size_ofFn] at hj
    simp only [Array.getElem_ofFn, Memory.read64, Memory.read, Width.bytes]
    exact Memory.readLittle_congr _ _ _ 8 (fun _ _ => rfl)

theorem memWritable_mkMaskedMem {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 base : Word} {push6 : Bool} {len : Nat}
    (hw : MemWritable m0 base len)
    (hok : ∀ off < 8 * len, writeOK (base + UInt64.ofNat off)) :
    MemWritable (mkMaskedMem m0 holes0 writeOK rsp0 push6) base len := by
  open Classical in
  intro off hoff
  unfold mkMaskedMem
  simp only [Bool.and_eq_true, hw off hoff, hok off hoff, ↓reduceIte, and_self]

theorem calleeSavedMatch_of_preserved {c0 c1 : Core} {snap : Array Word}
    (h0 : c0.calleeSavedMatch snap = true) (hcs : CalleeSavedPreserved c0 c1) :
    c1.calleeSavedMatch snap = true := by
  have heq : c1.calleeSavedSnapshot = c0.calleeSavedSnapshot := by
    simp only [Core.calleeSavedSnapshot, SysV.calleeSaved, Array.map_eq_map_iff]
    intro r hr
    simp only [List.mem_toArray, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcs.1
    · exact hcs.2.1
    · exact hcs.2.2.1
    · exact hcs.2.2.2.1
    · exact hcs.2.2.2.2.1
    · exact hcs.2.2.2.2.2
  simp only [Core.calleeSavedMatch, heq]; exact h0

private theorem byteStep_ret_impossible {blob : ExternBlob} (hwf : blob.wellFormed = true) {st st' : ByteEval.State}
    (hrip : st.rip.toNat = blob.retOffset)
    (hunread : st.core.memory.readable (st.core.readReg .rsp) = false)
    (hstep : ByteEval.step blob.bytes 0 st = .ok st') : False := by
  have hm : bytesMatchList blob.bytes 0 blob.bytesList = true := by
    apply (bytesMatchList_iff blob.bytes 0 blob.bytesList).mpr
    intro i hi
    simp [ExternBlob.bytes, hi]
  have hd : Decode.decodeAt blob.bytes blob.retOffset = some ⟨.ret, 1⟩ := by
    simpa using decodeAt_ret_of_externBlob hwf hm
  unfold ByteEval.step at hstep
  dsimp only at hstep
  simp only [show (st.rip - 0).toNat = blob.retOffset by simp [hrip], hd] at hstep
  simp only [ByteEval.execute, Decode.Operation.ret, Op.retZO, bind, Except.bind, pure, Except.pure,
    Except.mapError, Memory.read64?, Memory.read?, Width.bytes] at hstep
  have hfa : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 = false := by
    cases hra : Memory.rangeAllowed st.core.memory.readable (st.core.readReg .rsp) 8 with
    | false => rfl
    | true =>
        have h0 := rangeAllowed_elim hra 0 (by decide)
        simp [hunread] at h0
  simp [hfa] at hstep

/-- Inner induction lifting `ByteEval.run blob.bytes 0 fuel stM = .ok stMR` to `SafeSteps` on the
leaf block `{ instructions := #[], terminator := .externBlob blob }`. -/
private theorem byteRun_body_loop {checked : Checked} {blk : BlockId} {blob : ExternBlob}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blob })
    (runtime : Runtime) (frames : List ReturnFrame) (rsp0 : Word)
    (writeOK : Word → Prop) (hwriteDisj : ∀ a, writeOK a → ∀ f ∈ frames, ∀ i < 8, a ≠ f.returnSlot + UInt64.ofNat i)
    (mMask0 : Memory) (hmMaskW : ∀ a, mMask0.writable a = true → writeOK a)
    (hmMaskRsp : mMask0.readable rsp0 = false)
    (hcfg : BlobCfgOk blob)
    (validSet : List Nat) (hvalidAll : ∀ off, validSet.contains off = true → checkEntry blob.bytes blob.retOffset (blob.usesPush6) validSet off = true) :
    ∀ (fuel : Nat) (stM stMR : ByteEval.State) (core : Core) (holes : Holes) (ksOpt : Option KernelState),
      ByteEval.run blob.bytes 0 fuel stM = .ok stMR →
      CoreMask stM.core core →
      stM.core.memory.readable = mMask0.readable →
      stM.core.memory.writable = mMask0.writable →
      (ksOpt.getD { relRip := 0, flags := {} }).relRip = stM.rip →
      (ksOpt.getD { relRip := 0, flags := {} }).flags = stM.flags →
      (stM.rip.toNat = blob.retOffset ∨ validSet.contains stM.rip.toNat = true) →
      stM.core.readReg .rsp = rsp0 - UInt64.ofNat (expectedDepth blob.retOffset (blob.usesPush6) stM.rip.toNat) →
      (∀ a, mMask0.readable a = true → holes a → inRange (rsp0 - 48) (unclearBytes (blob.usesPush6) stM.rip.toNat) a) →
      ∃ (holesR : Holes) (coreR : Core),
        SafeSteps runtime checked fuel holes
          { core, pc := ⟨blk, 0⟩, returns := frames, status := .running, kernel := ksOpt }
          holesR
          { core := coreR, pc := ⟨blk, 0⟩, returns := frames, status := .running,
            kernel := if fuel == 0 then ksOpt else some ⟨stMR.rip, stMR.flags⟩ } ∧
        CoreMask stMR.core coreR ∧
        (∀ a, holesR a → holes a) ∧
        coreR.memory.readable = core.memory.readable ∧
        coreR.memory.writable = core.memory.writable
  | 0, stM, stMR, core, holes, ksOpt, hrun, hcm, _, _, _, _, _, _, _ => by
      simp only [ByteEval.run, Except.ok.injEq] at hrun
      subst hrun
      exact ⟨holes, core, SafeSteps.refl holes _, hcm, fun _ h => h, rfl, rfl⟩
  | fuel + 1, stM, stMR, core, holes, ksOpt, hrun, hcm, hrM, hwM, hksRip, hksFl, hoff, hrsp, hholesInv => by
      unfold ByteEval.run at hrun
      cases hsM : ByteEval.step blob.bytes 0 stM with
      | error _ => rw [hsM] at hrun; cases hrun
      | ok midM =>
          rw [hsM] at hrun
          dsimp only [bind, Except.bind] at hrun
          -- Rule out `stM.rip.toNat = blob.retOffset` via `hmMaskRsp`
          have hwf : blob.wellFormed = true := checked.externBlob_wf hblk rfl
          have hnotRet : stM.rip.toNat ≠ blob.retOffset := by
            intro hret
            have hrsp0 : stM.core.readReg .rsp = rsp0 := by
              rw [hrsp, hret, expectedDepth_retOffset hcfg]; simp
            exact byteStep_ret_impossible hwf hret (by rw [hrsp0, hrM]; exact hmMaskRsp) hsM
          have hmemV : validSet.contains stM.rip.toNat = true := hoff.resolve_left hnotRet
          have hce := hvalidAll stM.rip.toNat hmemV
          have hltRet : stM.rip.toNat < blob.retOffset := by
            simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hce; exact hce.1
          have hltSize : stM.rip.toNat < blob.bytes.size := by
            rw [ExternBlob.bytes_size]; exact Nat.lt_trans hltRet (ExternBlob.retOffset_lt_of_wf hwf)
          obtain ⟨hnxtOff, hnxtRsp, hokDec, hunc0, huncNz⟩ :=
            decodeStep_info_sound hwf hce rfl hrsp hsM
          obtain ⟨hreadAll, hwriteAll⟩ := byteStep_reads_writes_allowed hokDec hsM
          -- Lift step from masked memory `stM` to full memory `core`
          obtain ⟨midC, hsC, hcmMid, hripMid, hflMid⟩ :=
            byteStep_mask_lift (st1 := stM) (st2 := ⟨core, stM.rip, stM.flags⟩) hcm rfl rfl hsM
          obtain ⟨hrPermM, hwPermM, _⟩ := byteStep_perms hsM
          obtain ⟨hrPermC, hwPermC, _⟩ := byteStep_perms hsC
          -- Prove `ByteStepSafe holes frames blob.bytes stM.rip core`
          have hsafeStep : ByteStepSafe holes frames blob.bytes stM.rip core := by
            refine ⟨hltSize, fun d hd => ?_, fun acc hacc i hi => ?_, fun acc hacc f hf i hi j hj => ?_⟩
            · have := hokDec d hd
              cases d with
              | mk op _ => cases op with | op _ _ => exact ⟨this.1, this.2.1⟩
            · rw [← byteStepReads_registers hcm.regs] at hacc
              by_cases hu : unclearBytes (blob.usesPush6) stM.rip.toNat = 0
              · intro hhole
                have hmr : mMask0.readable (acc.address + UInt64.ofNat i) = true := by
                  rw [← hrM]; exact hreadAll acc hacc i hi
                have hin0 := hholesInv _ hmr hhole
                rw [hu] at hin0
                exact inRange_zero_false hin0
              · have hreadsNil := (huncNz hu).1
                rw [hreadsNil] at hacc; cases hacc
            · rw [← byteStepWrites_registers hcm.regs] at hacc
              have hmw : mMask0.writable (acc.address + UInt64.ofNat j) = true := by
                rw [← hwM]; exact hwriteAll acc hacc j hj
              exact (hwriteDisj _ (hmMaskW _ hmw) f hf i hi).symm
          -- Compute `SafeAt` and `step` and `holeStep` for the machine
          let mBefore : Machine := { core, pc := ⟨blk, 0⟩, returns := frames, status := .running, kernel := ksOpt }
          let mMid : Machine := { core := midC.core, pc := ⟨blk, 0⟩, returns := frames, status := .running, kernel := some ⟨midC.rip, midC.flags⟩ }
          have hbeqF : (stM.rip.toNat == blob.retOffset) = false := beq_false_of_ne hnotRet
          have hsafeAt : SafeAt checked.program holes mBefore := by
            simp only [SafeAt, mBefore, hblk, Array.getElem?_empty, UInt32.toNat_zero, Array.size_empty,
              true_and, hksRip, hbeqF, Bool.false_eq_true, ↓reduceIte]
            exact hsafeStep
          have hstepM : step runtime checked mBefore = mMid := by
            simp only [step, mBefore, hblk, Array.getElem?_empty, UInt32.toNat_zero, Array.size_empty,
              beq_self_eq_true, ↓reduceIte, executeTerminator, hksRip, hksFl, hbeqF, Bool.false_eq_true, hsC, mMid]
          have hholesNextEq : holeStep checked.program mBefore holes = byteStepHoles holes blob.bytes stM.rip core := by
            simp only [holeStep, mBefore, hblk, Array.getElem?_empty, terminatorHoles, hksRip, hbeqF,
              Bool.false_eq_true, ↓reduceIte]
          -- Maintain `hholesInv` for `midM`
          have hholesInvMid : ∀ a, mMask0.readable a = true →
              byteStepHoles holes blob.bytes stM.rip core a →
              inRange (rsp0 - 48) (unclearBytes (blob.usesPush6) midM.rip.toNat) a := by
            intro a hmr hha
            by_cases hu : unclearBytes (blob.usesPush6) stM.rip.toNat = 0
            · have haOld : holes a := clearAccesses_mono hha
              have hin0 := hholesInv a hmr haOld
              rw [hu] at hin0
              exact (inRange_zero_false hin0).elim
            · obtain ⟨_, hwrites, huSub⟩ := huncNz hu
              have hha' : clearRange holes ((rsp0 - 48) + UInt64.ofNat (unclearBytes (blob.usesPush6) midM.rip.toNat)) 8 a := by
                simpa only [byteStepHoles, ← byteStepWrites_registers hcm.regs, hwrites, clearAccesses] using hha
              have hinOld := hholesInv a hmr hha'.1
              have huEq : unclearBytes (blob.usesPush6) stM.rip.toNat - 8 = unclearBytes (blob.usesPush6) midM.rip.toNat := by omega
              have hres := inRange_clear_top8 (u := unclearBytes (blob.usesPush6) stM.rip.toNat) (by omega) hinOld (by rw [huEq]; exact hha'.2)
              rwa [huEq] at hres
          obtain ⟨holesR, coreR, hrest, hcmR, hholesSub, hrR, hwR⟩ :=
            byteRun_body_loop hblk runtime frames rsp0 writeOK hwriteDisj mMask0 hmMaskW hmMaskRsp hcfg validSet hvalidAll
              fuel midM stMR midC.core (byteStepHoles holes blob.bytes stM.rip core) (some ⟨midC.rip, midC.flags⟩)
              hrun hcmMid (hrPermM.trans hrM) (hwPermM.trans hwM)
              (by simpa using hripMid.symm) (by simpa using hflMid.symm)
              hnxtOff hnxtRsp hholesInvMid
          have hkernFinal : (if fuel == 0 then some ({ relRip := midC.rip, flags := midC.flags } : KernelState)
              else some ({ relRip := stMR.rip, flags := stMR.flags } : KernelState)) =
              some ({ relRip := stMR.rip, flags := stMR.flags } : KernelState) := by
            cases fuel with
            | zero =>
                simp only [ByteEval.run, Except.ok.injEq] at hrun
                subst hrun; simp [hripMid, hflMid]
            | succ _ => rfl
          rw [hkernFinal] at hrest
          refine ⟨holesR, coreR,
            SafeSteps.cons hsafeAt hstepM (by rw [hholesNextEq]; exact hrest),
            hcmR, fun a ha => clearAccesses_mono (hholesSub a ha), hrR.trans hrPermC, hwR.trans hwPermC⟩

/-- **Master Bridge Theorem**: lifts any `ByteEval.run blob.bytes 0 fuel stM0 = .ok stMR` on
`mkMaskedMem core0.memory holes0 writeOK rsp0 (blob.usesPush6)` stopping at `stMR.rip = blob.retOffset`
into `fuel + 1` certified `SafeSteps` on `{ instructions := #[], terminator := .externBlob blob }`
returning cleanly to `frame.continuation` with `0 < fuel + 1`, exact frame preservation
outside `writeOK`, `CalleeSavedPreserved`, and `holesF ⊆ holes0`. -/
theorem byteRun_body_to_safeSteps {checked : Checked} {blk : BlockId} {blob : ExternBlob}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blob })
    (hcfg : BlobCfgOk blob)
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (writeOK : Word → Prop)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true)
    (hwriteDisj : ∀ a, writeOK a → ∀ f ∈ frame :: rest, ∀ i < 8, a ≠ f.returnSlot + UInt64.ofNat i)
    {fuel : Nat} {stMR : ByteEval.State}
    (hrun : ByteEval.run blob.bytes 0 fuel
      { core := { core0 with memory := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) (blob.usesPush6) }
        rip := 0
        flags := {} } = .ok stMR)
    (hripR : stMR.rip = UInt64.ofNat blob.retOffset)
    (hrspR : stMR.core.readReg .rsp = core0.readReg .rsp)
    (hcsR : CalleeSavedPreserved { core0 with memory := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) (blob.usesPush6) } stMR.core) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      coreF.readReg .rax = stMR.core.readReg .rax ∧
      CalleeSavedPreserved core0 coreF ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      coreF.memory.bytes = stMR.core.memory.bytes ∧
      (∀ a, holesF a → holes0 a) ∧
      (∀ a, ¬ writeOK a → coreF.memory.bytes a = core0.memory.bytes a) := by
  let rsp0 := core0.readReg .rsp
  let mMask0 := mkMaskedMem core0.memory holes0 writeOK rsp0 (blob.usesPush6)
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask0 }, rip := 0, flags := {} }
  have ⟨validSet, _, hhas0, hvalidAll'⟩ := hcfg
  have hcm0 : CoreMask stM0.core core0 := ⟨rfl, rfl, rfl, mkMaskedMem_mask core0.memory holes0 writeOK rsp0 (blob.usesPush6)⟩
  have hd0 : expectedDepth blob.retOffset (blob.usesPush6) 0 = 0 := by
    unfold expectedDepth; cases blob.usesPush6 <;> simp
  have hholes0Inv : ∀ a, mMask0.readable a = true → holes0 a →
      inRange (rsp0 - 48) (unclearBytes (blob.usesPush6) 0) a := by
    intro a hmr hh
    rcases mkMaskedMem_readable_spec hmr with ⟨hp6, hin⟩ | hnh
    · unfold unclearBytes; simp [hp6]; exact hin
    · exact absurd hh hnh
  obtain ⟨holesR, coreR, hbodySteps, hcmR, hholesSub, hrR, hwR⟩ :=
    byteRun_body_loop hblk runtime (frame :: rest) rsp0 writeOK hwriteDisj mMask0
      (fun _ h => mkMaskedMem_writable_spec h) (mkMaskedMem_rsp0_unreadable hretHole)
      hcfg validSet hvalidAll' fuel stM0 stMR core0 holes0 none hrun hcm0 rfl rfl rfl rfl
      (.inr hhas0) (by simp [stM0, hd0, rsp0, Core.readReg]) hholes0Inv
  have h0lt : 0 < blob.retOffset := by
    have hce0 := hvalidAll' 0 hhas0
    simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at hce0
    exact hce0.1
  have hfuelPos : 0 < fuel := by
    cases fuel with
    | zero =>
        simp only [ByteEval.run, Except.ok.injEq] at hrun
        have hr0 : stMR.rip = 0 := by rw [← hrun]
        rw [hr0] at hripR
        have hkLt : blob.size < 2 ^ 64 := by
          have hwf : blob.wellFormed = true := checked.externBlob_wf hblk rfl
          have hlt := ExternBlob.size_lt_of_wf hwf
          unfold externBlobMaxBytes at hlt
          omega
        have htn := congrArg UInt64.toNat hripR
        simp only [UInt64.toNat_zero, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (Nat.lt_trans (ExternBlob.retOffset_lt_of_wf (checked.externBlob_wf hblk rfl)) hkLt)] at htn
        omega
    | succ _ => exact Nat.succ_pos _
  have hfuelNe0 : (fuel == 0) = false := beq_false_of_ne (by omega)
  simp only [hfuelNe0, Bool.false_eq_true, ↓reduceIte] at hbodySteps
  obtain ⟨_, _, hbytesOutM⟩ := byteRun_perms hrun
  have hbytesOut : ∀ a, ¬ writeOK a → coreR.memory.bytes a = core0.memory.bytes a := by
    intro a ha
    rw [← hcmR.mem.bytes]
    exact hbytesOutM a (mkMaskedMem_writable_false ha)
  have hretPres : coreR.memory.read64? rsp0 = .ok frame.continuation.encode := by
    have hnotW : ∀ i < 8, ¬ writeOK (rsp0 + UInt64.ofNat i) := fun i hi hw =>
      hwriteDisj _ hw frame List.mem_cons_self i hi (by rw [hretSlot])
    have hreadEq : coreR.memory.read64? rsp0 = core0.memory.read64? rsp0 := by
      unfold Memory.read64? Memory.read?
      rw [hrR]
      split
      · exact congrArg Except.ok (Memory.readLittle_congr coreR.memory core0.memory rsp0 8
          (fun i hi => hbytesOut _ (hnotW i hi)))
      · rfl
    rw [hreadEq]; exact hretVal
  have hrspCR : coreR.readReg .rsp = rsp0 := by
    change coreR.registers .rsp = rsp0; rw [← hcmR.regs]; exact hrspR
  have hcsCR : CalleeSavedPreserved core0 coreR := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change coreR.registers .rbx = core0.registers .rbx; rw [← hcmR.regs]; exact hcsR.1
    · change coreR.registers .rbp = core0.registers .rbp; rw [← hcmR.regs]; exact hcsR.2.1
    · change coreR.registers .r12 = core0.registers .r12; rw [← hcmR.regs]; exact hcsR.2.2.1
    · change coreR.registers .r13 = core0.registers .r13; rw [← hcmR.regs]; exact hcsR.2.2.2.1
    · change coreR.registers .r14 = core0.registers .r14; rw [← hcmR.regs]; exact hcsR.2.2.2.2.1
    · change coreR.registers .r15 = core0.registers .r15; rw [← hcmR.regs]; exact hcsR.2.2.2.2.2
  have hcsMatchR : coreR.calleeSavedMatch frame.calleeSaved = true :=
    calleeSavedMatch_of_preserved hcs0 hcsCR
  have hkLt : blob.size < 2 ^ 64 := by
    have hwf : blob.wellFormed = true := checked.externBlob_wf hblk rfl
    have hlt := ExternBlob.size_lt_of_wf hwf
    unfold externBlobMaxBytes at hlt
    omega
  have hripRToNat : stMR.rip.toNat = blob.retOffset := by
    rw [hripR, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans (ExternBlob.retOffset_lt_of_wf (checked.externBlob_wf hblk rfl)) hkLt)]
  let mAtRet : Machine :=
    { core := coreR, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running,
      kernel := some ⟨stMR.rip, stMR.flags⟩ }
  let coreF := coreR.setReg .rsp (rsp0 + 8)
  have hsafeRet : SafeAt checked.program holesR mAtRet := by
    simp only [SafeAt, mAtRet, hblk, Array.getElem?_empty, UInt32.toNat_zero, Array.size_empty,
      true_and, Option.getD_some, hripRToNat, beq_self_eq_true, ↓reduceIte]
    exact ⟨hrspCR.trans hretSlot.symm, by rw [hretSlot]; exact hretPres, hcsMatchR⟩
  have hstepRet : step runtime checked mAtRet =
      { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } := by
    simp only [step, mAtRet, hblk, Array.getElem?_empty, UInt32.toNat_zero, Array.size_empty,
      beq_self_eq_true, ↓reduceIte, executeTerminator, Option.getD_some, hripRToNat,
      hrspCR, hretSlot, rsp0, bne_self_eq_false, Bool.false_eq_true, hretPres, hcsMatchR,
      Bool.not_true, coreF]
  have hholesRet : holeStep checked.program mAtRet holesR = holesR := by
    simp only [holeStep, mAtRet, hblk, Array.getElem?_empty, terminatorHoles, Option.getD_some,
      hripRToNat, beq_self_eq_true, ↓reduceIte]
  have hretStep : SafeSteps runtime checked 1 holesR mAtRet holesR
      { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } := by
    have h1 := SafeSteps.single hsafeRet hstepRet
    rw [hholesRet] at h1
    exact h1
  refine ⟨fuel + 1, holesR, coreF, Nat.succ_pos fuel, hbodySteps.append hretStep,
    by simp [coreF, Core.setReg, Core.readReg, Registers.set, rsp0],
    by change (coreR.setReg .rsp (rsp0 + 8)).registers .rax = _; simp [Core.setReg, Registers.set, ← hcmR.regs]; rfl,
    ⟨by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.1,
     by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.2.1,
     by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.2.2.1,
     by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.2.2.2.1,
     by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.2.2.2.2.1,
     by simp [coreF, Core.setReg, Core.readReg, Registers.set]; exact hcsCR.2.2.2.2.2⟩,
    hrR, hwR, hcmR.mem.bytes.symm, hholesSub, hbytesOut⟩

/-! ## 6. Shared Disjointness & Postcondition Helpers -/

theorem memArray_of_bytes_eq {m1 m2 : Memory} {base : Word} {arr : Array UInt64}
    (hm1 : MemArray m1 base arr) (hb : m2.bytes = m1.bytes)
    (hr : ∀ off < 8 * arr.size, m2.readable (base + UInt64.ofNat off) = true) :
    MemArray m2 base arr := by
  refine ⟨hm1.aligned, hm1.noWrap, hr, fun j hj => ?_⟩
  rw [← hm1.matchesLimbs j hj]
  exact Memory.readLittle_congr m2 m1 (base + UInt64.ofNat (8 * j)) 8 (fun _ _ => congrFun hb _)

/-- Exact-footprint byte predicate: `[base + 8*i, base + 8*i + 8)` for `i < len` satisfying `P i`. -/
def inRangeP (base : Word) (len : Nat) (P : Nat → Prop) (addr : Word) : Prop :=
  ∃ i < len, P i ∧ ∃ off < 8, addr = base + UInt64.ofNat (8 * i + off)

/-- Exact-footprint hole-freedom on limb indices satisfying `P`. -/
def ReadableDataP (holes : Holes) (base : Word) (len : Nat) (P : Nat → Prop) : Prop :=
  ∀ i < len, P i → ∀ off < 8, ¬ holes (base + UInt64.ofNat (8 * i + off))

/-- Exact-footprint frame-slot disjointness on limb indices satisfying `P`. -/
def FramesDisjointP (frames : List ReturnFrame) (base : Word) (len : Nat) (P : Nat → Prop) : Prop :=
  ∀ f ∈ frames, ∀ i < 8, ∀ j < len, P j → ∀ off < 8,
    f.returnSlot + UInt64.ofNat i ≠ base + UInt64.ofNat (8 * j + off)

theorem framesDisjointP_inRangeP {frames : List ReturnFrame} {base : Word} {len : Nat} {P : Nat → Prop}
    (h : FramesDisjointP frames base len P) :
    ∀ a, inRangeP base len P a → ∀ f ∈ frames, ∀ i < 8, a ≠ f.returnSlot + UInt64.ofNat i := by
  intro a ⟨j, hj, hp, off, hoff, heq⟩ f hf i hi
  rw [heq]; exact (h f hf i hi j hj hp off hoff).symm

theorem memArrayP_mkMaskedMem {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 base : Word} {push6 : Bool} {arr : Array UInt64} {Pr Pv : Nat → Prop}
    (hm : MemArrayP m0 base arr Pr Pv) (hr : ReadableDataP holes0 base arr.size Pr) :
    MemArrayP (mkMaskedMem m0 holes0 writeOK rsp0 push6) base arr Pr Pv := by
  open Classical in
  refine ⟨hm.aligned, hm.noWrap, fun i hi hpr off hoff => ?_, fun i hi hpv => ?_⟩
  · unfold mkMaskedMem; dsimp only
    have hnh : ¬ holes0 (base + UInt64.ofNat (8 * i + off)) := hr i hi hpr off hoff
    rw [hm.readable i hi hpr off hoff, ite_eq_left (Or.inr hnh)]; rfl
  · rw [← hm.matchesLimbs i hi hpv]
    exact Memory.readLittle_congr _ _ _ 8 (fun _ _ => rfl)

theorem memWritableP_mkMaskedMem {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop}
    {rsp0 base : Word} {push6 : Bool} {len : Nat} {Pw : Nat → Prop}
    (hw : MemWritableP m0 base len Pw)
    (hok : ∀ i < len, Pw i → ∀ off < 8, writeOK (base + UInt64.ofNat (8 * i + off))) :
    MemWritableP (mkMaskedMem m0 holes0 writeOK rsp0 push6) base len Pw := by
  open Classical in
  intro i hi hpw off hoff
  unfold mkMaskedMem
  simp only [Bool.and_eq_true, hw i hi hpw off hoff, hok i hi hpw off hoff, ↓reduceIte, and_self]

theorem memArrayP_of_bytes_eq {m1 m2 : Memory} {base : Word} {arr : Array UInt64} {Pr Pv : Nat → Prop}
    (hm1 : MemArrayP m1 base arr Pr Pv) (hb : m2.bytes = m1.bytes)
    (hr : ∀ i < arr.size, Pr i → ∀ off < 8, m2.readable (base + UInt64.ofNat (8 * i + off)) = true) :
    MemArrayP m2 base arr Pr Pv := by
  refine ⟨hm1.aligned, hm1.noWrap, hr, fun j hj hpv => ?_⟩
  rw [← hm1.matchesLimbs j hj hpv]
  exact Memory.readLittle_congr m2 m1 (base + UInt64.ofNat (8 * j)) 8 (fun _ _ => congrFun hb _)

theorem framesDisjoint_inRange {frames : List ReturnFrame} {base : Word} {n : Nat}
    (h : FramesDisjoint frames base n) :
    ∀ a, inRange base n a → ∀ f ∈ frames, ∀ i < 8, a ≠ f.returnSlot + UInt64.ofNat i := by
  intro a ⟨j, hj, heq⟩ f hf i hi
  rw [heq]; exact (h f hf i hi j hj).symm

theorem hrspDisj_of_framesDisjoint {frame : ReturnFrame} {rest : List ReturnFrame}
    {base rsp0 : Word} {len : Nat}
    (hlen : 0 < len)
    (hretSlot : frame.returnSlot = rsp0)
    (hnoBase : base.toNat + 8 * len < 2 ^ 64)
    (hnoRsp : rsp0.toNat + 8 ≤ 2 ^ 64)
    (hdisj : FramesDisjoint (frame :: rest) base (8 * len)) :
    DisjointRanges base len rsp0 1 := by
  exact Classical.byContradiction fun hc => by
    unfold DisjointRanges at hc
    have hlt1 : rsp0.toNat < base.toNat + 8 * len := by omega
    have hlt2 : base.toNat < rsp0.toNat + 8 := by omega
    by_cases hle : base.toNat ≤ rsp0.toNat
    · have hne := hdisj frame List.mem_cons_self 0 (by decide) (rsp0.toNat - base.toNat) (by omega)
      apply hne
      rw [hretSlot]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show rsp0.toNat - base.toNat < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · have hne := hdisj frame List.mem_cons_self (base.toNat - rsp0.toNat) (by omega) 0 (by omega)
      apply hne
      rw [hretSlot]
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (show base.toNat - rsp0.toNat < 2 ^ 64 by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem disjStk7_of_framesDisjoint {frame : ReturnFrame} {rest : List ReturnFrame}
    {base rsp0 : Word} {len : Nat}
    (hlen : 0 < len)
    (hretSlot : frame.returnSlot = rsp0)
    (hnoBase : base.toNat + 8 * len < 2 ^ 64)
    (hrspLo : 48 ≤ rsp0.toNat) (hnoRsp : rsp0.toNat + 8 ≤ 2 ^ 64)
    (hdisjRet : FramesDisjoint (frame :: rest) base (8 * len))
    (hdisjStk6 : DisjointRanges base len (rsp0 - 48) 6) :
    DisjointRanges base len (rsp0 - 48) 7 := by
  have hsub : (rsp0 - 48).toNat = rsp0.toNat - 48 := by
    simpa only [show (48 : UInt64) = UInt64.ofNat 48 from rfl] using sub_u64_exact rsp0 48 hrspLo
  have hret := hrspDisj_of_framesDisjoint hlen hretSlot hnoBase hnoRsp hdisjRet
  rcases hdisjStk6 with h | h
  · exact Or.inl h
  · rcases hret with hr | hr
    · omega
    · exact Or.inr (by omega)

/-! ## 7. All 16 Whole-Kernel `SafeSteps` Bridge Theorems -/

/-- 1. `ixmp_add_n` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_add_n_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobAddN })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64)
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hmD : MemArrayP core0.memory dstPtr dst (fun _ => False)) (hwD : MemWritable core0.memory dstPtr a.size)
    (hmA : MemArray core0.memory aPtr a) (hmB : MemArray core0.memory bPtr b)
    (hreadA : ReadableData holes0 aPtr (8 * a.size))
    (hreadB : ReadableData holes0 bPtr (8 * b.size))
    (hfrD : FramesDisjoint (frame :: rest) dstPtr (8 * a.size))
    (hdisjRsp : DisjointRanges dstPtr a.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = dstPtr) (hrsi : core0.readReg .rsi = aPtr)
    (hrdx : core0.readReg .rdx = bPtr) (hrcx : core0.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core) (dst' : Array UInt64),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      dst'.size = a.size ∧
      (coreF.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + (coreF.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow a 0 a.size + natOfWindow b 0 a.size ∧
      MemArrayP coreF.memory dstPtr dst' (fun _ => False) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange dstPtr (8 * a.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange dstPtr (8 * a.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨fuel, stMR, dst', hrun, hripR, hrspR, hcsR, hsz', hraxLe, hnat, hmD', _, _, _⟩ :=
    ixmp_add_n_body 0 dstPtr aPtr bPtr dst a b stM0 hszD hszB hdisjA hdisjB rfl
      (memArrayP_mkMaskedMem hmD (fun _ _ h => False.elim h))
      (memWritable_mkMaskedMem hwD (fun off hoff => ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hmA hreadA) (memArray_mkMaskedMem hmB hreadB)
      hrdi hrsi hrdx hrcx hrspAl hrspNo hdisjRsp
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hraxF, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_add_n runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfrD)
      (by rw [bytes_eq_add_n]; exact hrun)
      (by simpa [retOffset_eq_add_n] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, dst', hpos, hsteps, hrspF, hcsF, hsz',
    by rw [hraxF]; exact hraxLe, by rw [hraxF]; exact hnat,
    memArrayP_of_bytes_eq hmD' hbF (fun _ _ h => False.elim h),
    hrF, hwF, hsub, hout⟩

/-- 2. `ixmp_sub_n` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_sub_n_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobSubN })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (dstPtr aPtr bPtr : Word) (dst a b : Array UInt64)
    (hszD : dst.size = a.size) (hszB : b.size = a.size)
    (hdisjA : DisjointRanges dstPtr a.size aPtr a.size)
    (hdisjB : DisjointRanges dstPtr a.size bPtr a.size)
    (hmD : MemArrayP core0.memory dstPtr dst (fun _ => False)) (hwD : MemWritable core0.memory dstPtr a.size)
    (hmA : MemArray core0.memory aPtr a) (hmB : MemArray core0.memory bPtr b)
    (hreadA : ReadableData holes0 aPtr (8 * a.size))
    (hreadB : ReadableData holes0 bPtr (8 * b.size))
    (hfrD : FramesDisjoint (frame :: rest) dstPtr (8 * a.size))
    (hdisjRsp : DisjointRanges dstPtr a.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = dstPtr) (hrsi : core0.readReg .rsi = aPtr)
    (hrdx : core0.readReg .rdx = bPtr) (hrcx : core0.readReg .rcx = UInt64.ofNat a.size)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core) (dst' : Array UInt64),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      dst'.size = a.size ∧
      (coreF.readReg .rax).toNat ≤ 1 ∧
      natOfWindow dst' 0 a.size + natOfWindow b 0 a.size =
        natOfWindow a 0 a.size + (coreF.readReg .rax).toNat * (2 ^ 64) ^ a.size ∧
      MemArrayP coreF.memory dstPtr dst' (fun _ => False) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange dstPtr (8 * a.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange dstPtr (8 * a.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨fuel, stMR, dst', hrun, hripR, hrspR, hcsR, hsz', hraxLe, hnat, hmD', _, _, _⟩ :=
    ixmp_sub_n_body 0 dstPtr aPtr bPtr dst a b stM0 hszD hszB hdisjA hdisjB rfl
      (memArrayP_mkMaskedMem hmD (fun _ _ h => False.elim h))
      (memWritable_mkMaskedMem hwD (fun off hoff => ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hmA hreadA) (memArray_mkMaskedMem hmB hreadB)
      hrdi hrsi hrdx hrcx hrspAl hrspNo hdisjRsp
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hraxF, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_sub_n runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfrD)
      (by rw [bytes_eq_sub_n]; exact hrun)
      (by simpa [retOffset_eq_sub_n] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, dst', hpos, hsteps, hrspF, hcsF, hsz',
    by rw [hraxF]; exact hraxLe, by rw [hraxF]; exact hnat,
    memArrayP_of_bytes_eq hmD' hbF (fun _ _ h => False.elim h),
    hrF, hwF, hsub, hout⟩

/-- 3. `ixmp_addmul1_adx` (`--isa modern` & `--isa avx512`). -/
theorem ixmpKernel_addmul1_adx_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobAddMul1Adx })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (dstPtr aPtr m : Word) (dst a : Array UInt64)
    (hszD : dst.size = a.size)
    (hdisj : DisjointRanges dstPtr a.size aPtr a.size)
    (hmD : MemArray core0.memory dstPtr dst) (hwD : MemWritable core0.memory dstPtr a.size)
    (hmA : MemArray core0.memory aPtr a)
    (hreadD : ReadableData holes0 dstPtr (8 * dst.size))
    (hreadA : ReadableData holes0 aPtr (8 * a.size))
    (hfrD : FramesDisjoint (frame :: rest) dstPtr (8 * a.size))
    (hdisjRsp : DisjointRanges dstPtr a.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = dstPtr) (hrsi : core0.readReg .rsi = aPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat a.size) (hrcx : core0.readReg .rcx = m)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core) (dst' : Array UInt64),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      dst'.size = a.size ∧
      natOfWindow dst' 0 a.size + (coreF.readReg .rax).toNat * (2 ^ 64) ^ a.size =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * m.toNat ∧
      MemArray coreF.memory dstPtr dst' ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange dstPtr (8 * a.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange dstPtr (8 * a.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨fuel, stMR, dst', hrun, hripR, hrspR, hcsR, hsz', hnat, hmD', _, _⟩ :=
    ixmp_addmul1_adx_body 0 dstPtr aPtr m dst a stM0 hszD hdisj rfl
      (memArray_mkMaskedMem hmD hreadD)
      (memWritable_mkMaskedMem hwD (fun off hoff => ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hmA hreadA)
      hrdi hrsi hrdx hrcx hrspAl hrspNo hdisjRsp
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hraxF, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_addmul1_adx runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfrD)
      (by rw [bytes_eq_addmul1_adx]; exact hrun)
      (by simpa [retOffset_eq_addmul1_adx] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, dst', hpos, hsteps, hrspF, hcsF, hsz',
    by rw [hraxF]; exact hnat,
    memArray_of_bytes_eq hmD' hbF (fun off hoff => by rw [hrF]; exact hmD.readable off (by omega)),
    hrF, hwF, hsub, hout⟩

/-- 4. `ixmp_addmul2_adx` (`--isa modern` & `--isa avx512`). -/
theorem ixmpKernel_addmul2_adx_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobAddMul2Adx })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (dstPtr aPtr m0 m1 : Word) (dst a : Array UInt64)
    (hszD : dst.size = a.size + 2)
    (hdisj : DisjointRanges dstPtr (a.size + 2) aPtr a.size)
    (hmD : MemArrayP core0.memory dstPtr dst (fun i => i < a.size)) (hwD : MemWritable core0.memory dstPtr (a.size + 2))
    (hmA : MemArray core0.memory aPtr a)
    (hreadD : ReadableData holes0 dstPtr (8 * a.size))
    (hreadA : ReadableData holes0 aPtr (8 * a.size))
    (hfrD : FramesDisjoint (frame :: rest) dstPtr (8 * (a.size + 2)))
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = dstPtr) (hrsi : core0.readReg .rsi = aPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat a.size)
    (hrcx : core0.readReg .rcx = m0) (hr8 : core0.readReg .r8 = m1)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStkD : DisjointRanges dstPtr (a.size + 2) (core0.readReg .rsp - 48) 7)
    (hdisjStkA : DisjointRanges (core0.readReg .rsp - 48) 6 aPtr a.size)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core) (dst' : Array UInt64),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      dst'.size = a.size + 2 ∧
      natOfWindow dst' 0 (a.size + 2) =
        natOfWindow dst 0 a.size + natOfWindow a 0 a.size * (m0.toNat + 2 ^ 64 * m1.toNat) ∧
      coreF.readReg .rax = limbAt dst' (a.size + 1) ∧
      MemArrayP coreF.memory dstPtr dst' (fun i => i < a.size) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange dstPtr (8 * (a.size + 2)) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRange dstPtr (8 * (a.size + 2)) addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stMR, dst', hrun, hripR, hrspR, hcsR, hsz', hnat, hrax, hmD', _, _⟩ :=
    ixmp_addmul2_adx_body 0 dstPtr aPtr m0 m1 dst a _ stM0 (fun _ hk => hk) hszD hszStk hdisj rfl
      (memArrayP_mkMaskedMem hmD (fun i _ hi off hoff => hreadD (8 * i + off) (by omega)))
      (memWritable_mkMaskedMem hwD (fun off hoff => Or.inl ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hmA hreadA)
      hrdi hrsi hrdx hrcx hr8 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStkD hdisjStkA
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hraxF, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_addmul2_adx runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjoint_inRange hfrD addr) (framesDisjoint_inRange hfrStk addr))
      (by rw [bytes_eq_addmul2_adx]; exact hrun)
      (by simpa [retOffset_eq_addmul2_adx] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, dst', hpos, hsteps, hrspF, hcsF, hsz', hnat,
    by rw [hraxF]; exact hrax,
    memArrayP_of_bytes_eq hmD' hbF (fun i hi hlt off hoff => by rw [hrF]; exact hmD.readable i (by omega) hlt off hoff),
    hrF, hwF, hsub, hout⟩

/-- 5. `ixmp_ntt_pointwise_mul_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_pointwise_mul_scalar_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobPointwiseMulScalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (hm1 : MemArray core0.memory b1Ptr buf1) (hw1 : MemWritable core0.memory b1Ptr buf1.size)
    (hm2 : MemArray core0.memory b2Ptr buf2)
    (hread1 : ReadableData holes0 b1Ptr (8 * buf1.size))
    (hread2 : ReadableData holes0 b2Ptr (8 * buf2.size))
    (hfr1 : FramesDisjoint (frame :: rest) b1Ptr (8 * buf1.size))
    (hdisjRsp : DisjointRanges b1Ptr buf1.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : core0.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : core0.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : core0.readReg .rcx = q) (hr8 : core0.readReg .r8 = qInv)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange b1Ptr (8 * buf1.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange b1Ptr (8 * buf1.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hm1', _, _⟩ :=
    ixmp_ntt_pointwise_mul_scalar_body 0 b1Ptr b2Ptr q qInv buf1 buf2 i0 rem0 h1 h2 hdisj stM0 rfl
      (memArray_mkMaskedMem hm1 hread1)
      (memWritable_mkMaskedMem hw1 (fun off hoff => ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hm2 hread2)
      hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hdisjRsp
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_pointwise_mul_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfr1)
      (by rw [bytes_eq_pointwise_mul_scalar]; exact hrun)
      (by simpa [retOffset_eq_pointwise_mul_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm1' hbF (fun off hoff => by rw [hrF]; exact hm1.readable off (by rw [pointwiseMulQLoop_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 6. `ixmp_ntt_pointwise_sqr_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_pointwise_sqr_scalar_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobPointwiseSqrScalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hdisjRsp : DisjointRanges bPtr buf.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = qInv)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange bPtr (8 * buf.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange bPtr (8 * buf.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_pointwise_sqr_scalar_body 0 bPtr q qInv buf i0 rem0 h stM0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hrspAl hrspNo hdisjRsp
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_pointwise_sqr_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfr)
      (by rw [bytes_eq_pointwise_sqr_scalar]; exact hrun)
      (by simpa [retOffset_eq_pointwise_sqr_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [pointwiseSqrQLoop_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 7. `ixmp_ntt_dif_last2_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_dif_last2_scalar_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDifLast2Scalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q q2 J Jq : Word) (buf : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = q2)
    (hr8 : core0.readReg .r8 = J) (hr9 : core0.readReg .r9 = Jq)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRange bPtr (8 * buf.size) addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_dif_last2_scalar_body 0 bPtr q q2 J Jq buf _ j0 rem0 hb hszStk stM0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => Or.inl ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStk
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dif_last2_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjoint_inRange hfr addr) (framesDisjoint_inRange hfrStk addr))
      (by rw [bytes_eq_dif_last2_scalar]; exact hrun)
      (by simpa [retOffset_eq_dif_last2_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [difFwdLast2_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 8. `ixmp_ntt_dit_first2_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_dit_first2_scalar_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDitFirst2Scalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q q2 iJ iJq : Word) (buf : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = q2)
    (hr8 : core0.readReg .r8 = iJ) (hr9 : core0.readReg .r9 = iJq)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRange bPtr (8 * buf.size) addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_dit_first2_scalar_body 0 bPtr q q2 iJ iJq buf _ j0 rem0 hb hszStk stM0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => Or.inl ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStk
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dit_first2_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjoint_inRange hfr addr) (framesDisjoint_inRange hfrStk addr))
      (by rw [bytes_eq_dit_first2_scalar]; exact hrun)
      (by simpa [retOffset_eq_dit_first2_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [ditInvFirst2_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 9. `ixmp_ntt_dif_r4_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_dif_r4_scalar_safeSteps {PB PP : Nat → Prop} {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDifR4Scalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr pPtr parPtr q q2 J Jq : Word) (buf pows : Array UInt64)
    (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (hmB : MemArrayS core0.memory bPtr buf PB) (hwB : MemWritableP core0.memory bPtr buf.size PB)
    (hmP : MemArrayS core0.memory pPtr pows PP)
    (hmPar : MemArray core0.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hreadB : ReadableDataP holes0 bPtr buf.size PB)
    (hreadP : ReadableDataP holes0 pPtr pows.size PP)
    (hreadPar : ReadableData holes0 parPtr (8 * 5))
    (hfrB : FramesDisjointP (frame :: rest) bPtr buf.size PB)
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = pPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat m)
    (hrcx : core0.readReg .rcx = UInt64.ofNat idx0)
    (hr8 : core0.readReg .r8 = UInt64.ofNat rem0)
    (hr9 : core0.readReg .r9 = parPtr)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (core0.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (core0.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 parPtr 5)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) PB ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size PB addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRangeP bPtr buf.size PB addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hmB', _, _⟩ :=
    ixmp_ntt_dif_r4_scalar_body 0 bPtr pPtr parPtr q q2 J Jq buf pows _ m j0 idx0 step2 rem0
      hmPos hs2 hb hp hszStk hPB hPP hdisjBP hdisjBPar stM0 rfl
      (memArrayP_mkMaskedMem hmB hreadB)
      (memWritableP_mkMaskedMem hwB (fun i hi hpB off hoff => Or.inl ⟨i, hi, hpB, off, hoff, rfl⟩))
      (memArrayP_mkMaskedMem hmP hreadP) (memArray_mkMaskedMem hmPar hreadPar)
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStkB hdisjStkP hdisjStkPar
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dif_r4_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjointP_inRangeP hfrB addr) (framesDisjoint_inRange hfrStk addr))
      (by rw [bytes_eq_dif_r4_scalar]; exact hrun)
      (by simpa [retOffset_eq_dif_r4_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArrayP_of_bytes_eq hmB' hbF (fun i hi hpB off hoff => by
      rw [hrF]; exact hmB.readable i (by rw [difFwdR4Inner_size] at hi; exact hi) hpB off hoff),
    hrF, hwF, hsub, hout⟩

/-- 10. `ixmp_ntt_dit_r4_scalar` (`--isa modern`, Mode `0x03`). -/
theorem ixmpKernel_dit_r4_scalar_safeSteps {PB PP : Nat → Prop} {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDitR4Scalar })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr pPtr parPtr q q2 iJ iJq : Word) (buf pows : Array UInt64)
    (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 6)
    (hmB : MemArrayS core0.memory bPtr buf PB) (hwB : MemWritableP core0.memory bPtr buf.size PB)
    (hmP : MemArrayS core0.memory pPtr pows PP)
    (hmPar : MemArray core0.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hreadB : ReadableDataP holes0 bPtr buf.size PB)
    (hreadP : ReadableDataP holes0 pPtr pows.size PP)
    (hreadPar : ReadableData holes0 parPtr (8 * 6))
    (hfrB : FramesDisjointP (frame :: rest) bPtr buf.size PB)
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = pPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat m)
    (hrcx : core0.readReg .rcx = UInt64.ofNat idx0)
    (hr8 : core0.readReg .r8 = UInt64.ofNat rem0)
    (hr9 : core0.readReg .r9 = parPtr)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (core0.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (core0.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 parPtr 6)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) PB ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size PB addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRangeP bPtr buf.size PB addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stM0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stMR, hrun, hripR, hrspR, hcsR, hmB', _, _⟩ :=
    ixmp_ntt_dit_r4_scalar_body 0 bPtr pPtr parPtr q q2 iJ iJq buf pows _ twoN m j0 idx0 step2 rem0
      hmPos hb hpHi hpLo hidxPos hszStk hPB hPP hdisjBP hdisjBPar stM0 rfl
      (memArrayP_mkMaskedMem hmB hreadB)
      (memWritableP_mkMaskedMem hwB (fun i hi hpB off hoff => Or.inl ⟨i, hi, hpB, off, hoff, rfl⟩))
      (memArrayP_mkMaskedMem hmP hreadP) (memArray_mkMaskedMem hmPar hreadPar)
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStkB hdisjStkP hdisjStkPar
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dit_r4_scalar runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjointP_inRangeP hfrB addr) (framesDisjoint_inRange hfrStk addr))
      (by rw [bytes_eq_dit_r4_scalar]; exact hrun)
      (by simpa [retOffset_eq_dit_r4_scalar] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArrayP_of_bytes_eq hmB' hbF (fun i hi hpB off hoff => by
      rw [hrF]; exact hmB.readable i (by rw [ditInvR4Inner_size] at hi; exact hi) hpB off hoff),
    hrF, hwF, hsub, hout⟩

private theorem ofAvx512_toAvx512 (st : ByteEval.State) :
    ofAvx512State (toAvx512State st) = st := by
  cases st with
  | mk c r f =>
      cases c; simp [ofAvx512State, toAvx512State, ByteEval.coreOfZmm_zmmOfCore]

private theorem decodeMixedAt_len15_of_validOrRet {blob : ExternBlob} (hwf : blob.wellFormed = true) {validSet : List Nat}
    (hvalidAll : ∀ off, validSet.contains off = true →
      checkEntry blob.bytes blob.retOffset (blob.usesPush6) validSet off = true)
    {off : Nat} (hoff : off = blob.retOffset ∨ validSet.contains off = true) :
    ∀ o args len, decodeMixedAt blob.bytes off = some ⟨.scalar o args, len⟩ → len ≤ 15 := by
  intro o args len hdm
  unfold decodeMixedAt at hdm
  by_cases hge : off ≥ blob.bytes.size
  · simp [hge] at hdm
  · simp only [hge, ↓reduceIte] at hdm
    have hle : off ≤ blob.bytes.size := by omega
    have hex : (blob.bytes.extract off blob.bytes.size).toList = blob.bytes.data.toList.drop off :=
      ba_extract_drop blob.bytes hle
    unfold decodeMixed at hdm
    cases ha : Avx512.decode (blob.bytes.data.toList.drop off) with
    | some _ => simp only [ha] at hdm; split at hdm <;> cases hdm
    | none =>
        simp only [ha] at hdm
        cases he : decodeExt (blob.bytes.data.toList.drop off) with
        | some _ => simp only [he] at hdm; split at hdm <;> cases hdm
        | none =>
            simp only [he] at hdm
            cases ho : Decode.one (blob.bytes.data.toList.drop off) with
            | none => simp [ho] at hdm
            | some po =>
                obtain ⟨op, rest⟩ := po
                cases op with
                | op o' args' =>
                    simp only [ho] at hdm
                    split at hdm
                    · simp only [Option.some.injEq, DecodedMixed.mk.injEq] at hdm
                      obtain ⟨_, rfl⟩ := hdm
                      have hdecSome : ∃ d, Decode.decodeAt blob.bytes off = some d := by
                        rcases hoff with rfl | hmem
                        · have hm : bytesMatchList blob.bytes 0 blob.bytesList = true :=
                            (bytesMatchList_iff blob.bytes 0 blob.bytesList).mpr (fun i hi => by simp [ExternBlob.bytes, hi])
                          exact ⟨⟨.ret, 1⟩, by simpa using decodeAt_ret_of_externBlob hwf hm⟩
                        · have hce := hvalidAll off hmem
                          simp only [checkEntry, Bool.and_eq_true] at hce
                          cases hde : decodeEntry blob.bytes off with
                          | none => rw [hde] at hce; cases hce.2
                          | some _ =>
                              unfold decodeEntry at hde
                              cases hd : Decode.decodeAt blob.bytes off with
                              | some d => exact ⟨d, rfl⟩
                              | none =>
                                  have h512None : ByteEval.decodeAvx512At blob.bytes off = none := by
                                    unfold ByteEval.decodeAvx512At Avx512.decodeAt decodeExtAt
                                    simp only [hle, ↓reduceIte, hex, ha, he, bind, Option.bind_none]
                                  rw [hd, h512None] at hde; cases hde
                      obtain ⟨d, hd⟩ := hdecSome
                      unfold Decode.decodeAt at hd
                      simp only [hge, ↓reduceIte, ho, bind, Option.bind_some] at hd
                      split at hd
                      · rename_i hcond
                        exact decide_eq_true_eq.mp (Bool.and_eq_true _ _ |>.mp hcond).2
                      · cases hd
                    · cases hdm

private theorem mixedRun_to_byteRun_cfg_loop {blob : ExternBlob} (hwf : blob.wellFormed = true) (hcfg : BlobCfgOk blob) {validSet : List Nat}
    (hvalidAll : ∀ off, validSet.contains off = true →
      checkEntry blob.bytes blob.retOffset (blob.usesPush6) validSet off = true)
    (rsp0 : Word) (mMask0 : Memory) (hmMaskRsp : mMask0.readable rsp0 = false) :
    ∀ {fuel : Nat} {st st' : Avx512State},
      mixedRun blob.bytes 0 fuel st = .ok st' →
      st.core.memory.readable = mMask0.readable →
      (st.rip.toNat = blob.retOffset ∨ validSet.contains st.rip.toNat = true) →
      st.core.readReg .rsp = rsp0 - UInt64.ofNat (expectedDepth blob.retOffset (blob.usesPush6) st.rip.toNat) →
      ByteEval.run blob.bytes 0 fuel (ofAvx512State st) = .ok (ofAvx512State st')
  | 0, _, _, h, _, _, _ => by simp [mixedRun] at h; subst h; rfl
  | fuel + 1, st, st', h, hrM, hoff, hrsp => by
      unfold mixedRun at h
      cases hs : mixedStep blob.bytes 0 st with
      | error _ => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp only [hs, bind, Except.bind] at h
          have hsub : (st.rip - 0).toNat = st.rip.toNat := by simp
          have hlen15 : ∀ o args len, decodeMixedAt blob.bytes (st.rip - 0).toNat = some ⟨.scalar o args, len⟩ → len ≤ 15 := by
            rw [hsub]; exact decodeMixedAt_len15_of_validOrRet hwf hvalidAll hoff
          have hstepB := mixedStep_to_byteStep hlen15 hs
          have hnotRet : st.rip.toNat ≠ blob.retOffset := by
            intro hret
            have hrsp0 : (ofAvx512State st).core.readReg .rsp = rsp0 := by
              change st.core.readReg .rsp = rsp0
              rw [hrsp, hret, expectedDepth_retOffset hcfg]; simp
            exact byteStep_ret_impossible hwf (st := ofAvx512State st) hret
              (by change st.core.memory.readable ((ofAvx512State st).core.readReg .rsp) = false
                  rw [hrsp0, hrM]; exact hmMaskRsp) hstepB
          have hce := hvalidAll st.rip.toNat (hoff.resolve_left hnotRet)
          obtain ⟨hnxtOff, hnxtRsp, _, _, _⟩ := decodeStep_info_sound hwf hce rfl hrsp hstepB
          obtain ⟨hrPerm, _, _⟩ := byteStep_perms hstepB
          unfold ByteEval.run
          rw [hstepB]
          exact mixedRun_to_byteRun_cfg_loop hwf hcfg hvalidAll rsp0 mMask0 hmMaskRsp h
            (hrPerm.trans hrM) hnxtOff hnxtRsp

private theorem mixedRun_to_byteRun_cfg {blob : ExternBlob} (hwf : blob.wellFormed = true) (hcfg : BlobCfgOk blob)
    {m0 : Memory} {holes0 : Holes} {writeOK : Word → Prop} {core0 : Core}
    (hretHole : holes0 (core0.readReg .rsp))
    {fuel : Nat} {stAR : Avx512State}
    (hrunA : mixedRun blob.bytes 0 fuel
      (toAvx512State { core := { core0 with memory := mkMaskedMem m0 holes0 writeOK (core0.readReg .rsp) (blob.usesPush6) }
                       rip := 0, flags := {} }) = .ok stAR) :
    ByteEval.run blob.bytes 0 fuel
      { core := { core0 with memory := mkMaskedMem m0 holes0 writeOK (core0.readReg .rsp) (blob.usesPush6) }
        rip := 0, flags := {} } = .ok (ofAvx512State stAR) := by
  have ⟨validSet, _, hhas0, hvalidAll'⟩ := hcfg
  have hd0 : expectedDepth blob.retOffset (blob.usesPush6) 0 = 0 := by
    unfold expectedDepth; cases blob.usesPush6 <;> simp
  have hres := mixedRun_to_byteRun_cfg_loop hwf hcfg hvalidAll' (core0.readReg .rsp)
    (mkMaskedMem m0 holes0 writeOK (core0.readReg .rsp) (blob.usesPush6))
    (mkMaskedMem_rsp0_unreadable hretHole) hrunA rfl (.inr hhas0) (by simp [toAvx512State, hd0, Core.readReg])
  simpa only [ofAvx512_toAvx512] using hres

/-- 11. `ixmp_ntt_pointwise_mul_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_pointwise_mul_avx512_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobPointwiseMulAvx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (b1Ptr b2Ptr q qInv : Word) (buf1 buf2 : Array UInt64) (i0 rem0 : Nat)
    (h1 : i0 + rem0 ≤ buf1.size) (h2 : i0 + rem0 ≤ buf2.size)
    (hdisj : DisjointRanges b1Ptr buf1.size b2Ptr buf2.size)
    (hm1 : MemArray core0.memory b1Ptr buf1) (hw1 : MemWritable core0.memory b1Ptr buf1.size)
    (hm2 : MemArray core0.memory b2Ptr buf2)
    (hread1 : ReadableData holes0 b1Ptr (8 * buf1.size))
    (hread2 : ReadableData holes0 b2Ptr (8 * buf2.size))
    (hfr1 : FramesDisjoint (frame :: rest) b1Ptr (8 * buf1.size))
    (hdisjRsp : DisjointRanges b1Ptr buf1.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = b1Ptr + UInt64.ofNat (8 * i0))
    (hrsi : core0.readReg .rsi = b2Ptr + UInt64.ofNat (8 * i0))
    (hrdx : core0.readReg .rdx = UInt64.ofNat rem0)
    (hrcx : core0.readReg .rcx = q) (hr8 : core0.readReg .r8 = qInv)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory b1Ptr (pointwiseMulQLoop q qInv buf1 buf2 i0 rem0 h1 h2) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange b1Ptr (8 * buf1.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange b1Ptr (8 * buf1.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hm1', _, _⟩ :=
    ixmp_ntt_pointwise_mul_avx512_body 0 b1Ptr b2Ptr q qInv buf1 buf2 i0 rem0 h1 h2 hdisj stA0 rfl
      (memArray_mkMaskedMem hm1 hread1)
      (memWritable_mkMaskedMem hw1 (fun off hoff => ⟨off, hoff, rfl⟩))
      (memArray_mkMaskedMem hm2 hread2)
      hrdi hrsi hrdx hrcx hr8 hrspAl hrspNo hdisjRsp
  have hrunB := mixedRun_to_byteRun_cfg blobPointwiseMulAvx512_wf blobCfgOk_pointwise_mul_avx512 hretHole (by rw [bytes_eq_pointwise_mul_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_pointwise_mul_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfr1) hrunB
      (by simpa [ofAvx512State, retOffset_eq_pointwise_mul_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm1' hbF (fun off hoff => by rw [hrF]; exact hm1.readable off (by rw [pointwiseMulQLoop_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 12. `ixmp_ntt_pointwise_sqr_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_pointwise_sqr_avx512_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobPointwiseSqrAvx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q qInv : Word) (buf : Array UInt64) (i0 rem0 : Nat)
    (h : i0 + rem0 ≤ buf.size)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hdisjRsp : DisjointRanges bPtr buf.size (core0.readReg .rsp) 1)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * i0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = qInv)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (pointwiseSqrQLoop q qInv buf i0 rem0 h) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ inRange bPtr (8 * buf.size) addr → coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let writeOK := inRange bPtr (8 * buf.size)
  let mMask := mkMaskedMem core0.memory holes0 writeOK (core0.readReg .rsp) false
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_pointwise_sqr_avx512_body 0 bPtr q qInv buf i0 rem0 h stA0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hrspAl hrspNo hdisjRsp
  have hrunB := mixedRun_to_byteRun_cfg blobPointwiseSqrAvx512_wf blobCfgOk_pointwise_sqr_avx512 hretHole (by rw [bytes_eq_pointwise_sqr_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_pointwise_sqr_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0 (framesDisjoint_inRange hfr) hrunB
      (by simpa [ofAvx512State, retOffset_eq_pointwise_sqr_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [pointwiseSqrQLoop_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 13. `ixmp_ntt_dif_last2_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_dif_last2_avx512_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDifLast2Avx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q q2 J Jq : Word) (buf : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hq2Pos : 0 < q2.toNat)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = q2)
    (hr8 : core0.readReg .r8 = J) (hr9 : core0.readReg .r9 = Jq)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (difFwdLast2 q q2 J Jq buf j0 rem0 hb) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRange bPtr (8 * buf.size) addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_dif_last2_avx512_body 0 bPtr q q2 J Jq buf _ j0 rem0 hb hszStk hq2Pos stA0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => Or.inl ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStk
  have hrunB := mixedRun_to_byteRun_cfg blobDifLast2Avx512_wf blobCfgOk_dif_last2_avx512 hretHole (by rw [bytes_eq_dif_last2_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dif_last2_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjoint_inRange hfr addr) (framesDisjoint_inRange hfrStk addr)) hrunB
      (by simpa [ofAvx512State, retOffset_eq_dif_last2_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [difFwdLast2_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 14. `ixmp_ntt_dit_first2_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_dit_first2_avx512_safeSteps {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDitFirst2Avx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr q q2 iJ iJq : Word) (buf : Array UInt64) (j0 rem0 : Nat)
    (hb : j0 + 4 * rem0 ≤ buf.size) (hq2Pos : 0 < q2.toNat)
    (hm : MemArray core0.memory bPtr buf) (hw : MemWritable core0.memory bPtr buf.size)
    (hread : ReadableData holes0 bPtr (8 * buf.size))
    (hfr : FramesDisjoint (frame :: rest) bPtr (8 * buf.size))
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = UInt64.ofNat rem0)
    (hrdx : core0.readReg .rdx = q) (hrcx : core0.readReg .rcx = q2)
    (hr8 : core0.readReg .r8 = iJ) (hr9 : core0.readReg .r9 = iJq)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStk : DisjointRanges bPtr buf.size (core0.readReg .rsp - 48) 7)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArray coreF.memory bPtr (ditInvFirst2 q q2 iJ iJq buf j0 rem0 hb) ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRange bPtr (8 * buf.size) addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRange bPtr (8 * buf.size) addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hm', _⟩ :=
    ixmp_ntt_dit_first2_avx512_body 0 bPtr q q2 iJ iJq buf _ j0 rem0 hb hszStk hq2Pos stA0 rfl
      (memArray_mkMaskedMem hm hread)
      (memWritable_mkMaskedMem hw (fun off hoff => Or.inl ⟨off, hoff, rfl⟩))
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStk
  have hrunB := mixedRun_to_byteRun_cfg blobDitFirst2Avx512_wf blobCfgOk_dit_first2_avx512 hretHole (by rw [bytes_eq_dit_first2_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dit_first2_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjoint_inRange hfr addr) (framesDisjoint_inRange hfrStk addr)) hrunB
      (by simpa [ofAvx512State, retOffset_eq_dit_first2_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArray_of_bytes_eq hm' hbF (fun off hoff => by rw [hrF]; exact hm.readable off (by rw [ditInvFirst2_size] at hoff; exact hoff)),
    hrF, hwF, hsub, hout⟩

/-- 15. `ixmp_ntt_dif_r4_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_dif_r4_avx512_safeSteps {PB PP : Nat → Prop} {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDifR4Avx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr pPtr parPtr q q2 J Jq : Word) (buf pows : Array UInt64)
    (m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m) (hs2 : 2 ≤ step2)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hp : 3 * (idx0 + rem0 * step2) ≤ pows.size)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP i ∧ PP (i + 1) ∧ PP (i + i) ∧ PP (i + i + 1) ∧ PP (i + i + i) ∧ PP (i + i + i + 1))
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 5)
    (hmB : MemArrayS core0.memory bPtr buf PB) (hwB : MemWritableP core0.memory bPtr buf.size PB)
    (hmP : MemArrayS core0.memory pPtr pows PP)
    (hmPar : MemArray core0.memory parPtr #[q, q2, J, Jq, UInt64.ofNat step2])
    (hreadB : ReadableDataP holes0 bPtr buf.size PB)
    (hreadP : ReadableDataP holes0 pPtr pows.size PP)
    (hreadPar : ReadableData holes0 parPtr (8 * 5))
    (hfrB : FramesDisjointP (frame :: rest) bPtr buf.size PB)
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = pPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat m)
    (hrcx : core0.readReg .rcx = UInt64.ofNat idx0)
    (hr8 : core0.readReg .r8 = UInt64.ofNat rem0)
    (hr9 : core0.readReg .r9 = parPtr)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (core0.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (core0.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 parPtr 5)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (difFwdR4Inner q q2 J Jq buf pows m j0 idx0 step2 rem0 hs2 hb hp) PB ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size PB addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRangeP bPtr buf.size PB addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hmB', _, _⟩ :=
    ixmp_ntt_dif_r4_avx512_body 0 bPtr pPtr parPtr q q2 J Jq buf pows _ m j0 idx0 step2 rem0
      hmPos hremM hs2 hb hp hszStk hPB hPP hq2Pos hdisjBP hdisjBPar stA0 rfl
      (memArrayP_mkMaskedMem hmB hreadB)
      (memWritableP_mkMaskedMem hwB (fun i hi hpB off hoff => Or.inl ⟨i, hi, hpB, off, hoff, rfl⟩))
      (memArrayP_mkMaskedMem hmP hreadP) (memArray_mkMaskedMem hmPar hreadPar)
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStkB hdisjStkP hdisjStkPar
  have hrunB := mixedRun_to_byteRun_cfg blobDifR4Avx512_wf blobCfgOk_dif_r4_avx512 hretHole (by rw [bytes_eq_dif_r4_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dif_r4_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjointP_inRangeP hfrB addr) (framesDisjoint_inRange hfrStk addr)) hrunB
      (by simpa [ofAvx512State, retOffset_eq_dif_r4_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArrayP_of_bytes_eq hmB' hbF (fun i hi hpB off hoff => by
      rw [hrF]; exact hmB.readable i (by rw [difFwdR4Inner_size] at hi; exact hi) hpB off hoff),
    hrF, hwF, hsub, hout⟩

/-- 16. `ixmp_ntt_dit_r4_avx512` (`--isa avx512`, Mode `0x04`). -/
theorem ixmpKernel_dit_r4_avx512_safeSteps {PB PP : Nat → Prop} {checked : Checked} {blk : BlockId}
    (hblk : checked.program.blocks[blk.toNat]? = some { instructions := #[], terminator := .externBlob blobDitR4Avx512 })
    (runtime : Runtime) (holes0 : Holes) (frame : ReturnFrame) (rest : List ReturnFrame)
    (core0 : Core) (bPtr pPtr parPtr q q2 iJ iJq : Word) (buf pows : Array UInt64)
    (twoN m j0 idx0 step2 rem0 : Nat)
    (hmPos : 1 ≤ m) (hremM : rem0 ≤ m)
    (hb : j0 + 3 * m + rem0 ≤ buf.size) (hpHi : twoN ≤ pows.size)
    (hpLo : 3 * (idx0 + rem0 * step2) ≤ twoN) (hidxPos : 2 ≤ idx0)
    (hPB : ∀ t < rem0, PB (j0 + t) ∧ PB (j0 + t + m) ∧ PB (j0 + t + m + m) ∧ PB (j0 + t + m + m + m))
    (hPP : ∀ t < rem0, let i := idx0 + t * step2;
      PP (twoN - i) ∧ PP (twoN - i + 1) ∧ PP (twoN - (i + i)) ∧ PP (twoN - (i + i) + 1) ∧
      PP (twoN - (i + i + i)) ∧ PP (twoN - (i + i + i) + 1))
    (hq2Pos : 0 < q2.toNat)
    (hdisjBP : DisjointRanges bPtr buf.size pPtr pows.size)
    (hdisjBPar : DisjointRangesPL bPtr buf.size PB parPtr 6)
    (hmB : MemArrayS core0.memory bPtr buf PB) (hwB : MemWritableP core0.memory bPtr buf.size PB)
    (hmP : MemArrayS core0.memory pPtr pows PP)
    (hmPar : MemArray core0.memory parPtr #[q, q2, iJ, iJq, UInt64.ofNat step2, UInt64.ofNat twoN])
    (hreadB : ReadableDataP holes0 bPtr buf.size PB)
    (hreadP : ReadableDataP holes0 pPtr pows.size PP)
    (hreadPar : ReadableData holes0 parPtr (8 * 6))
    (hfrB : FramesDisjointP (frame :: rest) bPtr buf.size PB)
    (hfrStk : FramesDisjoint (frame :: rest) (core0.readReg .rsp - 48) 48)
    (hrdi : core0.readReg .rdi = bPtr + UInt64.ofNat (8 * j0))
    (hrsi : core0.readReg .rsi = pPtr)
    (hrdx : core0.readReg .rdx = UInt64.ofNat m)
    (hrcx : core0.readReg .rcx = UInt64.ofNat idx0)
    (hr8 : core0.readReg .r8 = UInt64.ofNat rem0)
    (hr9 : core0.readReg .r9 = parPtr)
    (hrspLo : 48 ≤ (core0.readReg .rsp).toNat)
    (hrspAl : (core0.readReg .rsp).toNat % 8 = 0)
    (hrspNo : (core0.readReg .rsp).toNat + 8 ≤ 2 ^ 64)
    (hstkRead : ∀ off < 48, core0.memory.readable (core0.readReg .rsp - 48 + UInt64.ofNat off) = true)
    (hwStk : MemWritable core0.memory (core0.readReg .rsp - 48) 6)
    (hdisjStkB : DisjointRangesPL bPtr buf.size PB (core0.readReg .rsp - 48) 7)
    (hdisjStkP : DisjointRangesPL pPtr pows.size PP (core0.readReg .rsp - 48) 6)
    (hdisjStkPar : DisjointRanges (core0.readReg .rsp - 48) 6 parPtr 6)
    (hretSlot : frame.returnSlot = core0.readReg .rsp)
    (hretVal : core0.memory.read64? (core0.readReg .rsp) = .ok frame.continuation.encode)
    (hretHole : holes0 (core0.readReg .rsp))
    (hcs0 : core0.calleeSavedMatch frame.calleeSaved = true) :
    ∃ (steps : Nat) (holesF : Holes) (coreF : Core),
      0 < steps ∧
      SafeSteps runtime checked steps holes0
        { core := core0, pc := ⟨blk, 0⟩, returns := frame :: rest, status := .running, kernel := none }
        holesF
        { core := coreF, pc := frame.continuation, returns := rest, status := .running, kernel := none } ∧
      coreF.readReg .rsp = core0.readReg .rsp + 8 ∧
      CalleeSavedPreserved core0 coreF ∧
      MemArrayS coreF.memory bPtr (ditInvR4Inner q q2 iJ iJq buf pows twoN m j0 idx0 step2 rem0 hb hpHi hpLo hidxPos) PB ∧
      coreF.memory.readable = core0.memory.readable ∧
      coreF.memory.writable = core0.memory.writable ∧
      (∀ addr, holesF addr → holes0 addr) ∧
      (∀ addr, ¬ (inRangeP bPtr buf.size PB addr ∨ inRange (core0.readReg .rsp - 48) 48 addr) →
        coreF.memory.bytes addr = core0.memory.bytes addr) := by
  let rsp0 := core0.readReg .rsp
  let writeOK : Word → Prop := fun addr => inRangeP bPtr buf.size PB addr ∨ inRange (rsp0 - 48) 48 addr
  let mMask := mkMaskedMem core0.memory holes0 writeOK rsp0 true
  let stB0 : ByteEval.State := { core := { core0 with memory := mMask }, rip := 0, flags := {} }
  let stA0 : Avx512State := toAvx512State stB0
  obtain ⟨hszStk, hmStk⟩ := memArray_mkMaskedMem_stk (holes0 := holes0) (writeOK := writeOK) hrspLo hrspAl hstkRead
  obtain ⟨fuel, stAR, hrunA, hripR, hrspR, hcsR, hmB', _, _⟩ :=
    ixmp_ntt_dit_r4_avx512_body 0 bPtr pPtr parPtr q q2 iJ iJq buf pows _ twoN m j0 idx0 step2 rem0
      hmPos hremM hb hpHi hpLo hidxPos hszStk hPB hPP hq2Pos hdisjBP hdisjBPar stA0 rfl
      (memArrayP_mkMaskedMem hmB hreadB)
      (memWritableP_mkMaskedMem hwB (fun i hi hpB off hoff => Or.inl ⟨i, hi, hpB, off, hoff, rfl⟩))
      (memArrayP_mkMaskedMem hmP hreadP) (memArray_mkMaskedMem hmPar hreadPar)
      hrdi hrsi hrdx hrcx hr8 hr9 hrspLo hrspAl hrspNo hmStk
      (memWritable_mkMaskedMem hwStk (fun off hoff => Or.inr ⟨off, hoff, rfl⟩))
      hdisjStkB hdisjStkP hdisjStkPar
  have hrunB := mixedRun_to_byteRun_cfg blobDitR4Avx512_wf blobCfgOk_dit_r4_avx512 hretHole (by rw [bytes_eq_dit_r4_avx512]; exact hrunA)
  obtain ⟨steps, holesF, coreF, hpos, hsteps, hrspF, _, hcsF, hrF, hwF, hbF, hsub, hout⟩ :=
    byteRun_body_to_safeSteps hblk blobCfgOk_dit_r4_avx512 runtime holes0 frame rest core0 writeOK
      hretSlot hretVal hretHole hcs0
      (fun addr hw => hw.elim (framesDisjointP_inRangeP hfrB addr) (framesDisjoint_inRange hfrStk addr)) hrunB
      (by simpa [ofAvx512State, retOffset_eq_dit_r4_avx512] using hripR) hrspR hcsR
  refine ⟨steps, holesF, coreF, hpos, hsteps, hrspF, hcsF,
    memArrayP_of_bytes_eq hmB' hbF (fun i hi hpB off hoff => by
      rw [hrF]; exact hmB.readable i (by rw [ditInvR4Inner_size] at hi; exact hi) hpB off hoff),
    hrF, hwF, hsub, hout⟩

end IxCC.X86.IxMP.KernelBridge
