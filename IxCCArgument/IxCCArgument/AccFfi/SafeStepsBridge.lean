import IxCCArgument.AccFfi.Claim
import IxCC.X86.SafeSteps
import IxCC.X86.Proof.CallSpec
import IxCC.X86.Proof.ELFLinkSound

/-!
# Generic `SafeSteps` / `CallSpec` FFI Claim Interface & Compositional Soundness (`IxCCArgument.AccFfi.SafeStepsBridge`)

Defines the generic, kernel-agnostic Argument-Carrying FFI semantic contract
`SafeStepsExternContract` directly over `IxCC.X86.Stream.SafeSteps`,
`IxCC.X86.Proof.CallSpec`, `IxCC.X86.ByteEval`, `IxCC.X86.Spec.specRun`, and
`IxCC.X86.Proof.ELFLinkSound` — with **zero hardcoded kernel enum and zero loop
pattern matcher**:

1. **Permission-masked write-footprint soundness** (`op_exec_preserves_unwritable`,
   `byteStep_preserves_unwritable`, `byteRun_preserves_unwritable`,
   `specRun_preserves_unwritable`): ANY successful x86-64 byte execution preserves
   `readable`/`writable` permissions and leaves every byte `a` with `writable a = false`
   untouched.
2. **Verbatim text-slice lifting** (`byteStep_of_text_slice`, `byteRun_of_text_slice`,
   `specRun_of_text_slice`): any verified external machine-code blob placed verbatim at
   `targetOff` inside a linked `.text` section executes identically inside the linked
   binary (via `Decode.decodeAt_window`).
3. **Generic `ExternSpec` & `SafeStepsExternContract`** plus:
   - `SafeStepsExternContract.frame_preserved`: derives permission preservation, byte-for-byte
     memory preservation outside `writeFootprint`, and `Stream.FramesMapped` / `Stream.Holes`
     preservation for caller return frames disjoint from `writeFootprint`.
   - `SafeStepsExternContract.of_callSpec`: bridges any pure-scalar Kraken-style
     `IxCC.X86.Proof.CallSpec` (`Eventually (stepAt p)`) directly into `SafeStepsExternContract`.
4. **Generic compositional linking theorems**:
   - `safeSteps_extern_call_sound`: composes any caller `Stream.SafeSteps` prefix →
     patched `call rel32` → any external blob satisfying `SafeStepsExternContract` → clean
     `ret` back to caller continuation with `rsp`, callee-saved registers `{rbx, rbp, r12..r15}`,
     permissions, caller memory outside `writeFootprint`, and active caller `ReturnFrame`s
     preserved.
   - `linked_extern_elf_sound`: composes `ELFLinkSound.linkObjects_reloc_sound` and
     `ELFLinkSound.writeLinkedChecked_valid_wx` with `safeSteps_extern_call_sound` to deliver
     a strict static W^X `ET_EXEC` ELF64 (`StaticWX`, zero `PT_INTERP`, zero `PT_DYNAMIC`)
     executing verified external FFI calls safely.
-/

set_option autoImplicit false

namespace IxCC.Argument.AccFfi

open IxCC.X86
open IxCC.X86.Stream
open IxCC.X86.Spec
open IxCC.X86.ELFLink
open IxCC.X86.Proof
open IxCC.X86.Proof.ELFLinkSound

/-! ## 1. Permission-Masked Write-Footprint & Frame Preservation -/

theorem rangeAllowed_true_at {perm : Word → Bool} {addr : Word} {count : Nat}
    (h : Memory.rangeAllowed perm addr count = true) {i : Nat} (hi : i < count) :
    perm (addr + UInt64.ofNat i) = true := by
  induction count with
  | zero => omega
  | succ k ih =>
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h
      by_cases heq : i = k
      · subst heq; exact h.2
      · exact ih h.1 (by omega)

theorem memory_write?_preserves_unwritable {m m' : Memory} {w : Width} {addr val : Word}
    (h : m.write? w addr val = .ok m') :
    m'.readable = m.readable ∧
    m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) := by
  unfold Memory.write? at h
  cases hall : Memory.rangeAllowed m.writable addr w.bytes with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      refine ⟨Stream.writeLittle_readable m addr val w.bytes,
        Stream.writeLittle_writable m addr val w.bytes, ?_⟩
      intro a hnw
      apply Memory.writeLittle_bytes_outside
      intro i hi heq
      have hw := rangeAllowed_true_at hall hi
      rw [← heq, hnw] at hw
      cases hw

theorem memory_write64?_preserves_unwritable {m m' : Memory} {addr val : Word}
    (h : m.write64? addr val = .ok m') :
    m'.readable = m.readable ∧
    m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) :=
  memory_write?_preserves_unwritable h

private theorem addr_add8_add' (addr : Word) (i : Nat) :
    addr + 8 + UInt64.ofNat i = addr + UInt64.ofNat (8 + i) := by
  rw [UInt64.ofNat_add, ← UInt64.add_assoc]; rfl

theorem memory_write128?_preserves_unwritable {m m' : Memory} {addr : Word} {val : Vec128}
    (h : m.write128? addr val = .ok m') :
    m'.readable = m.readable ∧
    m'.writable = m.writable ∧
    (∀ a, m.writable a = false → m'.bytes a = m.bytes a) := by
  unfold Memory.write128? at h
  cases hall : Memory.rangeAllowed m.writable addr 16 with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      unfold Memory.write128 Memory.write64 Memory.write Width.bytes
      refine ⟨by simp [Stream.writeLittle_readable], by simp [Stream.writeLittle_writable], ?_⟩
      intro a hnw
      have h1 : ∀ i < 8, a ≠ addr + 8 + UInt64.ofNat i := by
        intro i hi heq
        rw [addr_add8_add'] at heq
        have hw := rangeAllowed_true_at hall (i := 8 + i) (by omega)
        rw [← heq, hnw] at hw
        cases hw
      have h0 : ∀ i < 8, a ≠ addr + UInt64.ofNat i := by
        intro i hi heq
        have hw := rangeAllowed_true_at hall (i := i) (by omega)
        rw [← heq, hnw] at hw
        cases hw
      rw [Memory.writeLittle_bytes_outside _ _ _ _ _ h1,
          Memory.writeLittle_bytes_outside _ _ _ _ _ h0]

/-- Transitive memory-frame invariant: permissions preserved and all unwritable bytes preserved. -/
def MemUnwritablePreserved (m0 m1 : Memory) : Prop :=
  m1.readable = m0.readable ∧
  m1.writable = m0.writable ∧
  (∀ a, m0.writable a = false → m1.bytes a = m0.bytes a)

theorem MemUnwritablePreserved.refl (m : Memory) : MemUnwritablePreserved m m :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

theorem MemUnwritablePreserved.trans {m0 m1 m2 : Memory}
    (h01 : MemUnwritablePreserved m0 m1) (h12 : MemUnwritablePreserved m1 m2) :
    MemUnwritablePreserved m0 m2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1,
    fun a hnw => (h12.2.2 a (h01.2.1.symm ▸ hnw)).trans (h01.2.2 a hnw)⟩

private theorem arg_store_preserves_unwritable {before c c' : Core} {w : Width} {val : Word}
    {arg : Arg} (h : arg.store before w val c = .ok c') :
    MemUnwritablePreserved c.memory c'.memory := by
  cases arg with
  | reg _ =>
      cases h; cases w <;> exact .refl _
  | xmm _ | imm _ =>
      cases h; exact .refl _
  | mem addr =>
      unfold Arg.store at h
      cases hw : c.memory.write? w (addr.eval before) val with
      | error e => simp [hw, bind, Except.bind] at h
      | ok m' =>
          simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact memory_write?_preserves_unwritable hw

private theorem arg_storeVec_preserves_unwritable {before c c' : Core} {slot : Slot}
    {val : RegVal} {arg : Arg} (h : arg.storeVec before slot val c = .ok c') :
    MemUnwritablePreserved c.memory c'.memory := by
  cases arg with
  | reg _ =>
      cases h; cases slot.width <;> exact .refl _
  | xmm _ | imm _ =>
      cases h; exact .refl _
  | mem addr =>
      unfold Arg.storeVec at h
      cases hv : slot.vec with
      | true =>
          simp only [hv, ↓reduceIte] at h
          cases hw : c.memory.write128? (addr.eval before) val.asVec with
          | error e => simp [hw, bind, Except.bind] at h
          | ok m' =>
              simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact memory_write128?_preserves_unwritable hw
      | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
          cases hw : c.memory.write? slot.width (addr.eval before) val.asWord with
          | error e => simp [hw, bind, Except.bind] at h
          | ok m' =>
              simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact memory_write?_preserves_unwritable hw

private theorem writeSlots_preserves_unwritable (before : Core) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List Word) {c c' : Core},
      writeSlots before c slots args vals = .ok c' →
      MemUnwritablePreserved c.memory c'.memory
  | [], _, _, _, _, h => by cases h; exact .refl _
  | _ :: _, [], _, _, _, h => by cases h; exact .refl _
  | slot :: slots, arg :: args, vals, c, c', h => by
      unfold writeSlots at h
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h
          exact writeSlots_preserves_unwritable before slots args vals h
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h
          cases hs : arg.store before slot.width (vals.headD 0) c with
          | error e => rw [hs] at h; cases h
          | ok mid =>
              rw [hs] at h
              exact (arg_store_preserves_unwritable hs).trans
                (writeSlots_preserves_unwritable before slots args vals.tail h)

private theorem writeVecSlots_preserves_unwritable (before : Core) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List RegVal) {c c' : Core},
      writeVecSlots before c slots args vals = .ok c' →
      MemUnwritablePreserved c.memory c'.memory
  | [], _, _, _, _, h => by cases h; exact .refl _
  | _ :: _, [], _, _, _, h => by cases h; exact .refl _
  | slot :: slots, arg :: args, vals, c, c', h => by
      unfold writeVecSlots at h
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h
          exact writeVecSlots_preserves_unwritable before slots args vals h
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h
          cases hs : arg.storeVec before slot (vals.headD (.vec 0)) c with
          | error e => rw [hs] at h; cases h
          | ok mid =>
              rw [hs] at h
              exact (arg_storeVec_preserves_unwritable hs).trans
                (writeVecSlots_preserves_unwritable before slots args vals.tail h)

private theorem writeImplicits_memory (c : Core) (imps : List Implicit) (vals : List Word) :
    (writeImplicits c imps vals).memory = c.memory := by
  induction imps generalizing c vals with
  | nil => rfl
  | cons imp rest ih =>
      unfold writeImplicits
      split
      · rw [ih]; cases imp.width <;> rfl
      · exact ih c vals

private theorem op_stage_preserves_unwritable {o : Op} {c c' : Core} {out : SemOut}
    (h : o.stage c out = .ok c') : MemUnwritablePreserved c.memory c'.memory := by
  unfold Op.stage at h
  cases hst : (desc o).stack with
  | none | pop =>
      simp only [hst, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact .refl _
  | push =>
      simp only [hst, bind, Except.bind] at h
      cases hw : c.memory.write64? (c.readReg .rsp - 8) (out.results.headD 0) with
      | error e => rw [hw] at h; cases h
      | ok m' =>
          rw [hw] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact memory_write64?_preserves_unwritable hw

theorem op_run_preserves_unwritable {o : Op} {args : List Arg} {c c' : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (h : o.run args c obs = .ok (c', out)) :
    MemUnwritablePreserved c.memory c'.memory := by
  unfold Op.run at h
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [hv] at h
      cases hr : readVecSlots c (desc o).slots args with
      | error e => simp [hr, bind, Except.bind, Except.mapError] at h
      | ok ins =>
          simp only [hr, bind, Except.bind, Except.mapError] at h
          cases hw : writeVecSlots c c (desc o).slots args (f ins) with
          | error e => simp [hw] at h
          | ok fin =>
              simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, _⟩ := h
              exact writeVecSlots_preserves_unwritable c (desc o).slots args (f ins) hw
  | none =>
      simp only [hv] at h
      cases hi : o.inputs args c with
      | error e => simp [hi, bind, Except.bind, Except.mapError] at h
      | ok ins =>
          simp only [hi, bind, Except.bind, Except.mapError] at h
          cases hs : (desc o).sem ⟨ins, obs⟩ with
          | error e => simp [hs] at h
          | ok semOut =>
              simp only [hs] at h
              cases hst : o.stage c semOut with
              | error e => simp [hst] at h
              | ok staged =>
                  simp only [hst] at h
                  cases hw : writeSlots c staged (desc o).slots args semOut.results with
                  | error e => simp [hw] at h
                  | ok fin =>
                      simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, _⟩ := h
                      rw [writeImplicits_memory]
                      exact (op_stage_preserves_unwritable hst).trans
                        (writeSlots_preserves_unwritable c (desc o).slots args semOut.results hw)

theorem op_exec_preserves_unwritable {o : Op} {args : List Arg} {c c' : Core}
    {fl fl' : ByteEval.Flags} (h : o.exec args c fl = .ok (c', fl')) :
    MemUnwritablePreserved c.memory c'.memory := by
  unfold Op.exec at h
  cases hr : o.run args c (fl.restrict (desc o).flagsIn) with
  | error e => simp [hr, bind, Except.bind] at h
  | ok res =>
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact op_run_preserves_unwritable hr

theorem byteExecute_preserves_unwritable {d : Decode.Decoded} {st st' : ByteEval.State}
    (h : ByteEval.execute d st = .ok st') :
    MemUnwritablePreserved st.core.memory st'.core.memory := by
  unfold ByteEval.execute at h
  cases hop : d.operation with
  | op o args0 =>
      rw [hop] at h
      dsimp only at h
      split at h
      · -- call rel32
        cases hw : st.core.memory.write64? (st.core.readReg .rsp - 8) (st.rip + UInt64.ofNat d.length) with
        | error e => simp [hw, bind, Except.bind, Except.mapError] at h
        | ok m' =>
            simp only [hw, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
            subst h
            exact memory_write64?_preserves_unwritable hw
      · -- jmp rel32
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h; exact .refl _
      · -- jcc rel32
        cases hsem : (desc o).sem ⟨[‹Word›], st.flags.restrict (desc o).flagsIn⟩ with
        | error e => simp [hsem, bind, Except.bind, Except.mapError] at h
        | ok out =>
            simp only [hsem, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
            subst h; exact .refl _
      · -- ret
        cases hr : st.core.memory.read64? (st.core.readReg .rsp) with
        | error e => simp [hr, bind, Except.bind, Except.mapError] at h
        | ok tgt =>
            simp only [hr, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
            subst h; exact .refl _
      · -- all other table rows via Op.exec
        simp only [bind, Except.bind, Except.mapError] at h
        split at h
        · cases h
        · rename_i res hx
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          split at hx
          · cases hx
          · rename_i res' hx'
            cases hx
            exact op_exec_preserves_unwritable hx'

private theorem writeBytes64_fold_preserves_unwritable (addr : Word) (v : Avx2.Avx512.Vec512) :
    ∀ (xs : List (Fin 64)) (m : Memory),
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) m).readable = m.readable ∧
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) m).writable = m.writable ∧
      (∀ a, (∀ i ∈ xs, a ≠ addr + UInt64.ofNat i.val) →
        (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) m).bytes a = m.bytes a)
  | [], _ => ⟨rfl, rfl, fun _ _ => rfl⟩
  | i :: rest, m => by
      have ih := writeBytes64_fold_preserves_unwritable addr v rest
        (m.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i))
      refine ⟨ih.1, ih.2.1, fun a hne => ?_⟩
      have hrest : ∀ j ∈ rest, a ≠ addr + UInt64.ofNat j.val :=
        fun j hj => hne j (List.mem_cons_of_mem i hj)
      have hi : a ≠ addr + UInt64.ofNat i.val := hne i List.mem_cons_self
      rw [List.foldl_cons, ih.2.2 a hrest]
      simp [Memory.writeByte, hi]

private theorem write512?_preserves_unwritable {m m' : Memory} {addr : Word}
    {v : Avx2.Avx512.Vec512}
    (h : Avx2.Avx512.write512? m addr v = .ok m') :
    MemUnwritablePreserved m m' := by
  unfold Avx2.Avx512.write512? at h
  cases hall : Memory.rangeAllowed m.writable addr 64 with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hfold := writeBytes64_fold_preserves_unwritable addr v (List.finRange 64) m
      refine ⟨hfold.1, hfold.2.1, fun a hnw => hfold.2.2 a fun i _ heq => ?_⟩
      have hw := rangeAllowed_true_at hall i.isLt
      rw [← heq, hnw] at hw
      cases hw

private theorem setZmm_memory (st : Avx2.Avx512.Avx512State) (r : Avx2.Avx512.Zmm)
    (v : Avx2.Avx512.Vec512) :
    (st.setZmm r v).core.memory = st.core.memory := by
  unfold Avx2.Avx512.Avx512State.setZmm
  cases r.toXmm? <;> rfl

private theorem execAvx512Instr_preserves_unwritable {i : Avx2.Avx512.Avx512Instr}
    {st st' : Avx2.Avx512.Avx512State}
    (h : Avx2.Avx512.Avx512State.execInstr i st = .ok st') :
    MemUnwritablePreserved st.core.memory st'.core.memory := by
  cases i <;> unfold Avx2.Avx512.Avx512State.execInstr at h
  all_goals
    try (simp only [Except.ok.injEq] at h; subst h; try rw [setZmm_memory]; exact .refl _)
  · -- vmovdqu64Load
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hr : Avx2.Avx512.read512? st.core.memory _ with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _
  · -- vmovdqu64Store
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hw : Avx2.Avx512.write512? st.core.memory _ _ with
    | error _ => rw [hw] at h; cases h
    | ok m' => rw [hw] at h; cases h; exact write512?_preserves_unwritable hw
  · -- vmovdqa64Load
    dsimp only at h
    split at h
    · cases h
    · simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
      cases hr : Avx2.Avx512.read512? st.core.memory _ with
      | error _ => rw [hr] at h; cases h
      | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _
  · -- vmovdqa64Store
    dsimp only at h
    split at h
    · cases h
    · simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
      cases hw : Avx2.Avx512.write512? st.core.memory _ _ with
      | error _ => rw [hw] at h; cases h
      | ok m' => rw [hw] at h; cases h; exact write512?_preserves_unwritable hw
  · -- vpbroadcastqMem
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hr : Avx2.Avx512.read64U? st.core.memory _ with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _
  · -- vpbroadcastdMem
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hr : Avx2.read32U? st.core.memory _ with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _
  · -- vpbroadcastbMem
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hr : Avx2.read8U? st.core.memory _ with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _
  · -- vzeroupper
    exact .refl _

private theorem execAvx512ExtInstr_preserves_unwritable {i : Avx2.Avx512.Ext.Avx512ExtInstr}
    {st st' : Avx2.Avx512.Avx512State}
    (h : Avx2.Avx512.Ext.execExtInstr i st = .ok st') :
    MemUnwritablePreserved st.core.memory st'.core.memory := by
  cases i <;> unfold Avx2.Avx512.Ext.execExtInstr at h
  all_goals
    try (simp only [Except.ok.injEq] at h; subst h; rw [setZmm_memory]; exact .refl _)
  · simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h
    cases hr : st.core.memory.read128? _ with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact .refl _

private theorem byteExecuteAvx512_preserves_unwritable {d : ByteEval.DecodedAvx512}
    {st st' : ByteEval.State} (h : ByteEval.executeAvx512 d st = .ok st') :
    MemUnwritablePreserved st.core.memory st'.core.memory := by
  unfold ByteEval.executeAvx512 at h
  cases d with
  | core i len =>
      dsimp only at h
      cases hx : Avx2.Avx512.Avx512State.execInstr i _ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st1 =>
          rw [hx] at h
          simp only [Except.ok.injEq] at h
          subst h
          exact execAvx512Instr_preserves_unwritable hx
  | ext i len =>
      dsimp only at h
      cases hx : Avx2.Avx512.Ext.execExtInstr i _ with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st1 =>
          rw [hx] at h
          simp only [Except.ok.injEq] at h
          subst h
          exact execAvx512ExtInstr_preserves_unwritable hx

theorem byteStep_preserves_unwritable {text : ByteArray} {textBase : Word}
    {st st' : ByteEval.State} (h : ByteEval.step text textBase st = .ok st') :
    MemUnwritablePreserved st.core.memory st'.core.memory := by
  unfold ByteEval.step at h
  dsimp only at h
  cases hd : Decode.decodeAt text (st.rip - textBase).toNat with
  | some d =>
      rw [hd] at h
      exact byteExecute_preserves_unwritable h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (st.rip - textBase).toNat with
      | none => rw [h512] at h; cases h
      | some d512 =>
          rw [h512] at h
          exact byteExecuteAvx512_preserves_unwritable h

theorem byteRun_preserves_unwritable {text : ByteArray} {textBase : Word} :
    ∀ {fuel : Nat} {st st' : ByteEval.State},
      ByteEval.run text textBase fuel st = .ok st' →
      MemUnwritablePreserved st.core.memory st'.core.memory
  | 0, _, _, h => by cases h; exact .refl _
  | fuel + 1, st, st', h => by
      unfold ByteEval.run at h
      cases hs : ByteEval.step text textBase st with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp only [hs, bind, Except.bind] at h
          exact (byteStep_preserves_unwritable hs).trans (byteRun_preserves_unwritable h)

/-- Convert any `X86.Spec.specRun` termination back to `ByteEval.run` via `Spec.Bisim`. -/
theorem byteRun_of_specRun {text : ByteArray} {textBase : Word} {fuel : Nat}
    {st0 stF : ByteEval.State}
    (h : Spec.specRun text textBase fuel (Spec.SpecState.ofByte st0) =
      .ok (Spec.SpecState.ofByte stF)) :
    ByteEval.run text textBase fuel st0 = .ok stF := by
  rw [Spec.specRun_eq_byteRun] at h
  cases hb : ByteEval.run text textBase fuel st0 with
  | error e => simp [hb] at h
  | ok s =>
      simp only [hb, Except.ok.injEq] at h
      have htb := congrArg Spec.SpecState.toByte h
      simp only [Spec.SpecState.toByte_ofByte] at htb
      rw [htb]

/-- Any successful `X86.Spec.specRun` unconditionally preserves memory permissions and leaves
every byte `a` with `st0.core.memory.writable a = false` untouched. -/
theorem specRun_preserves_unwritable {text : ByteArray} {textBase : Word} {fuel : Nat}
    {st0 stF : ByteEval.State}
    (h : Spec.specRun text textBase fuel (Spec.SpecState.ofByte st0) =
      .ok (Spec.SpecState.ofByte stF)) :
    MemUnwritablePreserved st0.core.memory stF.core.memory :=
  byteRun_preserves_unwritable (byteRun_of_specRun h)

/-! ## 1b. Return-Slot Permission Masking & `writable`-Monotonicity (`P1-1` Fix) -/

/-- Predicate: `a` lies inside the 8-byte caller-owned return-address slot `[slotAddr, slotAddr + 8)`. -/
def inReturnSlot (slotAddr a : Word) : Prop :=
  ∃ i < 8, a = slotAddr + UInt64.ofNat i

/-- Decidable check for `inReturnSlot slotAddr a` (modulo `2^64`). -/
def inReturnSlotBool (slotAddr a : Word) : Bool :=
  decide ((a - slotAddr).toNat < 8)

theorem inReturnSlotBool_eq_true_iff (slotAddr a : Word) :
    inReturnSlotBool slotAddr a = true ↔ inReturnSlot slotAddr a := by
  unfold inReturnSlotBool inReturnSlot
  simp only [decide_eq_true_eq]
  constructor
  · intro hlt
    refine ⟨(a - slotAddr).toNat, hlt, ?_⟩
    rw [UInt64.ofNat_toNat]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    grind
  · rintro ⟨i, hi, rfl⟩
    have hsub : slotAddr + UInt64.ofNat i - slotAddr = UInt64.ofNat i := by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add]
      grind
    rw [hsub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact hi

/-- Mask the caller-owned 8-byte return-address slot `[slotAddr, slotAddr + 8)` unwritable
while preserving all bytes, `readable` permissions, and `writable` permissions outside the slot. -/
def maskReturnSlotMem (m : Memory) (slotAddr : Word) : Memory :=
  { m with writable := fun a => if inReturnSlotBool slotAddr a then false else m.writable a }

/-- Virtual permission-masked callee-entry state with `[slotAddr, slotAddr + 8)` unwritable. -/
def maskReturnSlotState (st : ByteEval.State) (slotAddr : Word) : ByteEval.State :=
  { st with core := { st.core with memory := maskReturnSlotMem st.core.memory slotAddr } }

/-- Permission weakening relation on `Memory`: identical `bytes` and `readable` permissions,
and every byte writable in `m₁` is writable in `m₂`. -/
def MemWritableSub (m₁ m₂ : Memory) : Prop :=
  m₁.bytes = m₂.bytes ∧
  m₁.readable = m₂.readable ∧
  (∀ a, m₁.writable a = true → m₂.writable a = true)

/-- Permission weakening relation on `Core`: identical registers, XMMs, and ZMMs, plus `MemWritableSub`. -/
def CoreWritableSub (c₁ c₂ : Core) : Prop :=
  c₁.registers = c₂.registers ∧
  (c₁.xmms = c₂.xmms ∧ c₁.zmms = c₂.zmms) ∧
  MemWritableSub c₁.memory c₂.memory

/-- Permission weakening relation on `ByteEval.State`. -/
def StateWritableSub (s₁ s₂ : ByteEval.State) : Prop :=
  CoreWritableSub s₁.core s₂.core ∧
  s₁.rip = s₂.rip ∧
  s₁.flags = s₂.flags

theorem maskReturnSlotMem_writableSub (m : Memory) (slotAddr : Word) :
    MemWritableSub (maskReturnSlotMem m slotAddr) m := by
  refine ⟨rfl, rfl, fun a hw => ?_⟩
  unfold maskReturnSlotMem at hw
  dsimp only at hw
  split at hw
  · cases hw
  · exact hw

theorem maskReturnSlotState_writableSub (st : ByteEval.State) (slotAddr : Word) :
    StateWritableSub (maskReturnSlotState st slotAddr) st :=
  ⟨⟨rfl, ⟨rfl, rfl⟩, maskReturnSlotMem_writableSub st.core.memory slotAddr⟩, rfl, rfl⟩

private theorem rangeAllowed_mono {p₁ p₂ : Word → Bool}
    (hsub : ∀ a, p₁ a = true → p₂ a = true) {addr : Word} {n : Nat}
    (h : Memory.rangeAllowed p₁ addr n = true) :
    Memory.rangeAllowed p₂ addr n = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [Memory.rangeAllowed, Bool.and_eq_true] at h ⊢
      exact ⟨ih h.1, hsub _ h.2⟩

private theorem readLittle_eq_of_bytes {m₁ m₂ : Memory} (hb : m₁.bytes = m₂.bytes)
    (addr : Word) (n : Nat) :
    m₁.readLittle addr n = m₂.readLittle addr n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Memory.readLittle, ih, hb]

private theorem writeByte_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (addr : Word) (val : UInt8) :
    MemWritableSub (m₁.writeByte addr val) (m₂.writeByte addr val) := by
  obtain ⟨hb, hr, hw⟩ := hsub
  refine ⟨?_, hr, hw⟩
  funext c
  simp [Memory.writeByte, hb]

private theorem writeLittle_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (addr val : Word) (n : Nat) :
    MemWritableSub (m₁.writeLittle addr val n) (m₂.writeLittle addr val n) := by
  induction n with
  | zero => exact hsub
  | succ k ih => exact writeByte_writableSub ih _ _

private theorem memory_read?_eq_of_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (w : Width) (addr : Word) :
    m₁.read? w addr = m₂.read? w addr := by
  obtain ⟨hb, hr, _⟩ := hsub
  simp [Memory.read?, Memory.read, hr, readLittle_eq_of_bytes hb]

private theorem memory_read64?_eq_of_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (addr : Word) :
    m₁.read64? addr = m₂.read64? addr :=
  memory_read?_eq_of_writableSub hsub .w64 addr

private theorem memory_read128?_eq_of_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (addr : Word) :
    m₁.read128? addr = m₂.read128? addr := by
  obtain ⟨hb, hr, _⟩ := hsub
  simp [Memory.read128?, Memory.read128, Memory.read64, Memory.read, hr, readLittle_eq_of_bytes hb]

private theorem memory_write?_writable_mono {m₁ m₂ m₁' : Memory} {w : Width} {addr val : Word}
    (hsub : MemWritableSub m₁ m₂) (h : m₁.write? w addr val = .ok m₁') :
    ∃ m₂', m₂.write? w addr val = .ok m₂' ∧ MemWritableSub m₁' m₂' := by
  unfold Memory.write? at h ⊢
  cases hall : Memory.rangeAllowed m₁.writable addr w.bytes with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hall2 := rangeAllowed_mono hsub.2.2 hall
      refine ⟨m₂.write w addr val, by simp [hall2], writeLittle_writableSub hsub addr val w.bytes⟩

private theorem memory_write64?_writable_mono {m₁ m₂ m₁' : Memory} {addr val : Word}
    (hsub : MemWritableSub m₁ m₂) (h : m₁.write64? addr val = .ok m₁') :
    ∃ m₂', m₂.write64? addr val = .ok m₂' ∧ MemWritableSub m₁' m₂' :=
  memory_write?_writable_mono hsub h

private theorem memory_write128?_writable_mono {m₁ m₂ m₁' : Memory} {addr : Word} {val : Vec128}
    (hsub : MemWritableSub m₁ m₂) (h : m₁.write128? addr val = .ok m₁') :
    ∃ m₂', m₂.write128? addr val = .ok m₂' ∧ MemWritableSub m₁' m₂' := by
  unfold Memory.write128? at h ⊢
  cases hall : Memory.rangeAllowed m₁.writable addr 16 with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hall2 := rangeAllowed_mono hsub.2.2 hall
      refine ⟨m₂.write128 addr val, by simp [hall2], ?_⟩
      unfold Memory.write128 Memory.write64 Memory.write
      exact writeLittle_writableSub (writeLittle_writableSub hsub addr val.lo 8) (addr + 8) val.hi 8

private theorem core_readReg_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (r : GPR) :
    c₁.readReg r = c₂.readReg r := congrFun h.1 r

private theorem core_setReg_writableSub {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂)
    (r : GPR) (v : Word) :
    CoreWritableSub (c₁.setReg r v) (c₂.setReg r v) :=
  ⟨by simp [Core.setReg, h.1], h.2.1, h.2.2⟩

private theorem core_writeReg_writableSub {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂)
    (w : Width) (r : GPR) (v : Word) :
    CoreWritableSub (c₁.writeReg w r v) (c₂.writeReg w r v) := by
  unfold Core.writeReg
  cases w
  · dsimp only; rw [core_readReg_eq h r]; exact core_setReg_writableSub h r _
  · dsimp only; rw [core_readReg_eq h r]; exact core_setReg_writableSub h r _
  · dsimp only; exact core_setReg_writableSub h r _
  · dsimp only; exact core_setReg_writableSub h r _

private theorem core_setXmm_writableSub {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂)
    (x : XMM) (v : Vec128) :
    CoreWritableSub (c₁.setXmm x v) (c₂.setXmm x v) :=
  ⟨h.1, ⟨by simp [Core.setXmm, h.2.1.1], h.2.1.2⟩, h.2.2⟩

private theorem memAddr_eval_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (addr : MemAddr) :
    addr.eval c₁ = addr.eval c₂ := by
  unfold MemAddr.eval
  simp [Core.readReg, h.1]

private theorem arg_load_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (w : Width) (arg : Arg) :
    arg.load c₁ w = arg.load c₂ w := by
  cases arg with
  | reg r => simp [Arg.load, Core.readReg, h.1]
  | xmm _ | imm _ => rfl
  | mem addr => simp [Arg.load, memAddr_eval_eq h addr, memory_read?_eq_of_writableSub h.2.2]

private theorem arg_address_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (arg : Arg) :
    arg.address c₁ = arg.address c₂ := by
  cases arg with
  | mem addr => exact memAddr_eval_eq h addr
  | reg r => exact core_readReg_eq h r
  | xmm _ | imm _ => rfl

private theorem arg_loadVec_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (sl : Slot) (arg : Arg) :
    arg.loadVec c₁ sl = arg.loadVec c₂ sl := by
  cases arg with
  | xmm x => simp [Arg.loadVec, Core.readXmm, h.2.1.1]
  | reg r => simp [Arg.loadVec, Core.readReg, h.1]
  | imm _ => rfl
  | mem addr =>
      unfold Arg.loadVec; dsimp only
      rw [memAddr_eval_eq h addr, memory_read128?_eq_of_writableSub h.2.2,
          memory_read?_eq_of_writableSub h.2.2]

private theorem readSlots_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg), readSlots c₁ slots args = readSlots c₂ slots args
  | slot :: slots, arg :: args => by
      unfold readSlots
      cases slot.role <;>
        simp [arg_load_eq h, arg_address_eq h, readSlots_eq h slots args]
  | [], _ => rfl
  | _ :: _, [] => rfl

private theorem readVecSlots_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) :
    ∀ (slots : List Slot) (args : List Arg), readVecSlots c₁ slots args = readVecSlots c₂ slots args
  | slot :: slots, arg :: args => by
      unfold readVecSlots
      cases slot.role <;>
        simp [arg_loadVec_eq h, arg_address_eq h, readVecSlots_eq h slots args]
  | [], _ => rfl
  | _ :: _, [] => rfl

private theorem readImplicits_eq {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) (imps : List Implicit) :
    readImplicits c₁ imps = readImplicits c₂ imps := by
  unfold readImplicits
  simp [Core.readReg, h.1]

private theorem op_inputs_eq {o : Op} {args : List Arg} {c₁ c₂ : Core} (h : CoreWritableSub c₁ c₂) :
    o.inputs args c₁ = o.inputs args c₂ := by
  unfold Op.inputs
  rw [readSlots_eq h, readImplicits_eq h, core_readReg_eq h .rsp,
      memory_read64?_eq_of_writableSub h.2.2]

private theorem arg_store_writable_mono {b₁ b₂ c₁ c₂ c₁' : Core} {w : Width} {val : Word} {arg : Arg}
    (hb : CoreWritableSub b₁ b₂) (hc : CoreWritableSub c₁ c₂)
    (h : arg.store b₁ w val c₁ = .ok c₁') :
    ∃ c₂', arg.store b₂ w val c₂ = .ok c₂' ∧ CoreWritableSub c₁' c₂' := by
  cases arg with
  | reg r =>
      cases h
      exact ⟨c₂.writeReg w r val, rfl, core_writeReg_writableSub hc w r val⟩
  | xmm _ | imm _ =>
      cases h; exact ⟨c₂, rfl, hc⟩
  | mem addr =>
      unfold Arg.store at h ⊢; dsimp only at h ⊢
      rw [← memAddr_eval_eq hb addr]
      cases hw : c₁.memory.write? w (addr.eval b₁) val with
      | error e => simp [hw, bind, Except.bind] at h
      | ok m₁' =>
          simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨m₂', hw2, hsub'⟩ := memory_write?_writable_mono hc.2.2 hw
          exact ⟨{ c₂ with memory := m₂' }, by simp [hw2, bind, Except.bind, pure, Except.pure],
            ⟨hc.1, hc.2.1, hsub'⟩⟩

private theorem arg_storeVec_writable_mono {b₁ b₂ c₁ c₂ c₁' : Core} {sl : Slot} {val : RegVal}
    {arg : Arg} (hb : CoreWritableSub b₁ b₂) (hc : CoreWritableSub c₁ c₂)
    (h : arg.storeVec b₁ sl val c₁ = .ok c₁') :
    ∃ c₂', arg.storeVec b₂ sl val c₂ = .ok c₂' ∧ CoreWritableSub c₁' c₂' := by
  cases arg with
  | xmm x =>
      cases h; exact ⟨c₂.setXmm x val.asVec, rfl, core_setXmm_writableSub hc x val.asVec⟩
  | reg r =>
      cases h; exact ⟨c₂.writeReg sl.width r val.asWord, rfl, core_writeReg_writableSub hc sl.width r val.asWord⟩
  | imm _ =>
      cases h; exact ⟨c₂, rfl, hc⟩
  | mem addr =>
      unfold Arg.storeVec at h ⊢; dsimp only at h ⊢
      rw [← memAddr_eval_eq hb addr]
      cases hv : sl.vec with
      | true =>
          simp only [hv, ↓reduceIte] at h ⊢
          cases hw : c₁.memory.write128? (addr.eval b₁) val.asVec with
          | error e => simp [hw, bind, Except.bind] at h
          | ok m₁' =>
              simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨m₂', hw2, hsub'⟩ := memory_write128?_writable_mono hc.2.2 hw
              exact ⟨{ c₂ with memory := m₂' }, by simp [hw2, bind, Except.bind, pure, Except.pure],
                ⟨hc.1, hc.2.1, hsub'⟩⟩
      | false =>
          simp only [hv, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hw : c₁.memory.write? sl.width (addr.eval b₁) val.asWord with
          | error e => simp [hw, bind, Except.bind] at h
          | ok m₁' =>
              simp only [hw, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
              subst h
              obtain ⟨m₂', hw2, hsub'⟩ := memory_write?_writable_mono hc.2.2 hw
              exact ⟨{ c₂ with memory := m₂' }, by simp [hw2, bind, Except.bind, pure, Except.pure],
                ⟨hc.1, hc.2.1, hsub'⟩⟩

private theorem writeSlots_writable_mono {b₁ b₂ : Core} (hb : CoreWritableSub b₁ b₂) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List Word) {c₁ c₂ c₁' : Core},
      CoreWritableSub c₁ c₂ →
      writeSlots b₁ c₁ slots args vals = .ok c₁' →
      ∃ c₂', writeSlots b₂ c₂ slots args vals = .ok c₂' ∧ CoreWritableSub c₁' c₂'
  | [], _, _, _, c₂, _, hc, h => by cases h; exact ⟨c₂, rfl, hc⟩
  | _ :: _, [], _, _, c₂, _, hc, h => by cases h; exact ⟨c₂, rfl, hc⟩
  | slot :: slots, arg :: args, vals, c₁, c₂, c₁', hc, h => by
      unfold writeSlots at h ⊢
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h ⊢
          exact writeSlots_writable_mono hb slots args vals hc h
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h ⊢
          cases hs : arg.store b₁ slot.width (vals.headD 0) c₁ with
          | error e => rw [hs] at h; cases h
          | ok mid₁ =>
              rw [hs] at h
              obtain ⟨mid₂, hs2, hmid⟩ := arg_store_writable_mono hb hc hs
              rw [hs2]
              exact writeSlots_writable_mono hb slots args vals.tail hmid h

private theorem writeVecSlots_writable_mono {b₁ b₂ : Core} (hb : CoreWritableSub b₁ b₂) :
    ∀ (slots : List Slot) (args : List Arg) (vals : List RegVal) {c₁ c₂ c₁' : Core},
      CoreWritableSub c₁ c₂ →
      writeVecSlots b₁ c₁ slots args vals = .ok c₁' →
      ∃ c₂', writeVecSlots b₂ c₂ slots args vals = .ok c₂' ∧ CoreWritableSub c₁' c₂'
  | [], _, _, _, c₂, _, hc, h => by cases h; exact ⟨c₂, rfl, hc⟩
  | _ :: _, [], _, _, c₂, _, hc, h => by cases h; exact ⟨c₂, rfl, hc⟩
  | slot :: slots, arg :: args, vals, c₁, c₂, c₁', hc, h => by
      unfold writeVecSlots at h ⊢
      cases hrole : slot.role with
      | read | address =>
          simp only [hrole] at h ⊢
          exact writeVecSlots_writable_mono hb slots args vals hc h
      | write | readWrite =>
          simp only [hrole, bind, Except.bind] at h ⊢
          cases hs : arg.storeVec b₁ slot (vals.headD (.vec 0)) c₁ with
          | error e => rw [hs] at h; cases h
          | ok mid₁ =>
              rw [hs] at h
              obtain ⟨mid₂, hs2, hmid⟩ := arg_storeVec_writable_mono hb hc hs
              rw [hs2]
              exact writeVecSlots_writable_mono hb slots args vals.tail hmid h

private theorem writeImplicits_writableSub :
    ∀ (imps : List Implicit) (vals : List Word) {c₁ c₂ : Core},
      CoreWritableSub c₁ c₂ →
      CoreWritableSub (writeImplicits c₁ imps vals) (writeImplicits c₂ imps vals)
  | [], _, _, _, hc => hc
  | imp :: rest, vals, c₁, c₂, hc => by
      unfold writeImplicits
      split
      · exact writeImplicits_writableSub rest vals.tail (core_writeReg_writableSub hc imp.width imp.reg _)
      · exact writeImplicits_writableSub rest vals hc

private theorem op_stage_writable_mono {o : Op} {c₁ c₂ c₁' : Core} {out : SemOut}
    (hc : CoreWritableSub c₁ c₂) (h : o.stage c₁ out = .ok c₁') :
    ∃ c₂', o.stage c₂ out = .ok c₂' ∧ CoreWritableSub c₁' c₂' := by
  unfold Op.stage at h ⊢
  cases hst : (desc o).stack with
  | none =>
      simp only [hst, pure, Except.pure, Except.ok.injEq] at h ⊢
      subst h; exact ⟨c₂, rfl, hc⟩
  | pop =>
      simp only [hst, pure, Except.pure, Except.ok.injEq] at h ⊢
      subst h
      rw [← core_readReg_eq hc .rsp]
      exact ⟨c₂.setReg .rsp (c₁.readReg .rsp + 8), rfl, core_setReg_writableSub hc .rsp _⟩
  | push =>
      simp only [hst, bind, Except.bind] at h ⊢
      rw [← core_readReg_eq hc .rsp]
      cases hw : c₁.memory.write64? (c₁.readReg .rsp - 8) (out.results.headD 0) with
      | error e => rw [hw] at h; cases h
      | ok m₁' =>
          rw [hw] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h
          subst h
          obtain ⟨m₂', hw2, hsub'⟩ := memory_write64?_writable_mono hc.2.2 hw
          refine ⟨{ c₂.setReg .rsp (c₁.readReg .rsp - 8) with memory := m₂' }, ?_, ?_⟩
          · change (do let memory ← c₂.memory.write64? (c₁.readReg .rsp - 8) (out.results.headD 0)
                       pure { c₂.setReg .rsp (c₁.readReg .rsp - 8) with memory }) = _
            rw [hw2]; rfl
          · exact ⟨(core_setReg_writableSub hc .rsp _).1, hc.2.1, hsub'⟩

private theorem op_run_writable_mono {o : Op} {args : List Arg} {c₁ c₂ c₁' : Core}
    {obs : ByteEval.Flags} {out : SemOut}
    (hc : CoreWritableSub c₁ c₂) (h : o.run args c₁ obs = .ok (c₁', out)) :
    ∃ c₂', o.run args c₂ obs = .ok (c₂', out) ∧ CoreWritableSub c₁' c₂' := by
  unfold Op.run at h ⊢
  cases hv : (desc o).vecSem with
  | some f =>
      simp only [hv] at h ⊢
      rw [← readVecSlots_eq hc]
      cases hr : readVecSlots c₁ (desc o).slots args with
      | error e => simp [hr, bind, Except.bind, Except.mapError] at h
      | ok ins =>
          simp only [hr, bind, Except.bind, Except.mapError] at h ⊢
          cases hw : writeVecSlots c₁ c₁ (desc o).slots args (f ins) with
          | error e => simp [hw] at h
          | ok fin₁ =>
              simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨fin₂, hw2, hsub⟩ := writeVecSlots_writable_mono hc (desc o).slots args (f ins) hc hw
              exact ⟨fin₂, by simp [hw2, pure, Except.pure], hsub⟩
  | none =>
      simp only [hv] at h ⊢
      rw [← op_inputs_eq hc]
      cases hi : o.inputs args c₁ with
      | error e => simp [hi, bind, Except.bind, Except.mapError] at h
      | ok ins =>
          simp only [hi, bind, Except.bind, Except.mapError] at h ⊢
          cases hs : (desc o).sem ⟨ins, obs⟩ with
          | error e => simp [hs] at h
          | ok semOut =>
              simp only [hs] at h ⊢
              cases hst : o.stage c₁ semOut with
              | error e => simp [hst] at h
              | ok stg₁ =>
                  simp only [hst] at h
                  obtain ⟨stg₂, hst2, hstg⟩ := op_stage_writable_mono hc hst
                  rw [hst2]
                  cases hw : writeSlots c₁ stg₁ (desc o).slots args semOut.results with
                  | error e => simp [hw] at h
                  | ok fin₁ =>
                      simp only [hw, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      obtain ⟨fin₂, hw2, hfin⟩ :=
                        writeSlots_writable_mono hc (desc o).slots args semOut.results hstg hw
                      refine ⟨writeImplicits fin₂ (desc o).implicit semOut.implicit,
                        by simp [hw2, pure, Except.pure], ?_⟩
                      exact writeImplicits_writableSub (desc o).implicit semOut.implicit hfin

private theorem op_exec_writable_mono {o : Op} {args : List Arg} {c₁ c₂ c₁' : Core}
    {fl fl' : ByteEval.Flags} (hc : CoreWritableSub c₁ c₂)
    (h : o.exec args c₁ fl = .ok (c₁', fl')) :
    ∃ c₂', o.exec args c₂ fl = .ok (c₂', fl') ∧ CoreWritableSub c₁' c₂' := by
  unfold Op.exec at h ⊢
  cases hr : o.run args c₁ (fl.restrict (desc o).flagsIn) with
  | error e => simp [hr, bind, Except.bind] at h
  | ok res =>
      rcases res with ⟨fin₁, out⟩
      simp only [hr, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨fin₂, hr2, hsub⟩ := op_run_writable_mono hc hr
      exact ⟨fin₂, by simp [hr2, bind, Except.bind, pure, Except.pure], hsub⟩

theorem byteExecute_writable_mono {d : Decode.Decoded} {s₁ s₂ s₁' : ByteEval.State}
    (hsub : StateWritableSub s₁ s₂) (h : ByteEval.execute d s₁ = .ok s₁') :
    ∃ s₂', ByteEval.execute d s₂ = .ok s₂' ∧ StateWritableSub s₁' s₂' := by
  obtain ⟨hc, hrip, hfl⟩ := hsub
  rcases d with ⟨⟨o, args0⟩, len⟩
  revert h
  unfold ByteEval.execute
  rw [← hrip, ← hfl]
  dsimp only
  split
  · -- call rel32
    intro h
    rw [← core_readReg_eq hc .rsp]
    cases hw : s₁.core.memory.write64? (s₁.core.readReg .rsp - 8) (s₁.rip + UInt64.ofNat len) with
    | error e => simp [hw, bind, Except.bind, Except.mapError] at h
    | ok m₁' =>
        simp only [hw, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨m₂', hw2, hm'⟩ := memory_write64?_writable_mono hc.2.2 hw
        refine ⟨{ core := { s₂.core.setReg .rsp (s₁.core.readReg .rsp - 8) with memory := m₂' },
                  rip := s₁.rip + UInt64.ofNat len + _,
                  flags := s₁.flags },
          by simp [hw2, bind, Except.bind, Except.mapError, pure, Except.pure],
          ⟨⟨(core_setReg_writableSub hc .rsp _).1, hc.2.1, hm'⟩, rfl, rfl⟩⟩
  · -- jmp rel32
    intro h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨{ core := s₂.core, rip := s₁.rip + UInt64.ofNat len + _, flags := s₁.flags },
      rfl, ⟨hc, rfl, rfl⟩⟩
  · -- jcc rel32
    intro h
    cases hsem : (desc o).sem ⟨[‹Word›], s₁.flags.restrict (desc o).flagsIn⟩ with
    | error e => simp [hsem, bind, Except.bind, Except.mapError] at h
    | ok out =>
        simp only [hsem, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨{ core := s₂.core,
                 rip := if out.taken == some true then s₁.rip + UInt64.ofNat len + _
                        else s₁.rip + UInt64.ofNat len,
                 flags := s₁.flags },
          by simp [bind, Except.bind, Except.mapError, pure, Except.pure],
          ⟨hc, rfl, rfl⟩⟩
  · -- ret
    intro h
    rw [← core_readReg_eq hc .rsp, ← memory_read64?_eq_of_writableSub hc.2.2]
    cases hr : s₁.core.memory.read64? (s₁.core.readReg .rsp) with
    | error e => simp [hr, bind, Except.bind, Except.mapError] at h
    | ok tgt =>
        simp only [hr, bind, Except.bind, Except.mapError, pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨{ core := s₂.core.setReg .rsp (s₁.core.readReg .rsp + 8), rip := tgt, flags := s₁.flags },
          by simp [bind, Except.bind, Except.mapError, pure, Except.pure],
          ⟨core_setReg_writableSub hc .rsp _, rfl, rfl⟩⟩
  · -- all other table rows via Op.exec
    intro h
    simp only [bind, Except.bind, Except.mapError] at h ⊢
    split at h
    · cases h
    · rename_i res hmap
      split at hmap
      · cases hmap
      · rename_i res' hx
        simp only [Except.ok.injEq] at hmap
        subst hmap
        rcases res' with ⟨c₁', fl'⟩
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        obtain ⟨c₂', hx2, hc'⟩ := op_exec_writable_mono hc hx
        exact ⟨{ core := c₂', rip := s₁.rip + UInt64.ofNat len, flags := fl' },
          by simp [hx2, pure, Except.pure], ⟨hc', rfl, rfl⟩⟩

private theorem read512?_eq_of_writableSub {m₁ m₂ : Memory} (hsub : MemWritableSub m₁ m₂)
    (addr : Word) :
    Avx2.Avx512.read512? m₁ addr = Avx2.Avx512.read512? m₂ addr := by
  obtain ⟨hb, hr, _⟩ := hsub
  simp [Avx2.Avx512.read512?, hb, hr]

private theorem writeBytes64_fold_writableSub (addr : Word) (v : Avx2.Avx512.Vec512) :
    ∀ (xs : List (Fin 64)) {m₁ m₂ : Memory},
      MemWritableSub m₁ m₂ →
      MemWritableSub
        (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) m₁)
        (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val) (Avx2.Avx512.lane8_512 v i)) m₂)
  | [], _, _, hsub => hsub
  | _ :: rest, _, _, hsub =>
      writeBytes64_fold_writableSub addr v rest (writeByte_writableSub hsub _ _)

private theorem write512?_writable_mono {m₁ m₂ m₁' : Memory} {addr : Word}
    {v : Avx2.Avx512.Vec512}
    (hsub : MemWritableSub m₁ m₂) (h : Avx2.Avx512.write512? m₁ addr v = .ok m₁') :
    ∃ m₂', Avx2.Avx512.write512? m₂ addr v = .ok m₂' ∧ MemWritableSub m₁' m₂' := by
  unfold Avx2.Avx512.write512? at h ⊢
  cases hall : Memory.rangeAllowed m₁.writable addr 64 with
  | false => simp [hall] at h
  | true =>
      simp only [hall, ↓reduceIte, Except.ok.injEq] at h
      subst h
      have hall2 := rangeAllowed_mono hsub.2.2 hall
      refine ⟨Avx2.Avx512.writeBytes64 m₂ addr v, by simp [hall2],
        writeBytes64_fold_writableSub addr v (List.finRange 64) hsub⟩

private theorem setZmm_writableSub {st₁ st₂ : Avx2.Avx512.Avx512State}
    (hc : CoreWritableSub st₁.core st₂.core) (hz : st₁.zmms = st₂.zmms)
    (r : Avx2.Avx512.Zmm) (v : Avx2.Avx512.Vec512) :
    CoreWritableSub (st₁.setZmm r v).core (st₂.setZmm r v).core ∧
    (st₁.setZmm r v).zmms = (st₂.setZmm r v).zmms := by
  unfold Avx2.Avx512.Avx512State.setZmm
  cases hr : r.toXmm? with
  | none => exact ⟨hc, by simp [hz]⟩
  | some x => exact ⟨core_setXmm_writableSub hc x _, by simp [hz]⟩

private theorem execAvx512Instr_writable_mono {i : Avx2.Avx512.Avx512Instr}
    {st₁ st₂ st₁' : Avx2.Avx512.Avx512State}
    (hc : CoreWritableSub st₁.core st₂.core) (hz : st₁.zmms = st₂.zmms)
    (h : Avx2.Avx512.Avx512State.execInstr i st₁ = .ok st₁') :
    ∃ st₂', Avx2.Avx512.Avx512State.execInstr i st₂ = .ok st₂' ∧
      CoreWritableSub st₁'.core st₂'.core ∧ st₁'.zmms = st₂'.zmms := by
  cases i <;> unfold Avx2.Avx512.Avx512State.execInstr at h ⊢
  all_goals
    try (simp only [Except.ok.injEq] at h; subst h;
         try (have hsr := setZmm_writableSub hc hz; simp [Avx2.Avx512.Avx512State.readZmm, hz];
              exact setZmm_writableSub hc hz _ _);
         try (exact ⟨_, rfl, hc, by simp [hz]⟩))
  · -- vmovdqu64Load
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc, ← read512?_eq_of_writableSub hc.2.2]
    cases hr : Avx2.Avx512.read512? st₁.core.memory _ with
    | error _ => rw [hr] at h; cases h
    | ok v =>
        rw [hr] at h; cases h
        exact ⟨_, rfl, setZmm_writableSub hc hz _ v⟩
  · -- vmovdqu64Store
    rename_i addr src
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc]
    have hrz : st₂.readZmm src = st₁.readZmm src := by
      simp [Avx2.Avx512.Avx512State.readZmm, hz]
    rw [hrz]
    cases hw : Avx2.Avx512.write512? st₁.core.memory _ _ with
    | error _ => rw [hw] at h; cases h
    | ok m₁' =>
        rw [hw] at h; cases h
        obtain ⟨m₂', hw2, hm'⟩ := write512?_writable_mono hc.2.2 hw
        exact ⟨{ st₂ with core := { st₂.core with memory := m₂' } }, by simp [hw2],
          ⟨hc.1, hc.2.1, hm'⟩, hz⟩
  · -- vmovdqa64Load
    dsimp only at h ⊢
    rw [← memAddr_eval_eq hc]
    split at h
    · cases h
    · rename_i halign
      simp only [halign, bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
      rw [← read512?_eq_of_writableSub hc.2.2]
      cases hr : Avx2.Avx512.read512? st₁.core.memory _ with
      | error _ => rw [hr] at h; cases h
      | ok v =>
          rw [hr] at h; cases h
          exact ⟨st₂.setZmm _ v, rfl, setZmm_writableSub hc hz _ v⟩
  · -- vmovdqa64Store
    rename_i addr src
    dsimp only at h ⊢
    rw [← memAddr_eval_eq hc]
    split at h
    · cases h
    · rename_i halign
      simp only [halign, bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
      have hrz : st₂.readZmm src = st₁.readZmm src := by
        simp [Avx2.Avx512.Avx512State.readZmm, hz]
      rw [hrz]
      cases hw : Avx2.Avx512.write512? st₁.core.memory _ _ with
      | error _ => rw [hw] at h; cases h
      | ok m₁' =>
          rw [hw] at h; cases h
          obtain ⟨m₂', hw2, hm'⟩ := write512?_writable_mono hc.2.2 hw
          exact ⟨{ st₂ with core := { st₂.core with memory := m₂' } }, by simp [hw2],
            ⟨hc.1, hc.2.1, hm'⟩, hz⟩
  · -- vpbroadcastqMem
    rename_i dst addr
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc]
    have hrEq : Avx2.Avx512.read64U? st₁.core.memory (addr.eval st₁.core) =
        Avx2.Avx512.read64U? st₂.core.memory (addr.eval st₁.core) :=
      memory_read?_eq_of_writableSub hc.2.2 .w64 (addr.eval st₁.core)
    rw [← hrEq]
    cases hr : Avx2.Avx512.read64U? st₁.core.memory (addr.eval st₁.core) with
    | error _ => rw [hr] at h; cases h
    | ok v =>
        rw [hr] at h; cases h
        exact ⟨st₂.setZmm dst _, rfl, setZmm_writableSub hc hz dst _⟩
  · -- vpbroadcastdMem
    rename_i dst addr
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc]
    have hrEq : Avx2.read32U? st₁.core.memory (addr.eval st₁.core) =
        Avx2.read32U? st₂.core.memory (addr.eval st₁.core) := by
      simp [Avx2.read32U?, memory_read?_eq_of_writableSub hc.2.2 .w32]
    rw [← hrEq]
    cases hr : Avx2.read32U? st₁.core.memory (addr.eval st₁.core) with
    | error _ => rw [hr] at h; cases h
    | ok v =>
        rw [hr] at h; cases h
        exact ⟨st₂.setZmm dst _, rfl, setZmm_writableSub hc hz dst _⟩
  · -- vpbroadcastbMem
    rename_i dst addr
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc]
    have hrEq : Avx2.read8U? st₁.core.memory (addr.eval st₁.core) =
        Avx2.read8U? st₂.core.memory (addr.eval st₁.core) := by
      simp [Avx2.read8U?, memory_read?_eq_of_writableSub hc.2.2 .w8]
    rw [← hrEq]
    cases hr : Avx2.read8U? st₁.core.memory (addr.eval st₁.core) with
    | error _ => rw [hr] at h; cases h
    | ok v =>
        rw [hr] at h; cases h
        exact ⟨st₂.setZmm dst _, rfl, setZmm_writableSub hc hz dst _⟩

private theorem execAvx512ExtInstr_writable_mono {i : Avx2.Avx512.Ext.Avx512ExtInstr}
    {st₁ st₂ st₁' : Avx2.Avx512.Avx512State}
    (hc : CoreWritableSub st₁.core st₂.core) (hz : st₁.zmms = st₂.zmms)
    (h : Avx2.Avx512.Ext.execExtInstr i st₁ = .ok st₁') :
    ∃ st₂', Avx2.Avx512.Ext.execExtInstr i st₂ = .ok st₂' ∧
      CoreWritableSub st₁'.core st₂'.core ∧ st₁'.zmms = st₂'.zmms := by
  cases i <;> unfold Avx2.Avx512.Ext.execExtInstr at h ⊢
  all_goals
    try (simp only [Except.ok.injEq] at h; subst h;
         simp [Avx2.Avx512.Avx512State.readZmm, Core.readReg, hc.1, hz];
         exact setZmm_writableSub hc hz _ _)
  · -- vinserti64x2Mem
    simp only [bind, Except.bind, Except.mapError, pure, Except.pure] at h ⊢
    rw [← memAddr_eval_eq hc, ← memory_read128?_eq_of_writableSub hc.2.2]
    cases hr : st₁.core.memory.read128? _ with
    | error _ => rw [hr] at h; cases h
    | ok v =>
        rw [hr] at h; cases h
        simp only [Avx2.Avx512.Avx512State.readZmm, ← hz]
        exact ⟨_, rfl, setZmm_writableSub hc hz _ _⟩

private theorem byteExecuteAvx512_writable_mono {d : ByteEval.DecodedAvx512}
    {s₁ s₂ s₁' : ByteEval.State} (hsub : StateWritableSub s₁ s₂)
    (h : ByteEval.executeAvx512 d s₁ = .ok s₁') :
    ∃ s₂', ByteEval.executeAvx512 d s₂ = .ok s₂' ∧ StateWritableSub s₁' s₂' := by
  obtain ⟨hc, hrip, hfl⟩ := hsub
  have hz : ByteEval.zmmOfCore s₁.core.zmms = ByteEval.zmmOfCore s₂.core.zmms :=
    congrArg ByteEval.zmmOfCore hc.2.1.2
  unfold ByteEval.executeAvx512 at h ⊢
  cases d with
  | core i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Avx512State.execInstr i
          { core := s₁.core, zmms := ByteEval.zmmOfCore s₁.core.zmms, rip := s₁.rip, flags := s₁.flags } with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st₁' =>
          rw [hx] at h
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨st₂', hx2, hc', hz'⟩ := execAvx512Instr_writable_mono
            (st₂ := { core := s₂.core, zmms := ByteEval.zmmOfCore s₂.core.zmms, rip := s₂.rip, flags := s₂.flags })
            hc hz hx
          rw [hx2]
          refine ⟨_, rfl, ?_, by rw [hrip], hfl⟩
          exact ⟨hc'.1, ⟨hc'.2.1.1, congrArg ByteEval.coreOfZmm hz'⟩, hc'.2.2⟩
  | ext i len =>
      dsimp only at h ⊢
      cases hx : Avx2.Avx512.Ext.execExtInstr i
          { core := s₁.core, zmms := ByteEval.zmmOfCore s₁.core.zmms, rip := s₁.rip, flags := s₁.flags } with
      | error e => rw [hx] at h; cases e <;> cases h
      | ok st₁' =>
          rw [hx] at h
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨st₂', hx2, hc', hz'⟩ := execAvx512ExtInstr_writable_mono
            (st₂ := { core := s₂.core, zmms := ByteEval.zmmOfCore s₂.core.zmms, rip := s₂.rip, flags := s₂.flags })
            hc hz hx
          rw [hx2]
          refine ⟨_, rfl, ?_, by rw [hrip], hfl⟩
          exact ⟨hc'.1, ⟨hc'.2.1.1, congrArg ByteEval.coreOfZmm hz'⟩, hc'.2.2⟩

theorem byteStep_writable_mono {text : ByteArray} {textBase : Word}
    {s₁ s₂ s₁' : ByteEval.State} (hsub : StateWritableSub s₁ s₂)
    (h : ByteEval.step text textBase s₁ = .ok s₁') :
    ∃ s₂', ByteEval.step text textBase s₂ = .ok s₂' ∧ StateWritableSub s₁' s₂' := by
  unfold ByteEval.step at h ⊢
  dsimp only at h ⊢
  rw [← hsub.2.1]
  cases hd : Decode.decodeAt text (s₁.rip - textBase).toNat with
  | some d =>
      rw [hd] at h
      exact byteExecute_writable_mono hsub h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At text (s₁.rip - textBase).toNat with
      | none => rw [h512] at h; cases h
      | some d512 =>
          rw [h512] at h
          exact byteExecuteAvx512_writable_mono hsub h

/-- **Permission Monotonicity for `ByteEval.run`**: weakening `writable` permissions (making
additional bytes writable while preserving all bytes, registers, XMMs, flags, `rip`, and
`readable` permissions) never breaks a successful execution and produces an execution with
identical final bytes, registers, XMMs, flags, `rip`, and `readable` permissions! -/
theorem byteRun_writable_mono {text : ByteArray} {textBase : Word} :
    ∀ {fuel : Nat} {s₁ s₂ s₁' : ByteEval.State},
      StateWritableSub s₁ s₂ →
      ByteEval.run text textBase fuel s₁ = .ok s₁' →
      ∃ s₂', ByteEval.run text textBase fuel s₂ = .ok s₂' ∧ StateWritableSub s₁' s₂'
  | 0, _, s₂, _, hsub, h => by cases h; exact ⟨s₂, rfl, hsub⟩
  | fuel + 1, s₁, s₂, s₁', hsub, h => by
      unfold ByteEval.run at h ⊢
      cases hs : ByteEval.step text textBase s₁ with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid₁ =>
          simp only [hs, bind, Except.bind] at h
          obtain ⟨mid₂, hs2, hmid⟩ := byteStep_writable_mono hsub hs
          rw [hs2]
          exact byteRun_writable_mono hmid h

/-! ## 2. Verbatim Text-Slice Lifting (`byteRun_of_text_slice`, `specRun_of_text_slice`) -/

private theorem decodeAt_lt_size {text : ByteArray} {off : Nat} {d : Decode.Decoded}
    (h : Decode.decodeAt text off = some d) : off < text.size := by
  unfold Decode.decodeAt at h
  by_cases hge : off ≥ text.size
  · simp [hge] at h
  · omega

private theorem rip_sub_base_of_slice {textBase rip : Word} {targetOff j : Nat}
    (hj : (rip - (textBase + UInt64.ofNat targetOff)).toNat = j)
    (hbound : targetOff + j < 2 ^ 64) :
    (rip - textBase).toNat = targetOff + j := by
  have hjLt : j < 2 ^ 64 := by omega
  have h1 : rip - (textBase + UInt64.ofNat targetOff) = UInt64.ofNat j := by
    apply UInt64.toNat_inj.mp
    rw [hj, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hjLt]
  have h2 : rip - textBase = UInt64.ofNat targetOff + UInt64.ofNat j := by
    apply UInt64.toBitVec_inj.mp
    have h1bv := congrArg UInt64.toBitVec h1
    simp only [UInt64.toBitVec_sub, UInt64.toBitVec_add] at h1bv ⊢
    grind
  rw [h2, ← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hbound]

/-- Extract the list-drop suffix witness from `ELFRead.slice linkedText off code.size = some code`. -/
theorem drop_eq_of_elfRead_slice {linkedText code : ByteArray} {off : Nat}
    (h : ELFRead.slice linkedText off code.size = some code) :
    off + code.size ≤ linkedText.size ∧
    ∃ rest, linkedText.data.toList.drop off = code.data.toList ++ rest := by
  unfold ELFRead.slice at h
  split at h
  · rename_i hle
    simp only [Option.some.injEq] at h
    refine ⟨hle, linkedText.data.toList.drop (off + code.size), ?_⟩
    have htake : (linkedText.data.toList.drop off).take code.size = code.data.toList := by
      have hszExt : (linkedText.extract off (off + code.size)).size = code.size := by
        rw [ByteArray.size_extract]; omega
      apply List.ext_getElem
      · simp [Array.length_toList]; omega
      · intro i h1 h2
        have hilt : i < code.size := by rw [Array.length_toList] at h2; exact h2
        have h3 : i < (linkedText.extract off (off + code.size)).size := by omega
        have hgetExt : (linkedText.extract off (off + code.size))[i]'h3 = linkedText[off + i]'(by omega) :=
          ByteArray.getElem_extract h3
        have hcodeGet : code.data.toList[i]'h2 = (linkedText.extract off (off + code.size))[i]'h3 := by
          have heqAt : ∀ (a b : ByteArray), a = b → ∀ (k : Nat) (ha : k < a.size) (hb : k < b.size),
              a[k]'ha = b[k]'hb := by rintro _ _ rfl _ _ _; rfl
          exact heqAt code (linkedText.extract off (off + code.size)) h.symm i hilt h3
        rw [hcodeGet, hgetExt, List.getElem_take, List.getElem_drop]
        rfl
    have hdrop : (linkedText.data.toList.drop off).drop code.size =
        linkedText.data.toList.drop (off + code.size) := by
      rw [List.drop_drop, Nat.add_comm]
    rw [← htake, ← hdrop, List.take_append_drop]
  · cases h

/-- Single-step lifting: any instruction executed in `codeBytes` at `textBase + targetOff`
executes identically in `linkedText` at `textBase` whenever `codeBytes` sits verbatim at
`targetOff` in `linkedText`. -/
theorem byteStep_of_text_slice {linkedText codeBytes : ByteArray} {targetOff : Nat}
    {rest : List UInt8}
    (hw : linkedText.data.toList.drop targetOff = codeBytes.data.toList ++ rest)
    (hbound : targetOff + codeBytes.size < 2 ^ 64)
    {textBase : Word} {st st' : ByteEval.State}
    (h : ByteEval.step codeBytes (textBase + UInt64.ofNat targetOff) st = .ok st') :
    ByteEval.step linkedText textBase st = .ok st' := by
  unfold ByteEval.step at h ⊢
  dsimp only at h ⊢
  cases hd : Decode.decodeAt codeBytes (st.rip - (textBase + UInt64.ofNat targetOff)).toNat with
  | some d =>
      rw [hd] at h
      have hjLt : (st.rip - (textBase + UInt64.ofNat targetOff)).toNat < codeBytes.size :=
        decodeAt_lt_size hd
      have hoff := rip_sub_base_of_slice (textBase := textBase) (rip := st.rip) (targetOff := targetOff)
        rfl (by omega)
      rw [hoff, Decode.decodeAt_window hw hd]
      exact h
  | none =>
      rw [hd] at h
      cases h512 : ByteEval.decodeAvx512At codeBytes (st.rip - (textBase + UInt64.ofNat targetOff)).toNat with
      | none => rw [h512] at h; cases h
      | some d512 =>
          rw [h512] at h
          have hjLt : (st.rip - (textBase + UInt64.ofNat targetOff)).toNat < codeBytes.size :=
            ByteEval.decodeAvx512At_lt h512
          have hoff := rip_sub_base_of_slice (textBase := textBase) (rip := st.rip) (targetOff := targetOff)
            rfl (by omega)
          have hrest : rest = linkedText.data.toList.drop (targetOff + codeBytes.size) := by
            have hlen : codeBytes.data.toList.length = codeBytes.size := by
              rw [Array.length_toList]; rfl
            have h1 := congrArg (List.drop codeBytes.data.toList.length) hw
            rw [List.drop_left, List.drop_drop, hlen] at h1
            exact h1.symm
          have hw' : linkedText.data.toList.drop targetOff =
              codeBytes.data.toList ++ linkedText.data.toList.drop (targetOff + codeBytes.size) :=
            hrest ▸ hw
          have h512Linked := ByteEval.decodeAvx512At_window hw' h512
          have hdecNone := ByteEval.decodeAt_none_of_avx512 h512Linked
          rw [hoff, hdecNone, h512Linked]
          exact h

/-- Multi-step lifting for `ByteEval.run` into a larger linked `.text` section. -/
theorem byteRun_of_text_slice {linkedText codeBytes : ByteArray} {targetOff : Nat}
    {rest : List UInt8}
    (hw : linkedText.data.toList.drop targetOff = codeBytes.data.toList ++ rest)
    (hbound : targetOff + codeBytes.size < 2 ^ 64)
    {textBase : Word} :
    ∀ {fuel : Nat} {st0 stF : ByteEval.State},
      ByteEval.run codeBytes (textBase + UInt64.ofNat targetOff) fuel st0 = .ok stF →
      ByteEval.run linkedText textBase fuel st0 = .ok stF
  | 0, _, _, h => h
  | fuel + 1, st0, stF, h => by
      unfold ByteEval.run at h ⊢
      cases hs : ByteEval.step codeBytes (textBase + UInt64.ofNat targetOff) st0 with
      | error e => simp [hs, bind, Except.bind] at h
      | ok mid =>
          simp only [hs, bind, Except.bind] at h
          rw [byteStep_of_text_slice hw hbound hs]
          exact byteRun_of_text_slice hw hbound h

/-- Multi-step lifting for `X86.Spec.specRun` into a larger linked `.text` section. -/
theorem specRun_of_text_slice {linkedText codeBytes : ByteArray} {targetOff : Nat}
    {rest : List UInt8}
    (hw : linkedText.data.toList.drop targetOff = codeBytes.data.toList ++ rest)
    (hbound : targetOff + codeBytes.size < 2 ^ 64)
    {textBase : Word} {fuel : Nat} {st0 stF : ByteEval.State}
    (h : Spec.specRun codeBytes (textBase + UInt64.ofNat targetOff) fuel (Spec.SpecState.ofByte st0) =
      .ok (Spec.SpecState.ofByte stF)) :
    Spec.specRun linkedText textBase fuel (Spec.SpecState.ofByte st0) =
      .ok (Spec.SpecState.ofByte stF) :=
  IxMP.specRun_of_byteRun (byteRun_of_text_slice hw hbound (byteRun_of_specRun h))

/-! ## 3. Generic `ExternSpec` & `SafeStepsExternContract` -/

/-- Generic semantic specification of an external x86-64 procedure (`@[extern]`):
fully parametric over arbitrary preconditions, permission-masked read/write footprints,
and postconditions — zero hardcoded kernel enum, zero loop pattern matcher. -/
structure ExternSpec where
  /-- Entry precondition relating `(textBase, retAddr, st0)`. -/
  pre : Word → Word → ByteEval.State → Prop
  /-- Byte addresses the external procedure may read. -/
  readFootprint : ByteEval.State → Word → Prop
  /-- Byte addresses the external procedure may write (enforced via permission masking). -/
  writeFootprint : ByteEval.State → Word → Prop
  /-- Postcondition relating entry state `st0` and post-`ret` state `stF`. -/
  post : ByteEval.State → ByteEval.State → Prop

/-- System V AMD64 callee-saved GPR preservation (`{rbx, rbp, r12, r13, r14, r15}`). -/
def CalleeSavedOk (c0 cF : Core) : Prop :=
  cF.readReg .rbx = c0.readReg .rbx ∧
  cF.readReg .rbp = c0.readReg .rbp ∧
  cF.readReg .r12 = c0.readReg .r12 ∧
  cF.readReg .r13 = c0.readReg .r13 ∧
  cF.readReg .r14 = c0.readReg .r14 ∧
  cF.readReg .r15 = c0.readReg .r15

theorem CalleeSavedOk.refl (c : Core) : CalleeSavedOk c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CalleeSavedOk.trans {c0 c1 c2 : Core}
    (h01 : CalleeSavedOk c0 c1) (h12 : CalleeSavedOk c1 c2) : CalleeSavedOk c0 c2 :=
  ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
   h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
   h12.2.2.2.2.2.trans h01.2.2.2.2.2⟩

/-- Permission-masked footprint invariant at external procedure entry:
every declared read byte is readable, and every writable byte in memory lies inside
the procedure's declared `writeFootprint`. -/
def FootprintPermOk (spec : ExternSpec) (st0 : ByteEval.State) : Prop :=
  (∀ a, spec.readFootprint st0 a → st0.core.memory.readable a = true) ∧
  (∀ a, st0.core.memory.writable a = true → spec.writeFootprint st0 a)

/-- **Generic `SafeSteps` / `CallSpec` External FFI Contract (`SafeStepsExternContract`)**:
an arbitrary external x86-64 machine-code blob `codeBytes` satisfies `(spec, abi)` iff:
- `abi.wellFormed = true` and `0 < codeBytes.size`;
- for every `textBase`, `retAddr`, and entry state `st0` with `st0.rip = textBase`,
  `read64? rsp = .ok retAddr`, and `spec.pre textBase retAddr st0`, execution of the
  raw machine code `codeBytes` under the independent `Choice`-free architectural semantics
  `X86.Spec.specRun` terminates cleanly at `stF.rip = retAddr`, restores `rsp = st0.rsp + 8`,
  preserves all SysV callee-saved registers (`{rbx, rbp, r12..r15}`), and establishes
  `spec.post st0 stF`. -/
def SafeStepsExternContract (spec : ExternSpec) (codeBytes : ByteArray) (abi : ExternAbi) : Prop :=
  abi.wfBool = true ∧
  0 < codeBytes.size ∧
  ∀ (textBase retAddr : Word) (st0 : ByteEval.State),
    st0.rip = textBase →
    st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr →
    spec.pre textBase retAddr st0 →
    ∃ (fuel : Nat) (stF : ByteEval.State),
      Spec.specRun codeBytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedOk st0.core stF.core ∧
      spec.post st0 stF

/-- **Derived Permission-Masked Frame Preservation**: for ANY blob satisfying
`SafeStepsExternContract`, executing under `FootprintPermOk spec st0` automatically
preserves memory permissions, every byte outside `spec.writeFootprint st0`, every active
caller `ReturnFrame` disjoint from `spec.writeFootprint st0`, and `Stream.MemoryRelated`
outside `spec.writeFootprint st0`! -/
theorem SafeStepsExternContract.frame_preserved
    {spec : ExternSpec} {codeBytes : ByteArray} {abi : ExternAbi}
    (hc : SafeStepsExternContract spec codeBytes abi)
    {textBase retAddr : Word} {st0 : ByteEval.State}
    (hrip : st0.rip = textBase)
    (hret : st0.core.memory.read64? (st0.core.readReg .rsp) = .ok retAddr)
    (hpre : spec.pre textBase retAddr st0)
    (hperm : FootprintPermOk spec st0) :
    ∃ (fuel : Nat) (stF : ByteEval.State),
      ByteEval.run codeBytes textBase fuel st0 = .ok stF ∧
      Spec.specRun codeBytes textBase fuel (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stF) ∧
      stF.rip = retAddr ∧
      stF.core.readReg .rsp = st0.core.readReg .rsp + 8 ∧
      CalleeSavedOk st0.core stF.core ∧
      stF.core.memory.readable = st0.core.memory.readable ∧
      stF.core.memory.writable = st0.core.memory.writable ∧
      (∀ a, ¬ spec.writeFootprint st0 a → stF.core.memory.bytes a = st0.core.memory.bytes a) ∧
      spec.post st0 stF := by
  obtain ⟨_, _, hrun⟩ := hc
  obtain ⟨fuel, stF, hspec, hripF, hrspF, hcsF, hpost⟩ := hrun textBase retAddr st0 hrip hret hpre
  have hbyte := byteRun_of_specRun hspec
  have hmem := byteRun_preserves_unwritable hbyte
  refine ⟨fuel, stF, hbyte, hspec, hripF, hrspF, hcsF, hmem.1, hmem.2.1, ?_, hpost⟩
  intro a hnot
  have hnw : st0.core.memory.writable a = false := by
    cases hw : st0.core.memory.writable a
    · rfl
    · exact absurd (hperm.2 a hw) hnot
  exact hmem.2.2 a hnw

/-- Any caller `FramesMapped` whose 8-byte return slots lie outside `writeFootprint` is
preserved verbatim across the external call. -/
theorem framesMapped_preserved_of_footprint {prog : Program} {base : Word}
    {m0 mF : Memory} {frames : List ReturnFrame} {wf : Word → Prop}
    (hmapped : FramesMapped prog base m0 frames)
    (hpres : ∀ a, ¬ wf a → mF.bytes a = m0.bytes a)
    (hdisj : ∀ fr ∈ frames, ∀ i < 8, ¬ wf (fr.returnSlot + UInt64.ofNat i)) :
    FramesMapped prog base mF frames := by
  intro fr hfr
  obtain ⟨off, hpc, hread⟩ := hmapped fr hfr
  refine ⟨off, hpc, ?_⟩
  rw [← hread]
  exact Memory.readLittle_congr mF m0 fr.returnSlot 8 (fun i hi => hpres _ (hdisj fr hfr i hi))

/-! ## 4. Direct Bridge from Kraken-Style `IxCC.X86.Proof.CallSpec` (`Eventually (stepAt p)`) -/

/-- Pure-scalar predicate on a layout-polymorphic `AsmProgram`: every executable directive
resolves to a standard `IxCC.X86` scalar `Op` row (so `mixedStep` = `ByteEval.step`). -/
def AsmProgramAllScalar (p : AsmProgram) : Prop :=
  ∀ d ∈ p, match d with
    | .flat (.avx512 _) | .flat (.ext _) => False
    | _ => True

private theorem stepAt_scalar_to_byteStep {p : AsmProgram} [l : WellFormedLayout p]
    (hscalar : AsmProgramAllScalar p) {st : Avx2.Avx512.Avx512State} {post : Post Avx2.Avx512.Avx512State}
    (hstep : stepAt p st post) :
    ∃ (st' : Avx2.Avx512.Avx512State),
      ByteEval.step (Layout.encodeBytes p) l.start ⟨st.core, st.rip, st.flags⟩ =
        .ok ⟨st'.core, st'.rip, st'.flags⟩ ∧
      post st' := by
  obtain ⟨k, d, st', hd, hexec, hvalid, hrip, hmstep, hpost⟩ := hstep
  obtain ⟨ins, hhead, hmstepEq⟩ := mixedStep_at_directive p hd hexec hvalid st hrip
  rw [hmstepEq] at hmstep
  obtain ⟨ins', rem, hhead', hinsValid, henc⟩ :=
    AsmDirective.headFlatInstr_spec (L := Layout.toLabels p) (curAddr := Layout.addrOf p k) hexec hvalid
  rw [hhead] at hhead'
  cases hhead'
  have hmem : d ∈ p := List.mem_of_getElem? hd
  have hds := hscalar d hmem
  have hinsScalar : ∃ o args, ins = .scalar o args := by
    cases d with
    | flat fi =>
        cases fi with
        | scalar o args =>
            simp only [AsmDirective.headFlatInstr, Option.some.injEq] at hhead
            exact ⟨o, args, hhead.symm⟩
        | avx512 _ | ext _ => exact False.elim hds
    | jmp t =>
        simp only [AsmDirective.headFlatInstr, Option.some.injEq] at hhead
        exact ⟨_, _, hhead.symm⟩
    | jcc cond t =>
        simp only [AsmDirective.headFlatInstr, Option.some.injEq] at hhead
        exact ⟨_, _, hhead.symm⟩
    | call t =>
        simp only [AsmDirective.headFlatInstr, Option.some.injEq] at hhead
        exact ⟨_, _, hhead.symm⟩
    | label _ | nopPad _ | rawBytes _ => simp [AsmDirective.isExecutable] at hexec
  obtain ⟨o, args, rfl⟩ := hinsScalar
  simp only [IxMP.FlatInstr.valid, Bool.and_eq_true, List.contains_iff_mem] at hinsValid
  obtain ⟨hrow, hok⟩ := hinsValid
  have hlt : k < p.length := (List.getElem?_eq_some_iff.mp hd).1
  have hp : p = p.take k ++ (d :: p.drop (k + 1)) := by
    have hget : p[k]'hlt = d := (List.getElem?_eq_some_iff.mp hd).2
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hpreLen : (AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k)).length = p.offsetOf k :=
    AsmProgram.encodeFrom_length _ _ (p.take k)
  have hoffLt : p.offsetOf k < 2 ^ 64 := by
    have := AsmProgram.offsetOf_le_byteSize p k; have := l.size_lt; omega
  have hlist : AsmProgram.encodeFrom (Layout.toLabels p) l.start p =
      AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k) ++ Encode.encodeList o args ++
        (rem ++ AsmProgram.encodeFrom (Layout.toLabels p)
          (l.start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1))) := by
    conv => lhs; arg 3; rw [hp]
    rw [AsmProgram.encodeFrom_append, AsmProgram.encodeFrom]
    have hcur : l.start + UInt64.ofNat (AsmProgram.byteSize (p.take k)) = Layout.addrOf p k := rfl
    rw [← List.append_assoc, hcur, henc]
    simp only [IxMP.FlatInstr.encode, List.append_assoc]
    rfl
  have hbytes : Layout.encodeBytes p =
      ⟨(AsmProgram.encodeFrom (Layout.toLabels p) l.start (p.take k) ++ Encode.encodeList o args ++
        (rem ++ AsmProgram.encodeFrom (Layout.toLabels p)
          (l.start + UInt64.ofNat (p.offsetOf k) + UInt64.ofNat d.byteLen) (p.drop (k + 1)))).toArray⟩ := by
    unfold Layout.encodeBytes; rw [hlist]
  have hbstep : ByteEval.step (Layout.encodeBytes p) l.start ⟨st.core, st.rip, st.flags⟩ =
      ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ ⟨st.core, st.rip, st.flags⟩ := by
    rw [hbytes]
    exact IxMP.byteStep_at _ _ hrow hok l.start ⟨st.core, st.rip, st.flags⟩
      (by rw [hrip, Layout.addrOf, hpreLen]) (by rw [hpreLen]; omega)
  unfold IxMP.execFlat IxMP.FlatInstr.encode at hmstep
  cases hx : ByteEval.execute ⟨.op o args, (Encode.encodeList o args).length⟩ ⟨st.core, st.rip, st.flags⟩ with
  | error bf => simp [hx] at hmstep
  | ok bs' =>
      simp only [hx, Except.ok.injEq] at hmstep
      subst hmstep
      exact ⟨_, by rw [hbstep, hx], hpost⟩

/-- **Generic `Eventually (stepAt p)` → `Spec.specRun` Bridge**: any pure-scalar Kraken-style
`Eventually (stepAt p)` proof yields an exact `X86.Spec.specRun` termination witness over
`Layout.encodeBytes p`! -/
theorem eventually_stepAt_to_specRun {p : AsmProgram} [l : WellFormedLayout p]
    (hscalar : AsmProgramAllScalar p) {post : Post Avx2.Avx512.Avx512State} {st : Avx2.Avx512.Avx512State}
    (h : Eventually (stepAt p) post st) :
    ∃ (fuel : Nat) (stF : Avx2.Avx512.Avx512State),
      Spec.specRun (Layout.encodeBytes p) l.start fuel
        (Spec.SpecState.ofByte ⟨st.core, st.rip, st.flags⟩) =
        .ok (Spec.SpecState.ofByte ⟨stF.core, stF.rip, stF.flags⟩) ∧
      post stF := by
  have hbyte : ∃ (fuel : Nat) (stF : Avx2.Avx512.Avx512State),
      ByteEval.run (Layout.encodeBytes p) l.start fuel ⟨st.core, st.rip, st.flags⟩ =
        .ok ⟨stF.core, stF.rip, stF.flags⟩ ∧
      post stF := by
    induction h with
    | done s hp => exact ⟨0, s, rfl, hp⟩
    | step s mid_p hstep _ ih =>
        obtain ⟨s₁, hb1, hmid⟩ := stepAt_scalar_to_byteStep hscalar hstep
        obtain ⟨fuel, stF, hrun, hpost⟩ := ih s₁ hmid
        refine ⟨fuel + 1, stF, ?_, hpost⟩
        simp only [ByteEval.run, hb1, bind, Except.bind, hrun]
  obtain ⟨fuel, stF, hrun, hpost⟩ := hbyte
  exact ⟨fuel, stF, IxMP.specRun_of_byteRun hrun, hpost⟩

/-- **Generic `CallSpec` → `SafeStepsExternContract` Bridge**: any layout-polymorphic
pure-scalar `IxCC.X86.Proof.CallSpec` instantiates `SafeStepsExternContract` directly on its
encoded machine bytes, with zero manual byte-offset threading! -/
theorem SafeStepsExternContract.of_callSpec
    {p : AsmProgram} (hscalar : AsmProgramAllScalar p)
    {spec : ExternSpec} {codeBytes : ByteArray} {abi : ExternAbi}
    (habi : abi.wfBool = true) (hpos : 0 < codeBytes.size)
    (hsz : p.byteSize < 2 ^ 31) (huniq : p.labels.Nodup)
    (hbytesEq : ∀ (textBase : Word), textBase.toNat + p.byteSize < 2 ^ 64 →
      @Layout.encodeBytes p ⟨textBase⟩ = codeBytes)
    (hnoWrapPre : ∀ textBase retAddr st0, spec.pre textBase retAddr st0 →
      textBase.toNat + p.byteSize < 2 ^ 64)
    (hcall : ∀ (l : WellFormedLayout p) (retAddr : Word),
      CallSpec p none retAddr
        (fun s =>
          s.core.memory.read64? (s.core.readReg .rsp) = .ok retAddr ∧
          spec.pre l.start retAddr ⟨s.core, s.rip, s.flags⟩)
        (fun s st =>
          st.core.readReg .rsp = s.core.readReg .rsp + 8 ∧
          CalleeSavedOk s.core st.core ∧
          spec.post ⟨s.core, s.rip, s.flags⟩ ⟨st.core, st.rip, st.flags⟩)) :
    SafeStepsExternContract spec codeBytes abi := by
  refine ⟨habi, hpos, ?_⟩
  intro textBase retAddr st0 hrip0 hret0 hpre0
  have hnw := hnoWrapPre textBase retAddr st0 hpre0
  let l : WellFormedLayout p :=
    { start := textBase, size_lt := hsz, no_wrap := hnw, unique_labels := huniq }
  let s0 : Avx2.Avx512.Avx512State := { core := st0.core, rip := st0.rip, flags := st0.flags }
  have hev := hcall l retAddr s0 hrip0 ⟨hret0, hpre0⟩
  obtain ⟨fuel, stF, hspec, hripF, hrspF, hcsF, hpostF⟩ :=
    eventually_stepAt_to_specRun (l := l) hscalar hev
  rw [hbytesEq textBase hnw] at hspec
  exact ⟨fuel, ⟨stF.core, stF.rip, stF.flags⟩, hspec, hripF, hrspF, hcsF, hpostF⟩

/-! ## 5. Patched `call rel32` Decoding & `Stream.SafeSteps` Compositional Soundness -/

/-- Lift any `Stream.SafeSteps` prefix ending in `.running` into concrete `ByteEval.run`
steps over `output.text`. -/
theorem safeSteps_to_byteRun {checked : Checked} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid checked.program output externals)
    (runtime : Runtime) (base : Word) :
    ∀ {steps : Nat} {holes0 holesF : Holes} {m0 mF : Machine} {st0 : ByteEval.State},
      SafeSteps runtime checked steps holes0 m0 holesF mF →
      Related checked.program base holes0 m0 st0 →
      mF.status = .running →
      ∃ (fuel : Nat) (stF : ByteEval.State),
        ByteEval.run output.text base fuel st0 = .ok stF ∧
        Related checked.program base holesF mF stF
  | 0, _, _, _, _, st0, .refl _ _, hrel, _ =>
      ⟨0, st0, rfl, hrel⟩
  | steps + 1, holes0, holesF, m0, mF, st0, .cons hsafe hfirst hrest, hrel, hrunF => by
      have hmidRun : (step runtime checked m0).status = .running := by
        cases hst : (step runtime checked m0).status with
        | running => rfl
        | trapped f =>
            have hrunEq := hrest.steps.run_eq
            rw [hfirst] at hst
            rw [run_of_not_running _ _ _ _ (by simp [hst])] at hrunEq
            rw [← hrunEq, hst] at hrunF
            cases hrunF
        | halted r =>
            have hrunEq := hrest.steps.run_eq
            rw [hfirst] at hst
            rw [run_of_not_running _ _ _ _ (by simp [hst])] at hrunEq
            rw [← hrunEq, hst] at hrunF
            cases hrunF
      obtain ⟨c1, midSt, _, _, hrun1, hrel1⟩ :=
        safe_progress valid runtime m0 base holes0 st0 hrel hsafe hmidRun
      rw [hfirst] at hrel1
      obtain ⟨c2, stF, hrun2, hrel2⟩ := safeSteps_to_byteRun valid runtime base hrest hrel1 hrunF
      refine ⟨c1 + c2, stF, ?_, hrel2⟩
      rw [IxMP.byteRun_add, hrun1]
      exact hrun2

private theorem signExtend32_toUInt32' (d : Imm32) : (signExtend32 d).toUInt32 = d := by
  unfold signExtend32
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : d < 0x80000000
  · rw [ite_eq_left hlt]; simp [hi]
  · rw [ite_eq_right hlt]; simp [hi]

private theorem op_callRel32_mem_rows : Op.callRel32 ∈ Op.rows := by decide +kernel

private theorem op_callRel32_argsOk (imm : Imm32) :
    Op.callRel32.argsOk [.imm (signExtend32 imm)] = true := by
  have hnorm : ImmKind.imm32.norm (signExtend32 imm) = signExtend32 imm := by
    simp [ImmKind.norm, signExtend32_toUInt32']
  simp [Op.argsOk, slotsAccept, Op.callRel32, desc, Table.callDesc, Table.relSlot,
    ArgKind.accepts, hnorm]

private theorem leNat_4_mod (n m : Nat) (h : n % 2 ^ 32 = m % 2 ^ 32) :
    Encode.leNat 4 n = Encode.leNat 4 m := by
  simp only [Encode.leNat, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    omega

private theorem encodeList_callRel32 (imm : Imm32) :
    Encode.encodeList Op.callRel32 [.imm (signExtend32 imm)] =
      0xE8 :: (Encode.imm32Bytes imm).data.toList := by
  have hmod : (signExtend32 imm).toNat % 2 ^ 32 = imm.toNat % 2 ^ 32 := by
    have h := congrArg UInt32.toNat (signExtend32_toUInt32' imm)
    simp only [UInt64.toNat_toUInt32] at h
    exact h.trans (Nat.mod_eq_of_lt imm.toBitVec.isLt).symm
  have hle := leNat_4_mod (signExtend32 imm).toNat imm.toNat hmod
  simp only [Encode.encodeList, Encode.fields, Encode.tail, Encode.rexPrefix, Encode.opcodeBytes,
    Encode.immBytes, Encode.imm32Bytes, Encode.littleEndian, Encode.bytes, Encode.le,
    Op.callRel32, desc, Table.callDesc, LegacyPrefix.bytes, OpMap.bytes,
    Encode.rexR, Encode.byteForce, ImmKind.bytes,
    Bool.false_or, List.nil_append, List.cons_append,
    UInt32.toNat_toUInt64]
  exact congrArg (0xE8 :: ·) hle

private theorem drop_callRel32_eq {linkedText : ByteArray} {callOff : Nat} {disp : Int}
    (hb : linkedText[callOff]? = some 0xE8)
    (hsl : ELFRead.slice linkedText (callOff + 1) 4 = some (Encode.signed32Bytes disp)) :
    callOff + 5 ≤ linkedText.size ∧
    ∃ rest, linkedText.data.toList.drop callOff =
      Encode.encodeList Op.callRel32 [.imm (signExtend32 (Int32.ofInt disp).toUInt32)] ++ rest := by
  have hsl' : ELFRead.slice linkedText (callOff + 1) (Encode.signed32Bytes disp).size =
      some (Encode.signed32Bytes disp) := hsl
  have ⟨hle, rest, hdrop1⟩ := drop_eq_of_elfRead_slice hsl'
  have hsz4 : (Encode.signed32Bytes disp).size = 4 := rfl
  have hlt : callOff < linkedText.data.toList.length := by
    rw [Array.length_toList]; change callOff < linkedText.size; omega
  have hget : linkedText.data.toList[callOff]'hlt = 0xE8 := by
    have hb' : linkedText.data[callOff]? = some 0xE8 := hb
    rw [Array.getElem?_eq_getElem (by rw [← Array.length_toList]; exact hlt)] at hb'
    exact Option.some.inj hb'
  refine ⟨by omega, rest, ?_⟩
  rw [List.drop_eq_getElem_cons hlt, hget, hdrop1, encodeList_callRel32]
  rfl

/-- **Patched `call rel32` transfer over any linked `.text`**: whenever `callOff` holds
`0xE8` followed by `Encode.signed32Bytes (pc32 targetOff (-4) (callOff + 1))` (with
`fitsSigned32 = true`), `ByteEval.step` at `textBase + callOff` pushes `stCall.rip + 5`
at `rsp - 8`, decrements `rsp`, and transfers RIP directly to `textBase + targetOff`. -/
theorem byteStep_call_rel32_of_slice {linkedText : ByteArray} {callOff targetOff : Nat}
    {textBase : Word} {stCall : ByteEval.State} {memAfter : Memory}
    (hb : linkedText[callOff]? = some 0xE8)
    (hsl : ELFRead.slice linkedText (callOff + 1) 4 =
      some (Encode.signed32Bytes (pc32 (Int.ofNat targetOff) (-4) (callOff + 1))))
    (hfits : Encode.fitsSigned32 (pc32 (Int.ofNat targetOff) (-4) (callOff + 1)) = true)
    (hcallBound : callOff + 5 < 2 ^ 64)
    (hrip : stCall.rip = textBase + UInt64.ofNat callOff)
    (hpush : stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memAfter) :
    ByteEval.step linkedText textBase stCall =
      .ok { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memAfter }
            rip := textBase + UInt64.ofNat targetOff
            flags := stCall.flags } := by
  obtain ⟨_, rest, hdrop⟩ := drop_callRel32_eq hb hsl
  let dispInt : Int := pc32 (Int.ofNat targetOff) (-4) (callOff + 1)
  let imm : Imm32 := (Int32.ofInt dispInt).toUInt32
  have hlen5 : (Encode.encodeList Op.callRel32 [.imm (signExtend32 imm)]).length = 5 := by
    rw [encodeList_callRel32]; rfl
  have hdecCall : Decode.decodeAt
      ⟨(Encode.encodeList Op.callRel32 [.imm (signExtend32 imm)]).toArray⟩ 0 =
      some ⟨.op Op.callRel32 [.imm (signExtend32 imm)], 5⟩ := by
    have h := IxMP.decodeAt_scalar_prefix [] [] op_callRel32_mem_rows (op_callRel32_argsOk imm)
    simpa [hlen5] using h
  have hdrop' : linkedText.data.toList.drop callOff =
      (⟨(Encode.encodeList Op.callRel32 [.imm (signExtend32 imm)]).toArray⟩ : ByteArray).data.toList ++ rest :=
    hdrop
  have hdecLinked : Decode.decodeAt linkedText callOff =
      some ⟨.op Op.callRel32 [.imm (signExtend32 imm)], 5⟩ := by
    simpa using Decode.decodeAt_window hdrop' hdecCall
  have hoff : (stCall.rip - textBase).toNat = callOff := by
    rw [hrip]; exact IxMP.offset_of_rip_eq (by omega)
  have hdispEq : pc32 (Int.ofNat targetOff) (-4) (callOff + 1) =
      Int.ofNat targetOff - ((callOff + 5 : Nat) : Int) := by
    unfold pc32; omega
  have hfits' : Encode.fitsSigned32 (Int.ofNat targetOff - ((callOff + 5 : Nat) : Int)) = true :=
    hdispEq ▸ hfits
  have himmEq : imm = Stream.externalDisplacement (callOff + 5) (Int.ofNat targetOff) :=
    congrArg (fun x : Int => (Int32.ofInt x).toUInt32) hdispEq
  have hripNext : stCall.rip + UInt64.ofNat 5 = textBase + UInt64.ofNat (callOff + 5) := by
    rw [hrip, UInt64.ofNat_add, UInt64.add_assoc]
  have htarget : stCall.rip + UInt64.ofNat 5 + signExtend32 imm = textBase + UInt64.ofNat targetOff := by
    rw [hripNext, himmEq]
    have hres := ELFLink.external_resolves textBase (callOff + 5) (Int.ofNat targetOff) hfits'
    have haddr : ELFLink.address textBase (Int.ofNat targetOff) = textBase + UInt64.ofNat targetOff := by
      unfold ELFLink.address; congr 1
    exact hres.trans haddr
  have hpush' : stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + UInt64.ofNat 5) =
      .ok memAfter := hpush
  unfold ByteEval.step
  dsimp only
  rw [hoff, hdecLinked]
  unfold ByteEval.execute
  simp only [Op.callRel32, hpush', Except.mapError, bind, Except.bind, pure, Except.pure, htarget]

/-- **Generic Compositional FFI Call Soundness (`safeSteps_extern_call_sound`)**:
Given ANY caller `Stream.SafeSteps` prefix reaching a `call rel32` site at `callOff` inside
`linkedText` (whose 4-byte `R_X86_64_PC32` relocation targets `targetOff`), and ANY external
machine-code blob `codeBytes` placed verbatim at `targetOff` satisfying the generic
`SafeStepsExternContract spec codeBytes abi`:
1. The caller prefix executes safely to `stCall`, the `call rel32` pushes `stCall.rip + 5`
   and transfers control to `textBase + targetOff`, and the verified external blob executes
   and returns cleanly to `stCall.rip + 5`;
2. `stAfter.core.readReg .rsp = stCall.core.readReg .rsp` (`rsp` exact restoration);
3. `CalleeSavedOk stCall.core stAfter.core` (`{rbx, rbp, r12..r15}` preserved);
4. Memory permissions are preserved and every byte outside
   `spec.writeFootprint stCalleeEntry ∪ [rspCall - 8, rspCall)` is byte-for-byte preserved;
5. Every active caller `ReturnFrame` disjoint from `writeFootprint ∪ [rspCall - 8, rspCall)`
   stays `FramesMapped` after return;
6. `spec.post stCalleeEntry stAfter` holds directly at return;
7. Equivalent `X86.Spec.specRun` termination holds via `Spec.Bisim`! -/
theorem safeSteps_extern_call_sound
    -- Caller Stream.SafeSteps prefix
    {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (validCaller : Valid checked.program output externals)
    (runtime : Runtime) (textBase : Word)
    {callerSteps : Nat} {holes0 holesCall : Holes} {m0 mCall : Machine} {st0 : ByteEval.State}
    (hprefix : SafeSteps runtime checked callerSteps holes0 m0 holesCall mCall)
    (hrel0 : Related checked.program textBase holes0 m0 st0)
    (hrunCall : mCall.status = .running)
    -- Linked `.text` embedding both caller prefix and verified external blob
    {linkedText codeBytes : ByteArray} {callerOff callOff targetOff : Nat}
    (hcallerSlice : ELFRead.slice linkedText callerOff output.text.size = some output.text)
    (hcallerZero : callerOff = 0)
    (hcallerBound : output.text.size < 2 ^ 64)
    (hblobSlice : ELFRead.slice linkedText targetOff codeBytes.size = some codeBytes)
    (hblobBound : targetOff + codeBytes.size < 2 ^ 64)
    -- Patched `call rel32` instruction at `callOff` targeting `targetOff`
    (hcallOpcode : linkedText[callOff]? = some 0xE8)
    (hcallDisp : ELFRead.slice linkedText (callOff + 1) 4 =
      some (Encode.signed32Bytes (pc32 (Int.ofNat targetOff) (-4) (callOff + 1))))
    (hcallFits : Encode.fitsSigned32 (pc32 (Int.ofNat targetOff) (-4) (callOff + 1)) = true)
    (hcallBound : callOff + 5 < 2 ^ 64)
    -- Generic external contract (ZERO hardcoded kernel enum!)
    {spec : ExternSpec} {abi : ExternAbi}
    (hcontract : SafeStepsExternContract spec codeBytes abi)
    -- Call-site alignment / return-slot / precondition / permission mask obligations
    -- Note (`P1-1`): `spec.pre` and `FootprintPermOk` are evaluated on the virtual state
    -- `stMasked` where the caller-owned return-address slot `[rspCall - 8, rspCall)` is masked
    -- unwritable, then lifted back to unmasked `stCalleeEntry` via `byteRun_writable_mono`!
    (hcallAt : ∀ stCall, Related checked.program textBase holesCall mCall stCall →
      stCall.rip = textBase + UInt64.ofNat callOff ∧
      Memory.rangeAllowed stCall.core.memory.writable (stCall.core.readReg .rsp - 8) 8 = true ∧
      Memory.rangeAllowed stCall.core.memory.readable (stCall.core.readReg .rsp - 8) 8 = true ∧
      FramesDisjoint mCall.returns (stCall.core.readReg .rsp - 8) 8 ∧
      (∀ memPush,
        stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memPush →
        let stCalleeEntry : ByteEval.State :=
          { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memPush }
            rip := textBase + UInt64.ofNat targetOff
            flags := stCall.flags }
        let stMasked : ByteEval.State :=
          maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)
        spec.pre (textBase + UInt64.ofNat targetOff) (stCall.rip + 5) stMasked ∧
        FootprintPermOk spec stMasked ∧
        (∀ sF₁ sF₂, StateWritableSub sF₁ sF₂ → spec.post stMasked sF₁ → spec.post stCalleeEntry sF₂) ∧
        (∀ fr ∈ mCall.returns, ∀ i < 8, ¬ spec.writeFootprint stMasked (fr.returnSlot + UInt64.ofNat i)))) :
    ∃ (callerFuel calleeFuel : Nat) (stCall stCalleeEntry stAfter : ByteEval.State),
      Related checked.program textBase holesCall mCall stCall ∧
      ByteEval.run linkedText textBase callerFuel st0 = .ok stCall ∧
      ByteEval.step linkedText textBase stCall = .ok stCalleeEntry ∧
      ByteEval.run linkedText textBase (callerFuel + 1 + calleeFuel) st0 = .ok stAfter ∧
      Spec.specRun linkedText textBase (callerFuel + 1 + calleeFuel) (Spec.SpecState.ofByte st0) =
        .ok (Spec.SpecState.ofByte stAfter) ∧
      stAfter.rip = stCall.rip + 5 ∧
      stAfter.core.readReg .rsp = stCall.core.readReg .rsp ∧
      CalleeSavedOk stCall.core stAfter.core ∧
      stAfter.core.memory.readable = stCall.core.memory.readable ∧
      stAfter.core.memory.writable = stCall.core.memory.writable ∧
      (∀ a, ¬ spec.writeFootprint (maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)) a →
        (∀ i < 8, a ≠ (stCall.core.readReg .rsp - 8) + UInt64.ofNat i) →
        stAfter.core.memory.bytes a = stCall.core.memory.bytes a) ∧
      (∀ i < 8, stAfter.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) =
        stCalleeEntry.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i)) ∧
      FramesMapped checked.program textBase stAfter.core.memory mCall.returns ∧
      spec.post stCalleeEntry stAfter := by
  obtain ⟨callerFuel, stCall, hrunCaller0, hrelCall⟩ :=
    safeSteps_to_byteRun validCaller runtime textBase hprefix hrel0 hrunCall
  -- Lift caller prefix from `output.text` into `linkedText` at offset 0
  subst hcallerZero
  obtain ⟨_, restCaller, hdropCaller⟩ := drop_eq_of_elfRead_slice hcallerSlice
  have hrunCaller : ByteEval.run linkedText textBase callerFuel st0 = .ok stCall := by
    have h0 := byteRun_of_text_slice (targetOff := 0) hdropCaller (by simpa using hcallerBound)
      (textBase := textBase) (by simpa using hrunCaller0)
    exact h0
  obtain ⟨hripCall, hwPush, hrPush, hfrDisj, hcalleeObl⟩ := hcallAt stCall hrelCall
  -- Execute the patched `call rel32` instruction
  let memPush := stCall.core.memory.write64 (stCall.core.readReg .rsp - 8) (stCall.rip + 5)
  have hpushOk : stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memPush := by
    simp [Memory.write64?, Memory.write?, Width.bytes, hwPush, memPush, Memory.write64, Memory.write]
  let stCalleeEntry : ByteEval.State :=
    { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memPush }
      rip := textBase + UInt64.ofNat targetOff
      flags := stCall.flags }
  let stMasked : ByteEval.State :=
    maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)
  have hstepCall : ByteEval.step linkedText textBase stCall = .ok stCalleeEntry :=
    byteStep_call_rel32_of_slice hcallOpcode hcallDisp hcallFits hcallBound hripCall hpushOk
  obtain ⟨hpre, hperm, hpostMono, hfrDisjWf⟩ := hcalleeObl memPush hpushOk
  -- Verify return slot readback on masked callee entry (identical bytes and `readable`)
  have hretSlot : stMasked.core.memory.read64? (stMasked.core.readReg .rsp) = .ok (stCall.rip + 5) := by
    have hrspEntry : stMasked.core.readReg .rsp = stCall.core.readReg .rsp - 8 := by
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
    rw [hrspEntry]
    change (maskReturnSlotMem memPush (stCall.core.readReg .rsp - 8)).read64? (stCall.core.readReg .rsp - 8) = _
    rw [memory_read64?_eq_of_writableSub (maskReturnSlotMem_writableSub memPush _)]
    have hreadPerm : memPush.readable = stCall.core.memory.readable :=
      Memory.write64_readable _ _ _
    simp only [Memory.read64?, Memory.read?, Width.bytes, hreadPerm, hrPush, ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 _ _ _
  -- Invoke generic `SafeStepsExternContract.frame_preserved` on masked `stMasked`
  obtain ⟨calleeFuel, stAfterMasked, hrunBlobMasked, _, hripAfterM, hrspAfterM, hcsEntryM,
    _, _, hbytesOutM, hpostM⟩ :=
    hcontract.frame_preserved rfl hretSlot hpre hperm
  -- Lift masked execution to unmasked `stCalleeEntry` via `byteRun_writable_mono`
  obtain ⟨stAfter, hrunBlob, hsubAfter⟩ :=
    byteRun_writable_mono (maskReturnSlotState_writableSub stCalleeEntry (stCall.core.readReg .rsp - 8))
      hrunBlobMasked
  -- Lift external blob execution from `codeBytes` at `textBase + targetOff` into `linkedText`
  obtain ⟨_, restBlob, hdropBlob⟩ := drop_eq_of_elfRead_slice hblobSlice
  have hrunBlobLinked : ByteEval.run linkedText textBase calleeFuel stCalleeEntry = .ok stAfter :=
    byteRun_of_text_slice hdropBlob hblobBound hrunBlob
  -- Compose caller prefix + call rel32 + callee blob
  have hrunTotal : ByteEval.run linkedText textBase (callerFuel + 1 + calleeFuel) st0 = .ok stAfter := by
    rw [IxMP.byteRun_add, IxMP.byteRun_add, hrunCaller]
    simp only [bind, Except.bind, ByteEval.run, hstepCall, hrunBlobLinked]
  -- Extract rip, rsp, callee-saved regs, permissions, and bytes from `hsubAfter` + `byteRun_preserves_unwritable`
  have hripAfter : stAfter.rip = stCall.rip + 5 := hsubAfter.2.1.symm.trans hripAfterM
  have hrspRestored : stAfter.core.readReg .rsp = stCall.core.readReg .rsp := by
    have hrspM : stAfter.core.readReg .rsp = stAfterMasked.core.readReg .rsp :=
      (core_readReg_eq hsubAfter.1 .rsp).symm
    have hrspEntry : stMasked.core.readReg .rsp = stCall.core.readReg .rsp - 8 := by
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
    rw [hrspM, hrspAfterM, hrspEntry]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    grind
  have hcsCallEntry : CalleeSavedOk stCall.core stMasked.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
  have hcsAfterEq : CalleeSavedOk stAfterMasked.core stAfter.core :=
    ⟨(core_readReg_eq hsubAfter.1 .rbx).symm, (core_readReg_eq hsubAfter.1 .rbp).symm,
     (core_readReg_eq hsubAfter.1 .r12).symm, (core_readReg_eq hsubAfter.1 .r13).symm,
     (core_readReg_eq hsubAfter.1 .r14).symm, (core_readReg_eq hsubAfter.1 .r15).symm⟩
  have hcsTotal : CalleeSavedOk stCall.core stAfter.core :=
    (hcsCallEntry.trans hcsEntryM).trans hcsAfterEq
  -- Permissions preserved from `stCall` via `byteRun_preserves_unwritable` on unmasked `hrunBlob`
  have hblobPres := byteRun_preserves_unwritable hrunBlob
  have hpushPres := memory_write64?_preserves_unwritable hpushOk
  have hreadTotal : stAfter.core.memory.readable = stCall.core.memory.readable :=
    hblobPres.1.trans hpushPres.1
  have hwriteTotal : stAfter.core.memory.writable = stCall.core.memory.writable :=
    hblobPres.2.1.trans hpushPres.2.1
  -- Byte-for-byte frame preservation outside `writeFootprint stMasked ∪ [rspCall - 8, rspCall)`
  have hbytesAfterEq : stAfter.core.memory.bytes = stAfterMasked.core.memory.bytes :=
    hsubAfter.1.2.2.1.symm
  have hbytesOut : ∀ a, ¬ spec.writeFootprint stMasked a →
      stAfter.core.memory.bytes a = stCalleeEntry.core.memory.bytes a := by
    intro a hnotWf
    rw [hbytesAfterEq, hbytesOutM a hnotWf]
    rfl
  have hbytesTotal : ∀ a, ¬ spec.writeFootprint stMasked a →
      (∀ i < 8, a ≠ (stCall.core.readReg .rsp - 8) + UInt64.ofNat i) →
      stAfter.core.memory.bytes a = stCall.core.memory.bytes a := by
    intro a hnotWf hnotSlot
    rw [hbytesOut a hnotWf]
    exact Memory.write64_bytes_outside _ _ _ a hnotSlot
  -- Callee cannot overwrite its own caller-owned return slot `[rspCall - 8, rspCall)`!
  have hretSlotUntouched : ∀ i < 8,
      stAfter.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) =
        stCalleeEntry.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) := by
    intro i hi
    have hmaskedPres := byteRun_preserves_unwritable hrunBlobMasked
    have hnw : stMasked.core.memory.writable ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) = false := by
      have hin : inReturnSlotBool (stCall.core.readReg .rsp - 8)
          ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) = true :=
        (inReturnSlotBool_eq_true_iff _ _).mpr ⟨i, hi, rfl⟩
      simp [stMasked, maskReturnSlotState, maskReturnSlotMem, hin]
    rw [hbytesAfterEq, hmaskedPres.2.2 _ hnw]
    rfl
  -- Caller active `FramesMapped` preserved
  have hframesPush : FramesMapped checked.program textBase stCalleeEntry.core.memory mCall.returns :=
    hrelCall.core.frames.write (stCall.core.readReg .rsp - 8) (stCall.rip + 5) 8 hfrDisj
  have hframesAfter : FramesMapped checked.program textBase stAfter.core.memory mCall.returns :=
    framesMapped_preserved_of_footprint hframesPush hbytesOut hfrDisjWf
  have hpostAfter : spec.post stCalleeEntry stAfter := hpostMono stAfterMasked stAfter hsubAfter hpostM
  exact ⟨callerFuel, calleeFuel, stCall, stCalleeEntry, stAfter, hrelCall,
    hrunCaller, hstepCall, hrunTotal, IxMP.specRun_of_byteRun hrunTotal,
    hripAfter, hrspRestored, hcsTotal, hreadTotal, hwriteTotal, hbytesTotal, hretSlotUntouched,
    hframesAfter, hpostAfter⟩

/-- **Generic Linked Static W^X ELF64 External FFI Soundness (`linked_extern_elf_sound`)**:
For ANY `input : Exe.LinkedInput` certified by `Exe.writeLinkedChecked input = .ok cert`
(linking ANY caller object with ANY external blob `codeBytes` satisfying
`SafeStepsExternContract spec codeBytes abi` placed verbatim at symbol `sym ↦ targetOff` in
`cert.unit.mergedText`), and ANY caller `R_X86_64_PC32` `call rel32` relocation
`r ∈ cert.unit.relocations` targeting `sym`:
1. The emitted ELF64 `cert.bytes` parses via independent `Exe.Read.parse` as a strict static
   W^X `ET_EXEC` ELF64 (`StaticWX`, zero `PT_INTERP`, zero `PT_DYNAMIC`, non-executable
   `PT_GNU_STACK`, strictly read-only `.rodata`, verbatim `B2M16` provenance note and
   `cert.unit.mergedText` at `textOffset`);
2. Every relocation `r` resolves to `sym ↦ targetOff` with exact `signed32Bytes` displacement
   in both `cert.unit.mergedText` and `cert.bytes`;
3. Executing the `call rel32` at `r.offset - 1` followed by the verified external blob in
   `cert.unit.mergedText` (and equivalently in the independent architectural spec
   `X86.Spec.specRun`) transfers control cleanly to `targetOff`, returns to `stCall.rip + 5`,
   restores `rsp`, preserves all callee-saved registers `{rbx, rbp, r12..r15}`, preserves
   permissions, leaves the return slot `[rspCall - 8, rspCall)` untouched by the callee,
   preserves all caller memory outside `writeFootprint ∪ [rspCall - 8, rspCall)`, and
   establishes `spec.post`! -/
theorem linked_extern_elf_sound
    {input : Exe.LinkedInput} {cert : Exe.CertifiedLinked input}
    (hcert : Exe.writeLinkedChecked input = .ok cert)
    {sym : String} {targetOff : Nat} {codeBytes : ByteArray}
    {spec : ExternSpec} {abi : ExternAbi}
    (hsym : cert.unit.symbols.lookup sym = some targetOff)
    (hblobSlice : ELFRead.slice cert.unit.mergedText targetOff codeBytes.size = some codeBytes)
    (hblobBound : targetOff + codeBytes.size < 2 ^ 64)
    (hcontract : SafeStepsExternContract spec codeBytes abi)
    {r : ELFRead.Relocation} (hrMem : r ∈ cert.unit.relocations)
    (hrSym : sym.toUTF8 = r.symbolName) (hrAdd : r.addend = -4) (hrPos : 0 < r.offset)
    (hcallOpcode : cert.unit.mergedText[r.offset - 1]? = some 0xE8)
    (hcallBound : r.offset + 4 < 2 ^ 64) :
    -- (1) Certified static W^X zero-PT_INTERP / zero-PT_DYNAMIC ELF64 executable
    (∃ view, Exe.Read.parse cert.bytes = some view ∧
      StaticWX view (Exe.fileBase + cert.plan.placement.shellOffset)) ∧
    ELFRead.slice cert.bytes cert.plan.placement.noteOffset cert.plan.placement.noteSize =
      some cert.unit.note ∧
    ELFRead.slice cert.bytes cert.plan.placement.textOffset cert.plan.placement.textSize =
      some cert.unit.mergedText ∧
    -- (2) Exact relocation readback in `cert.bytes` and `cert.unit.mergedText`
    ELFRead.slice cert.bytes (cert.plan.placement.textOffset + r.offset) 4 =
      some (Encode.signed32Bytes (pc32 (Int.ofNat targetOff) (-4) r.offset)) ∧
    -- (3) Safe call-and-return execution of the verified external blob inside `cert.unit.mergedText`
    (∀ (textBase : Word) (stCall : ByteEval.State),
      stCall.rip = textBase + UInt64.ofNat (r.offset - 1) →
      Memory.rangeAllowed stCall.core.memory.writable (stCall.core.readReg .rsp - 8) 8 = true →
      Memory.rangeAllowed stCall.core.memory.readable (stCall.core.readReg .rsp - 8) 8 = true →
      (∀ memPush,
        stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memPush →
        let stCalleeEntry : ByteEval.State :=
          { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memPush }
            rip := textBase + UInt64.ofNat targetOff
            flags := stCall.flags }
        let stMasked : ByteEval.State :=
          maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)
        spec.pre (textBase + UInt64.ofNat targetOff) (stCall.rip + 5) stMasked ∧
        FootprintPermOk spec stMasked ∧
        (∀ sF₁ sF₂, StateWritableSub sF₁ sF₂ → spec.post stMasked sF₁ → spec.post stCalleeEntry sF₂)) →
      ∃ (calleeFuel : Nat) (stCalleeEntry stAfter : ByteEval.State),
        ByteEval.step cert.unit.mergedText textBase stCall = .ok stCalleeEntry ∧
        ByteEval.run cert.unit.mergedText textBase (1 + calleeFuel) stCall = .ok stAfter ∧
        Spec.specRun cert.unit.mergedText textBase (1 + calleeFuel) (Spec.SpecState.ofByte stCall) =
          .ok (Spec.SpecState.ofByte stAfter) ∧
        stAfter.rip = stCall.rip + 5 ∧
        stAfter.core.readReg .rsp = stCall.core.readReg .rsp ∧
        CalleeSavedOk stCall.core stAfter.core ∧
        stAfter.core.memory.readable = stCall.core.memory.readable ∧
        stAfter.core.memory.writable = stCall.core.memory.writable ∧
        (∀ a, ¬ spec.writeFootprint (maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)) a →
          (∀ i < 8, a ≠ (stCall.core.readReg .rsp - 8) + UInt64.ofNat i) →
          stAfter.core.memory.bytes a = stCall.core.memory.bytes a) ∧
        (∀ i < 8, stAfter.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) =
          stCalleeEntry.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i)) ∧
        spec.post stCalleeEntry stAfter) := by
  obtain ⟨hStaticWX, hNote, hText, _, hRelocsExe, _, _⟩ := writeLinkedChecked_valid_wx hcert
  -- Extract exact relocation properties from `cert.unit.applied` + `hRelocsExe`
  obtain ⟨name', target', hutf', _, hlu', hfits', hsliceExe⟩ := hRelocsExe r hrMem
  have hnameEq : name' = sym := String.toByteArray_inj.mp (hutf'.trans hrSym.symm)
  rw [hnameEq, hsym] at hlu'
  cases Option.some.inj hlu'
  rw [hrAdd] at hfits' hsliceExe
  -- Also extract the 4-byte slice directly inside `cert.unit.mergedText` from `elfLink_reloc_sound`
  obtain ⟨name2, target2, hutf2, hres2, _, hfits2, hsliceText, _⟩ :=
    elfLink_reloc_sound cert.unit.relocsDisjoint cert.unit.applied r hrMem
  have hnameEq2 : name2 = sym := String.toByteArray_inj.mp (hutf2.trans hrSym.symm)
  rw [hnameEq2] at hres2
  unfold lookupSymbol at hres2
  rw [hsym] at hres2
  simp only [Option.map_some, Option.some.injEq] at hres2
  subst hres2
  rw [hrAdd] at hsliceText
  refine ⟨hStaticWX, hNote, hText, hsliceExe, ?_⟩
  intro textBase stCall hripCall hwPush hrPush hcalleeObl
  let memPush := stCall.core.memory.write64 (stCall.core.readReg .rsp - 8) (stCall.rip + 5)
  have hpushOk : stCall.core.memory.write64? (stCall.core.readReg .rsp - 8) (stCall.rip + 5) = .ok memPush := by
    simp [Memory.write64?, Memory.write?, Width.bytes, hwPush, memPush, Memory.write64, Memory.write]
  let stCalleeEntry : ByteEval.State :=
    { core := { stCall.core.setReg .rsp (stCall.core.readReg .rsp - 8) with memory := memPush }
      rip := textBase + UInt64.ofNat targetOff
      flags := stCall.flags }
  let stMasked : ByteEval.State :=
    maskReturnSlotState stCalleeEntry (stCall.core.readReg .rsp - 8)
  have hro : (r.offset - 1) + 1 = r.offset := by omega
  have hstepCall : ByteEval.step cert.unit.mergedText textBase stCall = .ok stCalleeEntry :=
    byteStep_call_rel32_of_slice hcallOpcode (by rwa [hro]) (by rwa [hro]) (by omega) hripCall hpushOk
  obtain ⟨hpre, hperm, hpostMono⟩ := hcalleeObl memPush hpushOk
  have hretSlot : stMasked.core.memory.read64? (stMasked.core.readReg .rsp) = .ok (stCall.rip + 5) := by
    have hrspEntry : stMasked.core.readReg .rsp = stCall.core.readReg .rsp - 8 := by
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
    rw [hrspEntry]
    change (maskReturnSlotMem memPush (stCall.core.readReg .rsp - 8)).read64? (stCall.core.readReg .rsp - 8) = _
    rw [memory_read64?_eq_of_writableSub (maskReturnSlotMem_writableSub memPush _)]
    have hreadPerm : memPush.readable = stCall.core.memory.readable :=
      Memory.write64_readable _ _ _
    simp only [Memory.read64?, Memory.read?, Width.bytes, hreadPerm, hrPush, ↓reduceIte, Except.ok.injEq]
    exact Memory.read64_write64 _ _ _
  obtain ⟨calleeFuel, stAfterMasked, hrunBlobMasked, _, hripAfterM, hrspAfterM, hcsEntryM,
    _, _, hbytesOutM, hpostM⟩ :=
    hcontract.frame_preserved rfl hretSlot hpre hperm
  obtain ⟨stAfter, hrunBlob, hsubAfter⟩ :=
    byteRun_writable_mono (maskReturnSlotState_writableSub stCalleeEntry (stCall.core.readReg .rsp - 8))
      hrunBlobMasked
  obtain ⟨_, restBlob, hdropBlob⟩ := drop_eq_of_elfRead_slice hblobSlice
  have hrunBlobLinked : ByteEval.run cert.unit.mergedText textBase calleeFuel stCalleeEntry = .ok stAfter :=
    byteRun_of_text_slice hdropBlob hblobBound hrunBlob
  have hrunTotal : ByteEval.run cert.unit.mergedText textBase (1 + calleeFuel) stCall = .ok stAfter := by
    rw [IxMP.byteRun_add]
    simp only [ByteEval.run, hstepCall, bind, Except.bind, hrunBlobLinked]
  have hripAfter : stAfter.rip = stCall.rip + 5 := hsubAfter.2.1.symm.trans hripAfterM
  have hrspRestored : stAfter.core.readReg .rsp = stCall.core.readReg .rsp := by
    have hrspM : stAfter.core.readReg .rsp = stAfterMasked.core.readReg .rsp :=
      (core_readReg_eq hsubAfter.1 .rsp).symm
    have hrspEntry : stMasked.core.readReg .rsp = stCall.core.readReg .rsp - 8 := by
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
    rw [hrspM, hrspAfterM, hrspEntry]
    apply UInt64.toBitVec_inj.mp
    simp only [UInt64.toBitVec_add, UInt64.toBitVec_sub]
    grind
  have hcsCallEntry : CalleeSavedOk stCall.core stMasked.core := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [stMasked, maskReturnSlotState, stCalleeEntry, Core.readReg, Core.setReg]
  have hcsAfterEq : CalleeSavedOk stAfterMasked.core stAfter.core :=
    ⟨(core_readReg_eq hsubAfter.1 .rbx).symm, (core_readReg_eq hsubAfter.1 .rbp).symm,
     (core_readReg_eq hsubAfter.1 .r12).symm, (core_readReg_eq hsubAfter.1 .r13).symm,
     (core_readReg_eq hsubAfter.1 .r14).symm, (core_readReg_eq hsubAfter.1 .r15).symm⟩
  have hblobPres := byteRun_preserves_unwritable hrunBlob
  have hpushPres := memory_write64?_preserves_unwritable hpushOk
  have hbytesAfterEq : stAfter.core.memory.bytes = stAfterMasked.core.memory.bytes :=
    hsubAfter.1.2.2.1.symm
  have hretSlotUntouched : ∀ i < 8,
      stAfter.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) =
        stCalleeEntry.core.memory.bytes ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) := by
    intro i hi
    have hmaskedPres := byteRun_preserves_unwritable hrunBlobMasked
    have hnw : stMasked.core.memory.writable ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) = false := by
      have hin : inReturnSlotBool (stCall.core.readReg .rsp - 8)
          ((stCall.core.readReg .rsp - 8) + UInt64.ofNat i) = true :=
        (inReturnSlotBool_eq_true_iff _ _).mpr ⟨i, hi, rfl⟩
      simp [stMasked, maskReturnSlotState, maskReturnSlotMem, hin]
    rw [hbytesAfterEq, hmaskedPres.2.2 _ hnw]
    rfl
  refine ⟨calleeFuel, stCalleeEntry, stAfter, hstepCall, hrunTotal,
    IxMP.specRun_of_byteRun hrunTotal, hripAfter, hrspRestored,
    (hcsCallEntry.trans hcsEntryM).trans hcsAfterEq,
    hblobPres.1.trans hpushPres.1, hblobPres.2.1.trans hpushPres.2.1, ?_, hretSlotUntouched,
    hpostMono stAfterMasked stAfter hsubAfter hpostM⟩
  intro a hnotWf hnotSlot
  rw [hbytesAfterEq, hbytesOutM a hnotWf]
  exact Memory.write64_bytes_outside _ _ _ a hnotSlot

end IxCC.Argument.AccFfi
