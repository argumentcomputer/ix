import IxCC.Ring0
import IxCC.CompileClaim.Proof
import IxCC.X86.Proof.DriverSession
import IxCC.Rt.Proof.Mem

/-!
# `IxCC.Ring0.Proof`: Ring-0 Admission Soundness, Confinement & Frame Invariance

Proves:
1. **Decoded Stream & Instruction-Boundary Properties (`stream_check_cfi`)**:
   Every block instruction and terminator in an accepted `X86.Stream.check`
   output decodes at its canonical block/instruction offset (`instructionMatches`,
   `terminatorMatches`) with all direct `OpEn.D32` targets resolved to valid
   `blockOffset` boundaries, and any `ByteEval.step` executes at an instruction
   pointer `state.rip` inside `D.inText`.
2. **Conditional `ByteEval` / `ObjectEval` / `DriverSession` Frame Theorems**:
   Any step or call trace (`stream_run_framePreserved`, `byteEval_run_framePreserved`,
   `initCall_preserves_unmapped`, `rootCall_preserves_unmapped`,
   `session_runCalls_preserves_unmapped`, `text_preserved_of_canonicalOk`,
   `external_realizes_preserved`, `kernelTablesPreserved_of_session_runCalls`,
   `multi_sip_frame`, `pairwiseDisjointSips_frame`) that
   completes within the model's `D.mapped` permission map preserves every byte
   outside `D.mapped` bit-for-bit.
   - Note: These frame theorems are conditional
     preservation lemmas over runs that succeed (`.ok`) in `X86.Memory` (where
     stores outside `D.mapped` fail `Memory.write?`); they hold for any object.
     Absence of model faults for admitted SIPs, on source-safe inputs
     (`¬ GoesWrong i`) and for one call from `cx_init`, is established by
     `verifyRing0Sip_sound` and `admittedRing0Sip_call_not_goesWrong`;
     `admittedRing0Sip_call_frame` combines the two for that call.
3. **Non-Vacuous Certified-Compilation Admission (`AdmittedRing0Sip` & `verifyRing0Sip_sound`)**:
   `AdmittedRing0Sip sip P` explicitly binds the parsed certificate `cert` and
   the rechecked artifact `a` (`Recheck.run` / `Recheck.runWithContracts` /
   `Recheck.RcReplay.runUnified`), `Recheck.front`, `CompileClaim.rootParamsAllNat`,
   `root.ty = some (sig, ty)`, `sip.driver.CanonicalOk a.backend.encoded.text.size`,
   `Sem.Refines`, and `Ring0Safety`.
4. **Admitted-SIP Absence of Faults**:
   `admittedRing0Sip_call_not_goesWrong` proves that for any `sip` passing
   `sip.verifyProgram P = true`, the objects `Ring0Sip.artifact?` determines from
   the certificate satisfy: on any source-safe input `i` (`¬ GoesWrong i`),
   `Lang.run linked i k` never faults (`¬ (Lang.run linked i k).GoesWrong`) at any
   clock `k`, with no `.ok` premise. The peer and kernel frame clauses still concern
   runs that return `.ok`, and nothing here covers state carried between calls.
-/

set_option autoImplicit false

namespace IxCC.Ring0

open IxCC.Sem (Result Obs Lang)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.X86 (Word GPR Width Memory Core Registers Op Mnemonic Arg Slot Implicit)

/-! ## 1. Stream Validation & Instruction-Pointer Bounds -/

/-- When `D.base.toNat + text.size ≤ 2 ^ 64`, any byte step
`X86.ByteEval.step text D.base state = .ok next` executes at an instruction
pointer `state.rip` inside `D.inText text.size`. -/
theorem step_rip_inText (D : X86.Driver) {text : ByteArray} {state next : X86.ByteEval.State}
    (hbase : D.base.toNat + text.size ≤ 2 ^ 64)
    (hstep : X86.ByteEval.step text D.base state = .ok next) :
    D.inText text.size state.rip = true := by
  have hlt : (state.rip - D.base).toNat < text.size :=
    X86.ObjectEval.step_inText hstep
  have hadd : D.base + (state.rip - D.base) = state.rip := by
    rw [UInt64.add_comm, UInt64.sub_add_cancel]
  have hnat : state.rip.toNat = D.base.toNat + (state.rip - D.base).toNat := by
    calc state.rip.toNat
      _ = (D.base + UInt64.ofNat (state.rip - D.base).toNat).toNat := by
        rw [UInt64.ofNat_toNat, hadd]
      _ = D.base.toNat + (state.rip - D.base).toNat :=
        Rt.Proof.addr_toNat (by omega)
  simp only [X86.Driver.inText, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `X86.Stream.check` guarantees `X86.Stream.Valid`:
1. Every instruction in every block decodes at its canonical offset
   `blockOffset program blockIndex + instructionOffset block index` (`instructionMatches`),
2. Every block terminator decodes at the end of its block (`terminatorMatches`)
   with every direct control transfer (`OpEn.D32` `jmp`/`jcc`/`call`) targeting
   a valid block offset in `program.blocks` and every fall-through landing on
   the adjacent block boundary (`stream_targets_valid_block`, `stream_falls_valid_block`),
3. Any `ByteEval.step` executes at `state.rip` inside `D.inText output.text.size`.
Note: `ret` is an indirect control transfer that pops its return address
from `[rsp]`; return-slot integrity is guaranteed by the backend frame simulation
(`Recheck.sound` / `RcReplay.soundUnified`). -/
theorem stream_check_cfi (D : X86.Driver) {program : X86.Program}
    {output : X86.Encode.Output} {externals : X86.Stream.ExternalTargets}
    (hcheck : X86.Stream.check program output externals = true)
    (hbase : D.base.toNat + output.text.size ≤ 2 ^ 64) :
    X86.Stream.Valid program output externals ∧
    output.text.size = X86.Stream.textSize program ∧
    output.blockOffsets = X86.Stream.blockOffsets program ∧
    (∀ blockIndex block, program.blocks[blockIndex]? = some block →
      ∀ index instruction, block.instructions[index]? = some instruction →
        X86.Stream.instructionMatches program output.text externals
          (X86.Stream.blockOffset program blockIndex +
            X86.Stream.instructionOffset block index) instruction = true) ∧
    (∀ blockIndex block, program.blocks[blockIndex]? = some block →
      X86.Stream.terminatorMatches program output.text
        (X86.Stream.blockOffset program blockIndex +
          X86.Stream.instructionOffset block block.instructions.size)
        block.terminator = true) ∧
    ∀ state next, X86.ByteEval.step output.text D.base state = .ok next →
      D.inText output.text.size state.rip = true := by
  have hvalid := X86.Stream.check_sound hcheck
  refine ⟨hvalid, hvalid.textLength, hvalid.offsets,
    hvalid.instruction, hvalid.terminator, ?_⟩
  intro state next hstep
  exact step_rip_inText D hbase hstep

/-! ## 2. Conditional `ByteEval` / `ObjectEval` / `DriverSession` Frame Lemmas -/

attribute [local simp] pure Except.pure Functor.map Except.map bind Except.bind

/-- Any checked memory store `m.write? w a v = .ok after` preserves permissions
and leaves every non-writable byte (`m.writable addr = false`) untouched. -/
theorem write?_framePreserved {m after : Memory} {w : Width} {a v : Word}
    (h : m.write? w a v = .ok after) : FramePreserved m after := by
  unfold Memory.write? at h
  split at h
  · rename_i hallowed
    cases h
    refine ⟨Rt.Proof.writeLittle_readable m a v w.bytes,
            Rt.Proof.writeLittle_writable m a v w.bytes, ?_⟩
    intro addr hw
    apply Memory.writeLittle_bytes_outside
    intro offset hlt heq
    have hperm := (Rt.Proof.rangeAllowed_iff m.writable a w.bytes).mp hallowed offset hlt
    rw [← heq, hw] at hperm
    cases hperm
  · cases h

/-- Storing an instruction operand preserves the frame of all non-writable bytes. -/
theorem store_framePreserved {before core after : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v core = .ok after) : FramePreserved core.memory after.memory := by
  cases arg with
  | reg _ =>
    cases h
    cases w <;> exact FramePreserved.refl _
  | xmm _ =>
    cases h
    exact FramePreserved.refl _
  | imm _ =>
    cases h
    exact FramePreserved.refl _
  | mem addr =>
    simp only [Arg.store, bind, Except.bind, pure, Except.pure] at h
    cases hw : core.memory.write? w (addr.eval before) v with
    | error _ => rw [hw] at h; cases h
    | ok mem' =>
      rw [hw] at h
      cases h
      exact write?_framePreserved hw

/-- A successful 128-bit memory write preserves the frame of all non-writable bytes. -/
theorem write128?_framePreserved {m m' : Memory} {a : Word} {v : X86.Vec128}
    (h : m.write128? a v = .ok m') : FramePreserved m m' := by
  unfold Memory.write128? at h
  split at h
  · rename_i hallowed
    cases h
    unfold Memory.write128 Memory.write64 Memory.write
    have hlo : m.write? .w64 a v.lo = .ok (m.writeLittle a v.lo 8) := by
      unfold Memory.write? Memory.write
      have h8 : Memory.rangeAllowed m.writable a 8 = true := by
        rw [Rt.Proof.rangeAllowed_iff] at hallowed ⊢
        intro i hi; exact hallowed i (by omega)
      simp [Width.bytes, h8]
    have hfp1 : FramePreserved m (m.writeLittle a v.lo 8) := write?_framePreserved hlo
    have hhi : (m.writeLittle a v.lo 8).write? .w64 (a + 8) v.hi =
        .ok ((m.writeLittle a v.lo 8).writeLittle (a + 8) v.hi 8) := by
      unfold Memory.write? Memory.write
      have h8 : Memory.rangeAllowed m.writable (a + 8) 8 = true := by
        rw [Rt.Proof.rangeAllowed_iff] at hallowed ⊢
        intro i hi
        have hsum : a + 8 + UInt64.ofNat i = a + UInt64.ofNat (8 + i) := by
          rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
        rw [hsum]
        exact hallowed (8 + i) (by omega)
      simp [Width.bytes, h8]
    exact hfp1.trans (write?_framePreserved hhi)
  · cases h

/-- Storing a vector-row operand preserves the frame of all non-writable bytes. -/
theorem storeVec_framePreserved {before core after : Core} {slot : Slot} {v : X86.RegVal} {arg : Arg}
    (h : arg.storeVec before slot v core = .ok after) : FramePreserved core.memory after.memory := by
  cases arg with
  | reg _ =>
    cases h
    cases slot.width <;> exact FramePreserved.refl _
  | xmm _ =>
    cases h
    exact FramePreserved.refl _
  | imm _ =>
    cases h
    exact FramePreserved.refl _
  | mem addr =>
    simp only [Arg.storeVec] at h
    cases hvec : slot.vec <;> simp only [hvec, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    · cases hw : core.memory.write? slot.width (addr.eval before) v.asWord with
      | error _ => rw [hw] at h; cases h
      | ok mem' => rw [hw] at h; cases h; exact write?_framePreserved hw
    · cases hw : core.memory.write128? (addr.eval before) v.asVec with
      | error _ => rw [hw] at h; cases h
      | ok mem' => rw [hw] at h; cases h; exact write128?_framePreserved hw

/-- Writing vector output operand slots preserves the frame of all non-writable bytes. -/
theorem writeVecSlots_framePreserved (before : Core) (slots : List Slot)
    (args : List Arg) (results : List X86.RegVal) :
    ∀ {core after : Core}, X86.writeVecSlots before core slots args results = .ok after →
      FramePreserved core.memory after.memory := by
  induction slots generalizing args results with
  | nil =>
    intro core after h
    cases args <;> (cases h; exact FramePreserved.refl _)
  | cons slot slots ih =>
    intro core after h
    cases args with
    | nil => cases h; exact FramePreserved.refl _
    | cons arg args =>
      unfold X86.writeVecSlots at h
      cases hrole : slot.role <;> rw [hrole] at h
      case read | address => exact ih args results h
      all_goals
        cases hstore : arg.storeVec before slot (results.headD (.vec 0)) core with
        | error _ => rw [hstore] at h; cases h
        | ok middle =>
          rw [hstore] at h
          exact (storeVec_framePreserved hstore).trans (ih args results.tail h)

/-- Writing output operand slots preserves the frame of all non-writable bytes. -/
theorem writeSlots_framePreserved (before : Core) (slots : List Slot)
    (args : List Arg) (results : List Word) :
    ∀ {core after : Core}, X86.writeSlots before core slots args results = .ok after →
      FramePreserved core.memory after.memory := by
  induction slots generalizing args results with
  | nil =>
    intro core after h
    cases args <;> (cases h; exact FramePreserved.refl _)
  | cons slot slots ih =>
    intro core after h
    cases args with
    | nil => cases h; exact FramePreserved.refl _
    | cons arg args =>
      unfold X86.writeSlots at h
      cases hrole : slot.role <;> rw [hrole] at h
      case read | address => exact ih args results h
      all_goals
        cases hstore : arg.store before slot.width (results.headD 0) core with
        | error _ => rw [hstore] at h; cases h
        | ok middle =>
          rw [hstore] at h
          exact (store_framePreserved hstore).trans (ih args results.tail h)

/-- Implicit register writes do not modify memory. -/
theorem writeImplicits_framePreserved (core : Core) (implicits : List Implicit) (results : List Word) :
    FramePreserved core.memory (X86.writeImplicits core implicits results).memory := by
  induction implicits generalizing core results with
  | nil =>
    cases results <;> exact FramePreserved.refl _
  | cons implicit implicits ih =>
    simp only [X86.writeImplicits]
    split
    · have hfirst : FramePreserved core.memory (core.writeReg implicit.width implicit.reg (results.headD 0)).memory := by
        cases implicit.width <;> exact FramePreserved.refl _
      exact hfirst.trans (ih _ _)
    · exact ih _ _

/-- Stack staging (`push`, `pop`, `none`) preserves the frame of all non-writable bytes. -/
theorem stage_framePreserved {o : Op} {core after : Core} {out : X86.SemOut}
    (h : o.stage core out = .ok after) : FramePreserved core.memory after.memory := by
  unfold Op.stage at h
  cases hstack : (X86.desc o).stack <;> rw [hstack] at h
  · cases h; exact FramePreserved.refl _
  · cases hw : core.memory.write64? (core.readReg .rsp - 8) (out.results.headD 0) with
    | error _ => rw [hw] at h; cases h
    | ok mem' =>
      rw [hw] at h
      cases h
      exact write?_framePreserved hw
  · cases h; exact FramePreserved.refl _

/-- Running any instruction-table row `Op.run` preserves the frame of all non-writable bytes. -/
theorem op_run_framePreserved {o : Op} {args : List Arg} {core after : Core}
    {observed : X86.ByteEval.Flags} {out : X86.SemOut}
    (h : o.run args core observed = .ok (after, out)) :
    FramePreserved core.memory after.memory := by
  unfold Op.run at h
  cases hvec : (X86.desc o).vecSem with
  | some f =>
    simp only [hvec] at h
    cases hinputs : X86.readVecSlots core (X86.desc o).slots args with
    | error _ => simp [hinputs, Except.mapError] at h
    | ok inputs =>
      cases hwrite : X86.writeVecSlots core core (X86.desc o).slots args (f inputs) with
      | error _ => simp [hinputs, hwrite, Except.mapError] at h
      | ok final =>
        simp [hinputs, hwrite, Except.mapError] at h
        obtain ⟨rfl, rfl⟩ := h
        exact writeVecSlots_framePreserved core _ args _ hwrite
  | none =>
    simp only [hvec] at h
    cases hinputs : o.inputs args core with
    | error _ => simp [hinputs, Except.mapError] at h
    | ok inputs =>
      cases hsem : (X86.desc o).sem ⟨inputs, observed⟩ with
      | error _ => simp [hinputs, hsem, Except.mapError] at h
      | ok result =>
        cases hstage : o.stage core result with
        | error _ => simp [hinputs, hsem, hstage, Except.mapError] at h
        | ok staged =>
          cases hwrite : X86.writeSlots core staged (X86.desc o).slots args result.results with
          | error _ => simp [hinputs, hsem, hstage, hwrite, Except.mapError] at h
          | ok final =>
            simp [hinputs, hsem, hstage, hwrite, Except.mapError] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ((stage_framePreserved hstage).trans
              (writeSlots_framePreserved core _ args _ hwrite)).trans
              (writeImplicits_framePreserved _ _ _)

/-- Executing any instruction-table row `Op.exec` preserves the frame of all non-writable bytes. -/
theorem op_exec_framePreserved {o : Op} {args : List Arg} {core after : Core}
    {flags flagsAfter : X86.ByteEval.Flags}
    (h : o.exec args core flags = .ok (after, flagsAfter)) :
    FramePreserved core.memory after.memory := by
  obtain ⟨out, hran⟩ := X86.Stream.exec_ok h
  exact op_run_framePreserved hran

private theorem store_preserves_xmms {before core after : Core} {w : Width} {v : Word} {arg : Arg}
    (h : arg.store before w v core = .ok after) : after.xmms = core.xmms := by
  cases arg with
  | reg _ => cases h; cases w <;> rfl
  | xmm _ => cases h; rfl
  | imm _ => cases h; rfl
  | mem addr =>
    simp only [Arg.store, bind, Except.bind, pure, Except.pure] at h
    cases hw : core.memory.write? w (addr.eval before) v with
    | error _ => rw [hw] at h; cases h
    | ok mem' => rw [hw] at h; cases h; rfl

private theorem writeSlots_preserves_xmms (before : Core) (slots : List Slot)
    (args : List Arg) (results : List Word) :
    ∀ {core after : Core}, X86.writeSlots before core slots args results = .ok after →
      after.xmms = core.xmms := by
  induction slots generalizing args results with
  | nil => intro core after h; cases args <;> (cases h; rfl)
  | cons slot slots ih =>
    intro core after h
    cases args with
    | nil => cases h; rfl
    | cons arg args =>
      unfold X86.writeSlots at h
      cases hrole : slot.role <;> rw [hrole] at h
      case read | address => exact ih args results h
      all_goals
        cases hstore : arg.store before slot.width (results.headD 0) core with
        | error _ => rw [hstore] at h; cases h
        | ok middle =>
          rw [hstore] at h
          exact (ih args results.tail h).trans (store_preserves_xmms hstore)

private theorem writeImplicits_preserves_xmms (core : Core) (implicits : List Implicit) (results : List Word) :
    (X86.writeImplicits core implicits results).xmms = core.xmms := by
  induction implicits generalizing core results with
  | nil => cases results <;> rfl
  | cons implicit implicits ih =>
    simp only [X86.writeImplicits]
    split
    · have h1 : (core.writeReg implicit.width implicit.reg (results.headD 0)).xmms = core.xmms := by
        cases implicit.width <;> rfl
      exact (ih _ _).trans h1
    · exact ih _ _

private theorem stage_preserves_xmms {o : Op} {core after : Core} {out : X86.SemOut}
    (h : o.stage core out = .ok after) : after.xmms = core.xmms := by
  unfold Op.stage at h
  cases hstack : (X86.desc o).stack <;> rw [hstack] at h
  · cases h; rfl
  · cases hw : core.memory.write64? (core.readReg .rsp - 8) (out.results.headD 0) with
    | error _ => rw [hw] at h; cases h
    | ok mem' => rw [hw] at h; cases h; rfl
  · cases h; rfl

/-- Any strict Ring-0 scalar row (`o.isRing0Scalar = true`) preserves all 16
XMM registers bit-for-bit across execution. -/
theorem op_run_ring0Scalar_preserves_xmms {o : Op} {args : List Arg} {core after : Core}
    {observed : X86.ByteEval.Flags} {out : X86.SemOut}
    (hscalar : o.isRing0Scalar = true)
    (h : o.run args core observed = .ok (after, out)) :
    after.xmms = core.xmms := by
  simp only [Op.isRing0Scalar, Bool.and_eq_true, Option.isNone_iff_eq_none] at hscalar
  unfold Op.run at h
  rw [hscalar.2] at h
  cases hinputs : o.inputs args core with
  | error _ => simp [hinputs, Except.mapError] at h
  | ok inputs =>
    cases hsem : (X86.desc o).sem ⟨inputs, observed⟩ with
    | error _ => simp [hinputs, hsem, Except.mapError] at h
    | ok result =>
      cases hstage : o.stage core result with
      | error _ => simp [hinputs, hsem, hstage, Except.mapError] at h
      | ok staged =>
        cases hwrite : X86.writeSlots core staged (X86.desc o).slots args result.results with
        | error _ => simp [hinputs, hsem, hstage, hwrite, Except.mapError] at h
        | ok final =>
          simp [hinputs, hsem, hstage, hwrite, Except.mapError] at h
          obtain ⟨rfl, rfl⟩ := h
          exact (writeImplicits_preserves_xmms _ _ _).trans
            ((writeSlots_preserves_xmms core _ args _ hwrite).trans (stage_preserves_xmms hstage))

/-- Every linear typed instruction step preserves the frame of all non-writable bytes. -/
theorem linear_framePreserved (runtime : X86.Runtime) (checked : X86.Checked)
    (machine : X86.Machine) (instruction : X86.Instr)
    (linear : X86.Encode.linearInstruction instruction = true) :
    FramePreserved machine.core.memory
      (X86.executeInstr runtime checked instruction machine).core.memory := by
  cases instruction with
  | op o args =>
    show FramePreserved machine.core.memory (machine.afterRow (o.exec args machine.core {})).core.memory
    cases hexec : o.exec args machine.core {} with
    | error fault =>
      cases fault <;> exact FramePreserved.refl _
    | ok result =>
      obtain ⟨after, flagsAfter⟩ := result
      have hfp := op_exec_framePreserved hexec
      show FramePreserved machine.core.memory (machine.advanceWith after).core.memory
      unfold X86.Machine.advanceWith
      split
      · exact FramePreserved.refl _
      · exact hfp
  | fused | chain | call | callRuntime | unwind => simp [X86.Encode.linearInstruction] at linear

private theorem foldl_writeByte64_framePreserved {addr : Word} {v : X86.Avx2.Avx512.Vec512}
    (xs : List (Fin 64)) (m : Memory)
    (hallow : ∀ i : Fin 64, m.writable (addr + UInt64.ofNat i.val) = true) :
    FramePreserved m
      (xs.foldl (fun acc i => acc.writeByte (addr + UInt64.ofNat i.val)
        (X86.Avx2.Avx512.lane8_512 v i)) m) := by
  induction xs generalizing m with
  | nil => exact FramePreserved.refl m
  | cons i rest ih =>
    have hstep : FramePreserved m
        (m.writeByte (addr + UInt64.ofNat i.val) (X86.Avx2.Avx512.lane8_512 v i)) := by
      refine ⟨rfl, rfl, fun a hwa => ?_⟩
      simp only [Memory.writeByte]
      split
      · rename_i heq
        have ha : a = addr + UInt64.ofNat i.val := beq_iff_eq.mp heq
        rw [ha, hallow i] at hwa
        cases hwa
      · rfl
    exact hstep.trans (ih _ hallow)

private theorem write512?_framePreserved {m after : Memory} {a : Word} {v : X86.Avx2.Avx512.Vec512}
    (h : X86.Avx2.Avx512.write512? m a v = .ok after) : FramePreserved m after := by
  unfold X86.Avx2.Avx512.write512? at h
  split at h
  · rename_i hallowed
    cases h
    unfold X86.Avx2.Avx512.writeBytes64
    exact foldl_writeByte64_framePreserved (List.finRange 64) m fun i =>
      (Rt.Proof.rangeAllowed_iff m.writable a 64).mp hallowed i.val i.isLt
  · cases h

private theorem setZmm_memory (st : X86.Avx2.Avx512.Avx512State)
    (r : X86.Avx2.Avx512.Zmm) (v : X86.Avx2.Avx512.Vec512) :
    (st.setZmm r v).core.memory = st.core.memory := by
  unfold X86.Avx2.Avx512.Avx512State.setZmm
  cases r.toXmm? <;> rfl

private theorem execAvx512Instr_framePreserved {i : X86.Avx2.Avx512.Avx512Instr}
    {st st' : X86.Avx2.Avx512.Avx512State}
    (h : X86.Avx2.Avx512.Avx512State.execInstr i st = .ok st') :
    FramePreserved st.core.memory st'.core.memory := by
  cases i with
  | vmovdqu64Store addr src =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hw : X86.Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
    | error _ => rw [hw] at h; cases h
    | ok m' => rw [hw] at h; cases h; exact write512?_framePreserved hw
  | vmovdqa64Store addr src =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr] at h
    split at h
    · cases h
    · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hw : X86.Avx2.Avx512.write512? st.core.memory (addr.eval st.core) (st.readZmm src) with
      | error _ => rw [hw] at h; cases h
      | ok m' => rw [hw] at h; cases h; exact write512?_framePreserved hw
  | vmovdqu64Load dst addr =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hr : X86.Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
    | error _ => rw [hr] at h; cases h
    | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | vmovdqa64Load dst addr =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr] at h
    split at h
    · cases h
    · simp only [bind, Except.bind, pure, Except.pure, Except.mapError] at h
      cases hr : X86.Avx2.Avx512.read512? st.core.memory (addr.eval st.core) with
      | error _ => rw [hr] at h; cases h
      | ok v => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | vpbroadcastqMem dst addr =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hr : X86.Avx2.Avx512.read64U? st.core.memory (addr.eval st.core) with
    | error _ => rw [hr] at h; cases h
    | ok w => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | vpbroadcastdMem dst addr =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hr : X86.Avx2.read32U? st.core.memory (addr.eval st.core) with
    | error _ => rw [hr] at h; cases h
    | ok w => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | vpbroadcastbMem dst addr =>
    simp only [X86.Avx2.Avx512.Avx512State.execInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hr : X86.Avx2.read8U? st.core.memory (addr.eval st.core) with
    | error _ => rw [hr] at h; cases h
    | ok b => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | vzeroupper =>
    cases h; exact FramePreserved.refl _
  | _ =>
    cases h; rw [setZmm_memory]; exact FramePreserved.refl _

private theorem execAvx512ExtInstr_framePreserved {i : X86.Avx2.Avx512.Ext.Avx512ExtInstr}
    {st st' : X86.Avx2.Avx512.Avx512State}
    (h : X86.Avx2.Avx512.Ext.execExtInstr i st = .ok st') :
    FramePreserved st.core.memory st'.core.memory := by
  cases i with
  | vinserti64x2Mem dst s1 addr imm =>
    simp only [X86.Avx2.Avx512.Ext.execExtInstr, bind, Except.bind, pure, Except.pure,
      Except.mapError] at h
    cases hr : st.core.memory.read128? (addr.eval st.core) with
    | error _ => rw [hr] at h; cases h
    | ok v128 => rw [hr] at h; cases h; rw [setZmm_memory]; exact FramePreserved.refl _
  | _ =>
    cases h; rw [setZmm_memory]; exact FramePreserved.refl _

private theorem executeAvx512_framePreserved {decoded : X86.ByteEval.DecodedAvx512}
    {state next : X86.ByteEval.State}
    (h : X86.ByteEval.executeAvx512 decoded state = .ok next) :
    FramePreserved state.core.memory next.core.memory := by
  unfold X86.ByteEval.executeAvx512 at h
  dsimp only at h
  cases decoded with
  | core i len =>
    dsimp only at h
    cases hx : X86.Avx2.Avx512.Avx512State.execInstr i
        ⟨state.core, X86.ByteEval.zmmOfCore state.core.zmms, state.rip, state.flags⟩ with
    | error e => rw [hx] at h; cases e <;> cases h
    | ok st' => rw [hx] at h; cases h; exact execAvx512Instr_framePreserved hx
  | ext i len =>
    dsimp only at h
    cases hx : X86.Avx2.Avx512.Ext.execExtInstr i
        ⟨state.core, X86.ByteEval.zmmOfCore state.core.zmms, state.rip, state.flags⟩ with
    | error e => rw [hx] at h; cases e <;> cases h
    | ok st' => rw [hx] at h; cases h; exact execAvx512ExtInstr_framePreserved hx

/-- Executing one decoded byte-level x86-64 instruction (`ByteEval.execute`)
preserves permissions and every non-writable byte. -/
theorem byteEval_execute_framePreserved {decoded : X86.Decode.Decoded}
    {state next : X86.ByteEval.State}
    (h : X86.ByteEval.execute decoded state = .ok next) :
    FramePreserved state.core.memory next.core.memory := by
  rcases decoded with ⟨⟨o, opArgs⟩, length⟩
  unfold X86.ByteEval.execute at h
  simp only at h
  split at h
  · -- .call
    simp only [Except.mapError] at h
    cases hw : state.core.memory.write64? (state.core.readReg .rsp - 8)
        (state.rip + UInt64.ofNat length) with
    | error _ => rw [hw] at h; cases h
    | ok mem' =>
      rw [hw] at h
      cases h
      exact write?_framePreserved hw
  · -- .jmp
    cases h
    exact FramePreserved.refl _
  · -- .jcc
    simp only [Except.mapError] at h
    split at h
    · cases h
    · cases h; exact FramePreserved.refl _
  · -- .ret
    simp only [Except.mapError] at h
    split at h
    · cases h
    · cases h; exact FramePreserved.refl _
  · -- linear / other op
    simp only [Except.mapError] at h
    split at h
    · cases h
    · rename_i pair hexec
      cases h
      exact op_exec_framePreserved hexec

/-- One byte-machine step (`ByteEval.step`) preserves the frame of all non-writable bytes. -/
theorem byteEval_step_framePreserved {text : ByteArray} {base : Word}
    {state next : X86.ByteEval.State}
    (h : X86.ByteEval.step text base state = .ok next) :
    FramePreserved state.core.memory next.core.memory := by
  unfold X86.ByteEval.step at h
  dsimp only at h
  cases hd : X86.Decode.decodeAt text (state.rip - base).toNat with
  | some decoded =>
    rw [hd] at h
    exact byteEval_execute_framePreserved h
  | none =>
    rw [hd] at h
    cases h512 : X86.ByteEval.decodeAvx512At text (state.rip - base).toNat with
    | none => rw [h512] at h; cases h
    | some decoded512 =>
      rw [h512] at h
      exact executeAvx512_framePreserved h

/-- Every typed block terminator preserves the frame of all non-writable bytes. -/
theorem terminator_framePreserved (checked : X86.Checked) (machine : X86.Machine)
    (terminator : X86.Terminator) :
    FramePreserved machine.core.memory (X86.executeTerminator checked terminator machine).core.memory := by
  cases terminator with
  | branch producer args condition yes no _ =>
    simp only [X86.executeTerminator]
    cases hexec : producer.exec args machine.core {} with
    | error fault => cases fault <;> exact FramePreserved.refl _
    | ok result =>
      obtain ⟨after, flags⟩ := result
      have hfp := op_exec_framePreserved hexec
      simp only
      cases flags.test condition with
      | none => exact FramePreserved.refl _
      | some take =>
        simp only [X86.Machine.goto]
        split <;> split <;> exact hfp
  | jump _ | tailCall _ | ret =>
    simp only [X86.executeTerminator, X86.Machine.goto]
    all_goals (repeat' split) <;> exact FramePreserved.refl _
  | externBlob k =>
    simp only [X86.executeTerminator]
    split
    · cases machine.returns with
      | nil => exact FramePreserved.refl _
      | cons frame returns =>
        simp only
        split
        · exact FramePreserved.refl _
        · cases machine.core.memory.read64? (machine.core.readReg .rsp) with
          | error _ => exact FramePreserved.refl _
          | ok _ =>
            simp only
            split
            · exact FramePreserved.refl _
            · split <;> exact FramePreserved.refl _
    · cases hstep : X86.ByteEval.step k.bytes 0
        ⟨machine.core, (machine.kernel.getD { relRip := 0, flags := {} }).relRip,
          (machine.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
      | error fault => cases fault <;> exact FramePreserved.refl _
      | ok next => exact byteEval_step_framePreserved hstep

/-- One step of the typed x86-64 stream machine (`CallFree`) preserves the frame
of all non-writable bytes. -/
theorem stream_step_framePreserved (runtime : X86.Runtime) (checked : X86.Checked)
    (free : X86.Stream.CallFree checked.program) (machine : X86.Machine) :
    FramePreserved machine.core.memory
      (X86.step runtime checked machine).core.memory := by
  cases running : machine.status with
  | halted _ | trapped _ => simp [X86.step, running]
  | running =>
    cases found : checked.program.blocks[machine.pc.block.toNat]? with
    | none => simp [X86.step, running, found, X86.Machine.trap]
    | some block =>
      cases foundInstruction : block.instructions[machine.pc.offset.toNat]? with
      | some instruction =>
        simpa [X86.step, running, found, foundInstruction] using
          linear_framePreserved runtime checked machine instruction ((free _ _ found).1 _ _ foundInstruction)
      | none =>
        simp only [X86.step, running, found, foundInstruction]
        split
        · exact terminator_framePreserved checked machine block.terminator
        · simp [X86.Machine.trap]

/-- Any multi-step run of the typed x86-64 stream machine (`CallFree`) preserves
the frame of all non-writable bytes. -/
theorem stream_run_framePreserved (runtime : X86.Runtime) (checked : X86.Checked)
    (free : X86.Stream.CallFree checked.program) (fuel : Nat) (machine : X86.Machine) :
    FramePreserved machine.core.memory
      (X86.run runtime checked fuel machine).core.memory := by
  induction fuel generalizing machine with
  | zero => exact FramePreserved.refl _
  | succ fuel ih =>
    rw [X86.run_succ]
    have first := stream_step_framePreserved runtime checked free machine
    have rest := ih (X86.step runtime checked machine)
    exact first.trans rest

/-- Any `fuel`-step byte-machine execution (`ByteEval.run`) preserves the frame
of all non-writable bytes. -/
theorem byteEval_run_framePreserved {text : ByteArray} {base : Word}
    {fuel : Nat} {state final : X86.ByteEval.State}
    (h : X86.ByteEval.run text base fuel state = .ok final) :
    FramePreserved state.core.memory final.core.memory := by
  induction fuel generalizing state with
  | zero =>
    cases h
    exact FramePreserved.refl _
  | succ fuel ih =>
    unfold X86.ByteEval.run at h
    cases hs : X86.ByteEval.step text base state with
    | error _ => rw [hs] at h; cases h
    | ok next =>
      rw [hs] at h
      exact (byteEval_step_framePreserved hs).trans (ih h)

/-- Running the byte machine up to a return address (`ObjectEval.runTo`)
preserves the frame of all non-writable bytes. -/
theorem runTo_framePreserved {text : ByteArray} {base stop : Word}
    {fuel : Nat} {state final : X86.ByteEval.State}
    (h : X86.ObjectEval.runTo text base stop fuel state = .ok final) :
    FramePreserved state.core.memory final.core.memory := by
  induction fuel generalizing state with
  | zero =>
    cases h
    exact FramePreserved.refl _
  | succ fuel ih =>
    unfold X86.ObjectEval.runTo at h
    split at h
    · cases h; exact FramePreserved.refl _
    · cases hs : X86.ByteEval.step text base state with
      | error _ => rw [hs] at h; cases h
      | ok next =>
        rw [hs] at h
        exact (byteEval_step_framePreserved hs).trans (ih h)

/-- When `ObjectEval.finish` succeeds with `.ok (val, mem')`, `mem'` is the
exact final byte-machine memory `state.core.memory`. -/
theorem finish_mem_eq {core₀ : Core} {retAddr : Word} {state : X86.ByteEval.State}
    {val : Word} {mem' : Memory}
    (h : X86.ObjectEval.finish core₀ retAddr state = .ok (val, mem')) :
    mem' = state.core.memory := by
  unfold X86.ObjectEval.finish X86.ObjectEval.statusResult at h
  split at h
  · split at h
    · split at h
      · simp only [Result.ok.injEq, Prod.mk.injEq] at h
        exact h.2.symm
      · repeat' (split at h <;> try cases h)
    · cases h
  · cases h

/-- Conditional frame lemma: any exported symbol call (`ObjectEval.call`) that
returns `.ok (val, mem')` preserves permissions and leaves every non-writable
byte of `core₀.memory` untouched. -/
theorem objectEval_call_framePreserved {bytes : ByteArray} {name : String}
    {base : Word} {core₀ : Core} {flags : X86.ByteEval.Flags} {k : Nat}
    {val : Word} {mem' : Memory}
    (h : X86.ObjectEval.call bytes name base core₀ flags k = .ok (val, mem')) :
    FramePreserved core₀.memory mem' := by
  unfold X86.ObjectEval.call at h
  cases h1 : X86.ELFRead.text? bytes with
  | none => rw [h1] at h; cases h
  | some text =>
    rw [h1] at h
    cases h2 : X86.ELF.symbol? bytes name with
    | none => rw [h2] at h; cases h
    | some offset =>
      rw [h2] at h
      cases h3 : core₀.memory.read64? (core₀.readReg .rsp) with
      | error _ => rw [h3] at h; cases h
      | ok retAddr =>
        rw [h3] at h
        simp only at h
        cases hrun : X86.ObjectEval.runTo text base retAddr k
            ⟨core₀, base + UInt64.ofNat offset, flags⟩ with
        | error _ => rw [hrun] at h; cases h
        | ok state =>
          rw [hrun] at h
          have hmem := finish_mem_eq h
          subst hmem
          exact runTo_framePreserved hrun

/-- Conditional frame lemma: any entry-point execution (`ObjectEval.exec`) that
returns `.ok (val, mem')` preserves permissions and leaves every non-writable
byte of `core₀.memory` untouched. -/
theorem objectEval_exec_framePreserved {bytes : ByteArray} {name : String}
    {base : Word} {core₀ : Core} {flags : X86.ByteEval.Flags} {k : Nat}
    {val : Word} {mem' : Memory}
    (h : X86.ObjectEval.exec bytes name base core₀ flags k = .ok (val, mem')) :
    FramePreserved core₀.memory mem' := by
  unfold X86.ObjectEval.exec at h
  cases h1 : X86.ELFRead.text? bytes with
  | none => rw [h1] at h; cases h
  | some text =>
    rw [h1] at h
    cases h2 : X86.ELF.entry? bytes name with
    | none => rw [h2] at h; cases h
    | some offset =>
      rw [h2] at h
      cases h3 : core₀.memory.read64? (core₀.readReg .rsp) with
      | error _ => rw [h3] at h; cases h
      | ok retAddr =>
        rw [h3] at h
        simp only at h
        cases hrun : X86.ObjectEval.runTo text base retAddr k
            ⟨core₀, base + UInt64.ofNat offset, flags⟩ with
        | error _ => rw [hrun] at h; cases h
        | ok state =>
          rw [hrun] at h
          have hmem := finish_mem_eq h
          subst hmem
          exact runTo_framePreserved hrun

/-- Under `D.Ok textSize`, every byte outside `D.mapped` is outside the caller
return slot `[D.sp, D.sp + 8)` and is therefore unchanged by `D.mem`. -/
theorem driver_mem_unmapped_bytes {D : X86.Driver} {textSize : Nat}
    (hD : D.Ok textSize) (bytes : Word → UInt8) {addr : Word}
    (hunmapped : D.mapped addr = false) :
    (D.mem bytes).bytes addr = bytes addr := by
  apply D.mem_bytes hD bytes
  have hlow := hD.spLow
  simp only [X86.Driver.mapped, X86.Driver.inRegion, X86.Driver.inStack,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hunmapped
  omega

/-- Under `D.Ok textSize`, every byte outside `D.mapped` is outside the budget
slot `[D.ctx - 48, D.ctx - 40)` and is therefore unchanged by `D.initBytes`. -/
theorem driver_initBytes_unmapped {D : X86.Driver} {textSize : Nat}
    (hD : D.Ok textSize) {addr : Word}
    (hunmapped : D.mapped addr = false) :
    D.initBytes addr = D.init addr := by
  unfold X86.Driver.initBytes
  have hctx := hD.ctx48_toNat
  have hmin := hD.minSize
  have hbelow := hD.below
  simp only [Memory.write]
  apply Rt.Proof.writeLittle_bytes_out (by simp [Width.bytes]) (by simp [Width.bytes]; omega)
  simp only [X86.Driver.mapped, X86.Driver.inRegion, X86.Driver.inStack,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hunmapped
  simp only [Width.bytes]
  omega

/-- Conditional frame lemma: `Linked.initCall` preserves every byte outside `L.driver.mapped`. -/
theorem initCall_preserves_unmapped {L : X86.Linked} {textSize : Nat}
    (hD : L.driver.Ok textSize) {k : Nat} {w : Word} {mem' : Memory}
    (hcall : L.initCall k = .ok (w, mem')) :
    mem'.readable = L.driver.mapped ∧
    mem'.writable = L.driver.mapped ∧
    ∀ addr, L.driver.mapped addr = false → mem'.bytes addr = L.driver.init addr := by
  have hfp := objectEval_call_framePreserved hcall
  have hr : (L.driver.core [L.driver.size, L.driver.budget] L.driver.initBytes).memory.readable = L.driver.mapped :=
    X86.Driver.mem_readable L.driver.initBytes
  have hw : (L.driver.core [L.driver.size, L.driver.budget] L.driver.initBytes).memory.writable = L.driver.mapped :=
    X86.Driver.mem_writable L.driver.initBytes
  refine ⟨hfp.readable.trans hr, hfp.writable.trans hw, ?_⟩
  intro addr hunmapped
  have hw_false : (L.driver.core [L.driver.size, L.driver.budget] L.driver.initBytes).memory.writable addr = false := by
    rw [hw]; exact hunmapped
  rw [hfp.unwritable addr hw_false]
  show (L.driver.mem L.driver.initBytes).bytes addr = L.driver.init addr
  rw [driver_mem_unmapped_bytes hD L.driver.initBytes hunmapped]
  exact driver_initBytes_unmapped hD hunmapped

/-- Conditional frame lemma: `Linked.rootCall` preserves every byte outside `L.driver.mapped`. -/
theorem rootCall_preserves_unmapped {L : X86.Linked} {textSize : Nat}
    (hD : L.driver.Ok textSize) {r : X86.Linked.Root} {ns : List Nat}
    {bytes : Word → UInt8} {k : Nat} {w : Word} {mem' : Memory}
    (hcall : L.rootCall r ns bytes k = .ok (w, mem')) :
    mem'.readable = L.driver.mapped ∧
    mem'.writable = L.driver.mapped ∧
    ∀ addr, L.driver.mapped addr = false → mem'.bytes addr = bytes addr := by
  have hfp := objectEval_call_framePreserved hcall
  have hr : (L.driver.core (ns.map UInt64.ofNat) bytes).memory.readable = L.driver.mapped :=
    X86.Driver.mem_readable bytes
  have hw : (L.driver.core (ns.map UInt64.ofNat) bytes).memory.writable = L.driver.mapped :=
    X86.Driver.mem_writable bytes
  refine ⟨hfp.readable.trans hr, hfp.writable.trans hw, ?_⟩
  intro addr hunmapped
  have hw_false : (L.driver.core (ns.map UInt64.ofNat) bytes).memory.writable addr = false := by
    rw [hw]; exact hunmapped
  rw [hfp.unwritable addr hw_false]
  exact driver_mem_unmapped_bytes hD bytes hunmapped

/-- Conditional frame lemma: `DriverSession.Session.dropCall` preserves every byte outside `s.linked.driver.mapped`. -/
theorem dropCall_preserves_unmapped {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.Ok textSize) {word : Word} {bytes : Word → UInt8}
    {k : Nat} {rw : Word} {mem' : Memory}
    (hdrop : s.dropCall word bytes k = .ok (rw, mem')) :
    mem'.readable = s.linked.driver.mapped ∧
    mem'.writable = s.linked.driver.mapped ∧
    ∀ addr, s.linked.driver.mapped addr = false → mem'.bytes addr = bytes addr := by
  have hfp := objectEval_call_framePreserved hdrop
  have hr : (s.linked.driver.core [word] bytes).memory.readable = s.linked.driver.mapped :=
    X86.Driver.mem_readable bytes
  have hw : (s.linked.driver.core [word] bytes).memory.writable = s.linked.driver.mapped :=
    X86.Driver.mem_writable bytes
  refine ⟨hfp.readable.trans hr, hfp.writable.trans hw, ?_⟩
  intro addr hunmapped
  have hw_false : (s.linked.driver.core [word] bytes).memory.writable addr = false := by
    rw [hw]; exact hunmapped
  rw [hfp.unwritable addr hw_false]
  exact driver_mem_unmapped_bytes hD bytes hunmapped

/-- Conditional frame lemma: a single `DriverSession.Session.one` step
preserves every byte outside `s.linked.driver.mapped` in both `event.live` and `event.released`. -/
theorem session_one_preserves_unmapped {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.Ok textSize) {input : X86.DriverSession.Input}
    {bytes : Word → UInt8} {k : Nat} {event : X86.DriverSession.Event}
    (hone : s.one input bytes k = .ok event) :
    (∀ addr, s.linked.driver.mapped addr = false → event.live.bytes addr = bytes addr) ∧
    (∀ addr, s.linked.driver.mapped addr = false → event.released.bytes addr = bytes addr) := by
  obtain ⟨root, _, _, _, _, hcall, _, hdrop, _⟩ := X86.DriverSession.Session.one_ok_parts hone
  have hlive := (rootCall_preserves_unmapped hD hcall).2.2
  have hrel := (dropCall_preserves_unmapped hD hdrop).2.2
  refine ⟨hlive, fun addr hunmapped => ?_⟩
  rw [hrel addr hunmapped, hlive addr hunmapped]

/-- `DriverSession.ValidTrace` instantiation for external memory frame preservation
across `Session.runCalls`. -/
theorem session_runCalls_validTrace_frame {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.Ok textSize) {inputs : List X86.DriverSession.Input}
    {bytes : Word → UInt8} {k : Nat} {output : X86.DriverSession.Output}
    (hrun : s.runCalls inputs bytes k = .ok output) :
    X86.DriverSession.ValidTrace
      (fun _ m => ∀ addr, s.linked.driver.mapped addr = false → m.bytes addr = bytes addr)
      output.events ∧
    (∀ addr, s.linked.driver.mapped addr = false → output.bytes addr = bytes addr) := by
  exact X86.DriverSession.Session.runCalls_validTrace
    (ownedToken := fun _ m => ∀ addr, s.linked.driver.mapped addr = false → m.bytes addr = bytes addr)
    (Inv := fun b => ∀ addr, s.linked.driver.mapped addr = false → b addr = bytes addr)
    (fun _ _ => rfl)
    (fun _ _ b event hb hone => by
      obtain ⟨hlive, hrel⟩ := session_one_preserves_unmapped hD hone
      refine ⟨fun addr hunmapped => (hlive addr hunmapped).trans (hb addr hunmapped),
              fun addr hunmapped => (hrel addr hunmapped).trans (hb addr hunmapped)⟩)
    hrun

/-- Conditional `DriverSession` frame theorem: any `Session.runCalls`
execution that returns `.ok output` preserves every byte outside `s.linked.driver.mapped`
across the call sequence and at every intermediate event. -/
theorem session_runCalls_preserves_unmapped {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.Ok textSize) {inputs : List X86.DriverSession.Input}
    {bytes : Word → UInt8} {k : Nat} {output : X86.DriverSession.Output}
    (hrun : s.runCalls inputs bytes k = .ok output) :
    (∀ addr, s.linked.driver.mapped addr = false → output.bytes addr = bytes addr) ∧
    (∀ event ∈ output.events, ∀ addr, s.linked.driver.mapped addr = false →
      event.live.bytes addr = bytes addr ∧ event.released.bytes addr = bytes addr) := by
  induction inputs generalizing bytes output with
  | nil =>
    simp only [X86.DriverSession.Session.runCalls, Result.ok.injEq] at hrun
    subst hrun
    refine ⟨fun _ _ => rfl, ?_⟩
    intro event hev
    cases hev
  | cons input rest ih =>
    obtain ⟨event, tail, hone, hrest, rfl⟩ := X86.DriverSession.Session.runCalls_ok_cons hrun
    obtain ⟨hlive, hrel⟩ := session_one_preserves_unmapped hD hone
    obtain ⟨htailBytes, htailEv⟩ := ih hrest
    refine ⟨fun addr hunmapped => (htailBytes addr hunmapped).trans (hrel addr hunmapped), ?_⟩
    intro ev hev addr hunmapped
    rcases List.mem_cons.mp hev with rfl | hmem
    · exact ⟨hlive addr hunmapped, hrel addr hunmapped⟩
    · obtain ⟨hl, hr⟩ := htailEv ev hmem addr hunmapped
      exact ⟨hl.trans (hrel addr hunmapped), hr.trans (hrel addr hunmapped)⟩

/-- Conditional `DriverSession` frame theorem: full session `Session.run`
(`cx_init` followed by `runCalls`) preserves every byte outside
`s.linked.driver.mapped` relative to `s.linked.driver.init`. -/
theorem session_run_preserves_unmapped {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.Ok textSize) {inputs : List X86.DriverSession.Input}
    {k : Nat} {output : X86.DriverSession.Output}
    (hrun : s.run inputs k = .ok output) :
    (∀ addr, s.linked.driver.mapped addr = false → output.bytes addr = s.linked.driver.init addr) ∧
    (∀ event ∈ output.events, ∀ addr, s.linked.driver.mapped addr = false →
      event.live.bytes addr = s.linked.driver.init addr ∧
      event.released.bytes addr = s.linked.driver.init addr) := by
  unfold X86.DriverSession.Session.run at hrun
  cases hinit : s.linked.initCall k with
  | ok initialized =>
    simp only [hinit, Result.bind] at hrun
    have hinitBytes := (initCall_preserves_unmapped hD hinit).2.2
    obtain ⟨hout, hev⟩ := session_runCalls_preserves_unmapped hD hrun
    refine ⟨fun addr hunmapped => (hout addr hunmapped).trans (hinitBytes addr hunmapped),
            fun event hevent addr hunmapped => ?_⟩
    obtain ⟨hl, hr⟩ := hev event hevent addr hunmapped
    exact ⟨hl.trans (hinitBytes addr hunmapped), hr.trans (hinitBytes addr hunmapped)⟩
  | timeout | trap | resource _ | stuck =>
    simp [hinit, Result.bind] at hrun

/-- Under `D.CanonicalOk textSize`, `.text` addresses `[D.base, D.base + textSize)`
are disjoint from `D.mapped` (`textApart`), so no data store in `Session.runCalls`
modifies `bytes addr` for `inText textSize addr = true`.
Note: In `ByteEval`, instruction fetch reads the immutable `text : ByteArray`
while data stores update `Memory.bytes`; hardware W^X (see the assumptions in `IxCC.Ring0`)
identifies the two in unified physical memory. -/
theorem text_preserved_of_canonicalOk {s : X86.DriverSession.Session} {textSize : Nat}
    (hD : s.linked.driver.CanonicalOk textSize) {inputs : List X86.DriverSession.Input}
    {bytes : Word → UInt8} {k : Nat} {output : X86.DriverSession.Output}
    (hrun : s.runCalls inputs bytes k = .ok output)
    {addr : Word} (htext : s.linked.driver.inText textSize addr = true) :
    output.bytes addr = bytes addr :=
  (session_runCalls_preserves_unmapped hD.toOk hrun).1 addr
    (X86.Driver.CanonicalOk.text_disjoint_mapped s.linked.driver hD addr htext)

/-- When a `WordRegion.Layout` is disjoint from `D.mapped` (`ExternalDisjoint D layout`),
any byte update confined to `D.mapped` preserves every 64-bit word
`read64 (layout.address slot)` for `slot < layout.slots`. -/
theorem external_read64_preserved {D : X86.Driver} {layout : X86.WordRegion.Layout}
    (hdisj : ExternalDisjoint D layout) {m m' : Memory}
    (hframe : ∀ addr, D.mapped addr = false → m'.bytes addr = m.bytes addr)
    {slot : Nat} (hslot : slot < layout.slots) :
    m'.read64 (layout.address slot) = m.read64 (layout.address slot) := by
  apply Memory.readLittle_congr
  intro offset hoffset
  apply hframe
  apply hdisj
  exact layout.byteAllowed hslot hoffset

/-- **External `WordRegion.Realizes` Frame Theorem**:
1. If `WordRegion.Realizes layout outside words m` holds for an external word
   region (`ExternalDisjoint D layout`), then by `WordRegion.Realizes.frame`
   every byte inside `D.mapped` agrees between `m` and `outside`.
2. Any execution of `D` producing `m'` that preserves permissions and unmapped
   bytes preserves `WordRegion.Realizes` with the exact same `words`. -/
theorem external_realizes_preserved {D : X86.Driver} {layout : X86.WordRegion.Layout}
    (hdisj : ExternalDisjoint D layout)
    {outside m m' : Memory} {words : X86.WordRegion.Words}
    (hreal : X86.WordRegion.Realizes layout outside words m)
    (hread : m'.readable = m.readable)
    (hwrite : m'.writable = m.writable)
    (hframe : ∀ addr, D.mapped addr = false → m'.bytes addr = m.bytes addr) :
    (∀ addr, D.mapped addr = true → m.bytes addr = outside.bytes addr) ∧
    (∀ slot < layout.slots, m'.read64 (layout.address slot) = words slot) ∧
    X86.WordRegion.Realizes layout
      { outside with bytes := fun a => if layout.allowed a then outside.bytes a else m'.bytes a }
      words m' := by
  refine ⟨?_, ?_, ?_⟩
  · intro addr hmapped
    apply hreal.frame
    cases hall : layout.allowed addr with
    | false => rfl
    | true =>
      have := hdisj addr hall
      rw [this] at hmapped
      cases hmapped
  · intro slot hslot
    rw [external_read64_preserved hdisj hframe hslot]
    exact hreal.view slot hslot
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro slot hslot
      rw [external_read64_preserved hdisj hframe hslot]
      exact hreal.view slot hslot
    · intro slot hslot
      rw [hread]
      exact hreal.readable slot hslot
    · intro slot hslot
      rw [hwrite]
      exact hreal.writable slot hslot
    · intro addr hnotAllowed
      simp [hnotAllowed]

/-- **External `Rt.Proof.WordAt` Frame Theorem**: any `WordAt m b v` whose 8 bytes
lie outside `D.mapped` is preserved bit-for-bit by any execution of `D`. -/
theorem external_wordAt_preserved {D : X86.Driver} {m m' : Memory} {b v : Word}
    (hw : Rt.Proof.WordAt m b v)
    (hdisj : ∀ i < 8, D.mapped (b + UInt64.ofNat i) = false)
    (hread : m'.readable = m.readable)
    (hframe : ∀ addr, D.mapped addr = false → m'.bytes addr = m.bytes addr) :
    Rt.Proof.WordAt m' b v where
  bytes i hi := by
    rw [hframe _ (hdisj i hi)]
    exact hw.bytes i hi
  readable i hi := by
    rw [hread]
    exact hw.readable i hi

namespace KernelRegionLayout

theorem preserved_of_unmapped {kpt : KernelRegionLayout} {D : X86.Driver}
    (hdisj : kpt.DisjointFromDriver D) {before after : Word → UInt8}
    (hunmapped : ∀ addr, D.mapped addr = false → after addr = before addr) :
    kpt.Preserved before after where
  bytes_eq addr hin := hunmapped addr (hdisj addr hin)
  pml4_entries_eq slot hslot :=
    external_read64_preserved
      (fun a ha => hdisj a (by simp [inTables, ha])) hunmapped hslot
  pdpt_entries_eq slot hslot :=
    external_read64_preserved
      (fun a ha => hdisj a (by simp [inTables, ha])) hunmapped hslot
  pd_entries_eq slot hslot :=
    external_read64_preserved
      (fun a ha => hdisj a (by simp [inTables, ha])) hunmapped hslot
  pt_entries_eq slot hslot :=
    external_read64_preserved
      (fun a ha => hdisj a (by simp [inTables, ha])) hunmapped hslot

end KernelRegionLayout

namespace KernelPageTables

export KernelRegionLayout (preserved_of_unmapped)

end KernelPageTables

/-- Conditional frame corollary: running `Session.runCalls` under a driver
disjoint from `kpt` preserves all bytes and 64-bit slots of `kpt`. -/
theorem kernelTablesPreserved_of_session_runCalls {s : X86.DriverSession.Session}
    {textSize : Nat} (hD : s.linked.driver.Ok textSize)
    {kpt : KernelRegionLayout} (hdisj : kpt.DisjointFromDriver s.linked.driver)
    {inputs : List X86.DriverSession.Input} {bytes : Word → UInt8} {k : Nat}
    {output : X86.DriverSession.Output}
    (hrun : s.runCalls inputs bytes k = .ok output) :
    kpt.Preserved bytes output.bytes :=
  KernelRegionLayout.preserved_of_unmapped hdisj
    (session_runCalls_preserves_unmapped hD hrun).1

/-- Conditional frame corollary: running `Session.run` (`cx_init` + `runCalls`)
under a driver disjoint from `kpt` preserves all bytes and 64-bit slots of `kpt`. -/
theorem kernelTablesPreserved_of_session_run {s : X86.DriverSession.Session}
    {textSize : Nat} (hD : s.linked.driver.Ok textSize)
    {kpt : KernelRegionLayout} (hdisj : kpt.DisjointFromDriver s.linked.driver)
    {inputs : List X86.DriverSession.Input} {k : Nat}
    {output : X86.DriverSession.Output}
    (hrun : s.run inputs k = .ok output) :
    kpt.Preserved s.linked.driver.init output.bytes :=
  KernelRegionLayout.preserved_of_unmapped hdisj
    (session_run_preserves_unmapped hD hrun).1

/-! ## 3. Non-Vacuous Ring-0 Certified-Compilation Admission -/

/-- Ring-0 properties of a rechecked artifact's `CheckedProgram`, `view`,
`GoesWrong`, `program`, `encoded`, and `linked = a.linked sip.driver`. The fields
differ in what they rest on:

- **The compiled artifact** (false for arbitrary bytes): `elfHash_eq`,
  `streamValid` (the encoded stream decodes as the checked program), and
  `semantics` (value refinement of `CheckedProgram` up to `GoesWrong`, no model
  fault or trap at any clock on an input with `¬ GoesWrong`, and divergence
  ending in a timeout or a resource guard).
- **The admission's driver check** (`canonicalOk`, with `driver_eq`):
  `cfi_inText` holds for any text under a driver with `CanonicalOk`
  (`step_rip_inText`), and `initCall_frame`, `rootCall_frame` and
  `session_frame` hold for any object under such a driver, for runs that return
  `.ok`.
- **The byte model alone**: `runTo_framePreserved` holds for any bytes, base,
  clock and state (`IxCC.Ring0.runTo_framePreserved`): the model faults on a
  store outside the writable map, so a run that does not fault preserves the
  frame. It says nothing about admission.

What admission adds to the frame is the absence of a fault on a source-safe
input, for one call: `admittedRing0Sip_call_frame`. -/
structure Ring0Safety (sip : Ring0Sip) (Covered : (Nat × List Nat) → Prop) (checkedProg : CheckedProgram)
    (view : Nat → Option Obs → Option (Option Obs))
    (GoesWrong : (Nat × List Nat) → Prop)
    (program : X86.Program) (encoded : X86.Encode.Output) (linked : X86.Linked) : Prop where
  driver_eq   : linked.driver = sip.driver
  canonicalOk : sip.driver.CanonicalOk encoded.text.size
  elfHash_eq  : Ixon.Address.blake3Pure linked.object = sip.claim.elfHash
  streamValid : ∃ plan, X86.StreamCompact.Valid program plan encoded
  semantics :
    ∀ (i : Nat × List Nat), Covered i →
      (∀ k w, Lang.run linked i k = .ok w →
        (∃ k' v, Lang.run checkedProg i k' = .ok v ∧
          view i.1 (Lang.obs v) = some w) ∨ GoesWrong i) ∧
      (¬ GoesWrong i → ∀ k, ¬ (Lang.run linked i k).GoesWrong) ∧
      ((∀ k, Lang.run checkedProg i k = .timeout) →
        (∀ k, Lang.run linked i k = .timeout) ∨
          ∃ k failure, Lang.run linked i k = .resource failure)
  cfi_inText :
    ∀ state next, X86.ByteEval.step encoded.text sip.driver.base state = .ok next →
      sip.driver.inText encoded.text.size state.rip = true
  runTo_framePreserved :
    ∀ stop fuel state final,
      X86.ObjectEval.runTo encoded.text sip.driver.base stop fuel state = .ok final →
      FramePreserved state.core.memory final.core.memory
  initCall_frame :
    ∀ k w mem', linked.initCall k = .ok (w, mem') →
      ∀ addr, sip.driver.mapped addr = false → mem'.readByte addr = sip.driver.init addr
  rootCall_frame :
    ∀ r ns bytes k w mem', linked.rootCall r ns bytes k = .ok (w, mem') →
      ∀ addr, sip.driver.mapped addr = false → mem'.readByte addr = bytes addr
  session_frame :
    ∀ (drop : String) inputs bytes k output,
      (X86.DriverSession.Session.mk linked drop).runCalls inputs bytes k = .ok output →
      (∀ addr, sip.driver.mapped addr = false → output.bytes addr = bytes addr) ∧
      (∀ addr, sip.driver.inText encoded.text.size addr = true → output.bytes addr = bytes addr) ∧
      (∀ kpt : KernelRegionLayout, kpt.DisjointFromDriver sip.driver →
        kpt.Preserved bytes output.bytes)

/-- **Strong Non-Vacuous Ring-0 Certified-Compilation Admission Proposition**:
Explicitly binds the parsed certificate `cert` and the rechecked artifact `a`
produced by `Recheck.run` (for `.immortal`), `Recheck.runWithContracts` (for `.zeroRc`),
or `Recheck.RcReplay.runUnified` (for `.plainRc`) on `P`, pinning `checkedProg`, `view`,
`GoesWrong`, `program`, `encoded`, and `linked := a.linked sip.driver` directly
to `a` and establishing `sip.driver.CanonicalOk a.backend.encoded.text.size`
and `Sem.Refines a.front.source (a.linked sip.driver)`. -/
def AdmittedRing0Sip (sip : Ring0Sip) (P : Src.Program) : Prop :=
  match sip.claim.policy with
  | .immortal =>
    ∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      sip.claim.WellFormed ∧
      P.roots.head? = some (sip.claim.target, rootId) ∧
      sip.rc = .plain cert ∧
      Recheck.run sip.cfg P cert = .ok a ∧
      Recheck.front sip.cfg P cert = .ok (a.src, a.checked) ∧
      a.roots.head? = some root ∧
      CompileClaim.rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      CompileClaim.isImmortalViewType sig ty = true ∧
      root.params = sip.claim.abiArity ∧
      Ixon.Address.blake3Pure a.object = sip.claim.elfHash ∧
      (∀ ns : List Nat, ns.length = sip.claim.abiArity → a.front.Covered cert (0, ns)) ∧
      sip.driver.CanonicalOk a.backend.encoded.text.size ∧
      Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked sip.driver) ∧
      Ring0Safety sip (a.front.Covered cert) ⟨a.src, a.checked⟩ a.front.view a.front.GoesWrong
        a.backend.checked.program a.backend.encoded (a.linked sip.driver)
  | .zeroRc =>
    ∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (rootId : Src.CId) (root : Recheck.Root)
      (sig : Rt.Sig) (ty : Rt.FoTy),
      sip.claim.WellFormed ∧
      P.roots.head? = some (sip.claim.target, rootId) ∧
      sip.rc = .plain cert ∧
      Recheck.runWithContracts sip.cfg P cert = .ok a ∧
      Recheck.run sip.cfg P cert = .ok a ∧
      Recheck.front sip.cfg P cert = .ok (a.src, a.checked) ∧
      Own.Plain.selectRcPolicyForSrc a.src a.front.fir = .zeroRc ∧
      Own.Plain.checkContractPlainMap a.front.fir (Own.Plain.Program.canonical a.front.fir).bodies = true ∧
      a.roots.head? = some root ∧
      CompileClaim.rootParamsAllNat a.src root = true ∧
      root.ty = some (sig, ty) ∧
      CompileClaim.isImmortalViewType sig ty = true ∧
      root.params = sip.claim.abiArity ∧
      Ixon.Address.blake3Pure a.object = sip.claim.elfHash ∧
      (∀ ns : List Nat, ns.length = sip.claim.abiArity → a.front.Covered cert (0, ns)) ∧
      sip.driver.CanonicalOk a.backend.encoded.text.size ∧
      Sem.RefinesOn (a.front.Covered cert) (⟨a.src, a.checked⟩ : CheckedProgram)
        (Own.Plain.Program.canonical a.fir) ∧
      Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked sip.driver) ∧
      Ring0Safety sip (a.front.Covered cert) ⟨a.src, a.checked⟩ a.front.view a.front.GoesWrong
        a.backend.checked.program a.backend.encoded (a.linked sip.driver)
  | .plainRc =>
    ∃ (cert : Recheck.RcReplay.Cert) (a : Recheck.RcReplay.Artifact) (rootId : Src.CId)
      (root : Recheck.Root) (sig : Rt.Sig) (ty : Rt.FoTy),
      sip.claim.WellFormed ∧
      P.roots.head? = some (sip.claim.target, rootId) ∧
      sip.rc = .rc cert ∧
      Recheck.RcReplay.runUnified sip.cfg P cert = .ok a ∧
      Recheck.front sip.cfg P cert.base = .ok (a.front.src, a.front.checked) ∧
      a.roots.head? = some root ∧
      CompileClaim.rootParamsAllNat a.front.src root = true ∧
      root.ty = some (sig, ty) ∧
      root.params = sip.claim.abiArity ∧
      Ixon.Address.blake3Pure a.backend.object = sip.claim.elfHash ∧
      (∀ ns : List Nat, ns.length = sip.claim.abiArity → a.front.Covered cert (0, ns)) ∧
      sip.driver.CanonicalOk a.backend.encoded.text.size ∧
      Sem.RefinesOn (a.front.Covered cert) a.front.source (a.linked sip.driver) ∧
      Ring0Safety sip (a.front.Covered cert) ⟨a.front.src, a.front.checked⟩ a.front.view a.front.GoesWrong
        a.backend.checked.program a.backend.encoded (a.linked sip.driver)

/-- Helper constructing `Ring0Safety` once `sip.driver.CanonicalOk encoded.text.size`
has been discharged. -/
theorem ring0Safety_of_parts {sip : Ring0Sip} {Covered : (Nat × List Nat) → Prop} {checkedProg : CheckedProgram}
    {view : Nat → Option Obs → Option (Option Obs)}
    {GoesWrong : (Nat × List Nat) → Prop}
    {program : X86.Program} {encoded : X86.Encode.Output} {linked : X86.Linked}
    (hdriver : linked.driver = sip.driver)
    (hCanon : sip.driver.CanonicalOk encoded.text.size)
    (hhash : Ixon.Address.blake3Pure linked.object = sip.claim.elfHash)
    (hstream : ∃ plan, X86.StreamCompact.Valid program plan encoded)
    (hsem :
      ∀ (i : Nat × List Nat), Covered i →
        (∀ k w, Lang.run linked i k = .ok w →
          (∃ k' v, Lang.run checkedProg i k' = .ok v ∧
            view i.1 (Lang.obs v) = some w) ∨ GoesWrong i) ∧
        (¬ GoesWrong i → ∀ k, ¬ (Lang.run linked i k).GoesWrong) ∧
        ((∀ k, Lang.run checkedProg i k = .timeout) →
          (∀ k, Lang.run linked i k = .timeout) ∨
            ∃ k failure, Lang.run linked i k = .resource failure)) :
    Ring0Safety sip Covered checkedProg view GoesWrong program encoded linked where
  driver_eq := hdriver
  canonicalOk := hCanon
  elfHash_eq := hhash
  streamValid := hstream
  semantics := hsem
  cfi_inText state next hstep := by
    have hbase64 : sip.driver.base.toNat + encoded.text.size ≤ 2 ^ 64 := by
      have := hCanon.below47.2.2; omega
    exact step_rip_inText sip.driver hbase64 hstep
  runTo_framePreserved _ _ _ _ hrun :=
    IxCC.Ring0.runTo_framePreserved hrun
  initCall_frame k w mem' hinit addr hunm := by
    have hOk : linked.driver.Ok encoded.text.size := hdriver ▸ hCanon.toOk
    have h := (initCall_preserves_unmapped hOk hinit).2.2 addr (hdriver ▸ hunm)
    simpa [hdriver] using h
  rootCall_frame r ns bytes k w mem' hroot addr hunm := by
    have hOk : linked.driver.Ok encoded.text.size := hdriver ▸ hCanon.toOk
    exact (rootCall_preserves_unmapped hOk hroot).2.2 addr (hdriver ▸ hunm)
  session_frame drop inputs bytes k output hcalls := by
    let s : X86.DriverSession.Session := ⟨linked, drop⟩
    have hs : s.linked.driver = sip.driver := hdriver
    have hCanon' : s.linked.driver.CanonicalOk encoded.text.size := hs ▸ hCanon
    have hOk' : s.linked.driver.Ok encoded.text.size := hCanon'.toOk
    refine ⟨?_, ?_, ?_⟩
    · intro addr hunm
      exact (session_runCalls_preserves_unmapped (s := s) hOk' hcalls).1 addr (hs ▸ hunm)
    · intro addr htext
      exact text_preserved_of_canonicalOk (s := s) hCanon' hcalls (hs ▸ htext)
    · intro kpt hkpt
      exact kernelTablesPreserved_of_session_runCalls (s := s) hOk' (hs ▸ hkpt) hcalls

/-- Single-pass `Ring0Sip.verifyProgram` is logically equivalent to the certificate being
along the policy's standard route, `CompileClaim.verifyProgramRc`, and
`sip.driver.checkCanonical` on `sip.verifiedTextSize? P`. -/
theorem verifyProgramRing0Sip_iff (sip : Ring0Sip) (P : Src.Program) :
    sip.verifyProgram P = true ↔
      sip.rc.route = sip.claim.policy.stdRoute ∧
      CompileClaim.verifyProgramRc sip.cfg P sip.claim sip.rc = true ∧
      (match sip.verifiedTextSize? P with
       | some textSize => sip.driver.checkCanonical textSize
       | none => false) = true := by
  unfold Ring0Sip.verifyProgram Ring0Sip.verifyProgramWithTextSize?
    CompilePolicy.stdRoute Ring0Sip.verifiedTextSize?
  cases hpol : sip.claim.policy with
  | immortal =>
    simp only
    cases hrc : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases sip.claim.checkWellFormed <;> simp
    | plain cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : sip.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == sip.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.run sip.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkImmortalRoot a.src root &&
                  (root.params == sip.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == sip.claim.elfHash) &&
                  Xv.Select.programAllowsIsa sip.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]
  | zeroRc =>
    simp only
    cases hrc : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases sip.claim.checkWellFormed <;> simp
    | plain cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : sip.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == sip.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.runWithContracts sip.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkImmortalRoot a.src root &&
                  (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) &&
                  (root.params == sip.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.object == sip.claim.elfHash) &&
                  Xv.Select.programAllowsIsa sip.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]
  | plainRc =>
    simp only
    cases hrc : sip.rc with
    | plain _ | opt _ | rcOpt _ =>
      simp only [Recheck.RouteCert.route, reduceCtorEq, false_and, iff_false]
      rcases P.roots.head? with _ | ⟨_, _⟩ <;> cases sip.claim.checkWellFormed <;> simp
    | rc cert =>
      simp only [Recheck.RouteCert.route, true_and]
      unfold CompileClaim.verifyProgramRc
      simp only [hpol]
      cases hwf : sip.claim.checkWellFormed
      · simp
      · simp only [Bool.true_and, ite_true]
        cases hhead : P.roots.head? with
        | none => simp
        | some pair =>
          rcases pair with ⟨rootAddr, rootId⟩
          simp only
          by_cases htarget : (rootAddr == sip.claim.target) = true
          · simp only [htarget, ite_true]
            cases hrun : Recheck.RcReplay.runUnified sip.cfg P cert with
            | error _ => simp
            | ok a =>
              simp only
              cases hahead : a.roots.head? with
              | none => simp
              | some root =>
                simp only
                cases hcond : (CompileClaim.checkPlainRcRoot a.front.src root &&
                  (root.params == sip.claim.abiArity) &&
                  (Ixon.Address.blake3Pure a.backend.object == sip.claim.elfHash) &&
                  Xv.Select.programAllowsIsa sip.cfg.requireIsa a.backend.program) <;> simp
          · simp [htarget]

/-- **End-to-End Ring-0 Certified-Compilation Admission Theorem (`verifyRing0Sip_sound`)**:
Any `Ring0Sip` that passes `sip.verifyProgram P = true` (under `.immortal`,
`.zeroRc`, or `.plainRc` policy) satisfies the non-vacuous `AdmittedRing0Sip sip P`
.
It holds for every `P`; that the check runs within an 8 MiB stack assumes
`P` came from ingress (`Recheck.run`'s precondition). -/
theorem verifyRing0Sip_sound {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true) :
    AdmittedRing0Sip sip P := by
  obtain ⟨hroute, hclaimVer, hcanonCheck⟩ := (verifyProgramRing0Sip_iff sip P).mp hver
  unfold AdmittedRing0Sip
  cases hpol : sip.claim.policy with
  | immortal =>
    cases hcert : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
    | plain cert =>
      obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrun, hfront, hahead,
        hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩ :=
        CompileClaim.verifyProgramRc_immortal_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
      simp only [Ring0Sip.verifiedTextSize?, hpol, hcert, hrun] at hcanonCheck
      have hCanon : sip.driver.CanonicalOk a.backend.encoded.text.size :=
        (X86.Driver.checkCanonical_iff sip.driver _).mp hcanonCheck
      obtain ⟨_, _, _, _, hemit, _⟩ := Recheck.run_parts hrun
      obtain ⟨input, hem⟩ := Backend.emit_parts hemit
      have hstream : ∃ plan, X86.StreamCompact.Valid a.backend.checked.program plan a.backend.encoded :=
        ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩
      have hsemD := hsem sip.driver hCanon.toOk
      exact ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrun, hfront, hahead,
        hnatParams, hty, htyOk, hparams, hhash, hcov, hCanon, hsemD.1,
        ring0Safety_of_parts rfl hCanon hhash hstream hsemD.2⟩
  | zeroRc =>
    cases hcert : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
    | plain cert =>
      obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrunC, hrun, hfront,
        hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, -, hcov, hsem⟩ :=
        CompileClaim.verifyProgramRc_zeroRc_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
      simp only [Ring0Sip.verifiedTextSize?, hpol, hcert, hrunC] at hcanonCheck
      have hCanon : sip.driver.CanonicalOk a.backend.encoded.text.size :=
        (X86.Driver.checkCanonical_iff sip.driver _).mp hcanonCheck
      obtain ⟨_, _, _, _, hemit, _⟩ := Recheck.run_parts hrun
      obtain ⟨input, hem⟩ := Backend.emit_parts hemit
      have hstream : ∃ plan, X86.StreamCompact.Valid a.backend.checked.program plan a.backend.encoded :=
        ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩
      have hsemD := hsem sip.driver hCanon.toOk
      exact ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrunC, hrun, hfront,
        hrcPol, hcheckMap, hahead, hnatParams, hty, htyOk, hparams, hhash, hcov, hCanon,
        hsemD.1, hsemD.2.1,
        ring0Safety_of_parts rfl hCanon hhash hstream hsemD.2.2⟩
  | plainRc =>
    cases hcert : sip.rc with
    | plain _ | opt _ | rcOpt _ =>
      simp [hcert, hpol, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
    | rc cert =>
      obtain ⟨a, rootId, root, sig, ty, hwf, hhead, hrun, hfront, hahead,
        hnatParams, hty, hparams, hhash, -, hcov, hsem⟩ :=
        CompileClaim.verifyProgramRc_plainRc_sound_std hpol (by rw [hcert] at hclaimVer; exact hclaimVer)
      simp only [Ring0Sip.verifiedTextSize?, hpol, hcert, hrun] at hcanonCheck
      have hCanon : sip.driver.CanonicalOk a.backend.encoded.text.size :=
        (X86.Driver.checkCanonical_iff sip.driver _).mp hcanonCheck
      obtain ⟨_, _, _, _, _, hemit, _⟩ := Recheck.RcReplay.runUnified_parts hrun
      obtain ⟨input, hem⟩ := Backend.emit_parts hemit
      have hstream : ∃ plan, X86.StreamCompact.Valid a.backend.checked.program plan a.backend.encoded :=
        ⟨a.backend.plan, hem.encoded ▸ hem.stream⟩
      have hsemD := hsem sip.driver hCanon.toOk
      exact ⟨cert, a, rootId, root, sig, ty, hwf, hhead, rfl, hrun, hfront, hahead,
        hnatParams, hty, hparams, hhash, hcov, hCanon, hsemD.1,
        ring0Safety_of_parts rfl hCanon hhash hstream hsemD.2⟩

theorem verifyProgramRing0Sip_sound {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true) :
    AdmittedRing0Sip sip P :=
  verifyRing0Sip_sound hver

/-- **Byte-Level Ring-0 Certified-Compilation Admission Theorem (`verifyBytesRing0Sip_sound`)**:
Any `Ring0Sip` that passes `sip.verifyBytes envBytes equations = true` yields an ingested
`Recheck.Input` whose environment root and role-table address are the claim's, with the
certified kernel's acceptance of the whole environment (`Src.KernelFront.accept`: its tiered
entry ran on exactly the envelope's binding section, records and blobs, and accepted them),
`inp.program` built by `Src.Ingress.readConsts`
from the records of `inp.env` the seeds reach (`Src.Ingress.reach`) and the selected roots,
with the pins of the kernel's admitted table, and read
against the kernel's reading (`Recheck.ingressHints_parts`), and canonical relevance (`Stage A`):
the certificate's table passes `Src.Table.ofCert` and its annotation is exactly
`inp.kernel.annotateChecked { inp.program with table }` (`Recheck.checkCanonicalRelevance_iff`,
for the certificate `sip.rc`). Its program satisfies
the non-vacuous `AdmittedRing0Sip sip inp.program`.
As for `CompileClaim.verifyBytes_*_sound`, these facts bind `a.src` to
`(inp.env, cert.table)`; they do not relate it semantically to `inp.program` (open item S6 in
`IxCC/docs/certification-design.md`). -/
theorem verifyBytesRing0Sip_sound {sip : Ring0Sip} {envBytes : ByteArray}
    {hints : Src.Hints}
    (hver : sip.verifyBytes envBytes hints = true) :
    ∃ inp : Recheck.Input,
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH sip.cfg hints sip.claim.target) = .ok inp ∧
      Ixon.V3.decodeAnonymousEnv envBytes = .ok inp.env ∧
      Src.KernelFront.accept inp.env Src.KernelFront.defaultLimits = .ok inp.kernel.acc ∧
      Src.KernelFront.AcceptedFrom inp.env Src.KernelFront.defaultLimits inp.kernel.acc ∧
      Ix.Kernel.Admission.checkBytesTieredUsing (Src.KernelFront.preludeSource inp.kernel.acc.pre)
        Src.KernelFront.hash inp.kernel.acc.binding inp.kernel.acc.limits inp.kernel.acc.records
        inp.kernel.acc.blobs inp.kernel.acc.hints.lookup = .ok (inp.kernel.acc.env, inp.kernel.acc.tier) ∧
      Src.KernelFront.Reading.build inp.kernel.acc inp.program = .ok inp.kernel.rd ∧
      inp.kernel.fe = Ix.Kernel.mkFEnv inp.kernel.acc.env ∧
      (∃ chosen records rawProg,
        Recheck.selectRoots hints.roots
          (CompileClaim.selectTargetRootsH sip.cfg hints sip.claim.target) = .ok chosen ∧
        chosen.isEmpty = false ∧
        Src.Ingress.reach inp.env (Src.Ingress.Seeds.of hints
          (Src.KernelFront.pinsOfTable inp.kernel.acc.table)) = .ok records ∧
        Src.Ingress.readConsts inp.env records (chosen.map (·.1)) = .ok rawProg ∧
        inp.program = { rawProg with
          known := Src.Pinned.known
            { rawProg with known := { pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table } } }) ∧
      inp.env.root = sip.claim.env ∧
      inp.env.bindingAddress = sip.claim.roleTable ∧
      (∃ (tc : Src.Table.TableCert)
         (cl : CompileClaim.ClosureAccepted inp sip.claim.target tc Src.KernelFront.defaultLimits),
        sip.rc.table = tc ∧
        CompileClaim.checkSeedClosure inp sip.claim.target tc Src.KernelFront.defaultLimits = .ok cl ∧
        Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
          Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
        CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
        CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
          (Recheck.modeCheckEqns inp.hints) = .ok ()) ∧
      Recheck.checkCanonicalRelevance sip.cfg inp sip.rc.table sip.rc.relevance = true ∧
      CompileClaim.checkDefAssertsRc sip.cfg inp sip.rc = true ∧
      (match sip.claim.policy with
       | .immortal | .zeroRc =>
         ∃ (cert : Recheck.Cert) (table : Src.Table),
           sip.rc = .plain cert ∧
           Src.Table.ofCert sip.cfg.table inp.program cert.table = .ok table ∧
           inp.kernel.annotateChecked { inp.program with table } = .ok cert.relevance
       | .plainRc =>
         ∃ (cert : Recheck.RcReplay.Cert) (table : Src.Table),
           sip.rc = .rc cert ∧
           Src.Table.ofCert sip.cfg.table inp.program cert.base.table = .ok table ∧
           inp.kernel.annotateChecked { inp.program with table } = .ok cert.base.relevance) ∧
      AdmittedRing0Sip sip inp.program := by
  unfold Ring0Sip.verifyBytes at hver
  cases hing : Recheck.ingressHints envBytes hints
      (CompileClaim.selectTargetRootsH sip.cfg hints sip.claim.target) with
  | error _ => simp [hing] at hver
  | ok inp =>
    simp only [hing, Bool.and_eq_true, beq_iff_eq] at hver
    obtain ⟨⟨⟨⟨⟨henvRoot, hrole⟩, hseed⟩, hcanon⟩, hasserts⟩, hprog⟩ := hver
    obtain ⟨hdec, hacc, hfrom, htier, hrd, hfe, hingProg⟩ := Recheck.ingressHints_parts hing
    rw [Recheck.decodeEnvAt_defaultLimits] at hdec
    have hkf4 :
        ∃ (tc : Src.Table.TableCert)
          (cl : CompileClaim.ClosureAccepted inp sip.claim.target tc Src.KernelFront.defaultLimits),
          sip.rc.table = tc ∧
          CompileClaim.checkSeedClosure inp sip.claim.target tc Src.KernelFront.defaultLimits = .ok cl ∧
          Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
            Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
          CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
          CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
            (Recheck.modeCheckEqns inp.hints) = .ok () := by
      cases hcl : CompileClaim.checkSeedClosure inp sip.claim.target sip.rc.table
          Src.KernelFront.defaultLimits with
      | error _ => rw [hcl] at hseed; cases hseed
      | ok cl =>
        exact ⟨sip.rc.table, cl, rfl, hcl, cl.accepted, cl.tableRestricted, cl.modesOk⟩
    have hadm : AdmittedRing0Sip sip inp.program := verifyRing0Sip_sound hprog
    have hann :
        (match sip.claim.policy with
         | .immortal | .zeroRc =>
           ∃ (cert : Recheck.Cert) (table : Src.Table),
             sip.rc = .plain cert ∧
             Src.Table.ofCert sip.cfg.table inp.program cert.table = .ok table ∧
             inp.kernel.annotateChecked { inp.program with table } = .ok cert.relevance
         | .plainRc =>
           ∃ (cert : Recheck.RcReplay.Cert) (table : Src.Table),
             sip.rc = .rc cert ∧
             Src.Table.ofCert sip.cfg.table inp.program cert.base.table = .ok table ∧
             inp.kernel.annotateChecked { inp.program with table } =
               .ok cert.base.relevance) := by
      have hadm' := hadm
      unfold AdmittedRing0Sip at hadm'
      cases hpol : sip.claim.policy <;> simp only [hpol] at hadm' ⊢
      · obtain ⟨cert, _, _, _, _, _, _, _, hcert, -⟩ := hadm'
        simp only [hcert] at hcanon
        obtain ⟨table, htab, hann⟩ :=
          (Recheck.checkCanonicalRelevance_iff sip.cfg inp cert.table cert.relevance).mp hcanon
        exact ⟨cert, table, hcert, htab, hann⟩
      · obtain ⟨cert, _, _, _, _, _, _, _, hcert, -⟩ := hadm'
        simp only [hcert] at hcanon
        obtain ⟨table, htab, hann⟩ :=
          (Recheck.checkCanonicalRelevance_iff sip.cfg inp cert.table cert.relevance).mp hcanon
        exact ⟨cert, table, hcert, htab, hann⟩
      · obtain ⟨cert, _, _, _, _, _, _, _, hcert, -⟩ := hadm'
        simp only [hcert] at hcanon
        obtain ⟨table, htab, hann⟩ :=
          (Recheck.checkCanonicalRelevance_iff sip.cfg inp cert.base.table
            cert.base.relevance).mp hcanon
        exact ⟨cert, table, hcert, htab, hann⟩
    exact ⟨inp, rfl, hdec, hacc, hfrom, htier, hrd, hfe, hingProg, henvRoot, hrole,
      hkf4, hcanon, hasserts, hann, hadm⟩

/-- What a SIP's certificate determines on `P`: the checked source, its `view` and
`GoesWrong`, the checked stream and the linked object. -/
structure Ring0Artifact where
  /-- The inputs the end-to-end theorems cover (`Recheck.Covered`). -/
  Covered : (Nat × List Nat) → Prop
  checkedProg : CheckedProgram
  view : Nat → Option Obs → Option (Option Obs)
  GoesWrong : (Nat × List Nat) → Prop
  program : X86.Program
  encoded : X86.Encode.Output
  linked : X86.Linked

/-- The artifact `sip`'s certificate determines on `P` under its policy, or `none`
when the certificate does not parse or replay. Being a function of `sip` and `P`,
it leaves none of these objects to an existential. -/
noncomputable def Ring0Sip.artifact? (sip : Ring0Sip) (P : Src.Program) : Option Ring0Artifact :=
  match sip.claim.policy with
  | .immortal =>
    match sip.rc with
    | .plain cert =>
      match Recheck.run sip.cfg P cert with
      | .ok a => some ⟨a.front.Covered cert, ⟨a.src, a.checked⟩, a.front.view, a.front.GoesWrong,
          a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩
      | .error _ => none
    | _ => none
  | .zeroRc =>
    match sip.rc with
    | .plain cert =>
      match Recheck.runWithContracts sip.cfg P cert with
      | .ok a => some ⟨a.front.Covered cert, ⟨a.src, a.checked⟩, a.front.view, a.front.GoesWrong,
          a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩
      | .error _ => none
    | _ => none
  | .plainRc =>
    match sip.rc with
    | .rc cert =>
      match Recheck.RcReplay.runUnified sip.cfg P cert with
      | .ok a => some ⟨a.front.Covered cert, ⟨a.front.src, a.front.checked⟩, a.front.view, a.front.GoesWrong,
          a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩
      | .error _ => none
    | _ => none

/-- The guarantees an admitted SIP's artifact carries:
1. **No model faults, with no `.ok` premise.** On a covered (`Covered i`:
   `Recheck.Covered`), source-safe input (`¬ GoesWrong i`), `¬ (Lang.run linked i k).GoesWrong` at every clock `k`.
2. **Source value refinement.** Whenever `Lang.run linked i k = .ok w` on such an
   input, the source produces a value `v` with `view i.1 (Lang.obs v) = some w`.
3. **Conditional frames.** A `rootCall` that returns `.ok` preserves every byte of a
   disjoint peer, and a `Session.runCalls` that returns `.ok` preserves any disjoint
   `KernelRegionLayout`; these hold for any object under a driver with
   `CanonicalOk`. The `runTo` conjunct holds for any bytes and any driver
   (`runTo_framePreserved`). Neither says the runs do not fault; for one call on
   a source-safe input that is `admittedRing0Sip_call_frame`. -/
def Ring0Artifact.Safe (A : Ring0Artifact) (sip : Ring0Sip) : Prop :=
  A.linked.driver = sip.driver ∧
  sip.driver.CanonicalOk A.encoded.text.size ∧
  Ixon.Address.blake3Pure A.linked.object = sip.claim.elfHash ∧
  (∃ plan, X86.StreamCompact.Valid A.program plan A.encoded) ∧
  (∀ (i : Nat × List Nat), A.Covered i → ¬ A.GoesWrong i →
    (∀ k, ¬ (Lang.run A.linked i k).GoesWrong) ∧
    (∀ k w, Lang.run A.linked i k = .ok w →
      ∃ k' v, Lang.run A.checkedProg i k' = .ok v ∧
        A.view i.1 (Lang.obs v) = some w)) ∧
  (∀ stop fuel state final,
    X86.ObjectEval.runTo A.encoded.text sip.driver.base stop fuel state = .ok final →
    FramePreserved state.core.memory final.core.memory) ∧
  (∀ (D_peer : X86.Driver), DisjointDrivers sip.driver D_peer →
    ∀ r ns bytes k w mem', A.linked.rootCall r ns bytes k = .ok (w, mem') →
      ∀ addr, D_peer.mapped addr = true → mem'.readByte addr = bytes addr) ∧
  (∀ (kpt : KernelRegionLayout), kpt.DisjointFromDriver sip.driver →
    ∀ (drop : String) inputs bytes k output,
      (X86.DriverSession.Session.mk A.linked drop).runCalls inputs bytes k = .ok output →
      kpt.Preserved bytes output.bytes)

theorem Ring0Artifact.safe_of_ring0Safety {sip : Ring0Sip} {A : Ring0Artifact}
    (hsafe : Ring0Safety sip A.Covered A.checkedProg A.view A.GoesWrong A.program A.encoded A.linked) :
    A.Safe sip := by
  refine ⟨hsafe.driver_eq, hsafe.canonicalOk, hsafe.elfHash_eq, hsafe.streamValid, ?_,
    hsafe.runTo_framePreserved, ?_, ?_⟩
  · intro i hcov hnotGW
    have hsem := hsafe.semantics i hcov
    refine ⟨hsem.2.1 hnotGW, ?_⟩
    intro k w hok
    rcases hsem.1 k w hok with hval | hgw
    · exact hval
    · exact False.elim (hnotGW hgw)
  · intro D_peer hdisj r ns bytes k w mem' hroot addr hpeer
    exact hsafe.rootCall_frame r ns bytes k w mem' hroot addr (hdisj.symm addr hpeer)
  · intro kpt hkpt drop inputs bytes k output hcalls
    exact (hsafe.session_frame drop inputs bytes k output hcalls).2.2 kpt hkpt

/-- **Admitted SIPs do not fault on source-safe inputs.**
A SIP passing `sip.verifyProgram P` has the artifact its certificate determines
(`Ring0Sip.artifact?`), and that artifact satisfies `Ring0Artifact.Safe`: on an
input with `¬ A.GoesWrong i`, the linked call from `cx_init` never faults or traps
in the model, at any clock. Nothing is said about an input on which the source
goes wrong, or about state carried between calls.

The objects are functions of `sip` and `P`, and the certificate in `sip` decides the
checked source, and so `GoesWrong`, only within what the front end accepts: its
relevance annotation must pass `Relevance.check` and `Relevance.checkCanonical`,
which `Recheck.front` runs on every program, and its table entries must pass
`Table.ofCert`. (A hostile retag of a program with no pinned identities, which
made `GoesWrong` hold, is refused: `IxCCTests.Recheck.Hostile.pinFree`.) No theorem
states that `GoesWrong` is the same for every certificate these checks accept;
`Ring0Sip.verifyBytes` also requires the annotation to be the canonical annotator's
output (Stage A). -/
theorem admittedRing0Sip_call_not_goesWrong {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true) :
    ∃ A : Ring0Artifact, sip.artifact? P = some A ∧ A.Safe sip := by
  have hadm := verifyRing0Sip_sound hver
  unfold AdmittedRing0Sip at hadm
  cases hpol : sip.claim.policy <;> rw [hpol] at hadm
  · rcases hadm with ⟨cert, a, _, _, _, _, _, _, hcert, hrun, _, _, _, _, _, _, _, _, _, _, hsafe⟩
    exact ⟨⟨a.front.Covered cert, ⟨a.src, a.checked⟩, a.front.view, a.front.GoesWrong,
        a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩,
      by simp only [Ring0Sip.artifact?, hpol, hcert, hrun],
      Ring0Artifact.safe_of_ring0Safety hsafe⟩
  · rcases hadm with
      ⟨cert, a, _, _, _, _, _, _, hcert, hrunC, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsafe⟩
    exact ⟨⟨a.front.Covered cert, ⟨a.src, a.checked⟩, a.front.view, a.front.GoesWrong,
        a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩,
      by simp only [Ring0Sip.artifact?, hpol, hcert, hrunC],
      Ring0Artifact.safe_of_ring0Safety hsafe⟩
  · rcases hadm with ⟨cert, a, _, _, _, _, _, _, hcert, hrun, _, _, _, _, _, _, _, _, _, hsafe⟩
    exact ⟨⟨a.front.Covered cert, ⟨a.front.src, a.front.checked⟩, a.front.view, a.front.GoesWrong,
        a.backend.checked.program, a.backend.encoded, a.linked sip.driver⟩,
      by simp only [Ring0Sip.artifact?, hpol, hcert, hrun],
      Ring0Artifact.safe_of_ring0Safety hsafe⟩

/-! ## 4. Multi-SIP Single-Address-Space Coexistence Theorems -/

/-- **Conditional Multi-SIP Single-Address-Space Frame Theorem (`multi_sip_frame`)**:
When two SIP sessions `s₁` and `s₂` satisfy `CoexistingSipPair` and execute in an
interleaved schedule (`s₁` runs -> `s₂` runs -> `s₁` runs again) in the same
shared byte address space:
1. Running `s₁` preserves every byte of `s₂.linked.driver.mapped`, every byte of
   `s₁`'s `.text`, and every byte of `kernelPageTables`.
2. Running `s₂` on `out₁.bytes` preserves every byte of `s₁.linked.driver.mapped`,
   every byte of `s₂`'s `.text`, and every byte of `kernelPageTables`.
3. Resuming `s₁` on `out₂.bytes` preserves every byte of `s₂.linked.driver.mapped`
   from `out₂.bytes`, and `kernelPageTables` remains bit-for-bit identical to
   `bytes₀` across the entire three-stage schedule. -/
theorem multi_sip_frame {s₁ s₂ : X86.DriverSession.Session}
    {kernelPageTables : Word → Bool} {textSize₁ textSize₂ : Nat}
    (hco : CoexistingSipPair s₁.linked.driver s₂.linked.driver kernelPageTables textSize₁ textSize₂)
    {inputs₁ inputs₂ inputs₃ : List X86.DriverSession.Input}
    {bytes₀ : Word → UInt8} {k₁ k₂ k₃ : Nat}
    {out₁ out₂ out₃ : X86.DriverSession.Output}
    (hrun₁ : s₁.runCalls inputs₁ bytes₀ k₁ = .ok out₁)
    (hrun₂ : s₂.runCalls inputs₂ out₁.bytes k₂ = .ok out₂)
    (hrun₃ : s₁.runCalls inputs₃ out₂.bytes k₃ = .ok out₃) :
    (∀ addr, s₂.linked.driver.mapped addr = true → out₁.bytes addr = bytes₀ addr) ∧
    (∀ addr, s₁.linked.driver.mapped addr = true → out₂.bytes addr = out₁.bytes addr) ∧
    (∀ addr, s₂.linked.driver.mapped addr = true → out₃.bytes addr = out₂.bytes addr) ∧
    (∀ addr, s₁.linked.driver.inText textSize₁ addr = true → out₁.bytes addr = bytes₀ addr) ∧
    (∀ addr, s₂.linked.driver.inText textSize₂ addr = true → out₂.bytes addr = out₁.bytes addr) ∧
    (∀ addr, s₁.linked.driver.inText textSize₁ addr = true → out₃.bytes addr = out₂.bytes addr) ∧
    (∀ addr, kernelPageTables addr = true →
      out₁.bytes addr = bytes₀ addr ∧
      out₂.bytes addr = bytes₀ addr ∧
      out₃.bytes addr = bytes₀ addr) := by
  have h1 := (session_runCalls_preserves_unmapped hco.ok₁.toOk hrun₁).1
  have h2 := (session_runCalls_preserves_unmapped hco.ok₂.toOk hrun₂).1
  have h3 := (session_runCalls_preserves_unmapped hco.ok₁.toOk hrun₃).1
  have hsymm := hco.disjoint.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro addr hm₂
    exact h1 addr (hsymm addr hm₂)
  · intro addr hm₁
    exact h2 addr (hco.disjoint addr hm₁)
  · intro addr hm₂
    exact h3 addr (hsymm addr hm₂)
  · intro addr ht₁
    exact text_preserved_of_canonicalOk hco.ok₁ hrun₁ ht₁
  · intro addr ht₂
    exact text_preserved_of_canonicalOk hco.ok₂ hrun₂ ht₂
  · intro addr ht₁
    exact text_preserved_of_canonicalOk hco.ok₁ hrun₃ ht₁
  · intro addr hk
    have hk1 := h1 addr (hco.kernel₁ addr hk)
    have hk2 := (h2 addr (hco.kernel₂ addr hk)).trans hk1
    have hk3 := (h3 addr (hco.kernel₁ addr hk)).trans hk2
    exact ⟨hk1, hk2, hk3⟩

/-- Word-level corollary of `multi_sip_frame`: any aligned 64-bit word
region (`WordRegion.Layout`) inside `s₂.linked.driver.mapped` or inside
`kernelPageTables` has all of its 64-bit words preserved when `s₁` runs. -/
theorem multi_sip_wordRegion_preserved {s₁ s₂ : X86.DriverSession.Session}
    {kernelPageTables : Word → Bool} {textSize₁ textSize₂ : Nat}
    (hco : CoexistingSipPair s₁.linked.driver s₂.linked.driver kernelPageTables textSize₁ textSize₂)
    {inputs₁ : List X86.DriverSession.Input} {bytes₀ : Word → UInt8} {k₁ : Nat}
    {out₁ : X86.DriverSession.Output}
    (hrun₁ : s₁.runCalls inputs₁ bytes₀ k₁ = .ok out₁)
    {layout₂ layoutK : X86.WordRegion.Layout}
    (hsub₂ : ∀ addr, layout₂.allowed addr = true → s₂.linked.driver.mapped addr = true)
    (hsubK : ∀ addr, layoutK.allowed addr = true → kernelPageTables addr = true) :
    (∀ slot < layout₂.slots,
      (⟨out₁.bytes, s₂.linked.driver.mapped, s₂.linked.driver.mapped⟩ : Memory).read64 (layout₂.address slot) =
      (⟨bytes₀, s₂.linked.driver.mapped, s₂.linked.driver.mapped⟩ : Memory).read64 (layout₂.address slot)) ∧
    (∀ slot < layoutK.slots,
      (⟨out₁.bytes, kernelPageTables, fun _ => false⟩ : Memory).read64 (layoutK.address slot) =
      (⟨bytes₀, kernelPageTables, fun _ => false⟩ : Memory).read64 (layoutK.address slot)) := by
  have h1 := (session_runCalls_preserves_unmapped hco.ok₁.toOk hrun₁).1
  have hdisj₂ : ExternalDisjoint s₁.linked.driver layout₂ :=
    fun addr ha => hco.disjoint.symm addr (hsub₂ addr ha)
  have hdisjK : ExternalDisjoint s₁.linked.driver layoutK :=
    fun addr ha => hco.kernel₁ addr (hsubK addr ha)
  exact ⟨fun slot hslot => external_read64_preserved hdisj₂ h1 hslot,
         fun slot hslot => external_read64_preserved hdisjK h1 hslot⟩

/-- **Conditional $N$-SIP Single-Address-Space Frame Theorem (`pairwiseDisjointSips_frame`)**:
In a `PairwiseDisjointSips` family of $N$ SIPs, executing any SIP $i$ preserves
the private heap and stack (`sips[j].mapped`) of every peer SIP $j \ne i$ as well
as `kernelPageTables` bit-for-bit. -/
theorem pairwiseDisjointSips_frame {sips : List X86.Driver}
    {kernelPageTables : Word → Bool}
    (hfamily : PairwiseDisjointSips sips kernelPageTables)
    {i : Nat} (hi : i < sips.length)
    {s : X86.DriverSession.Session} (hs : s.linked.driver = sips[i])
    {textSize : Nat} (hOk : sips[i].Ok textSize)
    {inputs : List X86.DriverSession.Input} {bytes : Word → UInt8}
    {k : Nat} {output : X86.DriverSession.Output}
    (hrun : s.runCalls inputs bytes k = .ok output) :
    (∀ (j : Nat) (hj : j < sips.length), i ≠ j →
      ∀ addr, sips[j].mapped addr = true → output.bytes addr = bytes addr) ∧
    (∀ addr, kernelPageTables addr = true → output.bytes addr = bytes addr) := by
  have hOk' : s.linked.driver.Ok textSize := hs ▸ hOk
  have hunm := (session_runCalls_preserves_unmapped hOk' hrun).1
  refine ⟨?_, ?_⟩
  · intro j hj hne addr hmj
    have hdisj := (hfamily.1 i j hi hj hne).symm addr hmj
    exact hunm addr (hs ▸ hdisj)
  · intro addr hk
    have hmem : sips[i] ∈ sips := List.getElem_mem hi
    have hdisj := hfamily.2 sips[i] hmem addr hk
    exact hunm addr (hs ▸ hdisj)

/-- **Admitted SIP Step/Run Frame Theorem**:
For any SIP passing `sip.verifyProgram P = true`, its unique artifact `A`
(`sip.artifact? P = some A`) satisfies `FramePreserved` across any single step
and any multi-step `runTo` execution that does not fault. Both frame conjuncts
are facts of the byte model that hold for any bytes (`byteEval_step_framePreserved`,
`runTo_framePreserved`); they add nothing about admission. What admission adds,
that a call's byte runs do not fault on a source-safe input, is
`admittedRing0Sip_call_frame`. -/
theorem admittedRing0Sip_step_frame {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true) :
    ∃ A : Ring0Artifact,
      sip.artifact? P = some A ∧
      A.Safe sip ∧
      (∀ state next,
        X86.ByteEval.step A.encoded.text sip.driver.base state = .ok next →
        FramePreserved state.core.memory next.core.memory) ∧
      (∀ stop fuel state final,
        X86.ObjectEval.runTo A.encoded.text sip.driver.base stop fuel state = .ok final →
        FramePreserved state.core.memory final.core.memory) := by
  obtain ⟨A, hart, hsafe⟩ := admittedRing0Sip_call_not_goesWrong hver
  exact ⟨A, hart, hsafe,
    fun _ _ hstep => byteEval_step_framePreserved hstep,
    hsafe.2.2.2.2.2.1⟩

/-- The byte run of the exported call `name` from `core₀` (the `runTo` inside
`ObjectEval.call`), at clock `k`: the object has a text section, the symbol and
a readable return slot, the run reaches clock `k` or the return address without
a byte-machine fault, and the state it reaches leaves every byte that
`core₀.memory` does not mark writable unchanged (`FramePreserved`). -/
def CallRunsInFrame (bytes : ByteArray) (name : String) (base : Word) (core₀ : Core)
    (flags : X86.ByteEval.Flags) (k : Nat) : Prop :=
  ∃ (text : ByteArray) (offset : Nat) (retAddr : Word) (final : X86.ByteEval.State),
    X86.ELFRead.text? bytes = some text ∧
    X86.ELF.symbol? bytes name = some offset ∧
    core₀.memory.read64? (core₀.readReg .rsp) = .ok retAddr ∧
    X86.ObjectEval.runTo text base retAddr k ⟨core₀, base + UInt64.ofNat offset, flags⟩ =
      .ok final ∧
    FramePreserved core₀.memory final.core.memory

/-- A call that is not `stuck` ran its bytes without a fault, in its frame. -/
theorem callRunsInFrame_of_ne_stuck {bytes : ByteArray} {name : String} {base : Word}
    {core₀ : Core} {flags : X86.ByteEval.Flags} {k : Nat}
    (h : X86.ObjectEval.call bytes name base core₀ flags k ≠ .stuck) :
    CallRunsInFrame bytes name base core₀ flags k := by
  unfold X86.ObjectEval.call at h
  cases h1 : X86.ELFRead.text? bytes with
  | none => rw [h1] at h; exact absurd rfl h
  | some text =>
    rw [h1] at h
    cases h2 : X86.ELF.symbol? bytes name with
    | none => rw [h2] at h; exact absurd rfl h
    | some offset =>
      rw [h2] at h
      cases h3 : core₀.memory.read64? (core₀.readReg .rsp) with
      | error _ => rw [h3] at h; exact absurd rfl h
      | ok retAddr =>
        rw [h3] at h
        simp only at h
        cases hrun : X86.ObjectEval.runTo text base retAddr k
            ⟨core₀, base + UInt64.ofNat offset, flags⟩ with
        | error _ => rw [hrun] at h; exact absurd rfl h
        | ok final =>
          exact ⟨text, offset, retAddr, final, h1, h2, h3, hrun,
            runTo_framePreserved hrun⟩

/-- A linked call on in-range arguments that is not `stuck`: neither `cx_init`'s
call nor, after it returns, the root's call is `stuck`. -/
theorem linked_call_ne_stuck {L : X86.Linked} {r : X86.Linked.Root} {ns : List Nat} {k : Nat}
    (hns : ∀ n ∈ ns, n < 2 ^ 64) (h : L.call r ns k ≠ .stuck) :
    L.initCall k ≠ .stuck ∧ ∀ v, L.initCall k = .ok v → L.rootCall r ns v.2.bytes k ≠ .stuck := by
  have hall : ns.all (· < 2 ^ 64) = true := List.all_eq_true.2 fun n hn => decide_eq_true (hns n hn)
  unfold X86.Linked.call at h
  simp only [hall, ↓reduceIte] at h
  refine ⟨fun hs => h (by rw [hs]; rfl), fun v hv hs => h ?_⟩
  rw [hv, Result.bind_ok, hs]
  rfl

/-- A run of root `r` that does not go wrong made its call (on the first
`root.params` arguments) without it being `stuck`. -/
theorem linked_run_call_ne_stuck {L : X86.Linked} {r : Nat} {root : X86.Linked.Root}
    {ns : List Nat} {k : Nat} (hr : L.roots[r]? = some root) (hlen : root.params ≤ ns.length)
    (h : ¬ (Lang.run L (r, ns) k).GoesWrong) :
    L.call root (ns.take root.params) k ≠ .stuck := by
  rw [X86.Linked.lang_run] at h
  unfold X86.Linked.run at h
  simp only [hr] at h
  unfold Sem.entryRun at h
  intro hs
  by_cases heq : ns.length = root.params
  · simp only [heq, ↓reduceIte] at h
    rw [List.take_of_length_le (by omega)] at hs
    rw [hs] at h
    exact h trivial
  · have hlt : ¬ ns.length < root.params := by omega
    simp only [heq, hlt, ↓reduceIte, hs] at h
    exact h trivial

/-- **What admission buys for the frame of one call.** For a SIP passing
`sip.verifyProgram P`, its artifact `A` (`sip.artifact? P = some A`, with
`A.Safe sip`) satisfies, on every covered (`A.Covered`) source-safe input `(r, ns)`
(`¬ A.GoesWrong`)
whose root takes at most `ns.length` arguments and whose arguments fit a word,
at every clock `k`: `cx_init`'s byte run, and the root's byte run from the
bytes `cx_init` returns, reach clock `k` or return without a byte-machine fault,
and the state each reaches leaves every byte outside the call's writable map
unchanged (`CallRunsInFrame`). There is no `.ok` premise: the absence of a
fault comes from admission (`admittedRing0Sip_call_not_goesWrong`), and frame
preservation of a run without a fault is the model's (`runTo_framePreserved`,
which holds for any bytes). It covers one call from `cx_init`, not a session,
and the model, not the hardware (`Ring0.lean`'s hardware assumptions). -/
theorem admittedRing0Sip_call_frame {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true) :
    ∃ A : Ring0Artifact, sip.artifact? P = some A ∧ A.Safe sip ∧
      ∀ (r : Nat) (root : X86.Linked.Root) (ns : List Nat),
        A.linked.roots[r]? = some root → root.params ≤ ns.length → (∀ n ∈ ns, n < 2 ^ 64) →
        A.Covered (r, ns) → ¬ A.GoesWrong (r, ns) → ∀ k,
          CallRunsInFrame A.linked.object A.linked.init sip.driver.base
              (sip.driver.core [sip.driver.size, sip.driver.budget] sip.driver.initBytes)
              sip.driver.flags k ∧
          ∀ w mem, A.linked.initCall k = .ok (w, mem) →
            CallRunsInFrame A.linked.object root.symbol sip.driver.base
              (sip.driver.core ((ns.take root.params).map UInt64.ofNat) mem.bytes)
              sip.driver.flags k := by
  obtain ⟨A, hart, hsafe⟩ := admittedRing0Sip_call_not_goesWrong hver
  refine ⟨A, hart, hsafe, fun r root ns hr hlen hns hcov hsrc k => ?_⟩
  have hdrv : A.linked.driver = sip.driver := hsafe.1
  have hnot := (hsafe.2.2.2.2.1 (r, ns) hcov hsrc).1 k
  have hcall := linked_run_call_ne_stuck hr hlen hnot
  obtain ⟨hinit, hroot⟩ :=
    linked_call_ne_stuck (fun n hn => hns n (List.mem_of_mem_take hn)) hcall
  refine ⟨?_, fun w mem hok => ?_⟩
  · have := callRunsInFrame_of_ne_stuck hinit
    rw [hdrv] at this
    exact this
  · have := callRunsInFrame_of_ne_stuck (hroot (w, mem) hok)
    rw [hdrv] at this
    exact this

/-- **The view's rejections at an admitted SIP's root.** Under the immortal or
zero-RC policy, the artifact a SIP passing `sip.verifyProgram P` is admitted
with goes wrong at its claim's root only if SrcEval gets stuck or traps, or
returns a result off the shape the root's declared type describes, or (pinned
`Bool` result) a pinned `Bool` constructor has no row
(`Recheck.RootWrongOffShape`, `CompileClaim.verifyProgram_immortal_rootShape`). -/
theorem verifyRing0Sip_rootShape {sip : Ring0Sip} {P : Src.Program}
    (hver : sip.verifyProgram P = true)
    (hpol : sip.claim.policy = .immortal ∨ sip.claim.policy = .zeroRc) :
    ∃ (cert : Recheck.Cert) (a : Recheck.Artifact) (root : Recheck.Root),
      sip.rc = .plain cert ∧
      Recheck.run sip.cfg P cert = .ok a ∧
      a.roots.head? = some root ∧
      CompileClaim.checkImmortalRoot a.src root = true ∧
      Recheck.RootWrongOffShape a root := by
  obtain ⟨hroute, hclaim, hcanonCheck⟩ := (verifyProgramRing0Sip_iff sip P).mp hver
  rcases hpol with h | h
  · cases hcert : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp [hcert, h, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
    | plain cert =>
      obtain ⟨a, root, hrun, hahead, hok, hwrong⟩ :=
        CompileClaim.verifyProgramRc_immortal_rootShape_std h (by rw [hcert] at hclaim; exact hclaim)
      exact ⟨cert, a, root, rfl, hrun, hahead, hok, hwrong⟩
  · cases hcert : sip.rc with
    | opt _ | rc _ | rcOpt _ =>
      simp [hcert, h, Recheck.RouteCert.route, CompilePolicy.stdRoute] at hroute
    | plain cert =>
      obtain ⟨a, root, hrun, hahead, hok, hwrong⟩ :=
        CompileClaim.verifyProgramRc_zeroRc_rootShape_std h (by rw [hcert] at hclaim; exact hclaim)
      exact ⟨cert, a, root, rfl, hrun, hahead, hok, hwrong⟩

/-- **Admitted Two-SIP Coexistence & Frame Theorem**:
Connecting `sip₁.verifyProgram P₁ = true` and `sip₂.verifyProgram P₂ = true`
with `DisjointDrivers sip₁.driver sip₂.driver` and `DisjointFromKernel` directly
to `CoexistingSipPair` and `multi_sip_frame`. -/
theorem admittedRing0Sip_multi_sip_frame {sip₁ sip₂ : Ring0Sip} {P₁ P₂ : Src.Program}
    {kernelPageTables : Word → Bool}
    (hver₁ : sip₁.verifyProgram P₁ = true)
    (hver₂ : sip₂.verifyProgram P₂ = true)
    (hdisj : DisjointDrivers sip₁.driver sip₂.driver)
    (hker₁ : DisjointFromKernel sip₁.driver kernelPageTables)
    (hker₂ : DisjointFromKernel sip₂.driver kernelPageTables) :
    ∃ (A₁ A₂ : Ring0Artifact),
      sip₁.artifact? P₁ = some A₁ ∧
      sip₂.artifact? P₂ = some A₂ ∧
      A₁.Safe sip₁ ∧
      A₂.Safe sip₂ ∧
      CoexistingSipPair A₁.linked.driver A₂.linked.driver kernelPageTables
        A₁.encoded.text.size A₂.encoded.text.size ∧
      ∀ (drop₁ drop₂ : String) (inputs₁ inputs₂ inputs₃ : List X86.DriverSession.Input)
        (bytes₀ : Word → UInt8) (k₁ k₂ k₃ : Nat)
        (out₁ out₂ out₃ : X86.DriverSession.Output),
        let s₁ : X86.DriverSession.Session := ⟨A₁.linked, drop₁⟩
        let s₂ : X86.DriverSession.Session := ⟨A₂.linked, drop₂⟩
        s₁.runCalls inputs₁ bytes₀ k₁ = .ok out₁ →
        s₂.runCalls inputs₂ out₁.bytes k₂ = .ok out₂ →
        s₁.runCalls inputs₃ out₂.bytes k₃ = .ok out₃ →
        (∀ addr, sip₂.driver.mapped addr = true → out₁.bytes addr = bytes₀ addr) ∧
        (∀ addr, sip₁.driver.mapped addr = true → out₂.bytes addr = out₁.bytes addr) ∧
        (∀ addr, sip₂.driver.mapped addr = true → out₃.bytes addr = out₂.bytes addr) ∧
        (∀ addr, sip₁.driver.inText A₁.encoded.text.size addr = true → out₁.bytes addr = bytes₀ addr) ∧
        (∀ addr, sip₂.driver.inText A₂.encoded.text.size addr = true → out₂.bytes addr = out₁.bytes addr) ∧
        (∀ addr, sip₁.driver.inText A₁.encoded.text.size addr = true → out₃.bytes addr = out₂.bytes addr) ∧
        (∀ addr, kernelPageTables addr = true →
          out₁.bytes addr = bytes₀ addr ∧
          out₂.bytes addr = bytes₀ addr ∧
          out₃.bytes addr = bytes₀ addr) := by
  obtain ⟨A₁, hart₁, hsafe₁⟩ := admittedRing0Sip_call_not_goesWrong hver₁
  obtain ⟨A₂, hart₂, hsafe₂⟩ := admittedRing0Sip_call_not_goesWrong hver₂
  have hdrv₁ : A₁.linked.driver = sip₁.driver := hsafe₁.1
  have hdrv₂ : A₂.linked.driver = sip₂.driver := hsafe₂.1
  have hco : CoexistingSipPair A₁.linked.driver A₂.linked.driver kernelPageTables
      A₁.encoded.text.size A₂.encoded.text.size :=
    { ok₁ := hdrv₁ ▸ hsafe₁.2.1
      ok₂ := hdrv₂ ▸ hsafe₂.2.1
      disjoint := hdrv₁ ▸ hdrv₂ ▸ hdisj
      kernel₁ := hdrv₁ ▸ hker₁
      kernel₂ := hdrv₂ ▸ hker₂ }
  refine ⟨A₁, A₂, hart₁, hart₂, hsafe₁, hsafe₂, hco, ?_⟩
  intro drop₁ drop₂ inputs₁ inputs₂ inputs₃ bytes₀ k₁ k₂ k₃ out₁ out₂ out₃ s₁ s₂ hrun₁ hrun₂ hrun₃
  have hframe := multi_sip_frame (s₁ := s₁) (s₂ := s₂) hco hrun₁ hrun₂ hrun₃
  simpa [s₁, s₂, hdrv₁, hdrv₂] using hframe

end IxCC.Ring0
