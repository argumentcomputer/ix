import IxCC.X86.ExternStep

/-! Complete-text call and return effects, with bytewise return-slot
correspondence preserved across ordinary callee instructions and
certified `Terminator.externBlob` leaf blocks. -/

namespace IxCC.X86.Stream

attribute [local simp] pure Except.pure Functor.map Except.map bind Except.bind

/-- RIP and flag correspondence: outside an active `externBlob` terminator,
`machine.kernel = none` and `AtPC` holds; inside one, `state.rip` sits at
`blockOffset + instructionOffset + ks.relRip` and `ks.flags ⊑ state.flags`. -/
def AtPCKernel (program : Program) (base : Word) (pc : PC) (kernel : Option KernelState)
    (rip : Word) (flags : ByteEval.Flags) : Prop :=
  match kernel with
  | none => AtPC program base pc rip
  | some ks =>
      ∃ block, program.blocks[pc.block.toNat]? = some block ∧
        pc.offset.toNat = block.instructions.size ∧
        (∃ k, block.terminator = .externBlob k) ∧
        rip = base + UInt64.ofNat (blockOffset program pc.block.toNat + instructionOffset block block.instructions.size) + ks.relRip ∧
        Flags.le ks.flags flags

theorem AtPCKernel.block_info {program : Program} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    (h : AtPCKernel program base pc kernel rip flags) :
    ∃ block, program.blocks[pc.block.toNat]? = some block ∧ pc.offset.toNat ≤ block.instructions.size := by
  cases kernel with
  | none =>
      obtain ⟨_, mapped, _⟩ := h
      obtain ⟨block, found, bound, _⟩ := pcOffset_info mapped
      exact ⟨block, found, bound⟩
  | some ks =>
      obtain ⟨block, found, pos, _, _, _⟩ := h
      exact ⟨block, found, by omega⟩

theorem AtPCKernel.none_of_instr {program : Program} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block} {instr : Instr}
    (h : AtPCKernel program base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (hi : block.instructions[pc.offset.toNat]? = some instr) :
    kernel = none ∧ AtPC program base pc rip := by
  cases kernel with
  | none => exact ⟨rfl, h⟩
  | some ks =>
      obtain ⟨b, fb, pos, _, _, _⟩ := h
      rw [found] at fb; cases fb
      have hlt := (Array.getElem?_eq_some_iff.mp hi).1
      omega

theorem AtPCKernel.none_of_not_kernel {program : Program} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block}
    (h : AtPCKernel program base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (hnot : ∀ k, block.terminator ≠ .externBlob k) :
    kernel = none ∧ AtPC program base pc rip := by
  cases kernel with
  | none => exact ⟨rfl, h⟩
  | some ks =>
      obtain ⟨b, fb, _, ⟨k, hk⟩, _, _⟩ := h
      rw [found] at fb; cases fb
      exact absurd hk (hnot k)

theorem AtPCKernel.of_atPC {program : Program} {base : Word} {pc : PC}
    {rip : Word} {flags : ByteEval.Flags} (h : AtPC program base pc rip) :
    AtPCKernel program base pc none rip flags := h

theorem AtPCKernel.at_kernel {program : Program} {base : Word} {pc : PC}
    {kernel : Option KernelState} {rip : Word} {flags : ByteEval.Flags}
    {block : Block} {k : ExternBlob}
    (h : AtPCKernel program base pc kernel rip flags)
    (found : program.blocks[pc.block.toNat]? = some block)
    (pos : pc.offset.toNat = block.instructions.size)
    (_hterm : block.terminator = .externBlob k) :
    let ks := kernel.getD { relRip := 0, flags := {} }
    rip = base + UInt64.ofNat (blockOffset program pc.block.toNat + instructionOffset block block.instructions.size) + ks.relRip ∧
    Flags.le ks.flags flags := by
  cases kernel with
  | none =>
      have addr := h.offset found (by omega)
      rw [pos] at addr
      exact ⟨by simpa using addr, Flags.le_empty flags⟩
  | some ks =>
      obtain ⟨b, fb, _, _, hrip, hfl⟩ := h
      rw [found] at fb; cases fb
      exact ⟨hrip, hfl⟩

structure Related (program : Program) (base : Word) (holes : Holes) (machine : Machine) (state : ByteEval.State) : Prop where
  core : CoreRelated program base holes machine.returns machine.core state.core
  running : machine.status = .running
  pc : AtPCKernel program base machine.pc machine.kernel state.rip state.flags

theorem linear_kernel (runtime : Runtime) (checked : Checked) (machine : Machine)
    (instruction : Instr) (linear : Encode.linearInstruction instruction = true) :
    (executeInstr runtime checked instruction machine).kernel = machine.kernel := by
  cases instruction with
  | op o args =>
      simp only [executeInstr, Machine.afterRow]
      cases o.exec args machine.core {} with
      | error e => cases e <;> rfl
      | ok res =>
          simp only [Machine.advanceWith]
          cases machine.pc.next? <;> rfl
  | call _ | callRuntime _ | fused _ _ _ _ | chain _ _ | unwind _ =>
      simp [Encode.linearInstruction] at linear

theorem paired_linear_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {instruction : Instr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some instruction)
    (linear : Encode.linearInstruction instruction = true)
    (safe : OperationSafe holes machine.returns (Encode.instructionOperation instruction) machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base (nextHoles holes (Encode.instructionOperation instruction) machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have fetched := fetch_linear valid base state.rip machine.pc hatpc found foundInstruction linear
  have agreement := linear_step valid runtime machine related.running base state.rip state.flags
    hatpc found foundInstruction linear
  simp only [ByteEval.step, fetched] at agreement
  have pair := operation_pair checked.program base state.rip state.flags holes machine.returns
    machine.core state.core related.core (Encode.instructionOperation instruction) (instructionSize instruction)
    (instruction_linear_operation instruction linear) safe
  have sourceStep : step runtime checked machine = executeInstr runtime checked instruction machine := by
    simp [step, related.running, found, foundInstruction]
  have returns : (step runtime checked machine).returns = machine.returns := by
    rw [sourceStep, linear_returns runtime checked machine instruction linear]
  have hkern : (step runtime checked machine).kernel = none := by
    rw [sourceStep, linear_kernel runtime checked machine instruction linear, hknone]
  cases logicalStep : ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩
      ⟨machine.core, state.rip, state.flags⟩ with
  | error fault =>
      cases fault with
      | memory fault | undefinedCondition fault | divideError =>
          simp only [logicalStep, LinearResult] at agreement
          rw [agreement] at nextRunning
          contradiction
      | decode rip => simp [logicalStep, LinearResult] at agreement
      | reservedMxcsr _ => simp [logicalStep, LinearResult] at agreement
      | unaligned64 _ => simp [logicalStep, LinearResult] at agreement
  | ok logicalAfter =>
      simp only [logicalStep, LinearResult] at agreement
      cases physicalStep : ByteEval.execute ⟨Encode.instructionOperation instruction, instructionSize instruction⟩ state with
      | error fault => simp [logicalStep, physicalStep, CorePair] at pair
      | ok physicalAfter =>
          simp only [logicalStep, physicalStep, CorePair] at pair
          have sameRip := (linear_rip instruction linear state (instructionSize instruction) physicalStep).trans
            (linear_rip instruction linear ⟨machine.core, state.rip, state.flags⟩
              (instructionSize instruction) logicalStep).symm
          refine ⟨physicalAfter, by simp [ByteEval.step, fetched, physicalStep], ?_⟩
          refine ⟨?_, nextRunning, ?_⟩
          · rw [returns, agreement.1]
            exact pair
          · rw [hkern, sameRip]
            exact agreement.2.2

theorem CoreRelated.comparison {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (related : CoreRelated program base holes frames logical physical)
    (comparison : Compare) (condition : Condition) :
    comparison.holds condition logical = comparison.holds condition physical := by
  have source : comparison.right.eval logical = comparison.right.eval physical := by
    cases comparison.right <;> simp [AluSource.eval, related.readReg]
  rw [Compare.holds_eq, Compare.holds_eq, source, related.readReg]

/-- The return-slot mask after a terminator: a branch's producer clears the
bytes it writes, like any row; an `externBlob` step clears what that byte step
writes (or leaves holes unchanged at `ret`); other terminators write no memory. -/
def terminatorHoles (holes : Holes) (terminator : Terminator) (core : Core)
    (kernel : Option KernelState := none) : Holes :=
  match terminator with
  | .branch producer args _ _ _ _ => nextHoles holes (.op producer args) core
  | .externBlob k =>
      let ks := kernel.getD { relRip := 0, flags := {} }
      if ks.relRip.toNat == k.retOffset then holes
      else byteStepHoles holes k.bytes ks.relRip core
  | .jump _ | .tailCall _ | .ret => holes

/-- The access condition of a non-return, non-kernel terminator: a branch's producer
reads only ordinary data and writes no active return slot. -/
def TerminatorSafe (holes : Holes) (frames : List ReturnFrame) (terminator : Terminator) (core : Core) : Prop :=
  match terminator with
  | .branch producer args _ _ _ _ => OperationSafe holes frames (.op producer args) core
  | .jump _ | .tailCall _ | .ret | .externBlob _ => True

/-- A flag-free producer's typed run is its run on empty flags, with the
flags merged from none. -/
theorem exec_run {o : Op} (free : (desc o).flagsIn = []) {args : List Arg} {core after : Core}
    {flags : ByteEval.Flags} (executed : o.exec args core {} = .ok (after, flags)) :
    ∃ out, o.run args core {} = .ok (after, out) ∧ flags = ({} : ByteEval.Flags).merge (desc o).flagsOut out.flags := by
  rw [Encode.exec_flagsFree free] at executed
  cases hrun : o.run args core {} with
  | error fault => simp [hrun] at executed
  | ok result =>
      simp only [hrun, Except.map, Except.ok.injEq, Prod.mk.injEq] at executed
      exact ⟨result.2, by rw [← executed.1], executed.2.symm⟩

theorem paired_control_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (notRet : block.terminator ≠ .ret)
    (notKernel : ∀ k, block.terminator ≠ .externBlob k)
    (safe : TerminatorSafe holes machine.returns block.terminator machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ count after, 0 < count ∧ count ≤ 3 ∧ ByteEval.run output.text base count state = .ok after ∧
      Related checked.program base (terminatorHoles holes block.terminator machine.core machine.kernel)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_not_kernel found notKernel
  have sourceStep := source_terminator runtime machine related.running found position
  have address := hatpc.offset found (by omega)
  rw [position] at address
  have accepted := valid.terminator machine.pc.block.toNat block found
  have bound := terminator_bound found
  have textBound := valid.textBound
  have wf := checked_terminator_wf found
  cases term : block.terminator with
  | ret => exact False.elim (notRet term)
  | externBlob k => exact False.elim (notKernel k term)
  | jump target | tailCall target =>
      rw [term] at accepted bound
      change targets _ _ _ .jump 5 target = true at accepted
      have targetBound := (targets_sound accepted).1
      have jumped := jump_at accepted base state address (by simp only [terminatorSize] at bound; omega)
      have goEqual : step runtime checked machine = { machine with pc := ⟨target, 0⟩ } := by
        simp [sourceStep, term, executeTerminator, Machine.goto, hasBlock_of_bound targetBound]
      refine ⟨1, { state with rip := base + UInt64.ofNat (blockOffset checked.program target.toNat) },
        by decide, by decide, by simp [ByteEval.run, jumped], ?_⟩
      rw [goEqual]
      exact ⟨related.core, related.running, by rw [hknone]; exact ⟨_, target_entry targetBound, rfl⟩⟩
  | branch producer args condition yes no reach =>
      rw [term] at accepted bound wf safe
      obtain ⟨_, linear, free, _, fused⟩ := Encode.wellFormed_branch wf
      rw [term] at sourceStep
      rw [sourceStep] at nextRunning
      obtain ⟨core, flags, take, typed, tested, targetBound, goEqual⟩ := branch_running nextRunning
      obtain ⟨out, ranTyped, typedFlags⟩ := exec_run free typed
      have pair := run_pair related.core producer args {} safe
      rw [ranTyped] at pair
      cases ranByte : producer.run args state.core {} with
      | error fault => simp [ranByte, RunPair] at pair
      | ok result =>
          obtain ⟨physical, byteOut⟩ := result
          simp only [ranByte, RunPair] at pair
          obtain ⟨sameOut, coresRelated⟩ := pair
          subst sameOut
          have produced : producer.exec args state.core state.flags =
              .ok (physical, state.flags.merge (desc producer).flagsOut out.flags) := by
            rw [Encode.exec_flagsFree free, ranByte]
            rfl
          have byteTest : (state.flags.merge (desc producer).flagsOut out.flags).test condition = some take := by
            rw [ByteEval.test_merge_set (fun flag member => FusedOk.set fused flag (by simpa using member))
              state.flags {} out.flags, ← typedFlags, tested]
          have landed : Related checked.program base (terminatorHoles holes (.branch producer args condition yes no reach) machine.core machine.kernel)
              (step runtime checked machine)
              { core := physical, flags := state.flags.merge (desc producer).flagsOut out.flags,
                rip := base + UInt64.ofNat (blockOffset checked.program (if take then yes else no).toNat) } := by
            rw [sourceStep, goEqual]
            exact ⟨coresRelated, related.running, by rw [hknone]; exact ⟨_, target_entry targetBound, rfl⟩⟩
          cases reach with
          | rel32 =>
              have branched := branch_at accepted linear base state address
                (by simp only [terminatorSize] at bound; omega) produced byteTest
              refine ⟨if take then 2 else 3, _, ?_, ?_, branched, landed⟩
              · split <;> decide
              · split <;> decide
          | fall =>
              have branched := branch_fall_at accepted linear base state address
                (by simp only [terminatorSize] at bound; omega) produced byteTest
              exact ⟨2, _, by decide, by decide, branched, landed⟩

/-- A fused pair that keeps the typed machine running ran its producer, then
its consumer on the producer's flags, and advanced with the consumer's
core. -/
theorem fused_running {runtime : Runtime} {checked : Checked} {machine : Machine} {producer consumer : Op}
    {pargs cargs : List Arg}
    (running : (executeInstr runtime checked (.fused producer pargs consumer cargs) machine).status = .running) :
    ∃ core flags after flagsAfter, producer.exec pargs machine.core {} = .ok (core, flags) ∧
      consumer.exec cargs core flags = .ok (after, flagsAfter) ∧
      executeInstr runtime checked (.fused producer pargs consumer cargs) machine = machine.advanceWith after := by
  simp only [executeInstr] at running ⊢
  cases hproducer : producer.exec pargs machine.core {} with
  | error fault =>
      rw [hproducer] at running
      cases fault <;> simp [Machine.afterRow, Machine.trap] at running
  | ok result =>
      obtain ⟨core, flags⟩ := result
      rw [hproducer] at running
      simp only at running ⊢
      cases hconsumer : consumer.exec cargs core flags with
      | error fault =>
          rw [hconsumer] at running
          cases fault <;> simp [Machine.afterRow, Machine.trap] at running
      | ok value =>
          obtain ⟨after, flagsAfter⟩ := value
          refine ⟨core, flags, after, flagsAfter, ?_, ?_, ?_⟩ <;>
            first | rfl | exact hproducer | exact hconsumer | (rw [hconsumer]; rfl)

theorem instructionSize_fused (producer consumer : Op) (pargs cargs : List Arg) :
    instructionSize (.fused producer pargs consumer cargs) =
      (Encode.encodeOp producer pargs).size + (Encode.encodeOp consumer cargs).size := by
  simp [instructionSize, Encode.encodeInstr, Encode.Chunk.raw]

/-- E2 for a fused pair: its two byte steps keep the machines related, and
the mask clears exactly what the consumer writes (the producer writes only
flags). -/
theorem fused_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {producer consumer : Op} {pargs cargs : List Arg}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.fused producer pargs consumer cargs))
    (producerSafe : OperationSafe holes machine.returns (.op producer pargs) machine.core)
    (consumerSafe : OperationSafe holes machine.returns (.op consumer cargs) machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.run output.text base 2 state = .ok after ∧
      Related checked.program base (nextHoles holes (.op consumer cargs) machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have wf := checked_instruction_wf found foundInstruction
  obtain ⟨_, linear, free, only, _, _, consumes, _, fused⟩ := Encode.wellFormed_fused wf
  have sourceStep : step runtime checked machine =
      executeInstr runtime checked (.fused producer pargs consumer cargs) machine := by
    simp [step, related.running, found, foundInstruction]
  rw [sourceStep] at nextRunning ⊢
  obtain ⟨core1, flags1, core2, flags2, typedProducer, typedConsumer, stepEq⟩ := fused_running nextRunning
  rw [stepEq]
  obtain ⟨outP, ranP, flags1Eq⟩ := exec_run free typedProducer
  have core1Eq : core1 = machine.core := run_flagsOnly only ranP
  subst core1Eq
  -- The producer on the byte machine.
  have pairP := run_pair related.core producer pargs {} producerSafe
  rw [ranP] at pairP
  cases ranBP : producer.run pargs state.core {} with
  | error fault => simp [ranBP, RunPair] at pairP
  | ok resultB =>
    obtain ⟨phys1, outB⟩ := resultB
    simp only [ranBP, RunPair] at pairP
    obtain ⟨sameOut, _⟩ := pairP
    subst sameOut
    have phys1Eq : phys1 = state.core := run_flagsOnly only ranBP
    subst phys1Eq
    -- The consumer, typed and on bytes, observes the same flags.
    have observedEq : (state.flags.merge (desc producer).flagsOut outP.flags).restrict (desc consumer).flagsIn =
        flags1.restrict (desc consumer).flagsIn := by
      rw [flags1Eq]
      exact ByteEval.restrict_merge_set (FusedOk.set fused) _ _ _
    unfold Op.exec at typedConsumer
    cases ranC : consumer.run cargs machine.core (flags1.restrict (desc consumer).flagsIn) with
    | error fault => simp [ranC] at typedConsumer
    | ok resultC =>
      obtain ⟨typedCore, outC⟩ := resultC
      simp only [ranC, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at typedConsumer
      obtain ⟨rfl, _⟩ := typedConsumer
      have pairC := run_pair related.core consumer cargs (flags1.restrict (desc consumer).flagsIn) consumerSafe
      rw [ranC] at pairC
      cases ranBC : consumer.run cargs state.core (flags1.restrict (desc consumer).flagsIn) with
      | error fault => simp [ranBC, RunPair] at pairC
      | ok resultBC =>
        obtain ⟨phys2, outBC⟩ := resultBC
        simp only [ranBC, RunPair] at pairC
        obtain ⟨sameC, related2⟩ := pairC
        subst sameC
        -- Fetch both rows from the certified text.
        have accepted := valid.instruction _ _ found _ _ foundInstruction
        simp only [instructionMatches, Bool.and_eq_true, decodes, beq_iff_eq] at accepted
        obtain ⟨producerFetched, consumerFetched⟩ := accepted
        have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
        have address := hatpc.offset found (by omega)
        have mapped : pcOffset? checked.program machine.pc =
            some (blockOffset checked.program machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat) := by
          simp [pcOffset?, found, show machine.pc.offset.toNat ≤ block.instructions.size by omega]
        have small := AtPC.small valid.textBound mapped
        have nextMapped := pcOffset_next found foundInstruction
        have nextSmall := AtPC.small valid.textBound nextMapped
        rw [instructionSize_fused] at nextMapped nextSmall
        let offset := blockOffset checked.program machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat
        let middle : ByteEval.State :=
          { core := state.core
            rip := base + UInt64.ofNat (offset + (Encode.encodeOp producer pargs).size)
            flags := state.flags.merge (desc producer).flagsOut outP.flags }
        have first : ByteEval.step output.text base state = .ok middle := by
          rw [step_decoded address small producerFetched, Encode.execute_linear linear, Encode.exec_flagsFree free, ranBP]
          simp [middle, offset, address, UInt64.ofNat_add, UInt64.add_assoc]
        let final : ByteEval.State :=
          { core := phys2
            rip := base + UInt64.ofNat
              (offset + ((Encode.encodeOp producer pargs).size + (Encode.encodeOp consumer cargs).size))
            flags := (state.flags.merge (desc producer).flagsOut outP.flags).merge (desc consumer).flagsOut outC.flags }
        have second : ByteEval.step output.text base middle = .ok final := by
          rw [step_decoded (state := middle) rfl (by omega) consumerFetched,
            Encode.execute_row (Op.control_of_consumer consumes)]
          unfold Op.exec
          rw [observedEq, ranBC]
          simp [final, middle, UInt64.ofNat_add, UInt64.add_assoc]
        refine ⟨final, by simp [ByteEval.run, first, second], ?_⟩
        have next := pc_next found foundInstruction
        refine ⟨?_, ?_, ?_⟩
        · simp only [Machine.advanceWith, next.1]
          exact related2
        · simp only [Machine.advanceWith, next.1]
          exact related.running
        · simp only [Machine.advanceWith, next.1, hknone]
          exact ⟨_, nextMapped, rfl⟩

/-- E2 for `unwind`: its byte step is the `mov rsp, [m]` row, which keeps
the machines related; the typed step also drops the ghost frames above the
reloaded stack pointer, and the frames it keeps are a suffix, so their
physical return slots stay mapped. The mask is unchanged: the row writes no
memory, and the dropped frames' slots stay masked until ordinary writes
clear them. -/
theorem unwind_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {source : MemAddr}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (located : block.instructions[machine.pc.offset.toNat]? = some (.unwind source))
    (data : ReadableData holes (source.eval machine.core) 8)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found located
  have sourceStep : step runtime checked machine = executeInstr runtime checked (.unwind source) machine := by
    simp [step, related.running, found, located]
  have next := pc_next found located
  rw [sourceStep, executeInstr_unwind] at nextRunning ⊢
  revert nextRunning
  cases hread : machine.core.memory.read64? (source.eval machine.core) with
  | error fault => intro nextRunning; simp [Machine.trap] at nextRunning
  | ok sp =>
    simp only
    cases hcut : cutAt sp machine.returns with
    | none => intro nextRunning; simp [Machine.trap] at nextRunning
    | some rest =>
      intro nextRunning
      simp only [Machine.advanceWith, next.1] at nextRunning ⊢
      -- The byte machine fetches and runs the same `mov rsp, [m]` row.
      have accepted := valid.instruction _ _ found _ _ located
      simp only [instructionMatches, decodes, beq_iff_eq, Encode.instructionOperation] at accepted
      have indexBound := (Array.getElem?_eq_some_iff.mp located).1
      have address := hatpc.offset found (by omega)
      have mapped : pcOffset? checked.program machine.pc =
          some (blockOffset checked.program machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat) := by
        simp [pcOffset?, found, show machine.pc.offset.toNat ≤ block.instructions.size by omega]
      have small := AtPC.small valid.textBound mapped
      have physicalRead : state.core.memory.read64? (source.eval state.core) = .ok sp := by
        rw [← related.core.address source]
        change state.core.memory.read? .w64 (source.eval machine.core) = .ok sp
        rw [← related.core.memory.read? .w64 _ data]
        exact hread
      have linear : unwindRow.linear = true := rfl
      refine ⟨⟨state.core.setReg .rsp sp, state.rip + UInt64.ofNat (instructionSize (.unwind source)), state.flags⟩,
        ?_, ?_, nextRunning, ?_⟩
      · rw [step_decoded address small accepted, Encode.execute_linear linear, unwindRow_exec, physicalRead]
      · refine ⟨(related.core.setReg .rsp sp).registers, related.core.xmms, related.core.zmms, related.core.memory, ?_⟩
        exact related.core.frames.suffix (cutAt_suffix hcut)
      · rw [hknone]
        refine ⟨_, pcOffset_next found located, ?_⟩
        simp [address, UInt64.ofNat_add, UInt64.add_assoc]

theorem call_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {target : BlockId}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.call target))
    (aligned : SysV.callSiteAligned (machine.core.readReg .rsp) = true)
    (writable : Memory.rangeAllowed machine.core.memory.writable (machine.core.readReg .rsp - 8) 8 = true)
    (disjoint : FramesDisjoint machine.returns (machine.core.readReg .rsp - 8) 8) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base (addRange holes (machine.core.readReg .rsp - 8) 8)
        (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have accepted := valid.instruction _ _ found _ _ foundInstruction
  change targets _ _ _ .call 5 target = true at accepted
  obtain ⟨targetBound, fits, fetched⟩ := targets_sound accepted
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have address := hatpc.offset found (by omega)
  have mapped : pcOffset? checked.program machine.pc =
      some (blockOffset checked.program machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat) := by
    simp [pcOffset?, found, show machine.pc.offset.toNat ≤ block.instructions.size by omega]
  have physicalFetch := step_decoded address (AtPC.small valid.textBound mapped) fetched
  have next := pc_next found foundInstruction
  have continuation := pcOffset_next found foundInstruction
  have size : instructionSize (.call target) = 5 := rfl
  rw [size] at continuation
  let nextOffset := blockOffset checked.program machine.pc.block.toNat + instructionOffset block machine.pc.offset.toNat + 5
  have nextAddress : state.rip + 5 = base + UInt64.ofNat nextOffset := by
    simp [nextOffset, address, UInt64.ofNat_add, UInt64.add_assoc]
  have resolved := Encode.relative_resolves_base base nextOffset (blockOffset checked.program target.toNat) fits
  have sourceStep : step runtime checked machine =
      Encode.typedCallState machine target { machine.pc with offset := machine.pc.offset + 1 } := by
    simp [step, related.running, found, foundInstruction, executeInstr, aligned, hasBlock_of_bound targetBound,
      next.1, Memory.write64?, Memory.write?, Width.bytes, writable, Encode.typedCallState, Memory.write64]
  let physicalAfter : ByteEval.State := {
    core := { state.core.setReg .rsp (machine.core.readReg .rsp - 8) with
      memory := state.core.memory.write64 (machine.core.readReg .rsp - 8) (state.rip + 5) }
    rip := base + UInt64.ofNat (blockOffset checked.program target.toNat), flags := state.flags }
  have physicalStep : ByteEval.step output.text base state = .ok physicalAfter := by
    rw [physicalFetch]
    simp only [ByteEval.execute, Memory.write64?, Memory.write?, Width.bytes, ← related.core.readReg .rsp,
      ← related.core.memory.writable, writable, ↓reduceIte, Except.mapError, bind, Except.bind, pure, Except.pure]
    change Except.ok ({ core := _, rip := ByteEval.relative (state.rip + 5) (displacement nextOffset (blockOffset checked.program target.toNat)), flags := state.flags } : ByteEval.State) = _
    rw [nextAddress]
    change Except.ok ({ core := _, rip := ByteEval.relative (base + UInt64.ofNat nextOffset) (Int32.ofInt ((blockOffset checked.program target.toNat : Int) - nextOffset)).toUInt32, flags := state.flags } : ByteEval.State) = _
    rw [resolved]
    rfl
  refine ⟨physicalAfter, physicalStep, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, by simp only [Encode.typedCallState, hknone]; exact ⟨_, target_entry targetBound, rfl⟩⟩
  refine ⟨(related.core.setReg .rsp _).registers, related.core.xmms, related.core.zmms, ?_, ?_⟩
  · exact related.core.memory.write_different _ _ _ 8
  · intro frame member
    change frame ∈ _ :: machine.returns at member
    rcases List.mem_cons.mp member with equal | member
    · subst frame
      exact ⟨nextOffset, continuation, by simpa [physicalAfter, Memory.read64_write64] using nextAddress⟩
    · exact related.core.frames.write _ _ 8 disjoint frame member

theorem ret_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .ret)
    (frame : ReturnFrame) (rest : List ReturnFrame) (returns : machine.returns = frame :: rest)
    (stack : machine.core.readReg .rsp = frame.returnSlot)
    (typedRead : machine.core.memory.read64? frame.returnSlot = .ok frame.continuation.encode)
    (saved : machine.core.calleeSavedMatch frame.calleeSaved = true) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_not_kernel found (by intro k h; rw [term] at h; cases h)
  obtain ⟨offset, continuation, slot⟩ := related.core.frames frame (by simp [returns])
  have allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true := by
    by_cases allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true
    · exact allowed
    · simp [Memory.read64?, Memory.read?, Width.bytes, allowed] at typedRead
  have physicalRead : state.core.memory.read64? frame.returnSlot = .ok (base + UInt64.ofNat offset) := by
    simp only [Memory.read64?, Memory.read?, ← related.core.memory.readable, Width.bytes, allowed, ↓reduceIte]
    exact congrArg Except.ok slot
  have sourceStep : step runtime checked machine =
      { machine with core := machine.core.setReg .rsp (frame.returnSlot + 8), pc := frame.continuation, returns := rest } := by
    rw [source_terminator runtime machine related.running found position, term]
    simp [executeTerminator, returns, stack, typedRead, saved]
  have fetched := valid.terminator _ _ found
  have decode : Decode.decodeAt output.text
      (blockOffset checked.program machine.pc.block.toNat + instructionOffset block block.instructions.size) =
      some ⟨.ret, 1⟩ := by
    simpa [term, terminatorMatches, decodes, beq_iff_eq] using fetched
  have address := hatpc.offset found (by omega)
  rw [position] at address
  have bound := terminator_bound found
  have textBound := valid.textBound
  rw [term] at bound
  have one := step_decoded address (by simp only [terminatorSize] at bound; omega) decode
  let after : ByteEval.State := ⟨state.core.setReg .rsp (frame.returnSlot + 8), base + UInt64.ofNat offset, state.flags⟩
  have executed : ByteEval.step output.text base state = .ok after := by
    rw [one]
    simp [Encode.execute_ret, ← related.core.readReg .rsp, stack, physicalRead, after]
  refine ⟨after, executed, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, by rw [hknone]; exact ⟨offset, continuation, rfl⟩⟩
  have core := related.core.setReg .rsp (frame.returnSlot + 8)
  refine ⟨core.registers, core.xmms, core.zmms, core.memory, ?_⟩
  intro remaining member
  exact core.frames remaining (by simp [returns, member])

/-- Certified `Terminator.externBlob k` return step (`relRip = k.retOffset`, non-empty `returns`). -/
theorem externBlob_ret_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {k : ExternBlob}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .externBlob k)
    (atRet : (machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat = k.retOffset)
    (frame : ReturnFrame) (rest : List ReturnFrame) (returns : machine.returns = frame :: rest)
    (stack : machine.core.readReg .rsp = frame.returnSlot)
    (typedRead : machine.core.memory.read64? frame.returnSlot = .ok frame.continuation.encode)
    (saved : machine.core.calleeSavedMatch frame.calleeSaved = true) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base holes (step runtime checked machine) after := by
  obtain ⟨hrip, _⟩ := related.pc.at_kernel found position term
  obtain ⟨offset, continuation, slot⟩ := related.core.frames frame (by simp [returns])
  have allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true := by
    by_cases allowed : Memory.rangeAllowed machine.core.memory.readable frame.returnSlot 8 = true
    · exact allowed
    · simp [Memory.read64?, Memory.read?, Width.bytes, allowed] at typedRead
  have physicalRead : state.core.memory.read64? frame.returnSlot = .ok (base + UInt64.ofNat offset) := by
    simp only [Memory.read64?, Memory.read?, ← related.core.memory.readable, Width.bytes, allowed, ↓reduceIte]
    exact congrArg Except.ok slot
  have sourceStep : step runtime checked machine =
      { machine with
        core := machine.core.setReg .rsp (frame.returnSlot + 8)
        pc := frame.continuation
        returns := rest
        kernel := none } := by
    rw [source_terminator runtime machine related.running found position, term]
    simp [executeTerminator, atRet, returns, stack, typedRead, saved]
  have hwf := checked.externBlob_wf found term
  have fetched := valid.terminator _ _ found
  simp only [term, terminatorMatches] at fetched
  have decode := decodeAt_ret_of_externBlob hwf fetched
  have bound := terminator_bound found
  have textBound := valid.textBound
  rw [term] at bound
  have hrelEq : (machine.kernel.getD { relRip := 0, flags := {} }).relRip = UInt64.ofNat k.retOffset := by
    rw [← atRet, UInt64.ofNat_toNat]
  have address : state.rip = base + UInt64.ofNat
      (blockOffset checked.program machine.pc.block.toNat + instructionOffset block block.instructions.size + k.retOffset) := by
    rw [hrip, hrelEq, UInt64.add_assoc, ← UInt64.ofNat_add]
  have hretLt : k.retOffset < k.size := k.retOffset_lt_of_wf hwf
  have hsmall : blockOffset checked.program machine.pc.block.toNat +
      instructionOffset block block.instructions.size + k.retOffset < UInt64.size := by
    simp only [terminatorSize] at bound; omega
  have one := step_decoded address hsmall decode
  let after : ByteEval.State := ⟨state.core.setReg .rsp (frame.returnSlot + 8), base + UInt64.ofNat offset, state.flags⟩
  have executed : ByteEval.step output.text base state = .ok after := by
    rw [one]
    simp [Encode.execute_ret, ← related.core.readReg .rsp, stack, physicalRead, after]
  refine ⟨after, executed, ?_⟩
  rw [sourceStep]
  refine ⟨?_, related.running, offset, continuation, rfl⟩
  have core := related.core.setReg .rsp (frame.returnSlot + 8)
  refine ⟨core.registers, core.xmms, core.zmms, core.memory, ?_⟩
  intro remaining member
  exact core.frames remaining (by simp [returns, member])

/-- Certified `Terminator.externBlob k` intra-kernel byte step (`relRip ≠ k.retOffset`). -/
theorem externBlob_step_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {k : ExternBlob}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (position : machine.pc.offset.toNat = block.instructions.size) (term : block.terminator = .externBlob k)
    (notRet : (machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat ≠ k.retOffset)
    (safe : ByteStepSafe holes machine.returns k.bytes (machine.kernel.getD { relRip := 0, flags := {} }).relRip machine.core)
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.step output.text base state = .ok after ∧
      Related checked.program base
        (byteStepHoles holes k.bytes (machine.kernel.getD { relRip := 0, flags := {} }).relRip machine.core)
        (step runtime checked machine) after := by
  obtain ⟨hrip, hfl⟩ := related.pc.at_kernel found position term
  have sourceStep := source_terminator runtime machine related.running found position
  rw [term] at sourceStep
  have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = false :=
    beq_false_of_ne notRet
  simp only [executeTerminator, hbeq, Bool.false_eq_true, ↓reduceIte] at sourceStep
  cases hstep : ByteEval.step k.bytes 0
      ⟨machine.core, (machine.kernel.getD { relRip := 0, flags := {} }).relRip,
        (machine.kernel.getD { relRip := 0, flags := {} }).flags⟩ with
  | error e =>
      rw [hstep] at sourceStep
      cases e <;> simp [sourceStep, Machine.trap] at nextRunning
  | ok next =>
      rw [hstep] at sourceStep
      have fetched := valid.terminator _ _ found
      simp only [term, terminatorMatches] at fetched
      have hdrop : output.text.data.toList.drop
          (blockOffset checked.program machine.pc.block.toNat + instructionOffset block block.instructions.size) =
          k.bytes.data.toList ++ output.text.data.toList.drop
            (blockOffset checked.program machine.pc.block.toNat + instructionOffset block block.instructions.size + k.size) := by
        simpa [ExternBlob.size, ExternBlob.bytes] using bytesMatchList_drop fetched
      have bound := terminator_bound found
      have textBound := valid.textBound
      rw [term] at bound
      have hbound : blockOffset checked.program machine.pc.block.toNat +
          instructionOffset block block.instructions.size + k.size < UInt64.size := by
        simp only [terminatorSize] at bound; omega
      have hrelCore : ByteCoreRel holes machine.core state.core :=
        ⟨related.core.registers, related.core.xmms, related.core.zmms, related.core.memory⟩
      obtain ⟨physAfter, hpStep, hpRip, hpFl, hpRel, hpOut⟩ :=
        byteStep_sim_core hdrop hbound hrelCore hfl safe hstep hrip
      refine ⟨physAfter, hpStep, ?_⟩
      rw [sourceStep]
      refine ⟨⟨hpRel.registers, hpRel.xmms, hpRel.zmms, hpRel.memory, ?_⟩, related.running,
        block, found, position, ⟨k, term⟩, hpRip, hpFl⟩
      intro frame member
      obtain ⟨foff, fcont, fslot⟩ := related.core.frames frame member
      refine ⟨foff, fcont, ?_⟩
      rw [← fslot]
      apply Memory.readLittle_congr
      intro i hi
      exact hpOut (frame.returnSlot + UInt64.ofNat i) (fun acc hacc j hj =>
        safe.2.2.2 acc hacc frame member i hi j hj)

/-! ## Flag chains

A chain's rows read and write registers only (no memory operand, no stack
traffic), so they need no access condition and leave the mask unchanged; each
reads only flags an earlier row defined, so the byte machine's rows see the
flags the typed chain's rows see. -/

theorem chainSlotWrites_nil (core : Core) : ∀ (slots : List Slot) (args : List Arg),
    (∀ arg ∈ args, arg.isMem = false) → slotWrites core slots args = []
  | [], args, _ => by cases args <;> rfl
  | _ :: _, [], _ => rfl
  | slot :: slots, arg :: args, noMem => by
      have here := noMem arg List.mem_cons_self
      have tail := chainSlotWrites_nil core slots args (fun a member => noMem a (List.mem_cons_of_mem _ member))
      obtain ⟨kinds, width, role, vec⟩ := slot
      cases arg with
      | mem address => simp [Arg.isMem] at here
      | reg register => cases role <;> simp [slotWrites, tail, Arg.accessBytes]
      | imm value => cases role <;> simp [slotWrites, tail, Arg.accessBytes]
      | xmm register => cases role <;> simp [slotWrites, tail, Arg.accessBytes]

theorem chainSlotReads_nil (core : Core) : ∀ (slots : List Slot) (args : List Arg),
    (∀ arg ∈ args, arg.isMem = false) → slotReads core slots args = []
  | [], args, _ => by cases args <;> rfl
  | _ :: _, [], _ => rfl
  | slot :: slots, arg :: args, noMem => by
      have here := noMem arg List.mem_cons_self
      have tail := chainSlotReads_nil core slots args (fun a member => noMem a (List.mem_cons_of_mem _ member))
      obtain ⟨kinds, width, role, vec⟩ := slot
      cases arg with
      | mem address => simp [Arg.isMem] at here
      | reg register => cases role <;> simp [slotReads, tail, Arg.accessBytes]
      | imm value => cases role <;> simp [slotReads, tail, Arg.accessBytes]
      | xmm register => cases role <;> simp [slotReads, tail, Arg.accessBytes]

theorem chainRow_writes {o : Op} {args : List Arg} (noMem : ∀ arg ∈ args, arg.isMem = false)
    (stack : (desc o).stack = .none) (core : Core) : o.writes args core = [] := by
  simp [Op.writes, Op.pushes, stack, chainSlotWrites_nil core _ args noMem]

theorem chainRow_reads {o : Op} {args : List Arg} (noMem : ∀ arg ∈ args, arg.isMem = false)
    (stack : (desc o).stack = .none) (core : Core) : o.reads args core = [] := by
  simp [Op.reads, Op.pops, stack, chainSlotReads_nil core _ args noMem]

theorem chainRow_safe {o : Op} {args : List Arg} (noMem : ∀ arg ∈ args, arg.isMem = false)
    (stack : (desc o).stack = .none) (holes : Holes) (frames : List ReturnFrame) (core : Core) :
    OperationSafe holes frames (.op o args) core := by
  refine ⟨fun access member => ?_, fun access member => ?_⟩
  · simp [operationReads, chainRow_reads noMem stack] at member
  · simp [operationWrites, chainRow_writes noMem stack] at member

theorem chainRow_holes {o : Op} {args : List Arg} (noMem : ∀ arg ∈ args, arg.isMem = false)
    (stack : (desc o).stack = .none) (holes : Holes) (core : Core) :
    nextHoles holes (.op o args) core = holes := by
  simp [nextHoles, operationWrites, chainRow_writes noMem stack, clearAccesses]

/-- A relation between the typed and the byte machine's cores holds after a
row's two runs, which compute the same output, or both fail alike. -/
def RunRel (Rel : Core → Core → Prop) : Except ExecFault (Core × SemOut) → Except ExecFault (Core × SemOut) → Prop
  | .ok (logical, left), .ok (physical, right) => left = right ∧ Rel logical physical
  | .error left, .error right => left = right
  | _, _ => False

/-- `CoreRelated` (with the mask unchanged) is kept by every chain row. -/
theorem runRel_coreRelated {program : Program} {base : Word} {holes : Holes} {frames : List ReturnFrame}
    {logical physical : Core} (o : Op) (args : List Arg) (observed : ByteEval.Flags)
    (noMem : ∀ arg ∈ args, arg.isMem = false) (stack : (desc o).stack = .none)
    (related : CoreRelated program base holes frames logical physical) :
    RunRel (CoreRelated program base holes frames) (o.run args logical observed) (o.run args physical observed) := by
  have pair := run_pair related o args observed (chainRow_safe noMem stack holes frames logical)
  rw [chainRow_holes noMem stack] at pair
  cases hl : o.run args logical observed with
  | error el =>
      cases hp : o.run args physical observed with
      | error ep => rw [hl, hp] at pair; exact pair
      | ok _ => rw [hl, hp] at pair; exact (show False from pair).elim
  | ok a =>
      obtain ⟨l, outL⟩ := a
      cases hp : o.run args physical observed with
      | error _ => rw [hl, hp] at pair; exact (show False from pair).elim
      | ok b =>
          obtain ⟨p, outP⟩ := b
          rw [hl, hp] at pair
          exact pair

/-- One chain row on cores related by `Rel`, from typed flags that agree with
the byte machine's on the flags it reads: the byte machine steps to a related
core, with flags that agree on what the row defines. -/
theorem chainRow_step {Rel : Core → Core → Prop}
    (pairs : ∀ {logical physical : Core} (o : Op) (args : List Arg) (observed : ByteEval.Flags),
      (∀ arg ∈ args, arg.isMem = false) → (desc o).stack = .none → Rel logical physical →
        RunRel Rel (o.run args logical observed) (o.run args physical observed))
    {text : ByteArray} {base : Word} {o : Op} {args : List Arg} {offset : Nat} {state : ByteEval.State}
    {logical : Core} {typedFlags : ByteEval.Flags} {defined : List Flag}
    (fetched : decodes text offset (.op o args) (Encode.encodeOp o args).size = true)
    (address : state.rip = base + UInt64.ofNat offset)
    (bound : offset + (Encode.encodeOp o args).size < UInt64.size)
    (control : o.control = false) (noMem : ∀ arg ∈ args, arg.isMem = false) (stack : (desc o).stack = .none)
    (reads : (desc o).flagsIn.all defined.contains = true)
    (agree : Flags.AgreeOn defined typedFlags state.flags)
    (related : Rel logical state.core)
    {logical' : Core} {typedFlags' : ByteEval.Flags}
    (typed : o.exec args logical typedFlags = .ok (logical', typedFlags')) :
    ∃ after, ByteEval.step text base state = .ok after ∧ Rel logical' after.core ∧
      Flags.AgreeOn (flagsAfter defined o) typedFlags' after.flags ∧
      after.rip = base + UInt64.ofNat (offset + (Encode.encodeOp o args).size) := by
  have decoded : Decode.decodeAt text offset = some ⟨.op o args, (Encode.encodeOp o args).size⟩ := by
    simpa [decodes] using fetched
  rw [step_decoded address (by omega) decoded, Encode.execute_row control]
  have sub : ∀ flag ∈ (desc o).flagsIn, flag ∈ defined := fun flag member =>
    List.contains_iff_mem.mp (List.all_eq_true.mp reads flag member)
  have observed := restrict_agree sub agree
  have pair := pairs o args (typedFlags.restrict (desc o).flagsIn) noMem stack related
  unfold Op.exec at typed ⊢
  rw [← observed]
  cases hl : o.run args logical (typedFlags.restrict (desc o).flagsIn) with
  | error fault => rw [hl] at typed; simp at typed
  | ok resultL =>
      obtain ⟨coreL, outL⟩ := resultL
      rw [hl] at typed pair
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at typed
      obtain ⟨rfl, rfl⟩ := typed
      cases hp : o.run args state.core (typedFlags.restrict (desc o).flagsIn) with
      | error fault => rw [hp] at pair; exact (show False from pair).elim
      | ok resultP =>
          obtain ⟨coreP, outP⟩ := resultP
          rw [hp] at pair
          have pair' : outL = outP ∧ Rel coreL coreP := pair
          obtain ⟨rfl, relatedP⟩ := pair'
          refine ⟨_, rfl, relatedP, merge_agree agree o outL.flags, ?_⟩
          simp [address, UInt64.ofNat_add, UInt64.add_assoc]

/-- A chain's rows, from cores related by `Rel` and agreeing flags: as many
byte steps as rows, ending on a related core after the rows' bytes. -/
theorem chainRows_run {Rel : Core → Core → Prop}
    (pairs : ∀ {logical physical : Core} (o : Op) (args : List Arg) (observed : ByteEval.Flags),
      (∀ arg ∈ args, arg.isMem = false) → (desc o).stack = .none → Rel logical physical →
        RunRel Rel (o.run args logical observed) (o.run args physical observed))
    {text : ByteArray} {base : Word} :
    ∀ (parts : List (Op × List Arg)) (offset : Nat) (state : ByteEval.State) (logical : Core)
      (typedFlags : ByteEval.Flags) (defined : List Flag),
    rowsMatch decodes text offset parts = true →
    state.rip = base + UInt64.ofNat offset →
    offset + (Encode.encodeRowsList parts).length < UInt64.size →
    (∀ part ∈ parts, chainRowOk part = true) →
    chainFlagsOk defined (parts.map (·.1)) = true →
    Flags.AgreeOn defined typedFlags state.flags →
    Rel logical state.core →
    ∀ {logical' : Core} {typedFlags' : ByteEval.Flags}, execChain parts logical typedFlags = .ok (logical', typedFlags') →
    ∃ after, ByteEval.run text base parts.length state = .ok after ∧ Rel logical' after.core ∧
      after.rip = base + UInt64.ofNat (offset + (Encode.encodeRowsList parts).length)
  | [], offset, state, logical, typedFlags, defined, _, address, _, _, _, _, related, logical', typedFlags', typed => by
      simp only [execChain_nil, Except.ok.injEq, Prod.mk.injEq] at typed
      obtain ⟨rfl, rfl⟩ := typed
      exact ⟨state, rfl, related, by simp [address, Encode.encodeRowsList]⟩
  | part :: parts, offset, state, logical, typedFlags, defined, matched, address, bound, rows, flagsOk, agree,
      related, logical', typedFlags', typed => by
      simp only [rowsMatch, Bool.and_eq_true] at matched
      simp only [List.map_cons, chainFlagsOk, Bool.and_eq_true] at flagsOk
      have facts := chainRowOk_facts (rows part List.mem_cons_self)
      have sizeEq : (Encode.encodeOp part.1 part.2).size = (Encode.encodeList part.1 part.2).length := rfl
      simp only [Encode.encodeRowsList, List.length_append] at bound
      rw [execChain_cons] at typed
      cases hrow : part.1.exec part.2 logical typedFlags with
      | error fault => rw [hrow] at typed; simp at typed
      | ok value =>
          obtain ⟨logical₁, flags₁⟩ := value
          rw [hrow] at typed
          obtain ⟨after₁, stepped, related₁, agree₁, rip₁⟩ := chainRow_step pairs matched.1 address (by omega)
            facts.2.1 facts.2.2.2.2 facts.2.2.1 flagsOk.1 agree related hrow
          obtain ⟨after, ran, related', rip'⟩ := chainRows_run pairs parts
            (offset + (Encode.encodeOp part.1 part.2).size) after₁ logical₁ flags₁ (flagsAfter defined part.1)
            matched.2 rip₁ (by omega) (fun p member => rows p (List.mem_cons_of_mem _ member)) flagsOk.2 agree₁
            related₁ typed
          refine ⟨after, ?_, related', ?_⟩
          · simp only [List.length_cons, ByteEval.run, stepped, bind, Except.bind]
            exact ran
          · rw [rip']
            simp only [Encode.encodeRowsList, List.length_append, sizeEq, Nat.add_assoc]

/-- A chain that keeps the typed machine running ran its rows to a core and
advanced with it. -/
theorem chain_running {runtime : Runtime} {checked : Checked} {machine : Machine} {first : Op × List Arg}
    {rest : List (Op × List Arg)}
    (running : (executeInstr runtime checked (.chain first rest) machine).status = .running) :
    ∃ after flags, execChain (first :: rest) machine.core {} = .ok (after, flags) ∧
      executeInstr runtime checked (.chain first rest) machine = machine.advanceWith after := by
  simp only [executeInstr] at running ⊢
  cases h : execChain (first :: rest) machine.core {} with
  | error fault =>
      rw [h] at running
      cases fault <;> simp [Machine.afterRow, Machine.trap] at running
  | ok value =>
      obtain ⟨after, flags⟩ := value
      exact ⟨after, flags, rfl, rfl⟩

theorem instructionSize_chain (first : Op × List Arg) (rest : List (Op × List Arg)) :
    instructionSize (.chain first rest) = (Encode.encodeRowsList (first :: rest)).length := by
  simp [instructionSize, Encode.encodeInstr, Encode.Chunk.raw, Encode.bytes_size]

/-- E2 for a flag chain: its byte steps, one per row, keep the machines
related; the mask is unchanged (the rows write no memory). -/
theorem chain_progress {checked : Checked} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program output externals) (runtime : Runtime) (machine : Machine)
    (base : Word) (holes : Holes) (state : ByteEval.State) (related : Related checked.program base holes machine state)
    {block : Block} {first : Op × List Arg} {rest : List (Op × List Arg)}
    (found : checked.program.blocks[machine.pc.block.toNat]? = some block)
    (foundInstruction : block.instructions[machine.pc.offset.toNat]? = some (.chain first rest))
    (nextRunning : (step runtime checked machine).status = .running) :
    ∃ after, ByteEval.run output.text base (first :: rest).length state = .ok after ∧
      Related checked.program base holes (step runtime checked machine) after := by
  obtain ⟨hknone, hatpc⟩ := related.pc.none_of_instr found foundInstruction
  have wf := checked_instruction_wf found foundInstruction
  obtain ⟨_, _, rows, flagsOk⟩ := Encode.wellFormed_chain wf
  have sourceStep : step runtime checked machine = executeInstr runtime checked (.chain first rest) machine := by
    simp [step, related.running, found, foundInstruction]
  rw [sourceStep] at nextRunning ⊢
  obtain ⟨after, flags, typed, stepEq⟩ := chain_running nextRunning
  rw [stepEq]
  have accepted := valid.instruction _ _ found _ _ foundInstruction
  simp only [instructionMatches] at accepted
  have indexBound := (Array.getElem?_eq_some_iff.mp foundInstruction).1
  have address := hatpc.offset found (by omega)
  have nextMapped := pcOffset_next found foundInstruction
  have nextSmall := AtPC.small valid.textBound nextMapped
  rw [instructionSize_chain] at nextMapped nextSmall
  obtain ⟨final, ran, related', rip'⟩ := chainRows_run (fun o args observed noMem stack related =>
      runRel_coreRelated o args observed noMem stack related) (first :: rest) _ state machine.core {} []
    accepted address nextSmall rows flagsOk (Flags.agreeOn_nil _ _) related.core typed
  refine ⟨final, ran, ?_⟩
  have next := pc_next found foundInstruction
  refine ⟨?_, ?_, ?_⟩
  · simp only [Machine.advanceWith, next.1]
    exact related'
  · simp only [Machine.advanceWith, next.1]
    exact related.running
  · simp only [Machine.advanceWith, next.1, hknone]
    exact ⟨_, nextMapped, rip'⟩


end IxCC.X86.Stream
