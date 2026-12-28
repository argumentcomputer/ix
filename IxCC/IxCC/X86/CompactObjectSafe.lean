import IxCC.X86.CompactProof
import IxCC.X86.ObjectCallSafe

/-!
# Checked typed runs as runs/calls of a compact-encoded ELF object

Lifts `ObjectRunSafe` (`exec_exit`, `exec_running`, `sim_of_ends`) and
`ObjectCallSafe` (`call_exit`, `call_running`, `call_sim_of_ends`) from
baseline `Stream.Valid` to `StreamCompact.Valid` (short `rel8` jumps/branches
and canonical multi-byte NOP alignment pads).
-/

namespace IxCC.X86.StreamCompact

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream

/-- The compact stream certificate does not read `p.entry`. -/
theorem Valid.withEntry {p : Program} {plan : EncodingPlan} {output : Encode.Output}
    {externals : ExternalTargets} (valid : Valid p plan output externals) (b : BlockId) :
    Valid { p with entry := b } plan output externals := by
  cases p
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := valid
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Preserve the exact final return-slot mask of a compositional `SafeSteps` trace
under a compact stream certificate `StreamCompact.Valid`. -/
theorem SafeSteps.run_with_calls_compact {runtime : Runtime} {checked : Checked} {count : Nat}
    {machine after : Machine} {holes finalHoles : Holes}
    (steps : SafeSteps runtime checked count holes machine finalHoles after)
    {plan : EncodingPlan} {output : Encode.Output} {externals : ExternalTargets}
    (valid : Valid checked.program plan output externals) (base : Word) (state : ByteEval.State)
    (related : RelatedWith checked.program plan base holes machine state)
    {result returnAddress : Word} (halted : after.status = .halted result)
    (slot : after.core.memory.read64? (after.core.readReg .rsp) = .ok returnAddress) :
    ∃ byteCount finalState, 0 < byteCount ∧ byteCount ≤ (maxChain + maxPadSteps plan) * count ∧
      ByteEval.run output.text base byteCount state = .ok finalState ∧ finalState.rip = returnAddress ∧
      CoreRelatedWith checked.program plan base finalHoles []
        (after.core.setReg .rsp (after.core.readReg .rsp + 8)) finalState.core := by
  induction steps generalizing state with
  | refl => rw [related.running] at halted; contradiction
  | @cons machine middle after holes finalHoles count access first rest ih =>
      cases status : middle.status with
      | running =>
          obtain ⟨leading, next, positive, bound, run, nextRelated⟩ :=
            safe_progress_with valid runtime machine base holes state related access (first ▸ status)
          rw [first] at nextRelated
          obtain ⟨trailing, finalState, trailingPositive, trailingBound, tailRun, returned, core⟩ :=
            ih next nextRelated halted slot
          refine ⟨leading + trailing, finalState, by omega, ?_, ?_, returned, core⟩
          · rw [Nat.mul_succ]; omega
          · rw [byte_run_add, run]
            exact tailRun
      | trapped fault =>
          have same := rest.steps.run_eq
          rw [run_of_not_running _ _ _ _ (by simp [status])] at same
          rw [← same, status] at halted
          contradiction
      | halted value =>
          have middleHalted : (step runtime checked machine).status = .halted value := first ▸ status
          obtain ⟨block, found, position, term, returns, coreEqual⟩ :=
            halting_shape runtime machine related.running middleHalted
          have absent : block.instructions[machine.pc.offset.toNat]? = none := by simp [position]
          have fixedBefore : ∀ mask, holeStep checked.program machine mask = mask := by
            intro mask
            rcases term with hret | ⟨k, hk, hatRet⟩
            · simp [holeStep, found, absent, hret, terminatorHoles]
            · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
                beq_iff_eq.mpr hatRet
              simp [holeStep, found, absent, hk, terminatorHoles, hbeq]
          have pcKernSame : middle.pc = machine.pc ∧ middle.kernel = machine.kernel := by
            rcases term with hret | ⟨k, hk, hatRet⟩
            · rw [← first, source_terminator runtime machine related.running found position]
              simp [hret, executeTerminator, returns]
            · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
                beq_iff_eq.mpr hatRet
              rw [← first, source_terminator runtime machine related.running found position]
              simp [hk, executeTerminator, hbeq, returns]
          have fixedMiddle : ∀ mask, holeStep checked.program middle mask = mask := by
            intro mask
            rcases term with hret | ⟨k, hk, hatRet⟩
            · simp [holeStep, pcKernSame.1, found, absent, hret, terminatorHoles]
            · have hbeq : ((machine.kernel.getD { relRip := 0, flags := {} }).relRip.toNat == k.retOffset) = true :=
                beq_iff_eq.mpr hatRet
              simp [holeStep, pcKernSame.1, pcKernSame.2, found, absent, hk, terminatorHoles, hbeq]
          obtain ⟨same, maskSame⟩ := rest.finished (by simp [status]) fixedMiddle
          have maskSame : finalHoles = holes := maskSame.trans (fixedBefore holes)
          obtain ⟨finalState, last, returned, core⟩ := final_ret_with valid runtime machine base holes state
            related access middleHalted (by simpa [first, same] using slot)
          refine ⟨1, finalState, by decide, ?_, by simp [ByteEval.run, last, bind, Except.bind], returned, ?_⟩
          · have : 1 ≤ maxChain + maxPadSteps plan := by simp only [maxChain]; omega
            exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos count))
          · simpa only [first, same, maskSame] using core

end IxCC.X86.StreamCompact

namespace IxCC.X86.ObjectEval

open IxCC.X86 IxCC.X86.Compact IxCC.X86.Stream IxCC.X86.StreamCompact
open IxCC.Sem (Result Resource ClockMono Sim)

/-- Checked steps that end running are at least as many compact byte steps, ending
in a related state. -/
theorem safeSteps_bytes_compact {runtime : Runtime} {checked : Checked} {plan : EncodingPlan}
    {output : Encode.Output} {externals : Stream.ExternalTargets}
    (valid : StreamCompact.Valid checked.program plan output externals) (base : Word)
    {n : Nat} {holes finalHoles : Stream.Holes} {machine after : Machine}
    (steps : Stream.SafeSteps runtime checked n holes machine finalHoles after) :
    ∀ {state : ByteEval.State}, StreamCompact.RelatedWith checked.program plan base holes machine state →
      after.status = .running →
      ∃ count final,
        (if machine.pc.offset.toNat = 0 then n ≤ 2 * count else n ≤ 2 * count + 1) ∧
        ByteEval.run output.text base count state = .ok final ∧
        StreamCompact.RelatedWith checked.program plan base finalHoles after final := by
  induction steps with
  | refl => exact fun related _ => ⟨0, _, by split <;> omega, rfl, related⟩
  | @cons before middle after holes finalHoles count safe first rest ih =>
    intro state related running
    have middleRunning : middle.status = .running := by
      cases hm : middle.status with
      | running => rfl
      | halted v =>
        have := rest.steps.of_not_running (by simp [hm])
        rw [this, hm] at running; cases running
      | trapped t =>
        have := rest.steps.of_not_running (by simp [hm])
        rw [this, hm] at running; cases running
    obtain ⟨c₁, s₁, pos, _, run₁, related₁⟩ :=
      StreamCompact.safe_progress_with valid runtime before base holes state related safe (first ▸ middleRunning)
    rw [first] at related₁
    obtain ⟨c₂, final, le₂, run₂, related₂⟩ := ih related₁ running
    refine ⟨c₁ + c₂, final, ?_, ?_, related₂⟩
    · rcases pos with hpos | ⟨hgt, hzero⟩
      · split at le₂ <;> split <;> omega
      · rw [first] at hzero
        simp only [hzero, ↓reduceIte] at le₂
        split <;> omega
    · rw [Stream.byte_run_add, run₁]
      exact run₂

section ObjectCompact

variable {checked : Checked} {plan : EncodingPlan} {input : ELF.Input} {bytes : ByteArray}
  (stream : StreamCompact.Valid checked.program plan input.encoded) (object : ELF.Valid input bytes)
  (entry : input.entryBlock = checked.program.entry)
  {base : Word} {core₀ : Core} {flags : ByteEval.Flags} {retAddr : Word}
  (hret : core₀.memory.read64? (core₀.readReg .rsp) = .ok retAddr)

include stream object entry hret in
theorem exec_eq_compact (k : Nat) :
    exec bytes input.exportName base core₀ flags k =
      match runTo input.encoded.text base retAddr k
          ⟨core₀, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ with
      | .ok state => finish core₀ retAddr state
      | .error _ => .stuck := by
  have selected := object.entry
  rw [entry, stream.entryOffset] at selected
  simp only [exec, object.text, selected, hret]
  rfl

include stream object entry hret in
theorem exec_exit_compact (hout : input.encoded.text.size ≤ (retAddr - base).toNat) {n : Nat}
    {holes : Stream.Holes} {after : Machine} {st val : Word}
    (steps : Stream.SafeSteps Runtime.rejecting checked n (fun _ => False) (Machine.initial checked core₀)
      holes after)
    (exit : Exit core₀ retAddr st val after) :
    ∃ k mem, exec bytes input.exportName base core₀ flags k = statusResult st val mem ∧
      Stream.MemoryRelated holes after.core.memory mem := by
  obtain ⟨count, s, _, _, executed, rip, related⟩ :=
    StreamCompact.SafeSteps.run_with_calls_compact steps stream base _
      (StreamCompact.initial_related_with checked plan base core₀ flags) exit.halted exit.slot
  have rax := steps.steps.halted_rax rfl exit.halted
  have register (target : GPR) (other : target ≠ .rsp) : s.core.readReg target = after.core.readReg target := by
    rw [← related.readReg target]
    simp [Core.readReg, Core.setReg, Registers.set, other]
  have hrestored : restored core₀ s = true := by
    simp only [restored, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rw [← related.readReg .rsp, exit.rsp]
      simp [Core.readReg, Core.setReg, Registers.set]
    · rw [Array.all_eq_true_iff_forall_mem]
      intro r hr
      have hr' : r ∈ SysV.calleeSaved := hr
      rw [register r (rsp_not_calleeSaved hr'), exit.saved r hr']
      simp
  refine ⟨count, s.core.memory, ?_, related.memory⟩
  rw [exec_eq_compact stream object entry hret, runTo_of_run (rip ▸ hout) executed]
  simp only [finish, rip, ite_true, hrestored]
  rw [register .rax (by decide), register .rdx (by decide), rax, exit.value]

include stream object entry hret in
theorem exec_running_compact (hout : input.encoded.text.size ≤ (retAddr - base).toNat) {n : Nat}
    {holes : Stream.Holes} {after : Machine}
    (steps : Stream.SafeSteps Runtime.rejecting checked n (fun _ => False) (Machine.initial checked core₀)
      holes after)
    (running : after.status = .running) (pos : 0 < n) :
    exec bytes input.exportName base core₀ flags ((n - 1) / 2) = .timeout := by
  obtain ⟨count, final, le, executed, _⟩ :=
    safeSteps_bytes_compact stream base steps
      (StreamCompact.initial_related_with checked plan base core₀ flags) running
  have hle : n ≤ 2 * count := by simpa [Machine.initial] using le
  obtain ⟨r, hr⟩ : ∃ r, count = (n - 1) / 2 + (r + 1) := ⟨count - (n - 1) / 2 - 1, by omega⟩
  rw [hr, Stream.byte_run_add] at executed
  cases h₁ : ByteEval.run input.encoded.text base ((n - 1) / 2)
      ⟨core₀, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ with
  | error e => rw [h₁] at executed; cases executed
  | ok s₁ =>
    rw [h₁] at executed
    simp only [bind, Except.bind] at executed
    cases hs : ByteEval.step input.encoded.text base s₁ with
    | error e => simp [ByteEval.run, hs] at executed; cases executed
    | ok s₂ =>
      have hne : s₁.rip ≠ retAddr := fun heq => by
        have := step_inText hs
        rw [heq] at this
        omega
      rw [exec_eq_compact stream object entry hret, runTo_of_run hout h₁]
      simp [finish, hne]

include stream object entry hret in
theorem sim_of_ends_compact (hout : input.encoded.text.size ≤ (retAddr - base).toNat) {α : Type}
    {Final : α → Word → Memory → Stream.Holes → Prop} {c : Nat → Result α}
    {b f : Nat → Nat} (hb : ∀ k, 2 * k + 1 ≤ b (f k))
    (hends : ∀ k, c k ≠ .stuck → Ends checked core₀ retAddr Final (b k) (c k)) :
    Sim (Lifted Final) f c (exec bytes input.exportName base core₀ flags) where
  forward k hk := by
    cases hc : c k with
    | stuck => exact ⟨0, .stuck⟩
    | timeout => exact absurd hc hk
    | ok v =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex, hf⟩
      · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, hm⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_zero]; exact .ok ⟨_, _, hf, hm⟩⟩
    | resource failure =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex⟩
      · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_code]; exact .resource _⟩
    | trap =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex⟩
      · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_four]; exact .trap⟩
  timeout k hk := by
    obtain ⟨n, holes, after, steps, h⟩ := hends (f k) (by simp [hk])
    rw [hk] at h
    have hbk := hb k
    rcases h with ⟨val, ex⟩ | ⟨le, running⟩
    · obtain ⟨k', mem, he, _⟩ := exec_exit_compact stream object entry hret hout (flags := flags) steps ex
      rw [statusResult_two] at he
      by_cases ht : exec bytes input.exportName base core₀ flags k = .timeout
      · exact .inl ht
      · refine .inr ⟨.stack, ?_⟩
        rw [(exec_mono bytes input.exportName base core₀ flags).eq_of_ne_timeout (k' := k') ht
          (by rw [he]; simp), he]
    · have := exec_running_compact stream object entry hret hout (flags := flags) steps running (by omega)
      exact .inl ((exec_mono bytes input.exportName base core₀ flags).timeout_of_le (by omega) this)

end ObjectCompact

section CallCompact

variable {checked : Checked} {plan : EncodingPlan} {output : Encode.Output}
  {bytes : ByteArray} {name : String}
  (stream : StreamCompact.Valid checked.program plan output)
  (htext : ELFRead.text? bytes = some output.text)
  (hsym : ELF.symbol? bytes name = output.blockOffsets[checked.program.entry.toNat]?)
  {base : Word} {core₀ : Core} {flags : ByteEval.Flags} {retAddr : Word}
  (hret : core₀.memory.read64? (core₀.readReg .rsp) = .ok retAddr)

include stream htext hsym hret in
theorem call_eq_compact (k : Nat) :
    call bytes name base core₀ flags k =
      match runTo output.text base retAddr k
          ⟨core₀, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ with
      | .ok state => finish core₀ retAddr state
      | .error _ => .stuck := by
  rw [stream.entryOffset] at hsym
  simp only [call, htext, hsym, hret]
  rfl

include stream htext hsym hret in
theorem call_exit_compact (hout : output.text.size ≤ (retAddr - base).toNat) {n : Nat}
    {holes : Stream.Holes} {after : Machine} {st val : Word}
    (steps : Stream.SafeSteps Runtime.rejecting checked n (fun _ => False) (Machine.initial checked core₀)
      holes after)
    (exit : Exit core₀ retAddr st val after) :
    ∃ k mem, call bytes name base core₀ flags k = statusResult st val mem ∧
      Stream.MemoryRelated holes after.core.memory mem := by
  obtain ⟨count, s, _, _, executed, rip, related⟩ :=
    StreamCompact.SafeSteps.run_with_calls_compact steps stream base _
      (StreamCompact.initial_related_with checked plan base core₀ flags) exit.halted exit.slot
  have rax := steps.steps.halted_rax rfl exit.halted
  have register (target : GPR) (other : target ≠ .rsp) : s.core.readReg target = after.core.readReg target := by
    rw [← related.readReg target]
    simp [Core.readReg, Core.setReg, Registers.set, other]
  have hrestored : restored core₀ s = true := by
    simp only [restored, Bool.and_eq_true, beq_iff_eq]
    refine ⟨?_, ?_⟩
    · rw [← related.readReg .rsp, exit.rsp]
      simp [Core.readReg, Core.setReg, Registers.set]
    · rw [Array.all_eq_true_iff_forall_mem]
      intro r hr
      have hr' : r ∈ SysV.calleeSaved := hr
      rw [register r (rsp_not_calleeSaved hr'), exit.saved r hr']
      simp
  refine ⟨count, s.core.memory, ?_, related.memory⟩
  rw [call_eq_compact stream htext hsym hret, runTo_of_run (rip ▸ hout) executed]
  simp only [finish, rip, ite_true, hrestored]
  rw [register .rax (by decide), register .rdx (by decide), rax, exit.value]

include stream htext hsym hret in
theorem call_running_compact (hout : output.text.size ≤ (retAddr - base).toNat) {n : Nat}
    {holes : Stream.Holes} {after : Machine}
    (steps : Stream.SafeSteps Runtime.rejecting checked n (fun _ => False) (Machine.initial checked core₀)
      holes after)
    (running : after.status = .running) (pos : 0 < n) :
    call bytes name base core₀ flags ((n - 1) / 2) = .timeout := by
  obtain ⟨count, final, le, executed, _⟩ :=
    safeSteps_bytes_compact stream base steps
      (StreamCompact.initial_related_with checked plan base core₀ flags) running
  have hle : n ≤ 2 * count := by simpa [Machine.initial] using le
  obtain ⟨r, hr⟩ : ∃ r, count = (n - 1) / 2 + (r + 1) := ⟨count - (n - 1) / 2 - 1, by omega⟩
  rw [hr, Stream.byte_run_add] at executed
  cases h₁ : ByteEval.run output.text base ((n - 1) / 2)
      ⟨core₀, base + UInt64.ofNat (blockStartWith checked.program plan checked.program.entry.toNat), flags⟩ with
  | error e => rw [h₁] at executed; cases executed
  | ok s₁ =>
    rw [h₁] at executed
    simp only [bind, Except.bind] at executed
    cases hs : ByteEval.step output.text base s₁ with
    | error e => simp [ByteEval.run, hs] at executed; cases executed
    | ok s₂ =>
      have hne : s₁.rip ≠ retAddr := fun heq => by
        have := step_inText hs
        rw [heq] at this
        omega
      rw [call_eq_compact stream htext hsym hret, runTo_of_run hout h₁]
      simp [finish, hne]

include stream htext hsym hret in
theorem call_sim_of_ends_compact (hout : output.text.size ≤ (retAddr - base).toNat) {α : Type}
    {Final : α → Word → Memory → Stream.Holes → Prop} {c : Nat → Result α}
    {b f : Nat → Nat} (hb : ∀ k, 2 * k + 1 ≤ b (f k))
    (hends : ∀ k, c k ≠ .stuck → Ends checked core₀ retAddr Final (b k) (c k)) :
    Sim (Lifted Final) f c (call bytes name base core₀ flags) where
  forward k hk := by
    cases hc : c k with
    | stuck => exact ⟨0, .stuck⟩
    | timeout => exact absurd hc hk
    | ok v =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex, hf⟩
      · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, hm⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_zero]; exact .ok ⟨_, _, hf, hm⟩⟩
    | resource failure =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex⟩
      · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_code]; exact .resource _⟩
    | trap =>
      obtain ⟨n, holes, after, steps, h⟩ := hends k (by simp [hc])
      rw [hc] at h
      rcases h with ⟨val, ex⟩ | ⟨val, ex⟩
      · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_two]; exact .resource _⟩
      · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
        exact ⟨k', by rw [he, statusResult_four]; exact .trap⟩
  timeout k hk := by
    obtain ⟨n, holes, after, steps, h⟩ := hends (f k) (by simp [hk])
    rw [hk] at h
    have hbk := hb k
    rcases h with ⟨val, ex⟩ | ⟨le, running⟩
    · obtain ⟨k', mem, he, _⟩ := call_exit_compact stream htext hsym hret hout (flags := flags) steps ex
      rw [statusResult_two] at he
      by_cases ht : call bytes name base core₀ flags k = .timeout
      · exact .inl ht
      · refine .inr ⟨.stack, ?_⟩
        rw [(call_mono bytes name base core₀ flags).eq_of_ne_timeout (k' := k') ht
          (by rw [he]; simp), he]
    · have := call_running_compact stream htext hsym hret hout (flags := flags) steps running (by omega)
      exact .inl ((call_mono bytes name base core₀ flags).timeout_of_le (by omega) this)

end CallCompact

end IxCC.X86.ObjectEval
