import IxCC.Lir.Proof.Run
import IxCC.Cfg.Rc.Proof.Native.Outcome
import IxCC.Cfg.Rc.Proof.Native.Pipeline
import IxCC.Cfg.Rc.Proof.Native.Split
import IxCC.Cfg.Rc.Proof.Physical.Admission

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Native.Spec

/-- A genuine label/layout simulation preserves every non-stuck executable
outcome at the same clock, including timeouts and the full returned memory. -/
theorem program_eval_transfer {source target : Lir.Program}
    {labels : Nat → Lir.Label → Lir.Label → Prop}
    (simulation : Lir.ProgSim source target labels)
    (clock : Nat) (words : List Lir.Word) (memory : X86.Memory) (context : Lir.Word)
    (regular : Lir.eval source clock words memory context ≠ .stuck) :
    Lir.eval target clock words memory context = Lir.eval source clock words memory context := by
  cases entered : Lir.enter source source.main words with
  | none =>
    exact False.elim (regular (by simp [Lir.eval, Lir.State.initial, entered]))
  | some callee =>
    have initialized : Lir.State.initial source words memory context =
        some ({mem := memory, ctx := context, stack := [callee]} : Lir.State) := by
      simp [Lir.State.initial, entered]
    obtain ⟨callee', entered', related⟩ := simulation.enter entered
    have initialized' : Lir.State.initial target words memory context =
        some ({mem := memory, ctx := context, stack := [callee']} : Lir.State) := by
      simp [Lir.State.initial, simulation.main, entered']
    have states : Lir.StateRel labels
        {mem := memory, ctx := context, stack := [callee]}
        {mem := memory, ctx := context, stack := [callee']} :=
      ⟨rfl, rfl, .cons related .nil⟩
    exact (Lir.runs_eval initialized').eq
      (simulation.lockStep.reaches ((Lir.runs_eval initialized) clock) regular states)

/-- Same-clock non-stuck preservation transports any retained value relation
without discarding or reconstructing its physical return witness. -/
theorem eval_transfer_sim {source target : Lir.Program}
    {words : List Lir.Word} {memory : X86.Memory} {context : Lir.Word}
    (transfer : ∀ clock, Lir.eval source clock words memory context ≠ .stuck →
      Lir.eval target clock words memory context = Lir.eval source clock words memory context)
    {run : Nat → Sem.Result Fir.Val} {R : Fir.Val → (List Lir.Word × X86.Memory) → Prop}
    {clockMap : Nat → Nat}
    (simulation : Sem.Sim R clockMap run (fun clock => Lir.eval source clock words memory context)) :
    Sem.Sim R clockMap run (fun clock => Lir.eval target clock words memory context) where
  forward clock regular := by
    obtain ⟨targetClock, related⟩ := simulation.forward clock regular
    by_cases stuck : Lir.eval source targetClock words memory context = .stuck
    · have sourceStuck : run clock = .stuck := (stuck ▸ related).of_stuck
      exact ⟨0, sourceStuck ▸ .stuck⟩
    · exact ⟨targetClock, (transfer targetClock stuck).symm ▸ related⟩
  timeout clock timedOut := by
    rcases simulation.timeout clock timedOut with timeout | ⟨resource, failed⟩
    · exact .inl ((transfer clock (by rw [timeout]; intro h; cases h)).trans timeout)
    · exact .inr ⟨resource, (transfer clock (by rw [failed]; intro h; cases h)).trans failed⟩

end IxCC.Cfg.Rc.Native.Spec
