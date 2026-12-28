import IxCC.X86.StreamTrace

/-! Executable decisions for the concrete call/stack conditions. These
instances evaluate the stated predicates; they introduce no reflection axiom. -/

namespace IxCC.X86.Stream

instance (result : Except MemoryFault Word) (value : Word) : Decidable (result = .ok value) := by
  cases result with
  | error fault => exact isFalse (by intro impossible; cases impossible)
  | ok result => exact decidable_of_iff (result = value) ⟨congrArg Except.ok, Except.ok.inj⟩

instance (address candidate : Word) (count : Nat) : Decidable (inRange address count candidate) := by
  unfold inRange
  infer_instance

instance (holes : Holes) [DecidablePred holes] (address : Word) (count : Nat) :
    DecidablePred (addRange holes address count) := fun candidate => by
  unfold addRange
  infer_instance

instance (holes : Holes) [DecidablePred holes] (address : Word) (count : Nat) :
    DecidablePred (clearRange holes address count) := fun candidate => by
  unfold clearRange
  infer_instance

instance (holes : Holes) [DecidablePred holes] (address : Word) (count : Nat) :
    Decidable (ReadableData holes address count) := by
  unfold ReadableData
  infer_instance

instance (frames : List ReturnFrame) (address : Word) (count : Nat) :
    Decidable (FramesDisjoint frames address count) := by
  unfold FramesDisjoint
  infer_instance

instance (holes : Holes) [DecidablePred holes] (frames : List ReturnFrame)
    (operation : Decode.Operation) (core : Core) : Decidable (OperationSafe holes frames operation core) := by
  unfold OperationSafe
  infer_instance

@[instance_reducible] def clearAccessesDecidable (holes : Holes) [DecidablePred holes] :
    (accesses : List Access) → DecidablePred (clearAccesses holes accesses)
  | [] => inferInstanceAs (DecidablePred holes)
  | access :: accesses =>
      clearAccessesDecidable (clearRange holes access.address access.bytes) accesses

instance (holes : Holes) [DecidablePred holes] (accesses : List Access) :
    DecidablePred (clearAccesses holes accesses) := clearAccessesDecidable holes accesses

instance (holes : Holes) [DecidablePred holes] (operation : Decode.Operation) (core : Core) :
    DecidablePred (nextHoles holes operation core) := by
  unfold nextHoles
  infer_instance

instance (holes : Holes) [DecidablePred holes] (bytes : ByteArray) (relRip : Word) (core : Core) :
    DecidablePred (byteStepHoles holes bytes relRip core) := by
  unfold byteStepHoles
  infer_instance

instance (holes : Holes) [DecidablePred holes] (frames : List ReturnFrame)
    (bytes : ByteArray) (relRip : Word) (core : Core) :
    Decidable (ByteStepSafe holes frames bytes relRip core) := by
  unfold ByteStepSafe
  haveI : Decidable (∀ d, Decode.decodeAt bytes relRip.toNat = some d →
      match d.operation with | .op o _ => o.mn ≠ .call ∧ o.mn ≠ .ret) := by
    cases hd : Decode.decodeAt bytes relRip.toNat with
    | none => exact isTrue (fun _ h => by cases h)
    | some d =>
        cases d with
        | mk op len =>
            cases op with
            | op o args =>
                exact decidable_of_iff (o.mn ≠ .call ∧ o.mn ≠ .ret)
                  ⟨fun h d' hd' => by cases hd'; exact h, fun h => h _ rfl⟩
  infer_instance

instance (holes : Holes) [DecidablePred holes] (terminator : Terminator) (core : Core)
    (kernel : Option KernelState) : DecidablePred (terminatorHoles holes terminator core kernel) := by
  unfold terminatorHoles
  cases terminator with
  | jump _ | tailCall _ | ret => infer_instance
  | branch _ _ _ _ _ _ => infer_instance
  | externBlob k =>
      dsimp only
      split <;> infer_instance

instance (program : Program) (machine : Machine) (holes : Holes) [DecidablePred holes] :
    DecidablePred (holeStep program machine holes) := by
  unfold holeStep
  repeat' split
  all_goals infer_instance

instance (program : Program) (holes : Holes) [DecidablePred holes] (machine : Machine) :
    Decidable (SafeAt program holes machine) := by
  unfold SafeAt
  repeat' split
  all_goals infer_instance

def safeTraceDecidable (runtime : Runtime) (checked : Checked) (fuel : Nat)
    (holes : Holes) [DecidablePred holes] (machine : Machine) : Decidable (SafeTrace runtime checked fuel holes machine) :=
  match fuel with
  | 0 => isTrue trivial
  | fuel + 1 => by
      unfold SafeTrace
      letI := safeTraceDecidable runtime checked fuel (holeStep checked.program machine holes) (step runtime checked machine)
      split <;> infer_instance

instance (runtime : Runtime) (checked : Checked) (fuel : Nat) (holes : Holes) [DecidablePred holes] (machine : Machine) :
    Decidable (SafeTrace runtime checked fuel holes machine) := safeTraceDecidable runtime checked fuel holes machine

end IxCC.X86.Stream
