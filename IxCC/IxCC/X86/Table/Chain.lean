import IxCC.X86.Table.Exec

/-!
# Flag chains

A flag chain is a list of table rows run back to back on one core as one
typed instruction (`Instr.chain`): each row reads only flags that an earlier
row of the same chain defined (`chainFlagsOk`), so the chain computes the same
core from any flags it starts with, and no flag value crosses the typed
instruction's boundary. A fused pair is the two-row case with a flags-only
producer; a chain also lets a row both write registers and leave the flags the
next row reads (an `add` before an `adc`, an `adc` before a `setb`).

The rows of a chain are listed, not control, without stack traffic, with
operands of their slot kinds, and with no memory operand (`chainRowOk`); a
chain has two to `maxChain` rows. -/

namespace IxCC.X86

/-- The four modelled flags. -/
def Flag.all : List Flag := [.cf, .zf, .sf, .of]

theorem Flag.mem_all (flag : Flag) : flag ∈ Flag.all := by
  cases flag <;> decide

/-- The flags defined after row `o` when `defined` were defined before it: the
flags it sets, and those it leaves unchanged that were defined. -/
def flagsAfter (defined : List Flag) (o : Op) : List Flag :=
  Flag.all.filter fun flag =>
    match (desc o).flagsOut flag with
    | .set => true
    | .unchanged => defined.contains flag
    | .undefined => false

/-- Each row reads only flags that an earlier row defined, starting from
`defined`. -/
def chainFlagsOk : List Flag → List Op → Bool
  | _, [] => true
  | defined, o :: os => (desc o).flagsIn.all defined.contains && chainFlagsOk (flagsAfter defined o) os

/-- The most rows one chain may have (sized for wide unrolled carry/ADX chains). -/
def maxChain : Nat := 64

/-- A memory operand. -/
def Arg.isMem : Arg → Bool
  | .mem _ => true
  | _ => false

/-- A row a chain may contain: listed, not control, no stack traffic, operands of
its slot kinds, none of them in memory. -/
def chainRowOk (part : Op × List Arg) : Bool :=
  Op.rows.contains part.1 && !part.1.control && (desc part.1).stack == .none && part.1.argsOk part.2 &&
    !part.2.any Arg.isMem

/-- A well-formed chain: two to `maxChain` rows, each one a chain row, and each
reading only flags an earlier one defined. -/
def chainOk (parts : List (Op × List Arg)) : Bool :=
  decide (2 ≤ parts.length) && decide (parts.length ≤ maxChain) && parts.all chainRowOk &&
    chainFlagsOk [] (parts.map (·.1))

/-- Run rows in order on one core, threading the flags. -/
def execChain : List (Op × List Arg) → Core → ByteEval.Flags → Except ExecFault (Core × ByteEval.Flags)
  | [], core, flags => .ok (core, flags)
  | part :: rest, core, flags =>
      match part.1.exec part.2 core flags with
      | .ok (core', flags') => execChain rest core' flags'
      | .error fault => .error fault

@[simp] theorem execChain_nil (core : Core) (flags : ByteEval.Flags) : execChain [] core flags = .ok (core, flags) :=
  rfl

theorem execChain_cons (part : Op × List Arg) (rest : List (Op × List Arg)) (core : Core)
    (flags : ByteEval.Flags) :
    execChain (part :: rest) core flags =
      match part.1.exec part.2 core flags with
      | .ok (core', flags') => execChain rest core' flags'
      | .error fault => .error fault := rfl

theorem chainRowOk_facts {part : Op × List Arg} (h : chainRowOk part = true) :
    part.1 ∈ Op.rows ∧ part.1.control = false ∧ (desc part.1).stack = .none ∧ part.1.argsOk part.2 = true ∧
      ∀ arg ∈ part.2, arg.isMem = false := by
  simp only [chainRowOk, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', beq_iff_eq,
    List.any_eq_false] at h
  obtain ⟨⟨⟨⟨row, control⟩, stack⟩, args⟩, mem⟩ := h
  exact ⟨row, control, stack, args, fun arg member => by simpa using mem arg member⟩

theorem chainOk_facts {parts : List (Op × List Arg)} (h : chainOk parts = true) :
    2 ≤ parts.length ∧ parts.length ≤ maxChain ∧ (∀ part ∈ parts, chainRowOk part = true) ∧
      chainFlagsOk [] (parts.map (·.1)) = true := by
  simp only [chainOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ## Flag agreement -/

/-- Two flag states agree on the flags `defined`. -/
def Flags.AgreeOn (defined : List Flag) (first second : ByteEval.Flags) : Prop :=
  ∀ flag ∈ defined, first.get flag = second.get flag

/-- Any two flag states agree on no flags. -/
theorem Flags.agreeOn_nil (first second : ByteEval.Flags) : Flags.AgreeOn [] first second := by
  intro flag member
  cases member

theorem restrict_agree {reads defined : List Flag} (sub : ∀ flag ∈ reads, flag ∈ defined)
    {first second : ByteEval.Flags} (agree : Flags.AgreeOn defined first second) :
    first.restrict reads = second.restrict reads := by
  have same : ∀ flag, reads.contains flag = true → first.get flag = second.get flag := fun flag found =>
    agree flag (sub flag (List.contains_iff_mem.mp found))
  have cf := same .cf
  have zf := same .zf
  have sf := same .sf
  have of := same .of
  simp only [ByteEval.Flags.get] at cf zf sf of
  simp only [ByteEval.Flags.restrict]
  congr 1 <;> split <;> simp_all

theorem merge_get (effect : Flag → FlagEffect) (before computed : ByteEval.Flags) (flag : Flag) :
    (before.merge effect computed).get flag = (effect flag).pick (before.get flag) (computed.get flag) := by
  cases flag <;> rfl

theorem merge_agree {defined : List Flag} {first second : ByteEval.Flags}
    (agree : Flags.AgreeOn defined first second) (o : Op) (computed : ByteEval.Flags) :
    Flags.AgreeOn (flagsAfter defined o) (first.merge (desc o).flagsOut computed)
      (second.merge (desc o).flagsOut computed) := by
  intro flag member
  rw [merge_get, merge_get]
  simp only [flagsAfter, List.mem_filter] at member
  obtain ⟨_, keep⟩ := member
  cases h : (desc o).flagsOut flag with
  | set => rfl
  | undefined => rfl
  | unchanged =>
      simp only [h] at keep
      simp only [FlagEffect.pick]
      exact agree flag (List.contains_iff_mem.mp keep)

/-- A row whose input flags are defined computes the same result from flags
that agree on the defined ones, and leaves flags that agree on what it defines. -/
theorem exec_agree {o : Op} {defined : List Flag} (reads : (desc o).flagsIn.all defined.contains = true)
    {first second : ByteEval.Flags} (agree : Flags.AgreeOn defined first second) (args : List Arg)
    (core : Core) :
    (o.exec args core first).map (·.1) = (o.exec args core second).map (·.1) ∧
      ∀ core₁ flags₁ core₂ flags₂, o.exec args core first = .ok (core₁, flags₁) →
        o.exec args core second = .ok (core₂, flags₂) → Flags.AgreeOn (flagsAfter defined o) flags₁ flags₂ := by
  have sub : ∀ flag ∈ (desc o).flagsIn, flag ∈ defined := fun flag member =>
    List.contains_iff_mem.mp (List.all_eq_true.mp reads flag member)
  have same := restrict_agree sub agree
  unfold Op.exec
  rw [same]
  cases o.run args core (second.restrict (desc o).flagsIn) with
  | error fault => exact ⟨rfl, fun _ _ _ _ h => by simp [bind, Except.bind] at h⟩
  | ok result =>
      obtain ⟨final, out⟩ := result
      refine ⟨rfl, fun core₁ flags₁ core₂ flags₂ h₁ h₂ => ?_⟩
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h₁ h₂
      rw [← h₁.2, ← h₂.2]
      exact merge_agree agree o out.flags

/-- A chain whose flag condition holds from `defined` computes the same core or
the same fault from flags that agree on `defined`. -/
theorem execChain_agree :
    ∀ {parts : List (Op × List Arg)} {defined : List Flag}, chainFlagsOk defined (parts.map (·.1)) = true →
      ∀ {first second : ByteEval.Flags}, Flags.AgreeOn defined first second → ∀ (core : Core),
        (execChain parts core first).map (·.1) = (execChain parts core second).map (·.1)
  | [], _, _, _, _, _, _ => rfl
  | part :: rest, defined, ok, first, second, agree, core => by
      simp only [List.map_cons, chainFlagsOk, Bool.and_eq_true] at ok
      have row := exec_agree ok.1 agree part.2 core
      obtain ⟨same, after⟩ := row
      rw [execChain_cons, execChain_cons]
      cases h₁ : part.1.exec part.2 core first with
      | error fault₁ =>
          cases h₂ : part.1.exec part.2 core second with
          | error fault₂ =>
              rw [h₁, h₂] at same
              simp only [Except.map, Except.error.injEq] at same
              simp [same]
          | ok value => rw [h₁, h₂] at same; simp [Except.map] at same
      | ok value₁ =>
          cases h₂ : part.1.exec part.2 core second with
          | error fault => rw [h₁, h₂] at same; simp [Except.map] at same
          | ok value₂ =>
              obtain ⟨core₁, flags₁⟩ := value₁
              obtain ⟨core₂, flags₂⟩ := value₂
              rw [h₁, h₂] at same
              simp only [Except.map, Except.ok.injEq] at same
              subst same
              exact execChain_agree ok.2 (after _ _ _ _ h₁ h₂) core₁

end IxCC.X86
