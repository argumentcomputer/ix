import IxCC.Sys.Op
import IxCC.Sys.Prog
import IxCC.Sem.Result

/-!
# X4 Heap-State Session Model, `Tier1S` Trace Refinement & `Tier2S` Confinement (`IxCC.Sys.Session.Model`)

Kernel-pure, universe-0 (`Type 0`, zero `IO`, zero `partial`, zero `sorry`, zero custom axioms)
formalization of the Rust Parity Plan P3 E3 **X4 heap-state executable session model** for
`IxCC.Sys.Prog`:

1. **Wire encoding (`opTagCode` / `opTagOfCode?`, `doneCode = 12`)**:
   Maps the 12 P0 `IxCC.Sys.OpTag` constructors plus clean completion (`doneCode = 12`) to
   64-bit mailbox discriminants shared with `IxCC.X86.Exe.SessionShell`.
2. **Persistent heap memory & frame-stable heap relation (`HeapWindow`, `HeapRel`)**:
   Unlike X0 numeric state machines (`IxCC.Exe.Machine`, where `cx_init` wipes the region on
   every step), an X4 session initializes its heap region `[win.base, win.base + win.size)`
   **once** and re-passes the heap-state root word `state : UInt64` across every syscall.
   `HeapRel S win` requires frame stability (`win.agrees m₁ m₂ → rel s w m₁ → rel s w m₂`),
   capturing the exact guarantee that kernel syscalls writing strictly inside a disjoint I/O
   buffer preserve the live X4 heap invariant byte-for-byte.
3. **Session trace semantics (`X4Call`, `X4Event`, `X4Reaches`, `X4Last`, `X4Performs`)**:
   Models finite traces of an X4 heap-state executable under an operation-confinement envelope
   `allowed : OpTag → Prop` and arbitrary frame-preserving kernel answers.
4. **Core theorems**:
   - `X4Reaches.refines_stepMachine` & `X4Performs.refines_stepMachine`: per-step refinement
     (`X4StepRefines`) lifts to arbitrary finite X4 session traces over persistent heap memory.
   - **`X4Performs.tier1S` (`Tier1S`)**: every finite prefix of the X4 session's system-call
     trace agrees with the kernel meaning of `IxCC.Sys.Prog.next`.
   - **`X4Performs.tier2S` (`Tier2S`)**: every emitted system call lies strictly within the
     statically proved `Prog.UsesOnly` operation set `allowed`, and no requested operation can
     trigger a confinement violation.
   - Executable deterministic simulator `runStepMachine` + `runStepMachine_performs` for
     differential testing against `Prog.next` and `RunIO.runIO`.
-/

set_option autoImplicit false

namespace IxCC.Sys.Session

open IxCC.Sys
open IxCC.Sem (Resource)

/-! ## Wire Encoding for `OpTag` and Shell Exit Statuses -/

/-- Wire code for each P0 `OpTag` written into `X4Mailbox.opTag` (`0..11`). -/
def opTagCode : OpTag → Nat
  | .read => 0
  | .write => 1
  | .openat => 2
  | .close => 3
  | .lseek => 4
  | .pread64 => 5
  | .pwrite64 => 6
  | .statx => 7
  | .getdents64 => 8
  | .clockGettime => 9
  | .getrandom => 10
  | .exitGroup => 11

/-- Wire code for clean session completion (`Prog.head p = .done ()`). -/
def doneCode : Nat := 12

/-- Decode a mailbox wire code (`0..11`) back into an `OpTag`. -/
def opTagOfCode? : Nat → Option OpTag
  | 0 => some .read
  | 1 => some .write
  | 2 => some .openat
  | 3 => some .close
  | 4 => some .lseek
  | 5 => some .pread64
  | 6 => some .pwrite64
  | 7 => some .statx
  | 8 => some .getdents64
  | 9 => some .clockGettime
  | 10 => some .getrandom
  | 11 => some .exitGroup
  | _ => none

theorem opTagOfCode_code (t : OpTag) : opTagOfCode? (opTagCode t) = some t := by
  cases t <;> rfl

theorem opTagCode_lt_done (t : OpTag) : opTagCode t < doneCode := by
  cases t <;> decide

theorem opTagCode_injective {t₁ t₂ : OpTag} (h : opTagCode t₁ = opTagCode t₂) : t₁ = t₂ := by
  have h' := congrArg opTagOfCode? h
  rw [opTagOfCode_code, opTagOfCode_code] at h'
  exact Option.some.inj h'

/-- Mailbox answer tag: `0` = initial call (before any syscall), `1` = ok, `2` = errno. -/
def ansTagInit : Nat := 0
def ansTagOk : Nat := 1
def ansTagErr : Nat := 2

/-! ## Fail-Closed Shell Exit Statuses -/

/-- Resource failure exit statuses (`65..67`), unified with `IxCC.Exe.Machine`. -/
def statusOf : Resource → Nat
  | .heap => 65
  | .stack => 66
  | .natOverflow => 67

/-- Compiled step trapped (wrapper status `4`). -/
def statusTrap : Nat := 68
/-- Calling convention breach (`rsp` moved or unknown status word). -/
def statusAbi : Nat := 70
/-- Protocol answer mismatch / invalid decoded answer. -/
def statusBadAnswer : Nat := 71
/-- Disallowed operation tag, unknown wire code, or buffer length exceeding `bufSize`. -/
def statusDisallowed : Nat := 72
/-- Kernel returned a count exceeding the requested buffer length. -/
def statusKernelOverrun : Nat := 73
/-- Failure diagnostic write to `stderr` failed. -/
def statusWriteFailed : Nat := 74
/-- Startup confinement (`rt_sigaction`/`prctl`/`seccomp`) failed. -/
def statusConfine : Nat := 75

/-! ## Persistent X4 Heap Window & Frame-Stable Heap Invariant -/

/-- Byte-addressed flat memory snapshot. -/
abbrev HeapMem := Nat → UInt8

/-- Contiguous persistent heap region `[base, base + size)`. -/
structure HeapWindow where
  base : Nat
  size : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Address membership in a `HeapWindow`. -/
def HeapWindow.contains (win : HeapWindow) (a : Nat) : Prop :=
  win.base ≤ a ∧ a < win.base + win.size

/-- Two memory snapshots agree byte-for-byte on every address inside `win`. -/
def HeapWindow.agrees (win : HeapWindow) (m₁ m₂ : HeapMem) : Prop :=
  ∀ a, win.contains a → m₁ a = m₂ a

theorem HeapWindow.agrees_refl (win : HeapWindow) (m : HeapMem) : win.agrees m m :=
  fun _ _ => rfl

theorem HeapWindow.agrees_symm {win : HeapWindow} {m₁ m₂ : HeapMem} (h : win.agrees m₁ m₂) :
    win.agrees m₂ m₁ :=
  fun a ha => (h a ha).symm

theorem HeapWindow.agrees_trans {win : HeapWindow} {m₁ m₂ m₃ : HeapMem}
    (h₁ : win.agrees m₁ m₂) (h₂ : win.agrees m₂ m₃) : win.agrees m₁ m₃ :=
  fun a ha => (h₁ a ha).trans (h₂ a ha)

/-- **Frame-stable X4 heap invariant** relating an abstract universe-0 machine state `s : S`
to a persistent heap-state root word `w : UInt64` and memory snapshot `m : HeapMem` inside
`win`. Frame stability guarantees that any kernel syscall writing strictly outside `win`
(e.g., into a disjoint I/O buffer segment) preserves `rel s w m`. -/
structure HeapRel (S : Type) (win : HeapWindow) where
  rel : S → UInt64 → HeapMem → Prop
  frame : ∀ {s w m₁ m₂}, win.agrees m₁ m₂ → rel s w m₁ → rel s w m₂

/-! ## X4 Step Outcomes, Events, and Trace Semantics -/

/-- Outcome of one call into a compiled X4 heap-state session object. -/
inductive X4StepOutcome where
  /-- Request a P0 syscall `op`, returning the updated persistent heap state `(nextState, mem')`. -/
  | request (nextState : UInt64) (mem' : HeapMem) (op : Op)
  /-- Clean completion (`opTag = doneCode`), yielding final heap memory `mem'`. -/
  | done (mem' : HeapMem)
  /-- Runtime resource exhaustion (`heap`, `stack`, `natOverflow`). -/
  | resource (r : Resource)
  /-- Compiled code trapped. -/
  | trap
  /-- ABI breach (`rsp` moved or unknown wrapper status). -/
  | badAbi
  /-- Malformed request, disallowed wire code, or unexpected protocol answer. -/
  | badRequest
  /-- Unspecified / stuck object execution. -/
  | stuck

/-- Nondeterministic relation describing calls to a compiled X4 step function:
`call state mem prevAns outcome` where `prevAns = none` on the initial call and
`prevAns = some ans` after a returning syscall. -/
abbrev X4Call := UInt64 → HeapMem → Option Answer → X4StepOutcome → Prop

/-- Observable external event of an X4 heap-state session. -/
inductive X4Event where
  /-- A returning P0 system call and the platform's answer. -/
  | call (op : Op) (ans : Answer)
  /-- Terminating `exit_group(status)` system call. -/
  | exitGroup (status : UInt8)
  /-- Clean completion (`doneCode`, shell exits 0). -/
  | done
  /-- Fail-closed shell termination with status `status`. -/
  | fail (status : Nat)
  deriving Inhabited

/-- Extract the requested `Op` from an `X4Event`, if it represents a program syscall. -/
def X4Event.op? : X4Event → Option Op
  | .call op _ => some op
  | .exitGroup status => some (.exitGroup status)
  | .done => none
  | .fail _ => none

/-- Extract the platform `Answer` from a returning `X4Event`. -/
def X4Event.ans? : X4Event → Option Answer
  | .call _ ans => some ans
  | .exitGroup _ => none
  | .done => none
  | .fail _ => none

/-- Collect all recorded returning-syscall answers from an `X4Event` trace prefix. -/
def traceAnswers : List X4Event → List Answer
  | [] => []
  | ev :: rest =>
      match ev.ans? with
      | some a => a :: traceAnswers rest
      | none => traceAnswers rest

theorem traceAnswers_nil : traceAnswers [] = [] := rfl

theorem traceAnswers_cons_call (op : Op) (ans : Answer) (rest : List X4Event) :
    traceAnswers (.call op ans :: rest) = ans :: traceAnswers rest := rfl

theorem traceAnswers_append (t₁ t₂ : List X4Event) :
    traceAnswers (t₁ ++ t₂) = traceAnswers t₁ ++ traceAnswers t₂ := by
  induction t₁ with
  | nil => rfl
  | cons ev rest ih =>
      simp only [List.cons_append, traceAnswers]
      cases ev.ans? with
      | none => exact ih
      | some a => simp [ih]

/-- Live session configuration between X4 step calls. -/
structure X4Config where
  state : UInt64
  mem : HeapMem
  prevAns : Option Answer

/-- **`X4Reaches win call allowed c t c'`**: starting at `c`, the X4 session performs a
sequence of returning syscalls `t` (each allowed by `allowed`, with platform memory updates
that preserve the persistent heap window `win`), arriving at `c'`. -/
inductive X4Reaches (win : HeapWindow) (call : X4Call) (allowed : OpTag → Prop) :
    X4Config → List X4Event → X4Config → Prop where
  | refl (c : X4Config) : X4Reaches win call allowed c [] c
  | step {c c' : X4Config} {nextState : UInt64} {mem₁ mem₂ : HeapMem} {op : Op} {ans : Answer}
      {rest : List X4Event}
      (hc : call c.state c.mem c.prevAns (.request nextState mem₁ op))
      (hnotExit : op.tag ≠ .exitGroup)
      (hallow : allowed op.tag)
      (hvalid : (Answer.decode op ans).isSome = true)
      (hframe : win.agrees mem₁ mem₂)
      (hrest : X4Reaches win call allowed ⟨nextState, mem₂, some ans⟩ rest c') :
      X4Reaches win call allowed c (.call op ans :: rest) c'

/-- **`X4Last call allowed c ev`**: final terminating event of an X4 session at configuration `c`. -/
inductive X4Last (call : X4Call) (allowed : OpTag → Prop) (c : X4Config) : X4Event → Prop where
  | exitGroup {nextState : UInt64} {mem₁ : HeapMem} {status : UInt8}
      (hc : call c.state c.mem c.prevAns (.request nextState mem₁ (.exitGroup status)))
      (hallow : allowed .exitGroup) :
      X4Last call allowed c (.exitGroup status)
  | disallowed {nextState : UInt64} {mem₁ : HeapMem} {op : Op}
      (hc : call c.state c.mem c.prevAns (.request nextState mem₁ op))
      (hdis : ¬ allowed op.tag) :
      X4Last call allowed c (.fail statusDisallowed)
  | done {mem₁ : HeapMem}
      (hc : call c.state c.mem c.prevAns (.done mem₁)) :
      X4Last call allowed c .done
  | resource {r : Resource}
      (hc : call c.state c.mem c.prevAns (.resource r)) :
      X4Last call allowed c (.fail (statusOf r))
  | trap
      (hc : call c.state c.mem c.prevAns .trap) :
      X4Last call allowed c (.fail statusTrap)
  | badAbi
      (hc : call c.state c.mem c.prevAns .badAbi) :
      X4Last call allowed c (.fail statusAbi)
  | badRequest
      (hc : call c.state c.mem c.prevAns .badRequest) :
      X4Last call allowed c (.fail statusDisallowed)

/-- **`X4Performs win call allowed c t`**: `t` is a finite trace of the X4 session from `c`
(either still running after `t`, or ending with `X4Last`). -/
def X4Performs (win : HeapWindow) (call : X4Call) (allowed : OpTag → Prop)
    (c : X4Config) (t : List X4Event) : Prop :=
  (∃ c', X4Reaches win call allowed c t c') ∨
  (∃ t₀ c' ev, t = t₀ ++ [ev] ∧ X4Reaches win call allowed c t₀ c' ∧ X4Last call allowed c' ev)

/-! ## Per-Step Heap Refinement Contract (`X4StepRefines`) -/

/-- **Per-step persistent-heap refinement** connecting an X4 object's calls (`call`) to a
universe-0 `Prog.StepMachine S` (`m`) via a frame-stable heap invariant `H : HeapRel S win`.
Every call either matches `m.observe` (establishing/preserving `H.rel` across the persistent
heap) or exits fail-closed with a `Sem.Resource` failure. -/
structure X4StepRefines {S : Type} {win : HeapWindow}
    (call : X4Call) (m : Prog.StepMachine S) (H : HeapRel S win) (initCfg : X4Config) : Prop where
  initPrev : initCfg.prevAns = none
  initStep :
    ∀ {out : X4StepOutcome},
      call initCfg.state initCfg.mem none out →
        (∃ nextState mem' op,
          out = .request nextState mem' op ∧
          m.observe m.init = .request op ∧
          H.rel m.init nextState mem') ∨
        (∃ mem', out = .done mem' ∧ m.observe m.init = .done) ∨
        (∃ r, out = .resource r)
  contStep :
    ∀ {s : S} {state : UInt64} {mem : HeapMem} {op : Op} {ans : Answer} {s' : S}
      {out : X4StepOutcome},
      H.rel s state mem →
      m.observe s = .request op →
      m.step s ans = some s' →
      call state mem (some ans) out →
        (∃ nextState mem' op',
          out = .request nextState mem' op' ∧
          m.observe s' = .request op' ∧
          H.rel s' nextState mem') ∨
        (∃ mem', out = .done mem' ∧ m.observe s' = .done) ∨
        (∃ r, out = .resource r)
  badAnsStep :
    ∀ {s : S} {state : UInt64} {mem : HeapMem} {op : Op} {ans : Answer} {out : X4StepOutcome},
      H.rel s state mem →
      m.observe s = .request op →
      m.step s ans = none →
      call state mem (some ans) out →
        out = .badRequest ∨ ∃ r, out = .resource r

/-- Semantic obligation for a single `StepMachine` step: whenever `m.observe s = .request op`
and `Answer.decode op ans` succeeds, `m.step s ans` succeeds as well. -/
def StepMachineTotal {S : Type} (m : Prog.StepMachine S) : Prop :=
  ∀ s op ans, m.observe s = .request op → (Answer.decode op ans).isSome = true →
    (m.step s ans).isSome = true

/-! ## Core `Tier1S` & `Tier2S` Session Refinement Theorems -/

private theorem traceAnswers_take_cons_call (op : Op) (ans : Answer) (rest : List X4Event) (k : Nat) :
    traceAnswers ((.call op ans :: rest).take (k + 1)) = ans :: traceAnswers (rest.take k) := by
  rfl

private theorem reaches_from_inv {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {m : Prog.StepMachine S} {H : HeapRel S win} {initCfg : X4Config}
    (href : X4StepRefines call m H initCfg) (htot : StepMachineTotal m)
    {s : S} {c c' : X4Config} {t : List X4Event}
    (hreach : X4Reaches win call allowed c t c')
    (hcfg :
      (c = initCfg ∧ s = m.init) ∨
      (∃ sPrev opPrev ansPrev,
        c.prevAns = some ansPrev ∧
        H.rel sPrev c.state c.mem ∧
        m.observe sPrev = .request opPrev ∧
        m.step sPrev ansPrev = some s)) :
    (∀ i (hi : i < t.length),
      ∃ op ans,
        t[i]'hi = .call op ans ∧
        m.run s (traceAnswers (t.take i)) = .request op ∧
        allowed op.tag ∧
        (Answer.decode op ans).isSome = true) ∧
    (∃ sFinal,
      ((c' = initCfg ∧ sFinal = m.init) ∨
       (∃ sPrev opPrev ansPrev,
         c'.prevAns = some ansPrev ∧
         H.rel sPrev c'.state c'.mem ∧
         m.observe sPrev = .request opPrev ∧
         m.step sPrev ansPrev = some sFinal)) ∧
      ∀ tail, m.run s (traceAnswers t ++ tail) = m.run sFinal tail) := by
  induction hreach generalizing s with
  | refl c =>
      refine ⟨(fun _ hi => by cases hi), ⟨s, ?_, fun tail => rfl⟩⟩
      rcases hcfg with ⟨rfl, rfl⟩ | hcont
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr hcont
  | @step c c' nextState mem₁ mem₂ op ans rest hc _ hallow hvalid hframe _ ih =>
      have hstepInfo : m.observe s = .request op ∧ H.rel s nextState mem₁ := by
        rcases hcfg with ⟨rfl, rfl⟩ | ⟨sPrev, opPrev, ansPrev, hpa, hrel, hobs, hst⟩
        · rw [href.initPrev] at hc
          rcases href.initStep hc with ⟨ns, m1, op1, heq, hobs1, hrel1⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
          · cases heq; exact ⟨hobs1, hrel1⟩
          · cases heq
          · cases heq
        · rw [hpa] at hc
          rcases href.contStep hrel hobs hst hc with ⟨ns, m1, op1, heq, hobs1, hrel1⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
          · cases heq; exact ⟨hobs1, hrel1⟩
          · cases heq
          · cases heq
      obtain ⟨hobsS, hrel1⟩ := hstepInfo
      have hrel2 : H.rel s nextState mem₂ := H.frame hframe hrel1
      have hstepSome : (m.step s ans).isSome = true := htot s op ans hobsS hvalid
      cases hms : m.step s ans with
      | none =>
          rw [hms] at hstepSome
          cases hstepSome
      | some sNext =>
          have ⟨hrestMatch, ⟨sFinal, hfinInv, hfinRun⟩⟩ :=
            ih (.inr ⟨s, op, ans, rfl, hrel2, hobsS, hms⟩)
          refine ⟨?_, ⟨sFinal, hfinInv, ?_⟩⟩
          · intro i hi
            cases i with
            | zero =>
                refine ⟨op, ans, rfl, ?_, hallow, hvalid⟩
                simp only [List.take_zero, traceAnswers, Prog.StepMachine.run, hobsS]
            | succ k =>
                have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
                obtain ⟨op', ans', hget, hrun', hall', hval'⟩ := hrestMatch k hk
                refine ⟨op', ans', hget, ?_, hall', hval'⟩
                rw [traceAnswers_take_cons_call]
                simp only [Prog.StepMachine.run, hobsS, hms]
                exact hrun'
          · intro tail
            simp only [traceAnswers_cons_call, List.cons_append, Prog.StepMachine.run, hobsS, hms]
            exact hfinRun tail

/-- **Event-level `Tier1S` agreement predicate**: compares an observable `X4Event` against the
`Action` predicted by `Prog.StepMachine.run` or `Prog.next` on the preceding answer prefix. -/
def EventMatchesAction (act : Action) : X4Event → Prop
  | .call op _ => act = .request op
  | .exitGroup status => act = .request (.exitGroup status)
  | .done => act = .done
  | .fail _ => True

/-- **Prefix refinement for `X4Reaches`**: every returning syscall in `t` matches
`m.run m.init (traceAnswers (t.take i))` and lies in `allowed`. -/
theorem X4Reaches.refines_stepMachine {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {m : Prog.StepMachine S} {H : HeapRel S win} {initCfg : X4Config}
    (href : X4StepRefines call m H initCfg) (htot : StepMachineTotal m)
    {c' : X4Config} {t : List X4Event}
    (hreach : X4Reaches win call allowed initCfg t c') :
    ∀ i (hi : i < t.length),
      ∃ op ans,
        t[i]'hi = .call op ans ∧
        m.run m.init (traceAnswers (t.take i)) = .request op ∧
        allowed op.tag := by
  have ⟨hmatch, _⟩ := reaches_from_inv href htot hreach (.inl ⟨rfl, rfl⟩)
  intro i hi
  obtain ⟨op, ans, hget, hrun, hall, _⟩ := hmatch i hi
  exact ⟨op, ans, hget, hrun, hall⟩

/-- **Complete trace refinement for `X4Performs` against `StepMachine`**:
every event `t[i]` in ANY finite X4 session trace `t` agrees with `m.run m.init (traceAnswers (t.take i))`,
every emitted syscall lies in `allowed`, and no `call`/`exitGroup` diverges from `m`. -/
theorem X4Performs.refines_stepMachine {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {m : Prog.StepMachine S} {H : HeapRel S win} {initCfg : X4Config}
    (href : X4StepRefines call m H initCfg) (htot : StepMachineTotal m)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    (∀ i (hi : i < t.length),
      EventMatchesAction (m.run m.init (traceAnswers (t.take i))) (t[i]'hi)) ∧
    (∀ ev ∈ t, ∀ op, ev.op? = some op → allowed op.tag) := by
  rcases hperf with ⟨c', hreach⟩ | ⟨t₀, c', ev, rfl, hreach, hlast⟩
  · have ⟨hmatch, _⟩ := reaches_from_inv href htot hreach (.inl ⟨rfl, rfl⟩)
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨op, ans, hget, hrun, _, _⟩ := hmatch i hi
      rw [hget]
      exact hrun
    · intro ev hm op hop
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm
      obtain ⟨op', ans', hget, _, hall, _⟩ := hmatch i hi
      rw [hget] at hop
      cases hop
      exact hall
  · have ⟨hmatch, ⟨sFinal, hfinInv, hfinRun⟩⟩ := reaches_from_inv href htot hreach (.inl ⟨rfl, rfl⟩)
    have hrunLast : m.run m.init (traceAnswers t₀) = m.observe sFinal := by
      have h := hfinRun []
      rw [List.append_nil] at h
      exact h
    have hlastMatch : EventMatchesAction (m.observe sFinal) ev ∧
        (∀ op, ev.op? = some op → allowed op.tag) := by
      have inspectCall :
          ∀ {out : X4StepOutcome}, call c'.state c'.mem c'.prevAns out →
            (∃ nextState mem' op,
              out = .request nextState mem' op ∧
              m.observe sFinal = .request op ∧
              H.rel sFinal nextState mem') ∨
            (∃ mem', out = .done mem' ∧ m.observe sFinal = .done) ∨
            (∃ r, out = .resource r) := by
        intro out hc
        rcases hfinInv with ⟨rfl, rfl⟩ | ⟨sPrev, opPrev, ansPrev, hpa, hrel, hobs, hst⟩
        · rw [href.initPrev] at hc
          exact href.initStep hc
        · rw [hpa] at hc
          exact href.contStep hrel hobs hst hc
      cases hlast with
      | exitGroup hc hall =>
          rcases inspectCall hc with ⟨_, _, _, heq, hobs, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
          · cases heq
            exact ⟨hobs, fun op hop => by cases hop; exact hall⟩
          · cases heq
          · cases heq
      | disallowed _ _ =>
          exact ⟨trivial, fun _ hop => by cases hop⟩
      | done hc =>
          rcases inspectCall hc with ⟨_, _, _, heq, _, _⟩ | ⟨_, heq, hobs⟩ | ⟨_, heq⟩
          · cases heq
          · cases heq
            exact ⟨hobs, fun _ hop => by cases hop⟩
          · cases heq
      | resource _ => exact ⟨trivial, fun _ hop => by cases hop⟩
      | trap _ => exact ⟨trivial, fun _ hop => by cases hop⟩
      | badAbi _ => exact ⟨trivial, fun _ hop => by cases hop⟩
      | badRequest _ => exact ⟨trivial, fun _ hop => by cases hop⟩
    refine ⟨?_, ?_⟩
    · intro i hi
      by_cases hlt : i < t₀.length
      · have hget : (t₀ ++ [ev])[i]'hi = t₀[i]'hlt := List.getElem_append_left hlt
        have htake : (t₀ ++ [ev]).take i = t₀.take i := List.take_append_of_le_length (Nat.le_of_lt hlt)
        rw [hget, htake]
        obtain ⟨op, ans, hg, hrun, _, _⟩ := hmatch i hlt
        rw [hg]
        exact hrun
      · have heq : i = t₀.length := by
          simp only [List.length_append, List.length_singleton] at hi
          omega
        subst heq
        have hget : (t₀ ++ [ev])[t₀.length]'hi = ev := by simp
        have htake : (t₀ ++ [ev]).take t₀.length = t₀ := by simp
        rw [hget, htake, hrunLast]
        exact hlastMatch.1
    · intro e hm op hop
      rcases List.mem_append.1 hm with hm0 | hmev
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hm0
        obtain ⟨op', ans', hget, _, hall, _⟩ := hmatch i hi
        rw [hget] at hop
        cases hop
        exact hall
      · simp only [List.mem_singleton] at hmev
        subst hmev
        exact hlastMatch.2 op hop

/-- **`Tier1S` (X4 Heap-State Session Trace Refinement to `IxCC.Sys.Prog.next`)**:
Given a compiled X4 object refining `m : Prog.StepMachine S` over persistent heap window `win`
(`X4StepRefines`), where `m` simulates `p : Prog Unit` (`∀ answers, m.run m.init answers = Prog.next p answers`),
every finite prefix of EVERY `X4Performs` trace agrees step-for-step with the kernel meaning of
`IxCC.Sys.Prog.next p`! -/
theorem X4Performs.tier1S {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {m : Prog.StepMachine S} {H : HeapRel S win} {initCfg : X4Config}
    {p : Prog Unit}
    (href : X4StepRefines call m H initCfg) (htot : StepMachineTotal m)
    (hsim : ∀ answers, m.run m.init answers = Prog.next p answers)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    ∀ i (hi : i < t.length),
      EventMatchesAction (Prog.next p (traceAnswers (t.take i))) (t[i]'hi) := by
  have ⟨hmatch, _⟩ := hperf.refines_stepMachine href htot
  intro i hi
  rw [← hsim]
  exact hmatch i hi

/-- **`Tier2S` (Reached-Operation Confinement & Zero Confinement Violations)**:
If `p : Prog Unit` satisfies `Prog.UsesOnly allowed p` and is simulated by `m : Prog.StepMachine S`,
then for EVERY finite `X4Performs` trace `t`:
1. Every emitted syscall `op` satisfies `allowed op.tag`;
2. Every non-fail step `t[i]` whose `Prog.next` requests `op` satisfies `allowed op.tag`;
3. `X4Last.disallowed` is **unreachable** (no requested operation of `p` can ever be rejected
   by the `allowed` envelope)! -/
theorem X4Performs.tier2S {S : Type} {win : HeapWindow} {call : X4Call}
    {allowed : OpTag → Prop} {m : Prog.StepMachine S} {H : HeapRel S win} {initCfg : X4Config}
    {p : Prog Unit}
    (href : X4StepRefines call m H initCfg) (htot : StepMachineTotal m)
    (hsim : ∀ answers, m.run m.init answers = Prog.next p answers)
    (huses : Prog.UsesOnly allowed p)
    {t : List X4Event}
    (hperf : X4Performs win call allowed initCfg t) :
    (∀ ev ∈ t, ∀ op, ev.op? = some op → allowed op.tag) ∧
    (∀ i (hi : i < t.length),
      ∀ op, (t[i]'hi).op? = some op →
        Prog.next p (traceAnswers (t.take i)) = .request op ∧ allowed op.tag) ∧
    (∀ t₀ c' nextState mem₁ op,
      X4Reaches win call allowed initCfg t₀ c' →
      call c'.state c'.mem c'.prevAns (.request nextState mem₁ op) →
      allowed op.tag) := by
  have h1 := hperf.tier1S href htot hsim
  have ⟨_, h2⟩ := hperf.refines_stepMachine href htot
  refine ⟨h2, ?_, ?_⟩
  · intro i hi op hop
    have hm := h1 i hi
    cases hev : t[i]'hi with
    | call op' ans' =>
        rw [hev] at hop hm
        cases hop
        exact ⟨hm, Prog.next_usesOnly huses _ hm⟩
    | exitGroup st =>
        rw [hev] at hop hm
        cases hop
        exact ⟨hm, Prog.next_usesOnly huses _ hm⟩
    | done => rw [hev] at hop; cases hop
    | fail _ => rw [hev] at hop; cases hop
  · intro t₀ c' nextState mem₁ op hreach hc
    have ⟨_, ⟨sFinal, hfinInv, hfinRun⟩⟩ := reaches_from_inv href htot hreach (.inl ⟨rfl, rfl⟩)
    have hrunLast : Prog.next p (traceAnswers t₀) = m.observe sFinal := by
      rw [← hsim]
      have h := hfinRun []
      rw [List.append_nil] at h
      exact h
    have hobs : m.observe sFinal = .request op := by
      rcases hfinInv with ⟨rfl, rfl⟩ | ⟨sPrev, opPrev, ansPrev, hpa, hrel, hobsP, hst⟩
      · rw [href.initPrev] at hc
        rcases href.initStep hc with ⟨_, _, _, heq, hobs1, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
        · cases heq; exact hobs1
        · cases heq
        · cases heq
      · rw [hpa] at hc
        rcases href.contStep hrel hobsP hst hc with ⟨_, _, _, heq, hobs1, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
        · cases heq; exact hobs1
        · cases heq
        · cases heq
    rw [hobs] at hrunLast
    exact Prog.next_usesOnly huses _ hrunLast

/-! ## Canonical Functional X4 Session Runner (for Differential Testing) -/

/-- Run a `Prog.StepMachine S` deterministically against a platform answer oracle
`oracle : Env → Op → Option Answer × Env` for at most `fuel` steps, producing an
`X4Event` trace. Zero `partial`. -/
def runStepMachineAux {S Env : Type} (m : Prog.StepMachine S) (allowed : OpTag → Bool)
    (oracle : Env → Op → Option Answer × Env) :
    Nat → S → Env → List X4Event
  | 0, _, _ => []
  | fuel + 1, s, env =>
      match m.observe s with
      | .done => [.done]
      | .badAnswer _ _ => [.fail statusBadAnswer]
      | .request op =>
          if allowed op.tag then
            match op with
            | .exitGroup st => [.exitGroup st]
            | _ =>
                let (ans?, env') := oracle env op
                match ans? with
                | none => []
                | some ans =>
                    if (Answer.decode op ans).isSome then
                      match m.step s ans with
                      | some s' => .call op ans :: runStepMachineAux m allowed oracle fuel s' env'
                      | none => [.fail statusBadAnswer]
                    else
                      [.fail statusBadAnswer]
          else
            [.fail statusDisallowed]

/-- Run `m` from `m.init` for at most `fuel` steps under `oracle`. -/
def runStepMachine {S Env : Type} (m : Prog.StepMachine S) (allowed : OpTag → Bool)
    (oracle : Env → Op → Option Answer × Env) (fuel : Nat) (env : Env) : List X4Event :=
  runStepMachineAux m allowed oracle fuel m.init env

private theorem singleton_fail_sound {S : Type} (m : Prog.StepMachine S) (allowed : OpTag → Bool)
    (s : S) (st : Nat) :
    let tr : List X4Event := [.fail st]
    (∀ i (hi : i < tr.length),
      EventMatchesAction (m.run s (traceAnswers (tr.take i))) (tr[i]'hi)) ∧
    (∀ ev ∈ tr, ∀ op, ev.op? = some op → allowed op.tag = true) := by
  refine ⟨fun i hi => ?_, fun ev hm op hop => ?_⟩
  · cases i with
    | zero => exact trivial
    | succ k => simp at hi
  · simp only [List.mem_singleton] at hm
    subst hm
    cases hop

/-- Every step emitted by `runStepMachineAux` matches `m.run s` on its preceding answer prefix
and stays within `allowed`. -/
theorem runStepMachineAux_sound {S Env : Type} (m : Prog.StepMachine S) (allowed : OpTag → Bool)
    (oracle : Env → Op → Option Answer × Env) (fuel : Nat) (s : S) (env : Env) :
    let tr := runStepMachineAux m allowed oracle fuel s env
    (∀ i (hi : i < tr.length),
      EventMatchesAction (m.run s (traceAnswers (tr.take i))) (tr[i]'hi)) ∧
    (∀ ev ∈ tr, ∀ op, ev.op? = some op → allowed op.tag = true) := by
  induction fuel generalizing s env with
  | zero =>
      exact ⟨(fun _ hi => by cases hi), (fun _ hm => by cases hm)⟩
  | succ f ih =>
      dsimp only [runStepMachineAux]
      cases hobs : m.observe s with
      | done =>
          refine ⟨fun i hi => ?_, fun ev hm op hop => ?_⟩
          · cases i with
            | zero =>
                change Prog.StepMachine.run m s [] = .done
                simp only [Prog.StepMachine.run, hobs]
            | succ k => simp at hi
          · simp only [List.mem_singleton] at hm; subst hm; cases hop
      | badAnswer _ _ =>
          exact singleton_fail_sound m allowed s statusBadAnswer
      | request op =>
          dsimp only
          cases hall : allowed op.tag with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact singleton_fail_sound m allowed s statusDisallowed
          | true =>
              simp only [↓reduceIte]
              have handleNonExit :
                  let tr : List X4Event :=
                    match (oracle env op).1 with
                    | none => []
                    | some ans =>
                        if (Answer.decode op ans).isSome then
                          match m.step s ans with
                          | some s' => X4Event.call op ans :: runStepMachineAux m allowed oracle f s' (oracle env op).2
                          | none => [.fail statusBadAnswer]
                        else
                          [.fail statusBadAnswer]
                  (∀ i (hi : i < tr.length),
                    EventMatchesAction (m.run s (traceAnswers (tr.take i))) (tr[i]'hi)) ∧
                  (∀ ev ∈ tr, ∀ op', ev.op? = some op' → allowed op'.tag = true) := by
                dsimp only
                cases h1 : (oracle env op).1 with
                | none => exact ⟨(fun _ hi => by cases hi), (fun _ hm => by cases hm)⟩
                | some ans =>
                    cases hdec : (Answer.decode op ans).isSome with
                    | false =>
                        simp only [hdec, Bool.false_eq_true, ↓reduceIte]
                        exact singleton_fail_sound m allowed s statusBadAnswer
                    | true =>
                        simp only [hdec, ↓reduceIte]
                        have hstep : m.step s ans = none ∨ ∃ s', m.step s ans = some s' := by
                          cases m.step s ans with
                          | none => exact .inl rfl
                          | some s' => exact .inr ⟨s', rfl⟩
                        rcases hstep with hst | ⟨s', hst⟩
                        · simp only [hst]
                          exact singleton_fail_sound m allowed s statusBadAnswer
                        · simp only [hst]
                          have ⟨ih1, ih2⟩ := ih s' (oracle env op).2
                          refine ⟨fun i hi => ?_, fun ev hm op' hop' => ?_⟩
                          · cases i with
                            | zero =>
                                change Prog.StepMachine.run m s [] = .request op
                                simp only [Prog.StepMachine.run, hobs]
                            | succ k =>
                                have hk : k < (runStepMachineAux m allowed oracle f s' (oracle env op).2).length :=
                                  Nat.lt_of_succ_lt_succ hi
                                rw [traceAnswers_take_cons_call]
                                simp only [Prog.StepMachine.run, hobs, hst, List.getElem_cons_succ]
                                exact ih1 k hk
                          · rcases List.mem_cons.1 hm with rfl | htail
                            · cases hop'; exact hall
                            · exact ih2 ev htail op' hop'
              cases op with
              | exitGroup st =>
                  dsimp only
                  refine ⟨fun i hi => ?_, fun ev hm op' hop' => ?_⟩
                  · cases i with
                    | zero =>
                        change Prog.StepMachine.run m s [] = .request (.exitGroup st)
                        simp only [Prog.StepMachine.run, hobs]
                    | succ k => simp at hi
                  · simp only [List.mem_singleton] at hm
                    subst hm
                    cases hop'
                    exact hall
              | read _ _ | write _ _ | openat _ _ _ _ | close _ | lseek _ _ _ | pread64 _ _ _
              | pwrite64 _ _ _ | statx _ _ _ _ | getdents64 _ _ | clockGettime _ | getrandom _ _ =>
                  exact handleNonExit

end IxCC.Sys.Session
