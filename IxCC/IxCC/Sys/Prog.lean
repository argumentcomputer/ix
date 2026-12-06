import IxCC.Sys.Op

/-!
# Kernel-pure interaction monad (`IxCC.Sys.Prog`) and Stage-1 `Type 0` `StepMachine`

Defines the `IxCC.Sys.Prog` interaction monad over the first-order P0 system-call
signature (`IxCC.Sys.Op`), plus the universe-0 (`Type 0`) Stage-1 X4 heap-state machine
layer (`StepMachine` and `PureStep`):

1. Direct-style `do` notation (`Monad Prog`, `LawfulMonad Prog`: `pure_bind`, `bind_pure`,
   `bind_assoc`), plus ergonomic wrappers for every P0 syscall (`read`, `write`, `openat`,
   `close`, `lseek`, `pread64`, `pwrite64`, `statx`, `getdents64`, `clockGettime`,
   `getrandom`, `exitGroup`).
2. A **manifestly productive `loop` node** carrying a continuation `after`, so:
   - `Prog.bind` is structurally recursive on `Prog` and O(1) on `loop`;
   - `Prog.head` is structurally recursive on `Prog` with zero fuel and zero `partial`;
   - `Prog.next : Prog Unit → List Answer → Action` is structurally recursive on
     `List Answer`, giving every program (including non-terminating servers) an exact
     kernel-pure denotation without any world-passing `IO` interpretation.
3. **Stage-1 state-machine bridge** (`Prog.machine` + `Prog.machine_next`, AND universe-0
   `StepMachine (S : Type) : Type` + `StepMachine.simulates_next` + `PureStep` +
   `PureStep.toStepMachine_eq_next`): compiles concrete `Type 0` heap-state roots without
   `Type 1` or `Int` blockers while proving bit-identical observable `Action` traces with
   `Prog.next`.
4. **Static operation-set confinement** (`UsesOnly` and proved **`Prog.next_usesOnly`**):
   every `.request op` emitted by `Prog.next p answers` lies in the program's statically
   proved `OpTag` set, connecting directly to `CallSpec.seccompFilter`.
-/

set_option autoImplicit false

namespace IxCC.Sys

/-- Kernel-pure interaction tree over `Op` with a manifestly productive `loop` node.
Every `loop` iteration either exits immediately with `done? s = some g` (continuing to
`after g`, a direct structural subterm) or emits one concrete `nextOp s` before resuming
`body s r` (which may loop with `.inl s'` or exit with `.inr g`). -/
inductive Prog : Type → Type 1 where
  | ret {α : Type} (a : α) : Prog α
  | call {α : Type} (op : Op) (k : Res op → Prog α) : Prog α
  | loop {α σ γ : Type} (init : σ)
      (done? : σ → Option γ)
      (nextOp : σ → Op)
      (body : (s : σ) → Res (nextOp s) → Prog (Sum σ γ))
      (after : γ → Prog α) : Prog α

namespace Prog

/-- Sequencing (`bind`), structurally recursive on the first program and O(1) on `loop`. -/
def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .call op k, f => .call op (fun r => bind (k r) f)
  | .loop init done? nextOp body after, f =>
      .loop init done? nextOp body (fun g => bind (after g) f)

/-- Functorial `map`. -/
def map {α β : Type} (f : α → β) (p : Prog α) : Prog β :=
  bind p (fun a => .ret (f a))

instance : Monad Prog where
  pure := .ret
  bind := Prog.bind
  map := Prog.map

theorem pure_bind {α β : Type} (a : α) (f : α → Prog β) :
    bind (.ret a) f = f a := rfl

theorem bind_pure {α : Type} : ∀ (p : Prog α), bind p .ret = p
  | .ret _ => rfl
  | .call op k => by
      simp only [bind]
      congr
      funext r
      exact bind_pure (k r)
  | .loop init done? nextOp body after => by
      simp only [bind]
      congr
      funext g
      exact bind_pure (after g)

theorem bind_assoc {α β γ : Type} :
    ∀ (p : Prog α) (f : α → Prog β) (g : β → Prog γ),
      bind (bind p f) g = bind p (fun a => bind (f a) g)
  | .ret _, _, _ => rfl
  | .call op k, f, g => by
      simp only [bind]
      congr
      funext r
      exact bind_assoc (k r) f g
  | .loop init done? nextOp body after, f, g => by
      simp only [bind]
      congr
      funext x
      exact bind_assoc (after x) f g

instance : LawfulMonad Prog := LawfulMonad.mk' Prog
  (id_map := fun p => bind_pure p)
  (pure_bind := fun a f => pure_bind a f)
  (bind_assoc := fun p f g => bind_assoc p f g)

/-! ## Ergonomic combinators and P0 syscall helpers -/

/-- Perform one system call and return its typed result. -/
def callOp (op : Op) : Prog (Res op) :=
  .call op .ret

/-- Productive loop combinator (standalone, without an explicit `after` continuation). -/
def loopWith {σ γ : Type} (init : σ)
    (done? : σ → Option γ)
    (nextOp : σ → Op)
    (body : (s : σ) → Res (nextOp s) → Prog (Sum σ γ)) : Prog γ :=
  .loop init done? nextOp body .ret

/-- Infinite-capable productive loop (exits only when `body` returns `.inr g`). -/
def repeatOp {σ γ : Type} (init : σ) (nextOp : σ → Op)
    (body : (s : σ) → Res (nextOp s) → Prog (Sum σ γ)) : Prog γ :=
  .loop init (fun _ => none) nextOp body .ret

/-- `read(fd, maxBytes)`. -/
def read (fd : Fd) (maxBytes : Nat) : Prog (Except Errno ByteArray) :=
  callOp (.read fd maxBytes)

/-- `write(fd, bytes)`. -/
def write (fd : Fd) (bytes : ByteArray) : Prog (Except Errno Nat) :=
  callOp (.write fd bytes)

/-- `openat(dirfd, path, flags, mode)`. -/
def openat (dirfd : DirFd) (path : ByteArray) (flags : UInt32) (mode : UInt32) :
    Prog (Except Errno Fd) :=
  callOp (.openat dirfd path flags mode)

/-- `close(fd)`. -/
def close (fd : Fd) : Prog (Except Errno Unit) :=
  callOp (.close fd)

/-- `lseek(fd, offset, whence)` (`offset` in two's-complement 64-bit representation). -/
def lseek (fd : Fd) (offset : UInt64) (whence : Whence) : Prog (Except Errno Nat) :=
  callOp (.lseek fd offset whence)

/-- `pread64(fd, maxBytes, offset)`. -/
def pread64 (fd : Fd) (maxBytes : Nat) (offset : UInt64) : Prog (Except Errno ByteArray) :=
  callOp (.pread64 fd maxBytes offset)

/-- `pwrite64(fd, bytes, offset)`. -/
def pwrite64 (fd : Fd) (bytes : ByteArray) (offset : UInt64) : Prog (Except Errno Nat) :=
  callOp (.pwrite64 fd bytes offset)

/-- `statx(dirfd, path, flags, mask)`. -/
def statx (dirfd : DirFd) (path : ByteArray) (flags : UInt32) (mask : UInt32) :
    Prog (Except Errno ByteArray) :=
  callOp (.statx dirfd path flags mask)

/-- `getdents64(fd, maxBytes)`. -/
def getdents64 (fd : Fd) (maxBytes : Nat) : Prog (Except Errno ByteArray) :=
  callOp (.getdents64 fd maxBytes)

/-- `clock_gettime(clk)`. -/
def clockGettime (clk : ClockId) : Prog (Except Errno Timespec) :=
  callOp (.clockGettime clk)

/-- `getrandom(len, flags)`. -/
def getrandom (len : Nat) (flags : UInt32 := 0) : Prog (Except Errno ByteArray) :=
  callOp (.getrandom len flags)

/-- `exit_group(status)`: ends the process immediately and never returns. -/
def exitGroup {α : Type} (status : UInt8) : Prog α :=
  .call (.exitGroup status) Empty.elim

/-! ## Head normal form and observable `Prog.next` -/

/-- One-step normal form of a `Prog α`: either already finished with `a`, or waiting on
one concrete `op` with continuation `k`. -/
inductive Head (α : Type) : Type 1 where
  | done (a : α)
  | req (op : Op) (k : Res op → Prog α)

/-- Unfold a `Prog α` to its first observable step (`Head α`), structurally recursive on
`Prog` (no fuel, no `partial`). -/
def head {α : Type} : Prog α → Head α
  | .ret a => .done a
  | .call op k => .req op k
  | .loop init done? nextOp body after =>
      match done? init with
      | some g => head (after g)
      | none =>
          .req (nextOp init) fun r =>
            bind (body init r) fun
              | .inl s' => .loop s' done? nextOp body after
              | .inr g => after g

/-- Unfolding `bind p f` agrees with unfolding `p` first. -/
theorem head_bind {α β : Type} :
    ∀ (p : Prog α) (f : α → Prog β),
      head (bind p f) =
        match head p with
        | .done a => head (f a)
        | .req op k => .req op (fun r => bind (k r) f)
  | .ret a, f => rfl
  | .call op k, f => rfl
  | .loop init done? nextOp body after, f => by
      simp only [bind, head]
      cases h : done? init with
      | some g =>
          exact head_bind (after g) f
      | none =>
          simp only
          congr
          funext r
          rw [bind_assoc]
          congr
          funext x
          cases x <;> rfl

/-- **The kernel-pure observable of `Prog Unit`**: given the platform's answers so far,
returns the next system call requested (`.request op`), clean completion (`.done`), or
protocol mismatch (`.badAnswer op got`). Structurally recursive on `List Answer`. -/
def next (p : Prog Unit) : List Answer → Action
  | [] =>
      match head p with
      | .done () => .done
      | .req op _ => .request op
  | ans :: rest =>
      match head p with
      | .done () => .done
      | .req op k =>
          match Answer.decode op ans with
          | some r => next (k r) rest
          | none => .badAnswer op ans

theorem next_ret (answers : List Answer) : next (.ret ()) answers = .done := by
  cases answers <;> rfl

theorem next_call_nil (op : Op) (k : Res op → Prog Unit) :
    next (.call op k) [] = .request op := rfl

theorem next_call_cons (op : Op) (k : Res op → Prog Unit) (ans : Answer) (rest : List Answer) :
    next (.call op k) (ans :: rest) =
      match Answer.decode op ans with
      | some r => next (k r) rest
      | none => .badAnswer op ans := rfl

theorem next_call_ok {op : Op} {r : Res op} (hv : ValidRes op r)
    (k : Res op → Prog Unit) (rest : List Answer) :
    next (.call op k) (Answer.encode r :: rest) = next (k r) rest := by
  simp [next, head, Answer.decode_encode hv]

theorem next_exitGroup_nil (status : UInt8) :
    next (exitGroup status) [] = .request (.exitGroup status) := rfl

theorem next_exitGroup_cons (status : UInt8) (ans : Answer) (rest : List Answer) :
    next (exitGroup status) (ans :: rest) = .badAnswer (.exitGroup status) ans := by
  cases ans <;> rfl

/-! ## Stage-1 state machine and `Prog.machine_next` -/

/-- A first-order step machine over `Answer` and `Action`, matching the Stage-1 X4
heap-state execution model (universe-1 general form hosting arbitrary `Prog Unit`). -/
structure Machine where
  State : Type 1
  init : State
  observe : State → Action
  step : State → Answer → Option State

/-- Iterate a `Machine` over a list of platform answers. -/
def Machine.run (m : Machine) (s : m.State) : List Answer → Action
  | [] => m.observe s
  | ans :: rest =>
      match m.observe s with
      | .done => .done
      | .badAnswer op got => .badAnswer op got
      | .request op =>
          match m.step s ans with
          | some s' => m.run s' rest
          | none => .badAnswer op ans

/-- Turn any `Prog Unit` into its equivalent step `Machine`. -/
def machine (p : Prog Unit) : Machine where
  State := Prog Unit
  init := p
  observe s :=
    match head s with
    | .done () => .done
    | .req op _ => .request op
  step s ans :=
    match head s with
    | .done () => none
    | .req op k => (Answer.decode op ans).map k

/-- **Library bridge lemma (`Prog.machine_next_from`)**: running `(Prog.machine p₀)` from
any state `s : Prog Unit` over any answer list produces the exact same `Action` as `Prog.next s`. -/
theorem machine_next_from (p₀ s : Prog Unit) (answers : List Answer) :
    (machine p₀).run s answers = next s answers := by
  induction answers generalizing s with
  | nil =>
      simp only [Machine.run, machine, next]
  | cons ans rest ih =>
      simp only [Machine.run, machine, next]
      cases hh : head s with
      | done u =>
          cases u
          rfl
      | req op k =>
          simp only
          cases hd : Answer.decode op ans with
          | none =>
              simp [Option.map]
          | some r =>
              simp only [Option.map]
              exact ih (k r)

/-- Exact top-level `Prog.machine_next` statement starting from `(Prog.machine p).init`. -/
theorem machine_next (p : Prog Unit) (answers : List Answer) :
    (machine p).run (machine p).init answers = next p answers :=
  machine_next_from p p answers

/-! ## Universe-0 (`Type 0`) Stage-1 X4 Heap-State Machine (`StepMachine` & `PureStep`) -/

/-- **Universe-0 (`Type 0`) Stage-1 X4 step machine** over a concrete algebraic heap state
`S : Type`. Contains zero `Type 1` quantifiers, zero `Int`, and zero closures in `S`, so
`observe : S → Action` and `step : S → Answer → Option S` admit directly through Stage-1
`Src`/`Lam.erase` X4 heap-state compilation. -/
structure StepMachine (S : Type) : Type where
  init : S
  observe : S → Action
  step : S → Answer → Option S

/-- Iterate a universe-0 `StepMachine S` over a list of platform answers (lives in `Type 0`). -/
def StepMachine.run {S : Type} (m : StepMachine S) (s : S) : List Answer → Action
  | [] => m.observe s
  | ans :: rest =>
      match m.observe s with
      | .done => .done
      | .badAnswer op got => .badAnswer op got
      | .request op =>
          match m.step s ans with
          | some s' => m.run s' rest
          | none => .badAnswer op ans

/-- Lift any universe-0 `StepMachine S` into `Prog.Machine` via `ULift`. -/
def StepMachine.toMachine {S : Type} (m : StepMachine S) : Machine where
  State := ULift.{1} S
  init := .up m.init
  observe s := m.observe s.down
  step s ans := (m.step s.down ans).map ULift.up

theorem StepMachine.toMachine_run {S : Type} (m : StepMachine S) (s : S) (answers : List Answer) :
    m.toMachine.run (.up s) answers = m.run s answers := by
  induction answers generalizing s with
  | nil => rfl
  | cons ans rest ih =>
      simp only [Machine.run, StepMachine.toMachine, StepMachine.run]
      cases m.observe s with
      | done => rfl
      | badAnswer op got => rfl
      | request op =>
          cases hst : m.step s ans with
          | none => rfl
          | some s' =>
              simp only [Option.map]
              exact ih s'

/-- **General bisimulation bridge from a universe-0 `StepMachine S` to `Prog.next`**:
any relation `R : S → Prog Unit → Prop` preserved by one head step guarantees that
`m.run s answers = Prog.next p answers` for EVERY answer list `answers`. -/
theorem StepMachine.simulates_next {S : Type} (m : StepMachine S) (R : S → Prog Unit → Prop)
    (hDone : ∀ s p, R s p → Prog.head p = .done () → m.observe s = .done)
    (hReq : ∀ s p op k, R s p → Prog.head p = .req op k →
      m.observe s = .request op ∧
      ∀ ans,
        match Answer.decode op ans with
        | some r => ∃ s', m.step s ans = some s' ∧ R s' (k r)
        | none => m.step s ans = none)
    {s : S} {p : Prog Unit} (hR : R s p) (answers : List Answer) :
    m.run s answers = Prog.next p answers := by
  induction answers generalizing s p with
  | nil =>
      simp only [StepMachine.run, Prog.next]
      cases hh : Prog.head p with
      | done u =>
          cases u
          exact hDone s p hR hh
      | req op k =>
          exact (hReq s p op k hR hh).1
  | cons ans rest ih =>
      simp only [StepMachine.run, Prog.next]
      cases hh : Prog.head p with
      | done u =>
          cases u
          rw [hDone s p hR hh]
      | req op k =>
          have ⟨hobs, hstep⟩ := hReq s p op k hR hh
          rw [hobs]
          have hs := hstep ans
          cases hd : Answer.decode op ans with
          | none =>
              simp only [hd] at hs ⊢
              simp [hs]
          | some r =>
              simp only [hd] at hs ⊢
              obtain ⟨s', hs', hR'⟩ := hs
              simp only [hs']
              exact ih hR'

/-- A universe-0 (`Type 0`) sans-IO step system (`isDone`, `nextOp`, `advance`) that
canonically produces BOTH a Stage-1 `StepMachine S` (in `Type 0`) and an equivalent
`Prog Unit` (via `Prog.loopWith`). -/
structure PureStep (S : Type) : Type where
  init : S
  isDone : S → Bool
  nextOp : S → Op
  advance : (s : S) → Res (nextOp s) → S

/-- Compile a `PureStep S` into a universe-0 `StepMachine S`. -/
def PureStep.toStepMachine {S : Type} (ps : PureStep S) : StepMachine S where
  init := ps.init
  observe s := if ps.isDone s then .done else .request (ps.nextOp s)
  step s ans :=
    if ps.isDone s then none
    else (Answer.decode (ps.nextOp s) ans).map (ps.advance s)

/-- Embed a `PureStep S` into `Prog Unit` via `Prog.loopWith`. -/
def PureStep.toProgFrom {S : Type} (ps : PureStep S) (s : S) : Prog Unit :=
  Prog.loopWith s
    (fun st => if ps.isDone st then some () else none)
    ps.nextOp
    (fun st r => pure (.inl (ps.advance st r)))

def PureStep.toProg {S : Type} (ps : PureStep S) : Prog Unit :=
  ps.toProgFrom ps.init

/-- Every `PureStep S` universe-0 `StepMachine` produces the exact same `Action` as
`Prog.next ps.toProg` on every answer sequence. -/
theorem PureStep.toStepMachine_eq_next {S : Type} (ps : PureStep S) (answers : List Answer) :
    ps.toStepMachine.run ps.init answers = Prog.next ps.toProg answers := by
  let R : S → Prog Unit → Prop := fun s p => p = ps.toProgFrom s
  apply StepMachine.simulates_next ps.toStepMachine R
  · intro s p hR hh
    subst hR
    simp only [PureStep.toProgFrom, Prog.loopWith, Prog.head] at hh
    cases hd : ps.isDone s with
    | true => simp [PureStep.toStepMachine, hd]
    | false => simp [hd] at hh
  · intro s p op k hR hh
    subst hR
    simp only [PureStep.toProgFrom, Prog.loopWith, Prog.head] at hh
    cases hd : ps.isDone s with
    | true => simp [hd] at hh
    | false =>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hh
        cases hh
        refine ⟨by simp [PureStep.toStepMachine, hd], fun ans => ?_⟩
        cases hdec : Answer.decode (ps.nextOp s) ans with
        | none =>
            simp [PureStep.toStepMachine, hd, hdec]
        | some r =>
            refine ⟨ps.advance s r, by simp [PureStep.toStepMachine, hd, hdec], ?_⟩
            rfl
  · rfl

/-! ## Static operation-set confinement (`UsesOnly`, Tier2 bridge) -/

/-- `UsesOnly allowed p`: every system call syntactically reachable in `p` has its
`OpTag` in `allowed`. -/
def UsesOnly {α : Type} (allowed : OpTag → Prop) : Prog α → Prop
  | .ret _ => True
  | .call op k => allowed op.tag ∧ ∀ r, UsesOnly allowed (k r)
  | .loop _ done? nextOp body after =>
      (∀ s, done? s = none → allowed (nextOp s).tag ∧ ∀ r, UsesOnly allowed (body s r)) ∧
      (∀ g, UsesOnly allowed (after g))

theorem UsesOnly.mono {α : Type} {A B : OpTag → Prop} (hsub : ∀ t, A t → B t) :
    ∀ {p : Prog α}, UsesOnly A p → UsesOnly B p
  | .ret _, _ => trivial
  | .call _ _, h => ⟨hsub _ h.1, fun r => UsesOnly.mono hsub (h.2 r)⟩
  | .loop _ _ _ _ _, h =>
      ⟨fun s hn => ⟨hsub _ (h.1 s hn).1, fun r => UsesOnly.mono hsub ((h.1 s hn).2 r)⟩,
       fun g => UsesOnly.mono hsub (h.2 g)⟩

theorem UsesOnly.ret {α : Type} (allowed : OpTag → Prop) (a : α) :
    UsesOnly allowed (.ret a) := trivial

theorem UsesOnly.callOp {allowed : OpTag → Prop} {op : Op} (h : allowed op.tag) :
    UsesOnly allowed (callOp op) := ⟨h, fun _ => trivial⟩

theorem UsesOnly.exitGroup {α : Type} {allowed : OpTag → Prop} (status : UInt8)
    (h : allowed .exitGroup) : UsesOnly allowed (exitGroup (α := α) status) :=
  ⟨h, fun r => Empty.elim r⟩

theorem UsesOnly.bind {α β : Type} {allowed : OpTag → Prop} {f : α → Prog β} :
    ∀ {p : Prog α}, UsesOnly allowed p → (∀ a, UsesOnly allowed (f a)) →
      UsesOnly allowed (Prog.bind p f)
  | .ret a, _, hf => hf a
  | .call _ _, h, hf => ⟨h.1, fun r => UsesOnly.bind (h.2 r) hf⟩
  | .loop _ _ _ _ _, h, hf => ⟨h.1, fun g => UsesOnly.bind (h.2 g) hf⟩

theorem UsesOnly.loopWith {σ γ : Type} {allowed : OpTag → Prop}
    {init : σ} {done? : σ → Option γ} {nextOp : σ → Op}
    {body : (s : σ) → Res (nextOp s) → Prog (Sum σ γ)}
    (h : ∀ s, done? s = none → allowed (nextOp s).tag ∧ ∀ r, UsesOnly allowed (body s r)) :
    UsesOnly allowed (Prog.loopWith init done? nextOp body) :=
  ⟨h, fun _ => trivial⟩

theorem UsesOnly.repeatOp {σ γ : Type} {allowed : OpTag → Prop}
    {init : σ} {nextOp : σ → Op}
    {body : (s : σ) → Res (nextOp s) → Prog (Sum σ γ)}
    (h : ∀ s, allowed (nextOp s).tag ∧ ∀ r, UsesOnly allowed (body s r)) :
    UsesOnly allowed (Prog.repeatOp init nextOp body) :=
  ⟨fun s _ => h s, fun _ => trivial⟩

theorem UsesOnly.head {α : Type} {allowed : OpTag → Prop} :
    ∀ {p : Prog α}, UsesOnly allowed p →
      match Prog.head p with
      | .done _ => True
      | .req op k => allowed op.tag ∧ ∀ r, UsesOnly allowed (k r)
  | .ret _, _ => trivial
  | .call _ _, h => h
  | .loop init done? nextOp body after, h => by
      simp only [Prog.head]
      cases hd : done? init with
      | some g => exact UsesOnly.head (h.2 g)
      | none =>
          refine ⟨(h.1 init hd).1, fun r => UsesOnly.bind ((h.1 init hd).2 r) ?_⟩
          intro x
          cases x with
          | inl s' => exact h
          | inr g => exact h.2 g

/-- **Tier2 confinement theorem**: if `UsesOnly allowed p`, then for EVERY answer sequence
`answers`, any syscall `op` requested by `Prog.next p answers` satisfies `allowed op.tag`. -/
theorem next_usesOnly {allowed : OpTag → Prop} {p : Prog Unit} (hu : UsesOnly allowed p) :
    ∀ (answers : List Answer) {op : Op}, next p answers = .request op → allowed op.tag := by
  intro answers
  induction answers generalizing p with
  | nil =>
      intro op hreq
      have hh := UsesOnly.head hu
      simp only [next] at hreq
      cases h : Prog.head p with
      | done u => cases u; simp only [h] at hreq; cases hreq
      | req op' k =>
          simp only [h] at hreq hh
          cases hreq
          exact hh.1
  | cons ans rest ih =>
      intro op hreq
      have hh := UsesOnly.head hu
      simp only [next] at hreq
      cases h : Prog.head p with
      | done u => cases u; simp only [h] at hreq; cases hreq
      | req op' k =>
          simp only [h] at hreq hh
          cases hd : Answer.decode op' ans with
          | none => simp only [hd] at hreq; cases hreq
          | some r =>
              simp only [hd] at hreq
              exact ih (hh.2 r) hreq

end Prog

end IxCC.Sys
