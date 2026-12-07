import IxCC.Sys.Prog

/-!
# Panic-as-Event Semantics (`D-P6a`) & `IxCC.Sys.Prog` Abort Bridge (`IxCC.Sys.Panic.Model`)

Kernel-pure formalization of Rust Parity Plan §8 / decision **D-P6a** (panic-as-event
in one unified semantics with zero compiler flag):

- **Pure kernel meaning is unchanged (`pureEval`):** `panicCore msg default` evaluates to
  `default`, matching Lean's kernel definition of `panicCore`.
- **Unified traced semantics (`eval policy`):** hitting `panicCore msg default` emits a
  `PanicEvent msg` into the trace. Two shell policies interpret that single event stream:
  - `PanicPolicy.continue`: records `PanicEvent msg` and continues with `default`
    (preserves exact kernel value `pureEval m`).
  - `PanicPolicy.abort` (the default for standalone executables): halts immediately at
    the very first `PanicEvent msg` with exit code `101` (`panicExitCode`), never executing
    any subsequent continuation.
- **`IxCC.Sys.Prog` integration (`panicAbortProg`, `withPanicAbort`, `PanicProg`):**
  connects `PanicPolicy.abort` directly to `IxCC.Sys.Prog`, emitting
  `write(stderr, "panic: <msg>\n")` followed unconditionally by `exit_group(101)` while
  preserving `UsesOnly` seccomp confinement.
-/

set_option autoImplicit false

namespace IxCC.Sys.Panic

open IxCC.Sys

/-! ## Core Panic-Event Vocabulary (Universe 0) -/

/-- Standard exit code for aborted panics (`101`, matching Rust parity conventions). -/
def panicExitCode : UInt8 := 101

/-- A single observable panic event carrying the diagnostic message. -/
structure PanicEvent where
  message : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Shell policy interpreting panic events in the single unified semantics (`D-P6a`). -/
inductive PanicPolicy where
  /-- Default standalone-executable policy: report to `stderr` and halt immediately (`exit 101`). -/
  | abort
  /-- Kernel-compatible continuation policy: record the panic event and continue with `default`. -/
  | continue
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Ordered trace of panic events emitted during evaluation. -/
abbrev PanicTrace := List PanicEvent

/-- Outcome of evaluating a panic-capable computation. -/
inductive PanicOutcome (α : Type) where
  | value (val : α)
  | aborted (exitCode : UInt8) (first : PanicEvent)
  deriving BEq, DecidableEq, Repr

/-- Traced evaluation result combining final outcome and emitted panic event trace. -/
structure TracedResult (α : Type) where
  outcome : PanicOutcome α
  trace : PanicTrace
  deriving BEq, DecidableEq, Repr

namespace TracedResult

/-- Whether zero panic events were emitted. -/
def panicFree {α : Type} (r : TracedResult α) : Prop :=
  r.trace = []

/-- Decidable check for whether the result is panic-free. -/
def isPanicFree {α : Type} (r : TracedResult α) : Bool :=
  r.trace.isEmpty

/-- Whether evaluation halted via `PanicPolicy.abort`. -/
def isAborted {α : Type} (r : TracedResult α) : Bool :=
  match r.outcome with
  | .aborted _ _ => true
  | .value _ => false

/-- Extract the value when non-aborted. -/
def value? {α : Type} (r : TracedResult α) : Option α :=
  match r.outcome with
  | .value v => some v
  | .aborted _ _ => none

end TracedResult

/-! ## Pure Panic-Capable Computation Tree (`PanicComp`) -/

/-- Kernel-pure computation tree with explicit `panicCore` sites, enabling one unified
semantics (`eval`) parameterized by `PanicPolicy` plus trace-erased `pureEval`. -/
inductive PanicComp : Type → Type 1 where
  | ret {α : Type} (v : α) : PanicComp α
  | panicCore {α : Type} (msg : String) (default : α) : PanicComp α
  | bind {α β : Type} (m : PanicComp α) (k : α → PanicComp β) : PanicComp β

namespace PanicComp

/-- Functorial `map`. -/
def map {α β : Type} (f : α → β) (m : PanicComp α) : PanicComp β :=
  .bind m (fun a => .ret (f a))

instance : Monad PanicComp where
  pure := .ret
  bind := .bind
  map := PanicComp.map

/-- Trace-erased pure Lean kernel meaning: `panicCore msg default` evaluates to `default`. -/
def pureEval {α : Type} : PanicComp α → α
  | .ret v => v
  | .panicCore _ default => default
  | .bind m k => pureEval (k (pureEval m))

/-- **Unified traced panic-event semantics (`D-P6a`)**:
- Under `.continue`: `panicCore msg default` emits `[⟨msg⟩]` and returns `default`.
- Under `.abort`: `panicCore msg default` emits `[⟨msg⟩]` and immediately aborts with
  `panicExitCode` (`101`), short-circuiting every subsequent `.bind` continuation. -/
def eval {α : Type} (policy : PanicPolicy) : PanicComp α → TracedResult α
  | .ret v => { outcome := .value v, trace := [] }
  | .panicCore msg default =>
      let ev : PanicEvent := ⟨msg⟩
      match policy with
      | .continue => { outcome := .value default, trace := [ev] }
      | .abort => { outcome := .aborted panicExitCode ev, trace := [ev] }
  | .bind m k =>
      let r₁ := eval policy m
      match r₁.outcome with
      | .value v =>
          let r₂ := eval policy (k v)
          { outcome := r₂.outcome, trace := r₁.trace ++ r₂.trace }
      | .aborted code ev =>
          { outcome := .aborted code ev, trace := r₁.trace }

/-- Helper modeling `assert!` / precondition checks in `PanicComp`. -/
def assertOrPanic (cond : Bool) (msg : String) : PanicComp Unit :=
  if cond then .ret () else .panicCore msg ()

/-- Helper modeling bounds-checked indexing `xs[i]!` in `PanicComp`. -/
def listGetBang {α : Type} [Inhabited α] (xs : List α) (i : Nat) : PanicComp α :=
  match xs[i]? with
  | some v => .ret v
  | none => .panicCore s!"index {i} out of bounds for list of length {xs.length}" default

/-- Helper modeling bounds-checked array indexing `arr[i]!` in `PanicComp`. -/
def arrayGetBang {α : Type} [Inhabited α] (arr : Array α) (i : Nat) : PanicComp α :=
  match arr[i]? with
  | some v => .ret v
  | none => .panicCore s!"index {i} out of bounds for array of size {arr.size}" default

end PanicComp

/-! ## Bridge to `IxCC.Sys.Prog` (`panicAbortProg`, `withPanicAbort`, `PanicProg`) -/

/-- Exact `stderr` byte payload emitted by `PanicPolicy.abort`: `"panic: <msg>\n"`. -/
def panicStderrBytes (ev : PanicEvent) : ByteArray :=
  (s!"panic: {ev.message}\n").toUTF8

/-- Terminal `IxCC.Sys.Prog` action for an aborted panic: writes `panicStderrBytes ev` to
`Fd.stderr` and then unconditionally invokes `exit_group(101)` (`panicExitCode`), even if
`write` returns an error (`EPIPE`, etc.). -/
def panicAbortProg {α : Type} (ev : PanicEvent) : Prog α :=
  Prog.bind (Prog.write Fd.stderr (panicStderrBytes ev)) fun _ =>
    Prog.exitGroup panicExitCode

/-- Lift a `TracedResult α` into `IxCC.Sys.Prog Unit`:
- On `.value v`, runs continuation `k v`.
- On `.aborted _ ev`, runs `panicAbortProg ev` (`write(stderr, ...)` → `exit_group(101)`),
  never executing `k`. -/
def withPanicAbort {α : Type} (r : TracedResult α) (k : α → Prog Unit) : Prog Unit :=
  match r.outcome with
  | .value v => k v
  | .aborted _ ev => panicAbortProg ev

/-- Run a `PanicComp α` under `policy` and continue with `k` in `IxCC.Sys.Prog Unit`. -/
def runPanicInProg {α : Type} (policy : PanicPolicy) (m : PanicComp α) (k : α → Prog Unit) :
    Prog Unit :=
  withPanicAbort (PanicComp.eval policy m) k

/-- Interactive system-call program (`IxCC.Sys.Prog`) extended with explicit `panicCore`
events, lowered cleanly to `Prog` under either `PanicPolicy.abort` or `PanicPolicy.continue`. -/
inductive PanicProg : Type → Type 1 where
  | ret {α : Type} (v : α) : PanicProg α
  | call {α : Type} (op : Op) (k : Res op → PanicProg α) : PanicProg α
  | panicCore {α β : Type} (msg : String) (default : α) (k : α → PanicProg β) : PanicProg β

namespace PanicProg

/-- Sequencing on `PanicProg`. -/
def bind {α β : Type} : PanicProg α → (α → PanicProg β) → PanicProg β
  | .ret v, f => f v
  | .call op k, f => .call op (fun r => bind (k r) f)
  | .panicCore msg d k, f => .panicCore msg d (fun a => bind (k a) f)

/-- Lift a single `Op` into `PanicProg`. -/
def callOp (op : Op) : PanicProg (Res op) :=
  .call op .ret

/-- Lift a `PanicComp α` into `PanicProg α`. -/
def ofComp {α : Type} : PanicComp α → PanicProg α
  | .ret v => .ret v
  | .panicCore msg d => .panicCore msg d .ret
  | .bind m k => bind (ofComp m) (fun a => ofComp (k a))

/-- Lower a `PanicProg α` to `IxCC.Sys.Prog α` under `policy`:
- `.continue` evaluates `panicCore msg d k` as `k d` (exact kernel meaning);
- `.abort` lowers `panicCore msg d k` to `panicAbortProg ⟨msg⟩` (`write(stderr)` + `exit_group(101)`),
  immediately stopping before any subsequent system call in `k`. -/
def lower {α : Type} (policy : PanicPolicy) : PanicProg α → Prog α
  | .ret v => .ret v
  | .call op k => .call op (fun r => lower policy (k r))
  | .panicCore msg d k =>
      match policy with
      | .continue => lower .continue (k d)
      | .abort => panicAbortProg ⟨msg⟩

/-- Static predicate: `p` contains no reachable `panicCore` node. -/
def PanicFree {α : Type} : PanicProg α → Prop
  | .ret _ => True
  | .call _ k => ∀ r, PanicFree (k r)
  | .panicCore _ _ _ => False

/-- Static operation-set confinement predicate on `PanicProg`. -/
def UsesOnly {α : Type} (allowed : OpTag → Prop) : PanicProg α → Prop
  | .ret _ => True
  | .call op k => allowed op.tag ∧ ∀ r, UsesOnly allowed (k r)
  | .panicCore _ _ k => ∀ a, UsesOnly allowed (k a)

end PanicProg

end IxCC.Sys.Panic
