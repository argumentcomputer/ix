-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Interrupt
public import X86.Machine.Request

/-! The free monad over `Req`, with early exits. An instruction that loads from `loc` and returns
the value is `ask (.load loc) fun v => ret v`. The machine answers one request per step, so other
processors can run between any two requests of an instruction. -/

@[expose] public section
namespace X86

/-- What the model leaves out at a stuck state: an encoding, a kind of memory or caching, a system
feature, or running code that changed after it was fetched. -/
inductive Unmodelled
  | instruction | memory | system | staleCode
  /-- A host misused the structures that control its guest. -/
  | controlBlock
  deriving DecidableEq

/-- Why a processor runs nothing. -/
inductive Stop
  /-- It waits for an interrupt. -/
  | halted
  /-- As `halted`, but it may resume at any time. `masked` asks to wake on an interrupt that IF
  holds back (`Processor.wakeDue`). -/
  | waiting (masked : Bool)
  | shutdown
  /-- After INIT, it waits for a startup signal. -/
  | waitForSipi

/-- How a computation ends early. The saved registers stay. -/
inductive Exit
  | raise (e : Exception)
  | stop (s : Stop)
  /-- Go on from the saved registers, as a switch between host and guest does. -/
  | resume
  /-- The model makes no claim about what the processor does next. -/
  | stuck (reason : Unmodelled)

/-- A computation that interacts with the machine through requests. -/
inductive Prog (α : Type)
  | ret (a : α)
  | exit (x : Exit)
  | ask (q : Req) (k : q.Ans → Prog α)

namespace Prog
variable {α β : Type}

@[inline_if_reduce] def bind : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .exit x, _ => .exit x
  | .ask q k, f => .ask q fun a => bind (k a) f

instance : Monad Prog where
  pure := .ret
  bind := bind

def request (q : Req) : Prog q.Ans := .ask q .ret

def anyUpTo (bound : Nat) : Prog Nat := if bound == 0 then pure 0 else request (.any bound)

def anyBool : Prog Bool := do return (← anyUpTo 1) != 0

def shows (d : Choice) : Prog Bool := request (.choice d)

/-- `shows d` if it `matters`, and otherwise false without asking. -/
abbrev showsIf (d : Choice) (matters : Bool) : Prog Bool := if matters then shows d else pure false

def mapM (f : α → Prog β) : List α → Prog (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← mapM f rest
    pure (b :: bs)

def forM (f : α → Prog Unit) : List α → Prog Unit
  | [] => pure ()
  | a :: rest => do
    f a
    forM f rest

/-- Return a fault instead of raising it. -/
def attempt : Prog α → Prog (Sum Exception α)
  | .ret a => .ret (.inr a)
  | .exit (.raise e) => .ret (.inl e)
  | .exit x => .exit x
  | .ask q k => .ask q fun a => attempt (k a)

/-- `none` if the tree faults or is stuck. -/
def toOption : Prog α → Prog (Option α)
  | .ret a => .ret (some a)
  | .exit (.raise _) | .exit (.stuck _) => .ret none
  | .exit x => .exit x
  | .ask q k => .ask q fun a => toOption (k a)

end Prog
end X86
