-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Machine.Prog
public import X86.Sem.Interleave

/-! The monad instructions are written in: reader for what is fixed during an instruction, state for
the registers, over `Prog`. The registers are a working copy. It replaces the saved copy when the
instruction completes and is dropped if it faults; `persist` changes the saved copy early. -/

@[expose] public section
namespace X86

structure Sem.Env where
  cpu : CpuModel
  /-- The registers when the instruction began. -/
  start : Regs

/-- Instruction semantics: a tree over a working copy of the registers. -/
def Sem (α : Type) : Type := Sem.Env → Regs → Prog (α × Regs)

instance : Monad Sem where
  pure a := fun _ r => .ret (a, r)
  bind m f := fun c r => (m c r).bind fun x => f x.1 c x.2

namespace Sem

variable {α β : Type}

/-! ## Registers -/

def run (m : Sem Unit) (c : CpuModel) (r : Regs) : Prog Regs :=
  (m ⟨c, r⟩ r).bind fun x => .ret x.2

@[inline] def lift (t : Prog α) : Sem α := fun _ r => t.bind fun a => .ret (a, r)

@[inline] def cpu : Sem CpuModel := fun c r => .ret (c.cpu, r)
@[inline] def startRegs : Sem Regs := fun c r => .ret (c.start, r)
@[inline] def regs : Sem Regs := fun _ r => .ret (r, r)
@[inline] def modifyRegs (f : Regs → Regs) : Sem Unit := fun _ r => .ret ((), f r)

/-- The tree of a computation on the current registers. Its changes to the working copy are
dropped; a `persist` inside still changes the saved copy. -/
def detach (m : Sem α) : Sem (Prog α) := fun c r => .ret ((m c r).bind fun x => .ret x.1, r)

/-- Run `m` on a copy of the working registers, and drop its changes to them. -/
def scratch (m : Sem α) : Sem α := do lift (← detach m)

/-- Run `m` with registers `r`, and drop its register changes. -/
def withRegs (r : Regs) (m : Sem α) : Sem α := scratch do
  modifyRegs fun _ => r
  m

/-! ## Requests and exits -/

def ask (q : Req) : Sem q.Ans := lift (Prog.request q)
def askPlatform (q : PlatformReq) : Sem q.Ans := ask (.platform q)
def raise (e : Exception) : Sem α := lift (.exit (.raise e))
def stop (s : Stop) : Sem α := lift (.exit (.stop s))
def stuck (reason : Unmodelled) : Sem α := lift (.exit (.stuck reason))

/-- A change that survives a later fault. -/
def persist (f : Regs → Regs) : Sem Unit := do
  ask (.persist f)
  modifyRegs f

/-- Save the working registers, so a later trap sees a completed instruction. -/
def commit : Sem Unit := do
  let r ← regs
  persist fun _ => r

/-! ## Sequencing and catching faults -/

@[inline] def when (b : Bool) (m : Sem Unit) : Sem Unit := if b then m else pure ()
def raiseIf (b : Bool) (e : Exception) : Sem Unit := when b (raise e)

/-- Run `m`, which may fault, and drop its result. -/
def void (m : Sem α) : Sem Unit := do
  let _ ← m
  pure ()

def mapM (f : α → Sem β) : List α → Sem (List β)
  | [] => pure []
  | a :: rest => do
    let b ← f a
    let bs ← mapM f rest
    pure (b :: bs)

def forM (f : α → Sem Unit) : List α → Sem Unit
  | [] => pure ()
  | a :: rest => do
    f a
    forM f rest

/-- Return a fault instead of raising it. Register changes are dropped. -/
def attempt (m : Sem α) : Sem (Sum Exception α) := do lift (Prog.attempt (← detach m))

/-- `none` if `m` faults or is stuck. Register changes are dropped. -/
abbrev toOption (m : Sem α) : Sem (Option α) := do lift (Prog.toOption (← detach m))

/-- Run `m`. If it faults, drop its register changes and run the handler. -/
def onFault (m : Sem α) (handler : Exception → Sem α) : Sem α := do
  match ← attempt (do return (← m, ← regs)) with
  | .inl e => handler e
  | .inr x => do
    modifyRegs fun _ => x.2
    pure x.1

/-- Run `m`. If it faults, `first` runs before the fault is raised. -/
abbrev beforeFault (m : Sem α) (first : Sem Unit) : Sem α :=
  onFault m fun e => do
    first
    raise e

def notifyHost (x : GuestNotice) : Sem Unit := do
  when (← regs).virt.inGuest (ask (.virt (.notify x)))

/-! ## Results that are left open -/

abbrev anyUpTo (bound : Nat) : Sem Nat := lift (Prog.anyUpTo bound)

def anyBool : Sem Bool := lift Prog.anyBool

abbrev anyBoolIf (matters : Bool) : Sem Bool := if matters then anyBool else pure false

def anyBits (n : Nat) : Sem (Bits n) := do
  pure (Bits.ofNat n (← anyUpTo (2 ^ n - 1)))

def anyOf (first : α) (rest : List α) : Sem α := do
  pure (rest.getD (← anyUpTo rest.length) first)

def maybe (m : Sem Unit) : Sem Unit := do when (← anyBool) m

/-- As `maybe`, but the answer `false` runs `m`. -/
def maySkip (m : Sem Unit) : Sem Unit := do when (!(← anyBool)) m

/-! ## How chips differ -/

def shows (d : Choice) : Sem Bool := lift (Prog.shows d)

/-- `shows d` if it `matters`, and otherwise false without asking. -/
def showsIf (d : Choice) (matters : Bool) : Sem Bool := if matters then shows d else pure false

/-- `shows d`, but either answer under a hypervisor, which may carry out the step itself. -/
def showsBare (d : Choice) : Sem Bool := do
  if (← cpu).has .hypervisor then anyBool else shows d

def whenShown (d : Choice) (m : Sem Unit) : Sem Unit := do when (← shows d) m

abbrev whenShownIf (d : Choice) (matters : Bool) (m : Sem Unit) : Sem Unit :=
  when matters (whenShown d m)

def unlessShown (d : Choice) (m : Sem Unit) : Sem Unit := do when (!(← shows d)) m

abbrev unlessShownIf (d : Choice) (matters : Bool) (m : Sem Unit) : Sem Unit := do
  when (!(← showsIf d matters)) m

abbrev unlessShownBare (d : Choice) (m : Sem Unit) : Sem Unit := do when (!(← showsBare d)) m

/-- The `usual` answer, or under `d` the opposite. -/
def usually (d : Choice) (usual : Bool) : Sem Bool := do pure (usual != (← shows d))

/-- `usually d usual` if it `matters`, and otherwise false. -/
def usuallyIf (d : Choice) (usual matters : Bool) : Sem Bool :=
  if matters then usually d usual else pure false

/-- Whether the processor follows `q`: chips of `q.vendor` do and others do not, and the reverse
where `q.liftedBy` is shown. -/
@[inline] def quirk (q : Quirk) : Sem Bool := do
  let usual := (← cpu).hasQuirk q
  match q.liftedBy with
  | some d => usually d usual
  | none => pure usual

def quirkIf (q : Quirk) (matters : Bool) : Sem Bool := if matters then quirk q else pure false

def whenQuirk (q : Quirk) (m : Sem Unit) : Sem Unit := do when (← quirk q) m

abbrev whenQuirkIf (q : Quirk) (matters : Bool) (m : Sem Unit) : Sem Unit :=
  when matters (whenQuirk q m)

/-- An undefined result as a function of the inputs: the processor's own, or any constant. -/
def undefinedResult (u : ChipResult) (n : Nat) : Sem (List Nat → Bits n) := do
  if ← shows (.free u) then do
    let x ← anyBits n
    pure fun _ => x
  else do pure ((← cpu).result u n)

/-- The processor's own value for `f`. A value that is not `ok` is replaced by `exact`. -/
def boundedResult (f : ChipResult) (inputs : List Nat) {n : Nat} (ok : Bits n → Bool)
    (exact : Bits n) : Sem (Bits n) := do
  let x := (← cpu).result f n inputs
  pure (if ok x then x else exact)

/-! ## Interleaving -/

/-- Two computations whose accesses may interleave under `order`. Register changes are dropped. -/
def parUnder (order : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) := do
  lift (Prog.par order (← detach x) (← detach y))

def par (x : Sem α) (y : Sem β) : Sem (α × β) := parUnder .accessesReorder x y

/-- As `parUnder`, for a list. -/
def parAllUnder (order : Choice) (ms : List (Sem α)) : Sem (List α) := do
  lift (Prog.parAll order (← Sem.mapM detach ms))

def parAll (ms : List (Sem α)) : Sem (List α) := parAllUnder .accessesReorder ms

/-- Computations whose accesses may interleave, each returning its change to the registers. -/
def parModify (changes : List (Sem (Regs → Regs))) : Sem Unit := do
  Sem.forM modifyRegs (← parAll changes)

end Sem
end X86
