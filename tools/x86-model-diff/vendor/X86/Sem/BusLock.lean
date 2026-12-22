-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.Sem.Order
public import X86.Sem.Physical

/-! Locked accesses that stall other processors, which the kernel can trap or refuse. -/

@[expose] public section
namespace X86.Sem

def crossesLine (start size : Nat) : Bool := !Physical.within lineBytes start size

def detectsBusLocks : Sem Bool := do
  let r ← regs
  pure (r.debug.debugCtl.bld && r.cpl != ring0 && (← cpu).has .busLockDetect)

/-- A lock on more than one cache line locks the bus. SDM 3A 11.1.2, APM 2 7.3.3. -/
def noteBusLock (start size : Nat) : Sem Unit := do
  let note := modifyRegs fun r => { r with busLockDue := true }
  if crossesLine start size then note
  else whenShownIf .misalignedBusLock (!Physical.aligned start size) note

/-- A VMX host may learn of a bus lock at the next exit. -/
def reportBusLock : Sem Unit := notifyHost .lockedBus

/-- `m` locates a locked access across lines. If it faults, a host may still learn of a bus lock.
SDM 3C 30.2.1. -/
def lockingBus {α : Type} (m : Sem α) : Sem α :=
  beforeFault m do when (← regs).virt.inGuest (maybe reportBusLock)

/-- The result, and whether a bus lock has been noted. -/
def withLock {α : Type} (m : Sem α) : Sem (α × Bool) := do return (← m, (← regs).busLockDue)

def keepLocks {α β : Type} (both : Sem ((α × Bool) × (β × Bool))) : Sem (α × β) := do
  let z ← both
  modifyRegs fun r => { r with busLockDue := z.1.2 || z.2.2 }
  pure (z.1.1, z.2.1)

/-- As `par`, but a bus lock that either notes is kept. -/
def parLocking {α β : Type} (x : Sem α) (y : Sem β) : Sem (α × β) :=
  keepLocks (par (withLock x) (withLock y))

/-- As `parLocking`, for `inTurn`. -/
def inTurnLocking {α β : Type} (d : Choice) (x : Sem α) (y : Sem β) : Sem (α × β) :=
  keepLocks (inTurn d (withLock x) (withLock y))

/-- As `parLocking`, for `parModify`. -/
def parModifyLocking (changes : List (Sem (Regs → Regs))) : Sem Unit := do
  Sem.forM (fun x => modifyRegs fun r => { x.1 r with busLockDue := r.busLockDue || x.2 })
    (← parAll (changes.map withLock))

def memoryControl : Bits 32 := 0x33#32

def splitLockDisable : Nat := 29

/-- The kernel can refuse locks on more than one cache line. SDM 3A 11.1.2.3. -/
def checkSplitLock : Sem Unit := do
  when ((← quirk .splitLockControl) && !(← cpu).lacksMsr memoryControl) do
    match ← askPlatform (.readMsr memoryControl) with
    | some control => when (control.bit splitLockDisable) alignmentFault
    | none => maybe alignmentFault

end X86.Sem
