-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Breakpoint
public import X86.Delivery.Gate
public import X86.Delivery.TaskShadow

/-! A task switch checks the new task's descriptor, exchanges the registers with memory, and then
loads the new segments. A fault in the last part belongs to the new task.
SDM 3A 10.3, APM 2 12.3.2. -/

@[expose] public section
namespace X86
open Sem

/-- What causes the switch. `resume` is IRET. -/
inductive TaskSwitch
  | jump | call | resume
  | interrupt (e : Interrupt) (errorCode : Option (Bits 64))

namespace TaskSwitch

def external : TaskSwitch → Bool
  | .interrupt e _ => e.setsExt
  | _ => false

/-- INT1 is an instruction, though its faults are marked external. -/
def byInstruction : TaskSwitch → Bool
  | .interrupt (.exception (.debug .int1)) _ => true
  | how => !how.external

def request (s : Selector) (r : Regs) : TaskSwitch → TaskRequest
  | .call => ⟨s, .call, none, r⟩
  | .resume => ⟨s, .iret, none, r⟩
  | .jump => ⟨s, .jump, none, r⟩
  | .interrupt _ code => ⟨s, .gate, code, r⟩

def expected : TaskSwitch → Bits 5
  | .resume => Descriptor.busyTask
  | _ => Descriptor.availableTask

/-- The slots of a 16-bit task end at 2BH, but SDM 3A 10.6 asks for 2CH. -/
def leastLimit : Size16To32 → Sem Nat
  | .b16 => do return if ← showsBare .taskEffectsFree then 0x2C else 0x2B
  | .b32 => do return if (← regs).cr4.cet then 0x6B else 0x67

/-- A refused task raises #TS on IRET and #GP otherwise. SDM 3A Table 10-1. -/
def refuse {α : Type} (code : ErrorCode) : TaskSwitch → Sem α
  | .resume => do
    raiseIf (← shows .taskIretRaisesGp) (.generalProtection code)
    raise (.invalidTss code)
  | _ => raise (.generalProtection code)

def popsShadow (r : Regs) : TaskSwitch → Bool
  | .resume => r.shadowActive
  | _ => false

/-- The order of the checks depends on the processor. A host may see the switch before those for
shadow stacks (SDM 3C 28.4.2). -/
def admit (how : TaskSwitch) (s : Selector) : Sem Tss := do
  let code : ErrorCode := ⟨.segment s, how.external⟩
  when s.isLocal (how.refuse code)
  match ← findDescriptor s 0 with
  | none => how.refuse code
  | some d => do
    let r ← regs
    stuckIf (r.cr4.cet && d.hasType r how.expected && (← quirk .taskSwitchBreaksShadow))
    let checks : List (Bool × Sem Unit) := [(!d.hasType r how.expected, how.refuse code),
      (!d.present, raise (.segmentNotPresent code)),
      (d.limit.toNat <ᵇ (← leastLimit d.systemSize), raise (.invalidTss code))]
    let shadow : List (Bool × Sem Unit) :=
      [(r.cr4.cet && d.systemSize == .b16, raise (.invalidTss code)),
       (how.popsShadow r && r.ssp.toNat % 8 != 0, raise r.tr.invalidTss)]
    -- An SVM host may also see it before the check of the limit.
    let first := if r.virt.inSvmGuest then checks.take 2 else checks
    when ((checks ++ shadow).any (·.1) && !first.any (·.1))
      (maybe (notifyHost (.taskSwitch (how.request s r))))
    Sem.forM (·.2) (← lift (Prog.permute ((checks ++ shadow).filter (·.1))))
    pure ⟨d.systemSegment s, d.systemSize⟩

/-- A descriptor that changed since it was checked may be refused. Only a change of its busy bit
is modelled. -/
def checkUnchanged (new : Tss) : Sem Unit := maybe do
  let now := (← readDescriptor new.selector 0 false).systemSegment new.selector
  let other := now.table.base != new.table.base || now.table.limit != new.table.limit
    || now.accessRights.setBit 1 true != new.accessRights.setBit 1 true
  maybe (stuckIf other)
  raiseIf (other || now.accessRights != new.accessRights) new.selector.refused

def markEntered (new : Tss) : Sem Unit := do
  checkUnchanged new
  markTaskBusy new.selector

/-- The busy bits and the link to the caller. A return may mark its busy target again. -/
def links (old new : Tss) : TaskSwitch → List (Sem Unit)
  | .jump => [markEntered new, old.release]
  | .resume => [old.release, checkUnchanged new, maybe (void (markBusy new.selector true))]
  | _ => [markEntered new, new.writeSelector 0 old.selector]

def unlinks (old new : Tss) : TaskSwitch → List (Sem Unit)
  | .jump => [markTaskBusy old.selector, new.release]
  | .resume => [markTaskBusy old.selector]
  | _ => [new.release]

/-- The last byte that the new task must have may be checked for reading. -/
def probeEnd (new : Tss) : Sem Unit := do
  let last := min (← leastLimit new.size) new.table.limit.toNat
  maybe (void (new.table.locate last 1 .read new.invalidTss))

def writes (how : TaskSwitch) (old new : Tss) : List (Sem Unit) :=
  old.probe :: new.probe :: probeEnd new :: old.slots.map (fun x => old.save x.1 x.2)
    ++ how.links old new

def unchanged (m : Sem Unit) : Sem (Regs → Regs) := do
  m
  pure fun r => r

/-- The shadow frame that IRET pops, if any. The old task may be saved first. -/
def leaveShadow (how : TaskSwitch) (old new : Tss) : Sem (Option ShadowFrame) := do
  if how.popsShadow (← regs) then do
    Sem.forM maybe (how.writes old new)
    new.unwindShadow
  else pure none

/-- The accesses may come in any order, and CR3 changes among them (SDM 3B 25.28.3). For both
vendors they are listed in AMD's order, which reads the first field (CR3 in a 32-bit task) once
early and again last. Returns the trap bit. -/
def exchange (how : TaskSwitch) (old new : Tss) : Sem Bool := do
  let reads := (new.slots.drop 1 ++ new.slots.take 1).map fun x => new.restore x.1 x.2
  let early ← anyBool
  let trap ← if early then new.trapsOnEntry 32 else pure false
  parModifyLocking ((how.writes old new ++ [void (new.read Tss.firstField)]).map unchanged ++ reads)
  if early then pure trap else new.trapsOnEntry 32

/-- A call or interrupt sets NT. A jump may clear it, since SDM 3A 10.4 has it both cleared and
loaded. A return from above level 0 may clear VM, which only SDM 3B 23.3.1.3 requires. -/
def switchFlags : TaskSwitch → Sem Unit
  | .jump => Tss.whenEffectsFree (setSystemFlags fun f => { f with nt := false })
  | .resume => do
    when ((← regs).cpl != ring0)
      (Tss.whenEffectsFree (setSystemFlags fun f => { f with vm := false }))
  | _ => setSystemFlags fun f => { f with nt := true }

def parkShadow (before : Regs) : TaskSwitch → Sem Unit
  | .jump => pure ()
  | .resume => when before.shadowActive (setSsp 0#64)
  | _ => do when ((← hadShadow before) && (← leavesUser before)) (saveUserSsp before)

/-- The four local enables, and usually the unused fifth. -/
def clearLocalBreakpoints : Sem Unit := do
  let count := if ← showsBare .taskEffectsFree then 4 else 5
  let control := (← regs).debug.dr7.clearLocal count
  modifyRegs fun r => { r with debug.dr7 := control }

/-- The changes to registers that the new task does not hold. CR3 may lose its upper half. -/
def install (how : TaskSwitch) (new : Tss) (before : Regs) : List (Sem Unit) :=
  [modifyRegs fun r => { r with tr := new },
   modifyRegs fun r => { r with cr0.ts := true },
   modifyRegs fun r => { r with cpl := if r.inV86Mode then ring3 else r.cs.selector.rpl },
   how.parkShadow before, clearLocalBreakpoints,
   when (before.cr3.toBits >>> 32 != 0#64)
     (maybe (modifyRegs fun r => { r with cr3 := .ofBits (r.cr3.toBits.splice 32 0#32) })),
   when (new.size == .b16) (Sem.forM (fun seg => maybe (dropSegment seg)) [.fs, .gs])]

/-- After a fault in the exchange its other accesses may still happen, and the busy bits and CR3
may be put back. SDM 3A 10.3, APM 2 8.3. -/
def abandon (how : TaskSwitch) (old new : Tss) : Sem Unit := scratch do
  let before ← regs
  let undo := ask (.persist fun r => { r with cr3 := before.cr3 }) :: how.unlinks old new
  let reads := new.slots.map fun x => void (new.restore x.1 x.2)
  parModify ((how.writes old new ++ reads ++ undo).map fun m =>
    unchanged (maybe (void (attempt m))))

/-- Any part of the new task may have been loaded, or lost. SDM 3A 10.3. -/
def loseRegisters (how : TaskSwitch) (new : Tss) : Sem Unit := do
  let before ← regs
  new.forgetFields
  Sem.forM maybe (how.install new before)
  Tss.forgetSegments
  let r ← regs
  persist fun saved => { r with cr3 := saved.cr3 }
  maybe do
    let root := Bits.zext 64 (← anyBits 32)
    persist fun s => { s with cr3 := .ofBits root }

/-- Let the trap wait for the handler of a fault, as it does after a load of SS. -/
def postponeTrap : Sem Unit := do
  reportDebug (.exception (.debug .taskSwitch))
  persist fun r => { setDue .perhaps r with interruptShadow := .movSs }

def marked (how : TaskSwitch) (e : Exception) : Sem Exception := do
  pure (e.withExternal (how.external && (← anyBool)))

/-- A fault in the new task. The manuals do not say whether the delivery that asked for the
switch, even of a double fault, has ended. A benign delivery escalates nothing, and marks the
switch for `mayBeInNewTask`. -/
def fail {α : Type} (how : TaskSwitch) (trap : Bool) (e : Exception) : Sem α := do
  when trap (maybe postponeTrap)
  maybe (persist fun r => { r with delivering := some .benign })
  raise (← how.marked e)

/-- The local breakpoints may not have been cleared yet. -/
def failLate {α : Type} (how : TaskSwitch) (before : Regs) (trap : Bool) (e : Exception) :
    Sem α := do
  maybe (persist fun r => { r with debug.dr7 := before.debug.dr7 })
  how.fail trap e

def loseGpr (g : Gpr) : Sem Unit := do
  let v ← anyBits 64
  persist fun r => { r with gpr := r.gpr.set g v }

/-- A fault in the exchange belongs to either task. A protection fault is reported as itself,
without its selector, or as an invalid task, and may lose R8 to R11. -/
def failEarly {α : Type} (how : TaskSwitch) (old new : Tss) (e : Exception) : Sem α := do
  let trap ← if ← anyBool then onFault (new.trapsOnEntry 32) fun _ => pure false else pure false
  let fault ← anyOf e.inTask [e, e.withoutIndex]
  how.abandon old new
  when e.protectionIndex.isSome (Sem.forM loseGpr [.r8, .r9, .r10, .r11])
  maySkip do raise (← how.marked fault)
  how.loseRegisters new
  how.fail trap fault

/-- The width follows the task, its stack or its code, and the AC flag may be ignored.
SDM 3A 7.13. -/
def pushErrorCode (new : Tss) : TaskSwitch → Sem Unit
  | .interrupt _ (some code) => do
    let r ← regs
    let n ← anyOf new.bits [stackBits r, if r.mode == .protected32 then 32 else 16]
    store (← frameSlot (← anyBool) n 1) (Bits.zext n code)
    moveStack (-Bits.ofNat 64 (n / 8))
  | _ => pure ()

def startShadow (how : TaskSwitch) (new : Tss) (before : Regs) (frame : Option ShadowFrame) :
    Sem Unit := do
  let r ← regs
  raiseIf (r.inV86Mode && r.userCetEnabled) new.invalidTss
  match how with
  | .jump => new.claimShadowStack none
  | .resume => Tss.restoreShadow frame
  | _ => new.claimShadowStack (some before)

/-- A bad target faults before the push, after it, or when it is fetched. The trap bit may be
read again last. -/
def start (how : TaskSwitch) (new : Tss) (trap : Bool) : Sem Bool := do
  let target := maybe (checkTarget (← regs).rip)
  target
  when how.byInstruction (fence .discardRewritten)
  how.pushErrorCode new
  maybe commit
  target
  if ← anyBool then new.trapsOnEntry 16 else pure trap

/-- The trap on entry may also report a single step. Single-stepping a switch from a task to
itself is not modelled. -/
def run (how : TaskSwitch) (s : Selector) : Sem Unit := do
  let before ← regs
  let new ← how.admit s
  notifyHost (.taskSwitch (how.request s before))
  let old ← Tss.current
  when old.readOnly (maybe do raise (← how.marked (.generalProtection .zero)))
  let frame ← onFault (how.leaveShadow old new) (how.failEarly old new)
  let trap ← onFault (how.exchange old new) (how.failEarly old new)
  let stepped := (← startRegs).systemFlags.tf || (← regs).systemFlags.tf
  stuckIf (how.byInstruction && stepped && s.index == old.selector.index)
  how.switchFlags
  Sem.forM id (how.install new before)
  onFault new.enterSegments fun e => do
    Tss.forgetSegments
    commit
    how.failLate before trap e.inTask
  commit
  onFault (how.startShadow new before frame) (how.failLate before trap)
  commit
  let traps ← onFault (how.start new trap) fun e => do
    -- CS may keep its hidden part.
    maybe (persist fun r => { r with cs := { before.cs with selector := r.cs.selector } })
    how.failLate before trap e
  commit
  notifyHost .delivered
  when (traps && stepped) (Tss.whenEffectsFree (reportDebug (.exception (.debug .singleStep))))
  raiseIf traps (.debug .taskSwitch)

end TaskSwitch
end X86
