-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Arith.Scalar
public import X86.Sem.Stack

/-! Near jumps, calls and returns. -/

@[expose] public section
namespace X86.Insn
open Sem

def relativeTarget (size : Size) (offset : Bits 64) : Sem (Bits size.bits) := do
  pure (Bits.zext size.bits ((← regs).rip + offset))

def jumpTo (size : Size) (target : Bits size.bits) : Sem Unit := jump (Bits.zext 64 target)

def jumpIf (taken : Bool) (size : Size) (offset : Bits 64) : Sem Unit := do
  let r ← regs
  when taken do
    whenShownIf .lastBranchFaults (!r.in64BitMode && r.rip == Bits.zext 64 r.cs.limit + 1#64) gp
    jumpTo size (← relativeTarget size offset)

/-- A 16-bit address takes 32 bits of shadow stack. -/
def shadowBits (size : Size) : Nat := max 32 size.bits

/-- `guard` runs before the ordinary push, perhaps after the push to the shadow stack. -/
def pushReturn (size : Size) (shadowed : Bool) (guard : Sem Unit) : Sem Unit := do
  let r ← regs
  let next := Bits.zext size.bits r.rip
  let slot := Bits.ofNat 64 (shadowBits size / 8)
  if shadowed && r.shadowActive then do
    let push : Sem Unit := do
      guard
      store (← stackSlot size.bits 1) next
    let saved := if ← showsIf .shadowSavesWholeIp (size == .b16) then r.rip else Bits.zext 64 next
    let shadow := storeShadow (r.ssp - slot) (Bits.zext (shadowBits size) saved)
    let early ← quirk .shadowPushedFirst
    void (parAllUnder .shadowOrderFree (if early then [shadow, push] else [push, shadow]))
    moveStack (-Bits.ofNat 64 size.bytes)
    addSsp (-slot)
  else do
    guard
    pushValue next

def popReturn (size : Size) : Sem (Bits size.bits) := do
  let r ← regs
  if r.shadowActive then do
    let top : Sem (Bits size.bits) := do
      let target ← load size.bits (← locate .ss (← stackOffset 0#64) size.bytes .read)
      whenShown .returnTargetCheckedFirst (checkTarget (Bits.zext 64 target))
      pure target
    let (target, saved) ← inTurn .shadowOrderFree top (loadShadow (shadowBits size) r.ssp)
    raiseIf (Bits.zext (shadowBits size) target != saved) (.controlProtection .nearReturn)
    moveStack (Bits.ofNat 64 size.bytes)
    addSsp (Bits.ofNat 64 (shadowBits size / 8))
    pure target
  else popValue size.bits

/-- Outside 64-bit mode a fault after the push may pop the shadow stack, even if the call pushed
nothing there. -/
def popAtFault (size : Size) (check : Sem Unit) : Sem Unit := do
  let r ← regs
  when (r.shadowActive && !r.in64BitMode) (beforeFault check (maybe do
    addSsp (Bits.ofNat 64 (shadowBits size / 8))
    let ssp := (← regs).ssp
    persist fun s => { s with ssp := ssp }))

/-- A bad target faults before or after the push, or once the stack slot is checked. -/
def callTo (size : Size) (target : Bits size.bits) (shadowed : Bool) : Sem Unit := do
  let check := checkTarget (Bits.zext 64 target)
  let early := beforeFault check (whenShown .badCallChecksStack (void (stackSlot size.bits 1)))
  pushReturn size shadowed (unlessShown .badCallPushes early)
  popAtFault size check
  jumpTo size target

def Tracking.apply (t : Tracking) : Sem Unit := do
  when (t == .tracked || !(← regs).cetControl.noTrackEn) waitUnlessSuppressed

def Branch.conditional : Branch → Bool
  | .jcc _ _ _ | .jrcxz _ _ _ | .loop _ _ _ _ => true
  | _ => false

/-- Whether the instruction branches. A loop has already counted down. -/
def Branch.taken : Branch → Sem Bool
  | .jcc cond _ _ => do return cond.holds (← regs).flags
  | .jrcxz counter _ _ => do return (← readGpr counter.size .rcx).toNat == 0
  | .loop op counter _ _ => do
    pure ((← readGpr counter.size .rcx).toNat != 0 && op.continues (← regs).flags)
  | .jmp _ _ | .jmpabs _ | .jmpIndirect _ _ _ | .call _ _ | .callIndirect _ _ _ | .ret _ _ =>
    pure true

def Branch.run (i : Branch) : Sem Unit :=
  match i with
  | .jcc _ size offset | .jrcxz _ size offset => do jumpIf (← i.taken) size.size offset
  | .loop _ counter size offset => do
    writeGpr counter.size .rcx ((← readGpr counter.size .rcx) - 1#counter.bits)
    jumpIf (← i.taken) size.size offset
  | .jmp size offset => do jumpTo size.size (← relativeTarget size.size offset)
  | .jmpabs target => jump target
  | .jmpIndirect tracking size target => do
    jumpTo size.size (← target.read)
    tracking.apply
  -- A CALL to the next instruction, used to read RIP, leaves the shadow stack alone.
  | .call size offset => do callTo size.size (← relativeTarget size.size offset) (offset != 0#64)
  | .callIndirect tracking size target => do
    callTo size.size (← target.read) true
    tracking.apply
  | .ret size popBytes => do
    jumpTo size.size (← popReturn size.size)
    moveStack (Bits.zext 64 popBytes)

end X86.Insn
