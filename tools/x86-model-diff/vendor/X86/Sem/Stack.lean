-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Access
public import X86.Sem.Registers

/-! The stack, and jumps. -/

@[expose] public section
namespace X86.Sem
variable {n : Nat}

def stackBits (r : Regs) : Nat :=
  if r.in64BitMode then 64 else if r.ss.big then 32 else 16

/-- The stack pointer plus `delta`, at the width of the stack. -/
def stackOffset (delta : Bits 64) : Sem (Bits 64) := do
  let r ← regs
  pure (Bits.zext 64 (Bits.slice (r.gpr.get .rsp + delta) 0 (stackBits r)))

/-- Bits above the width of the stack are kept, but a 32-bit stack usually clears them. -/
def setStack (v : Bits 64) : Sem Unit := do
  let r ← regs
  let old := r.gpr.get .rsp
  let clears ← usuallyIf .upperRspFree true (stackBits r == 32 && old >>> 32 != 0#64)
  setGpr .rsp (Bits.splice (if clears then 0#64 else old) 0 (Bits.slice v 0 (stackBits r)))

def clearUpperRsp : Sem Unit := do setGpr .rsp ((← gpr .rsp).splice 32 0#32)

def moveStack (delta : Bits 64) : Sem Unit := do setStack ((← gpr .rsp) + delta)

/-- The stack slot `i` places below the stack pointer. -/
def stackSlot (n i : Nat) : Sem Loc := do
  locate .ss (← stackOffset (-Bits.ofNat 64 (i * (n / 8)))) (n / 8) .write

def pushValue (v : Bits n) : Sem Unit := do
  store (← stackSlot n 1) v
  moveStack (-Bits.ofNat 64 (n / 8))

/-- Store to slots 1, 2 and so on, without moving the stack pointer. -/
def fillSlots (inOrder : Bool) (slot : Nat → Sem Loc) (srcs : List (Sem (MoveSource n)))
    (guard : Sem Unit) : Sem Unit :=
  storeFrame inOrder (srcs.zipIdx.map fun x => do return ⟨← x.1, ← slot (x.2 + 1)⟩) guard

def pushTo (inOrder : Bool) (slot : Nat → Sem Loc) (srcs : List (Sem (MoveSource n)))
    (guard : Sem Unit) : Sem Unit := do
  fillSlots inOrder slot srcs guard
  moveStack (-Bits.ofNat 64 (srcs.length * (n / 8)))

/-- The pushes of ENTER, PUSHA and a far CALL. -/
def pushWords (srcs : List (Sem (MoveSource n))) (guard : Sem Unit) : Sem Unit := do
  pushTo (← shows .wordsPushedInOrder) (stackSlot n) srcs guard

def pushAll (srcs : List (Sem (MoveSource n))) (guard : Sem Unit) : Sem Unit :=
  pushTo false (stackSlot n) srcs guard

def popValue (n : Nat) : Sem (Bits n) := do
  let v ← load n (← locate .ss (← stackOffset 0#64) (n / 8) .read)
  moveStack (Bits.ofNat 64 (n / 8))
  pure v

/-- CR4.LASS applies when code is fetched, not at the branch. SDM 3A 4.3.2. -/
def checkTarget (target : Bits 64) : Sem Unit := void (linearAddress .cs target 1 .execute)

/-- Go on at `target`. Code that the processor wrote is then current, but for non-temporal stores.
SDM 1 10.4.6.2, 3A 11.1.3. -/
def jump (target : Bits 64) : Sem Unit := do
  checkTarget target
  fence .discardRewritten
  modifyRegs fun r => { r with rip := target }

/-- The slot `offset` bytes above the stack pointer. -/
def stackWord (size : Size) (offset : Nat) : Sem (Bits 64) := do
  let loc ← locate .ss (← stackOffset (Bits.ofNat 64 offset)) size.bytes .read
  pure (Bits.zext 64 (← load size.bits loc))

end X86.Sem
