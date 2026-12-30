-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.ReadWrite
public import X86.Syntax.General
public import X86.Sem.Stack

/-! Pushes, pops and stack frames. -/

@[expose] public section
namespace X86.Insn
open Sem

/-- The stack pointer plus `delta`. On a 16-bit stack the sum carries into the upper bits under
`carry`. SDM 3B 25.31.1. -/
def movedStack (carry : Choice) (delta : Bits 64) : Sem (Bits 64) := do
  let old ← gpr .rsp
  let wrapped := old.splice 0 (Bits.zext 16 (old + delta))
  let loose := stackBits (← regs) == 16 && wrapped != old + delta
  let carries ← if loose then shows carry else pure true
  pure (if carries then old + delta else wrapped)

/-- A memory operand is addressed with RSP already incremented. -/
def popInto (size : Size) : RegMem size → Sem Unit
  | .reg r => do writeReg r (← popValue size.bits)
  | .mem a => do
    let base ← movedStack .narrowPopCarries (Bits.ofNat 64 size.bytes)
    let v ← popValue size.bits
    let r ← regs
    withRegs { r with gpr := r.gpr.set .rsp base } (writeMem size a v)

/-- Two 64-bit slots at `delta` from an aligned stack pointer, the lower one first. -/
def stackPair (delta : Bits 64) (kind : AccessKind) : Sem (Loc × Loc) := do
  let a : Address := ⟨.ss, .regs (some .rsp) none, delta, .b64⟩
  requireAligned a 16
  par (locateMem a 8 kind) (locateMem (a.plus 8) 8 kind)

/-- In the order they are pushed. -/
def savedGprs : List Gpr := [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi]

/-- The change from popping `word`, which survives a fault on a later slot. SDM 3A 7.5. The saved
stack pointer is ignored. It cannot fault under `popaSkipsSlot`, and need not on a 16-bit stack. -/
def popSlot (size : Size) (word : Sem (Bits 64)) : Gpr → Sem (Regs → Regs)
  | .rsp => do
    let skips ← if stackBits (← regs) == 16 then anyBool else shows .popaSkipsSlot
    when (!skips) (void word)
    pure id
  | g => scratch do
    writeGpr size g (Bits.zext size.bits (← word))
    let v ← gpr g
    let change := fun (r : Regs) => { r with gpr := r.gpr.set g v }
    persist change
    pure change

/-- The distance from the stack pointer to the frame pointer. -/
def frameDistance : Sem (Bits 64) := do return (← gpr .rbp) - (← gpr .rsp)

/-- The `i`-th frame pointer saved in the caller's frame. It is not loaded early from where
ENTER's own pushes, at most 32, may fall. -/
def outerFrame (size : Size) (i : Nat) : Sem (MoveSource size.bits) := do
  let below := Bits.ofNat 64 (i * size.bytes) - (← frameDistance)
  let loc ← locate .ss (← stackOffset (-below)) size.bytes .read
  if Bits.field (below - 1#64) 0 (stackBits (← regs)) <ᵇ 33 * size.bytes then pure (.memory loc)
  else copyFrom size.bits loc

/-- Push the sources and reserve `space` bytes, whose lowest slot must be writable. -/
def pushFrame (size : Size) (sources : List (Sem (MoveSource size.bits))) (space : Bits 64) :
    Sem Unit := do
  let last ← stackOffset (-(Bits.ofNat 64 (sources.length * size.bytes) + space))
  pushWords sources (void (locate .ss last size.bytes .write))
  moveStack (-space)

def StackInstr.run : StackInstr → Sem Unit
  | .push _ src => do pushValue (← src.read)
  | .pop size dst => popInto size.size dst
  | .push2 first second => do
    let (low, high) ← stackPair (-16#64) .write
    void (par (store high (← gpr first)) (store low (← gpr second)))
    moveStack (-16#64)
  | .pop2 first second => do
    let (low, high) ← stackPair 0#64 .read
    let (top, next) ← par (load 64 low) (load 64 high)
    setGpr first top
    setGpr second next
    moveStack 16#64
  | .pusha size =>
    pushWords (savedGprs.map fun g => do return .value (← readGpr size.size g)) (pure ())
  | .popa size => do
    let word := fun i => stackWord size.size (i * size.size.bytes)
    let early ← loadAhead .loadsReorder word (List.range savedGprs.length)
    let slots := (early.zip savedGprs.reverse).map fun x => popSlot size.size (orLoad word x.1) x.2
    Sem.forM modifyRegs (← parAllUnder .partOrderFree slots)
    moveStack (Bits.ofNat 64 (savedGprs.length * size.size.bytes))
  | .enter size frameSize level => do
    let depth := Bits.field level 0 5
    let caller ← readGpr size.size .rbp
    let top ← movedStack .narrowStackCarries (-Bits.ofNat 64 size.bytes)
    let frame := Bits.zext size.bits top
    let early ← loadAhead .loadsReorder (outerFrame size.size) (List.range' 1 (depth - 1))
    let outer := early.map (orLoad (outerFrame size.size))
    let own := if depth == 0 then [] else [pure (MoveSource.value frame)]
    pushFrame size.size (pure (.value caller) :: outer ++ own) (Bits.zext 64 frameSize)
    writeGpr size.size .rbp frame
  | .leave size => do
    moveStack (← frameDistance)
    writeGpr size.size .rbp (← popValue size.bits)

end X86.Insn
