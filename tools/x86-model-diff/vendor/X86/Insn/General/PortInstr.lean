-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Delivery.Tss
public import X86.Sem.Fault
public import X86.Insn.General.StringInstr

/-! Ports are a separate space of 65536 byte addresses that devices answer. Code less privileged
than RFLAGS.IOPL, or in virtual-8086 mode, may use a port only if its bits are clear in a map in
the task-state segment. SDM 1 20.3, 20.5 and 20.6, APM 1 3.8 and 2 12.2.4. -/

@[expose] public section
namespace X86
open Insn Sem
namespace Port

def numbered (number : Option (Bits 8)) : Sem (Bits 16) := do
  pure ((number.map (Bits.zext 16)).getD (← readGpr .b16 .rdx))

def bytes (p : Port) : Nat := p.width.size.bytes

/-- Two bytes of the map are read. A map that starts in the last 8 KB of 64 KB may be refused;
APM 2 12.2.4 and SDM 3B 25.28.5 differ. A 16-bit task may be refused after the reads. -/
def checkMap (p : Port) : Sem Unit := do
  let tss := (← regs).tr.table
  let size := (← Tss.current).size
  let long := (← regs).efer.lma
  let checkTask := if long then void (longModeTask false) else gpIf (size == .b16)
  unlessShownIf .systemChecksReorder (!long && size == .b16) checkTask
  let map ← tss.ioMapBase
  let offset := map.toNat + p.number.toNat / 8
  gpIf (← showsIf .highPortMapRefused (0xE000 ≤ᵇ map.toNat))
  let denied ← tss.read 16 offset (.generalProtection .zero)
  checkTask
  gpIf (denied.field (p.number.toNat % 8) p.bytes != 0)

def authorize (p : Port) : Sem Unit := do
  let r ← regs
  when (!r.ioPrivileged || r.inV86Mode) p.checkMap

def aligned (p : Port) : Bool := p.number.toNat % p.bytes == 0

/-- The offset and width of the largest aligned parts of a misaligned access. -/
def alignedParts (p : Port) : List (Nat × Size32Down) :=
  if p.bytes == 2 then [(0, .b8), (1, .b8)]
  else if p.number.bit 0 then [(0, .b8), (1, .b16), (3, .b8)]
  else [(0, .b16), (2, .b16)]

/-- A misaligned access may be split, in any order. Parts past the last port wrap around or reach
no device. SDM 1 20.3, APM 1 3.8.2.1. -/
def parts (p : Port) : Sem (List (Nat × Port)) := do
  let split ← anyOf [(0, p.width)] [p.alignedParts, (List.range p.bytes).map (·, .b8)]
  let made ← anyOf split [split.filter fun x => p.number.toNat + x.1 <ᵇ 2 ^ 16]
  lift (Prog.permute (made.map fun x => (x.1, ⟨p.number + Bits.ofNat 16 x.1, x.2⟩)))

def readParts {n : Nat} (v : Bits n) : List (Nat × Port) → Sem (Bits n)
  | [] => pure v
  | x :: rest => do readParts (v.splice (8 * x.1) (← askPlatform (.portIn x.2))) rest

def read (p : Port) : Sem p.Value := do
  if p.aligned then askPlatform (.portIn p)
  else do readParts (← anyBits p.width.size.bits) (← p.parts)

def write (p : Port) (v : p.Value) : Sem Unit := do
  if p.aligned then askPlatform (.portOut p v) else do
    Sem.forM (fun x => askPlatform (.portOut x.2 (v.slice (8 * x.1) x.2.width.size.bits)))
      (← p.parts)

/-- Input waits for older stores. -/
def reading (permit body : Sem Unit) : Sem Unit := do
  permit
  fence .drain
  body

/-- Output waits for older stores, and the next instruction for the output. SDM 3A 11.2.5, APM 1
3.8.2. -/
def writing (permit body : Sem Unit) : Sem Unit := do
  permit
  fence .drain
  body
  fence .drain

/-- Transfer this many elements, keeping the progress made if one faults. -/
def transferSome (s : StringInstr) (element : Sem Unit) : Nat → Sem Unit
  | .zero => pure ()
  | .succ left => do
    element
    s.advance 1
    let count ← readGpr s.addressSize.size .rcx
    writeGpr s.addressSize.size .rcx (count - 1#s.addressSize.bits)
    commitProgress
    transferSome s element left

/-- One element when single-stepping, otherwise from one to all. -/
def transferBatch (s : StringInstr) (element : Sem Unit) (count : Nat) : Sem Unit := do
  let r ← regs
  let extra ← anyUpTo (if r.stepsInstructions then 0 else count - 1)
  transferSome s element (extra + 1)
  if extra + 1 == count then fence (.buffered .endString) else do
    whenShown .portSuspendSetsRf setResumeFlag
    s.suspend r.flags

def transferRepeated (s : StringInstr) (element : Sem Unit) : Sem Unit := do
  when (s.addressSize == .b32)
    (Sem.forM (StringInstr.mayClearUpper .repPortClearsUpper) (.rcx :: s.pointers))
  let count ← s.remaining
  when (count != 0) (transferBatch s element count)

/-- Step the registers as `s` does, with `element` in place of its memory access. -/
def transfer (s : StringInstr) (element : Sem Unit) : Sem Unit :=
  if s.single then do
    element
    s.advance 1
  else transferRepeated s element

/-- Permission is checked first, even with a zero count, except under `portOperandFirst` and
`emptyPortRepIdle`. A zero count need not wait for stores. -/
def permittedFirst (permit : Sem Unit) (s : StringInstr) (operand : Sem Loc) (body : Sem Unit) :
    Sem Unit := do
  let empty := s.repeats && (← s.remaining) == 0
  whenShownIf .portOperandFirst (!empty) (void operand)
  if !empty then body else unlessShown .emptyPortRepIdle do
    permit
    transfer s (pure ())

/-- The port may be read even if the store faults. SDM 2 INS. -/
def readString (p : Port) (permit : Sem Unit) (addressSize : Size16Up) (times : Times) :
    Sem Unit :=
  let s : StringInstr := ⟨.stos times, p.width.size, addressSize⟩
  permittedFirst permit s (s.target .write 0) <| reading permit <| transfer s do
    let (loc, v) ← par (s.target .write 0) p.read
    storeAs (← s.atomicity) s.storeKind loc v

def writeString (p : Port) (permit : Sem Unit) (seg : Seg) (addressSize : Size16Up)
    (times : Times) : Sem Unit :=
  let s : StringInstr := ⟨.lods seg times, p.width.size, addressSize⟩
  permittedFirst permit s (s.source seg 0) <| writing permit <| transfer s do
    p.write (← s.loadSource seg 0)

end Port

/-- The permission is not looked up again if it was `granted` already. -/
def Insn.PortInstr.runAfter (granted : Bool) : PortInstr → Sem Unit
  | .inPort size number => do
    let port : Port := ⟨← Port.numbered number, size⟩
    Port.reading (when (!granted) port.authorize) do writeGpr size.size .rax (← port.read)
  | .outPort size number => do
    let port : Port := ⟨← Port.numbered number, size⟩
    Port.writing (when (!granted) port.authorize) do port.write (← readGpr size.size .rax)
  | .ins size addressSize times => do
    let port : Port := ⟨← readGpr .b16 .rdx, size⟩
    port.readString (when (!granted) port.authorize) addressSize times
  | .outs size seg addressSize times => do
    let port : Port := ⟨← readGpr .b16 .rdx, size⟩
    port.writeString (when (!granted) port.authorize) seg addressSize times

def Insn.PortInstr.run (i : PortInstr) : Sem Unit := i.runAfter false

end X86
