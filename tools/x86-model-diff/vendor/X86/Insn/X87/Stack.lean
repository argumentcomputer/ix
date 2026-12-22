-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.FloatEnv
public import X86.Arith.Extended
public import X86.Syntax.X87Instr

/-! The register stack and the status word. An instruction runs as if every exception were masked.
If one that stops it turns out to be unmasked, `stoppable` undoes the work. The fault itself waits
for a later instruction. SDM 1 8.5 and 8.6, APM 1 6.8. -/

@[expose] public section
namespace X86.Insn
open Sem

def x87 : Sem X87 := do return (← regs).x87

def setX87 (f : X87 → X87) : Sem Unit := modifyRegs fun r => { r with x87 := f r.x87 }

def setX87Status (f : X87Status → X87Status) : Sem Unit :=
  setX87 fun s => { s with status := f s.status }

def setC1 (b : Bool) : Sem Unit := setX87Status fun s => { s with c1 := b }

def setC2 (b : Bool) : Sem Unit := setX87Status fun s => { s with c2 := b }

def undefineC3C0 : Sem Unit := do
  let x ← anyBits 2
  setX87Status fun s => { s with c3 := x.bit 1, c0 := x.bit 0 }

def undefineC3C2C0 : Sem Unit := do
  undefineC3C0
  setC2 (← anyBool)

def undefineAllCodes : Sem Unit := do
  undefineC3C2C0
  setC1 (← anyBool)

def recordX87Exceptions (es : List FloatException) : Sem Unit :=
  setX87Status fun s => { s with raised := s.raised.adding es }

def Rounded.report {n : Nat} (r : Rounded n) : Sem (Bits n) := do
  recordX87Exceptions r.raised
  when r.up (setC1 true)
  pure r.value

def recordStackFault (overflow : Bool) : Sem Unit := do
  recordX87Exceptions [.invalid]
  setX87Status fun s => { s with stackFault := true, c1 := overflow }

/-- `none` after a stack underflow. -/
def readSt (i : StackPos) : Sem (Option (Bits 80)) := do
  let f ← x87
  when (!f.holds i) (recordStackFault false)
  pure (if f.holds i then some (f.st i) else none)

def copySt (i : StackPos) : Sem (Bits 80) := do return (← readSt i).getD Extended.indefinite

def valueSt (i : StackPos) : Sem X87Value := do
  pure (((← readSt i).map Extended.unpack).getD .unsupported)

def writeSt (i : StackPos) (x : Bits 80) : Sem Unit :=
  setX87 fun f =>
    { f with reg := f.reg.set (f.physical i) x, inUse := f.inUse.set (f.physical i) true }

def freeSt (i : StackPos) : Sem Unit :=
  setX87 fun f => { f with inUse := f.inUse.set (f.physical i) false }

def moveTop (delta : Bits 3) : Sem Unit := setX87Status fun s => { s with top := s.top + delta }

def popSt : Sem Unit := do
  freeSt st0
  moveTop 1#3

def Pop.run : Pop → Sem Unit
  | .keep => pure ()
  | .pop => popSt

def pushSt (x : Bits 80) : Sem Unit := do
  moveTop (-1#3)
  writeSt st0 x

/-- The operand of an instruction that pushes, or `missing` after a stack overflow. -/
def beforePush {α : Type} (missing : α) (operand : Sem α) : Sem α := do
  let full := (← x87).holds st7
  when full (recordStackFault true)
  let x ← operand
  pure (if full then missing else x)

/-- The control word as seen by instructions that ignore precision control. -/
def fullPrecision : Sem X87Control := do return { (← x87).control with precision := 3#2 }

/-- The control word as seen by instructions that obey precision control. -/
def chosenPrecision : Sem X87Control := do
  let c := (← x87).control
  if ← showsIf .reservedPrecision (c.precision == 1#2) then do
    pure { c with precision := ← anyBits 2 }
  else pure c

/-- Apply `op` to numbers and round the result. -/
def compute (c : X87Control) (op : FloatValue → FloatValue → Sem ExactResult) :
    X87Value → X87Value → Sem (Rounded 80)
  | .number a d, .number b e => do
    pure (Extended.round c (Ieee.raisedIf (d || e) .denormal) (← op a b))
  | x, y => pure (Extended.propagate x y)

def computeOne (op : FloatValue → ExactResult) (x : X87Value) : Sem (Bits 80) := do
  (← compute (← fullPrecision) (fun a _ => pure (op a)) x x).report

/-- If one of `stops` is unmasked and raised, only those exceptions and a stack fault remain. -/
def stoppable {α : Type} (stops : List FloatException) (m : Sem α) : Sem α := do
  let old ← x87
  let result ← m
  let f ← x87
  when (f.stopped stops) do
    setX87 fun _ => old
    recordX87Exceptions (stops.filter f.status.raised.get)
    when (f.stopped [.invalid])
      (setX87Status fun s => { s with stackFault := f.status.stackFault, c1 := f.status.c1 })
  pure result

/-- `m` sees only the exceptions it raises, so one that is being ignored does not stop it. -/
def withOwnExceptions (m : Sem Unit) : Sem Unit := do
  let earlier := (← x87).status.raised
  setX87Status fun s => { s with raised := Table.const false }
  m
  recordX87Exceptions (FloatException.all.filter earlier.get)

def operandStops : List FloatException := [.invalid, .denormal, .zeroDivide]

def storeStops : List FloatException := [.invalid, .overflow, .underflow]

end X86.Insn
