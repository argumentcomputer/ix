-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.Series
public import X86.Insn.X87.Stack

/-! Moving numbers between memory and the x87 stack. -/

@[expose] public section
namespace X86.Insn
open Sem
open Extended (indefinite)

/-- A ten-byte number is accessed as eight bytes and two, neither promised to be atomic. -/
def readTenBytes (a : Address) : Sem (Bits 80) := do
  let (low, high) ← loadInTurn .laterFaultFirst (do loadAs .bytewise 64 (← locateMem a 8 .read))
    (do loadAs .bytewise 16 (← locateMem (a.plus 8) 2 .read))
  pure (high ++ low)

/-- A stopped store may still fault on its address. -/
def writeNumber {n : Nat} (a : Address) (x : Bits n) : Sem Unit := do
  if (← x87).stopped storeStops then do
    whenShown .stoppedStoreChecked (void (locateMem a (min 8 (n / 8)) .write))
    whenShownIf .stoppedStoreChecked (n == 80) (void (locateMem (a.plus 8) 2 .write))
  else if n == 80 then do
    storeInTwo (← quirk .tenBytesCheckedFirst) a (x.zext 64) (x.slice 64 16)
  else store (← locateMem a (n / 8) .write) x

def ShortFormat.read (a : Address) : ShortFormat → Sem X87Value
  | .single => do return Extended.ofFloat Ieee.single (← readMem .b32 a)
  | .double => do return Extended.ofFloat Ieee.double (← readMem .b64 a)
  | .int16 => do return Extended.ofSigned (← readMem .b16 a)
  | .int32 => do return Extended.ofSigned (← readMem .b32 a)

def StMem.value : StMem ShortFormat → Sem X87Value
  | .reg i => valueSt i
  | .mem format a => format.read a

def readDecimal (a : Address) : Sem (Bits 80) := do
  let x ← readTenBytes a
  if (Extended.digits x).all (· <ᵇ 10) then computeOne Ieee.exactly (Extended.ofDecimal x)
  else do pure ((← undefinedResult .badDecimal 80) [x.toNat])

/-- The value a load pushes. -/
def StMem.loaded : StMem X87Format → Sem (Bits 80)
  | .reg i => beforePush indefinite (copySt i)
  | .mem (.short format) a => do computeOne Ieee.exactly (← beforePush .unsupported (format.read a))
  | .mem .extended a => beforePush indefinite (readTenBytes a)
  | .mem .int64 a =>
    beforePush indefinite do computeOne Ieee.exactly (Extended.ofSigned (← readMem .b64 a))
  | .mem .bcd a => beforePush indefinite (readDecimal a)

def X87Constant.exact : X87Constant → ExactResult
  | .fldz => .ratio false 0 1
  | .fld1 => .ratio false 1 1
  | .fldpi => .ratio false Series.pi Series.unit
  | .fldl2t => .ratio false Series.ln10 Series.ln2
  | .fldl2e => .ratio false Series.unit Series.ln2
  | .fldlg2 => .ratio false Series.ln2 Series.ln10
  | .fldln2 => .ratio false Series.ln2 Series.unit

/-- Rounding a constant reports nothing. SDM 1 8.3.4. -/
def X87Constant.value (c : X87Constant) : Sem (Bits 80) := do
  pure (Extended.round (← fullPrecision) [] (Ieee.scale Extended.one 1 c.exact)).value

def writeConverted {n : Nat} (a : Address) (convert : X87Control → X87Value → Rounded n) :
    Sem Unit := do
  writeNumber a (← (convert (← x87).control (← valueSt st0)).report)

def X87Format.write (a : Address) : X87Format → Sem Unit
  | .short .single => writeConverted a (Extended.toFloat Ieee.single)
  | .short .double => writeConverted a (Extended.toFloat Ieee.double)
  | .short .int16 => writeConverted a fun c => Extended.toSigned 16 c.mode
  | .short .int32 => writeConverted a fun c => Extended.toSigned 32 c.mode
  | .int64 => writeConverted a fun c => Extended.toSigned 64 c.mode
  | .bcd => writeConverted a fun c => Extended.toDecimal c.mode
  | .extended => do writeNumber a (← copySt st0)

def StMem.writeTop {Format : Type} (embed : Format → X87Format) : StMem Format → Sem Unit
  | .reg i => do writeSt i (← copySt st0)
  | .mem f a => (embed f).write a

end X86.Insn
