-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Progress
public import X86.Insn.Simd.VecMemory

/-! Reading and writing vector operands. -/

@[expose] public section
namespace X86.Insn
open Sem

variable {n : Nat}

/-- The operating system must have enabled the register state. SDM 2A 2.5, 2.8. -/
def requireSimd (encoding : Encoding) : Sem Unit := do
  let r ← regs
  let sse := r.cr4.osfxsr && !r.cr0.em
  let avx := r.cr4.osxsave && r.xcr0.sse && r.xcr0.avx
  let enabled := match encoding with
    | .legacy => sse
    | .vex => avx
    | .evex => avx && r.xcr0.opmask && r.xcr0.zmmHi256 && r.xcr0.hi16Zmm
  udIf (!enabled)
  let doubt : Choice := match encoding with
    | .legacy | .vex => .vexNeedsSse
    | .evex => .evexNeedsSse
  udIf (← showsIf doubt (!sse && (← quirk .avxMayNeedSse)))
  nmIf r.cr0.ts

def readVec (n : Nat) (v : VReg) : Sem (Bits n) := do return Bits.zext n ((← regs).vec.get v)

/-- The upper half is untouched while XCR0 disables it (SDM 1 13.3); see `setXcr0` for AMD. -/
def setVec (v : VReg) (x : Bits 512) : Sem Unit :=
  modifyRegs fun r =>
    let enabled := if r.xcr0.zmmHi256 then 512 else 256
    { r with vec := r.vec.set v ((r.vec.get v).splice 0 (Bits.zext enabled x)) }

/-- Legacy encodings keep the upper bits of the register; the others clear them. -/
def writeVec (encoding : Encoding) (v : VReg) (x : Bits n) : Sem Unit := do
  let upper ← if encoding == .legacy then readVec 512 v else pure 0#512
  setVec v (upper.splice 0 x)

/-- Clear all but the low `n` bits. -/
abbrev keepLowBits (n : Nat) (v : VReg) : Sem Unit := do writeVec .vex v (← readVec n v)

/-- A legacy form may start again before `finish` writes its result. It keeps the flags and some of
the MXCSR exceptions it has set, so this shows only if it has set any. -/
def writeOrRestart (encoding : Encoding) (finish : Sem Unit) : Sem Unit := do
  let start ← startRegs
  let r ← regs
  let changed := r.flags.toBits != start.flags.toBits || r.mxcsr.toBits != start.mxcsr.toBits
  if ← showsIf .legacyFormRestarts (encoding == .legacy && changed) then do
    let kept := start.mxcsr.toBits ||| (r.mxcsr.toBits &&& (← anyBits 6).zext 32)
    -- If `kept` has no new exception, all are kept, so MXCSR soon stops changing.
    when (kept != start.mxcsr.toBits) (modifyRegs fun s => { s with mxcsr := .ofBits kept })
    when start.systemFlags.rf setResumeFlag
    restart
  else finish

/-- Fault suppression, the usual case, leaves the shape as it is: only active lanes of memory are
read. SDM 2A 2.8, classes such as E4. -/
abbrev Shape.faultSuppression (s : Shape) : Shape := s

/-- No fault suppression: all of memory is read, and may fault. Classes such as E4NF. -/
def Shape.noFaultSuppression (s : Shape) : Shape := { s with masking := .none }

/-- Without fault suppression, and with lanes of size `lane`. -/
abbrev Shape.allLanesOf (lane : Size) (s : Shape) : Shape :=
  { s.noFaultSuppression with lane := lane }

def requireSseAligned (a : Address) : Sem Unit := do
  when (!(← regs).mxcsr.allowsMisaligned) (requireAligned a 16)

/-- `n` bits in lanes of `s.lane`. -/
def readSource (s : Shape) (n : Nat) : VecSource → Sem (Bits n)
  | .reg v => readVec n v
  | .broadcast a => do loadBroadcast n s.lane a s.masking (← activeWithin s n)
  | .mem a => do
    when (s.encoding == .legacy && n == 128) (requireSseAligned a)
    loadVec s .ordinary n a

def readUnaligned (n : Nat) : VecMem → Sem (Bits n)
  | .reg v => readVec n v
  | .mem a => loadUnmasked .ordinary n a

abbrev loadScalar (s : Shape) (a : Address) : Sem (Bits s.lane.bits) := do
  if (← activeLanes s).contains 0 then do
    checkElementRange s.lane a s.masking
    readMem s.lane a
  else do
    touchMasked s.lane.bits a .read
    pure 0#s.lane.bits

def readScalar (s : Shape) : VecSource → Sem (Bits s.lane.bits)
  | .reg v => readVec s.lane.bits v
  | .mem a | .broadcast a => loadScalar s a

/-- What inactive lanes of a destination register hold afterwards. -/
def inactiveLanes (n : Nat) (dst : VReg) : Masking → Sem (Bits n)
  | .zero _ => pure 0#n
  | .none | .merge _ => readVec n dst

/-- A result narrower than 128 bits is padded with zeros. -/
def writeLanes (s : Shape) (dst : VReg) (x : Bits n) : Sem Unit := do
  let rest ← inactiveLanes n dst s.masking
  let lanes ← activeWithin s n
  let merged := setLanes rest (lanes.map fun i => (i, x.lane s.lane.bits i))
  writeVec s.encoding dst (Bits.zext (max n 128) merged)

/-- Only the lowest lane is masked. -/
def writeScalar (s : Shape) (dst : VReg) (x : Bits 128) : Sem Unit := do
  let rest ← inactiveLanes s.lane.bits dst s.masking
  let active := (← activeLanes s).contains 0
  writeVec s.encoding dst (if active then x else x.splice 0 rest)

def VecDest.write (s : Shape) (x : Bits n) : VecDest → Sem Unit
  | .reg _ dst _ => writeLanes s dst x
  | .mem _ dst _ => storeVec s .ordinary dst x

def writeBits (s : Shape) (dst : KReg) (bit : Nat → Bool) : Sem Unit := do
  writeMask dst (Bits.ofFlags 64 ((← activeLanes s).map fun i => (i, bit i)))

/-- A function of the old destination and the two sources, at any vector width. -/
abbrev VecFn := (n : Nat) → (old left right : Bits n) → Bits n

/-- `source` gives the shape of the right source, such as `Shape.faultSuppression` or
`Shape.noFaultSuppression`. -/
def Operands.run (v : Operands) (source : Shape → Shape) (f : VecFn) : Sem Unit := do
  let right ← readSource (source v.shape) (source v.shape).bits v.right
  let n := v.shape.bits
  writeLanes v.shape v.dst (f n (← readVec n v.dst) (← readVec n v.left) (Bits.zext n right))

def readPair (s : Shape) (left : VReg) (right : VecSource) : Sem (Bits s.bits × Bits s.bits) := do
  pure (← readVec s.bits left, ← readSource s s.bits right)

/-- An SSE instruction that uses only the low half of its memory operand may read no more, yet
check the range of the whole. -/
def runOnLowHalf (dst : VReg) (a : Address) (f : (left right : Bits 128) → Bits 128) :
    Sem Unit := do
  requireSseAligned a
  let whole := void (linearPart a 0 16 .read)
  if (← regs).in64BitMode then maybe whole else whenShown .halfReadChecksWhole whole
  checkAlignment (← linearPart a 0 8 .read) 16
  let right ← readUnaligned (if ← shows .unpackReadsHalf then 64 else 128) (.mem a)
  writeVec .legacy dst (f (← readVec 128 dst) (Bits.zext 128 right))

/-- An instruction with one vector length. -/
def runAt (encoding : Encoding) (length : Length) (dst left : VReg) (right : VecMem)
    (f : (old left right : Bits length.bits) → Bits length.bits) : Sem Unit := do
  let y ← readSource (.whole encoding length .b64) length.bits right.source
  writeVec encoding dst (f (← readVec length.bits dst) (← readVec length.bits left) y)

end X86.Insn
