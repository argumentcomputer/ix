import IxOS.DevCompiler.Abi

/-!
# `IxOS.DevCompiler.X86Emit` — Pure-`Init` Zero-`NatLib` D20-Clean x86-64 Machine-Code Emitter

Minimal, self-contained, zero-`NatLib` x86-64 assembler used by `IxOS.DevCompiler.UnitCompile`
to emit relocatable per-definition `.ixobj` code chunks in a single fast linear pass.

**Security & IxOS D20 Invariant by Construction:**
- Emits ONLY direct control transfers (`call rel32`, `jmp rel32`, `jcc rel32`, `ret`).
- Contains **ZERO** indirect `call r/m64` (`FF /2`) or indirect `jmp r/m64` (`FF /4`)
  encoders and **ZERO** `syscall` (`0F 05`) encoders, so every emitted unit satisfies
  IxOS D20 / Ring-0 / `IxOS.Format.validateImage` automatically!
-/

set_option autoImplicit false

namespace IxOS.DevCompiler.X86Emit

open IxOS.Fs
open IxOS.FsAbi
open IxOS.FsCore
open IxOS.DevCompiler.Abi

/-! ## 1. Register Codes & Condition Codes -/

def rRAX : UInt64 := 0
def rRCX : UInt64 := 1
def rRDX : UInt64 := 2
def rRBX : UInt64 := 3
def rRSP : UInt64 := 4
def rRBP : UInt64 := 5
def rRSI : UInt64 := 6
def rRDI : UInt64 := 7
def rR8  : UInt64 := 8
def rR9  : UInt64 := 9
def rR10 : UInt64 := 10
def rR11 : UInt64 := 11
def rR12 : UInt64 := 12
def rR13 : UInt64 := 13
def rR14 : UInt64 := 14
def rR15 : UInt64 := 15 -- Reserved for IxCC/IxOS `ctx`!

-- x86-64 condition codes (`0F 80 + cc` for rel32 `jcc`)
def ccE  : UInt8 := 0x04 -- je / jz
def ccNE : UInt8 := 0x05 -- jne / jnz
def ccB  : UInt8 := 0x02 -- jb / jc (unsigned <)
def ccAE : UInt8 := 0x03 -- jae / jnc (unsigned >=)
def ccBE : UInt8 := 0x06 -- jbe (unsigned <=)
def ccA  : UInt8 := 0x07 -- ja (unsigned >)
def ccL  : UInt8 := 0x0C -- jl (signed <)
def ccGE : UInt8 := 0x0D -- jge (signed >=)
def ccLE : UInt8 := 0x0E -- jle (signed <=)
def ccG  : UInt8 := 0x0F -- jg (signed >)

/-! ## 2. Assembler Buffer (`AsmBuf`) -/

structure LocalFixup where
  patchOff : UInt64 -- offset of 4-byte rel32 slot in `code`
  labelId  : UInt64

structure LabelBinding where
  labelId : UInt64
  offset  : UInt64

structure Imm32Patch where
  patchOff : UInt64
  value    : UInt64

structure AsmBuf where
  revBytes    : List UInt8      -- emitted bytes in reverse for O(1) push
  pos         : UInt64          -- current byte offset (`revBytes.length`)
  nextLabel   : UInt64
  labels      : List LabelBinding
  localFixups : List LocalFixup
  immPatches  : List Imm32Patch
  unitFixups  : List UnitFixup  -- stored in reverse; reversed on finish

def AsmBuf.empty : AsmBuf :=
  { revBytes := [], pos := 0, nextLabel := 0, labels := [], localFixups := [],
    immPatches := [], unitFixups := [] }

def AsmBuf.emit1 (a : AsmBuf) (b : UInt8) : AsmBuf :=
  { a with revBytes := b :: a.revBytes, pos := a.pos + 1 }

def AsmBuf.emitBytesGo (a : AsmBuf) : List UInt8 → AsmBuf
  | [] => a
  | b :: rest => AsmBuf.emitBytesGo (a.emit1 b) rest

def AsmBuf.emitBytes (a : AsmBuf) (bs : List UInt8) : AsmBuf :=
  AsmBuf.emitBytesGo a bs

def AsmBuf.emitU32 (a : AsmBuf) (v : UInt64) : AsmBuf :=
  a.emitBytes (encU32LE v)

def AsmBuf.emitU64 (a : AsmBuf) (v : UInt64) : AsmBuf :=
  a.emitBytes (encU64LE v)

def AsmBuf.freshLabel (a : AsmBuf) : UInt64 × AsmBuf :=
  (a.nextLabel, { a with nextLabel := a.nextLabel + 1 })

def AsmBuf.bindLabel (a : AsmBuf) (lbl : UInt64) : AsmBuf :=
  { a with labels := { labelId := lbl, offset := a.pos } :: a.labels }

def AsmBuf.addUnitFixup (a : AsmBuf) (kind patchOff targetIdx calleeProf : UInt64) : AsmBuf :=
  { a with unitFixups := { kind, patchOff, targetIdx, calleeProf } :: a.unitFixups }

def AsmBuf.addImm32Patch (a : AsmBuf) (patchOff value : UInt64) : AsmBuf :=
  { a with immPatches := { patchOff, value } :: a.immPatches }

/-- Emit fixed-width `sub rsp, imm32` (`48 81 EC <imm32>`) returning `(patchOff, asm')`
so the frame size can be backpatched once all local slots are allocated. -/
def subRspPatchable (a : AsmBuf) : UInt64 × AsmBuf :=
  let a1 := a.emitBytes [0x48, 0x81, 0xEC]
  let patchOff := a1.pos
  (patchOff, a1.emitU32 0)

/-! ## 3. REX / ModRM / SIB Encoding Helpers -/

private def regLow (r : UInt64) : UInt8 := (r &&& 7).toUInt8
private def regHi (r : UInt64) : UInt8 := if !u64Eq (r &&& 8) 0 then 1 else 0

private def rex (w r x b : UInt8) : UInt8 :=
  (0x40 : UInt8) ||| (w <<< 3) ||| (r <<< 2) ||| (x <<< 1) ||| b

private def modrm (md reg rm : UInt8) : UInt8 :=
  ((md &&& 3) <<< 6) ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7)

/-- Check if signed 64-bit `disp` fits in signed 8-bit `[-128, 127]`. -/
private def fitsDisp8 (disp : UInt64) : Bool :=
  let hi := disp >>> 7
  u64Eq hi 0 || u64Eq hi 0x1FFFFFFFFFFFFFF

/-- Emit ModRM + optional SIB (for `rsp`/`r12`) + displacement (`0`/`disp8`/`disp32`) for `[base + disp]`. -/
private def emitMemModRM (a : AsmBuf) (regField : UInt8) (base disp : UInt64) : AsmBuf :=
  let baseLow := regLow base
  let needSib := u8Eq baseLow 4 -- rsp(4) or r12(12)
  let zeroDisp := u64Eq disp 0 && !u8Eq baseLow 5 -- rbp(5)/r13(13) require disp8=0
  if zeroDisp then
    let a1 := a.emit1 (modrm 0 regField baseLow)
    if needSib then a1.emit1 0x24 else a1
  else if fitsDisp8 disp then
    let a1 := a.emit1 (modrm 1 regField baseLow)
    let a2 := if needSib then a1.emit1 0x24 else a1
    a2.emit1 (disp &&& 0xFF).toUInt8
  else
    let a1 := a.emit1 (modrm 2 regField baseLow)
    let a2 := if needSib then a1.emit1 0x24 else a1
    a2.emitU32 disp

/-! ## 4. Core x86-64 Instruction Encoders (Zero Indirect Branches!) -/

/-- `push r64` -/
def pushReg (a : AsmBuf) (r : UInt64) : AsmBuf :=
  let a1 := if !u8Eq (regHi r) 0 then a.emit1 (rex 0 0 0 1) else a
  a1.emit1 (0x50 + regLow r)

/-- `pop r64` -/
def popReg (a : AsmBuf) (r : UInt64) : AsmBuf :=
  let a1 := if !u8Eq (regHi r) 0 then a.emit1 (rex 0 0 0 1) else a
  a1.emit1 (0x58 + regLow r)

/-- `ret` -/
def ret (a : AsmBuf) : AsmBuf := a.emit1 0xC3

/-- `ud2` (trap) -/
def ud2 (a : AsmBuf) : AsmBuf := a.emitBytes [0x0F, 0x0B]

/-- `mov dst, src` (64-bit) -/
def movReg (a : AsmBuf) (dst src : UInt64) : AsmBuf :=
  if u64Eq dst src then a
  else
    let a1 := a.emit1 (rex 1 (regHi src) 0 (regHi dst))
    let a2 := a1.emit1 0x89
    a2.emit1 (modrm 3 (regLow src) (regLow dst))

/-- `mov dst, imm64` (uses 32-bit zero-extending `mov r32, imm32` or `xor r32, r32` when possible!) -/
def movImm64 (a : AsmBuf) (dst imm : UInt64) : AsmBuf :=
  if u64Eq imm 0 then
    -- `xor r32, r32`
    let b := regHi dst
    let a1 := if !u8Eq b 0 then a.emit1 (rex 0 b 0 b) else a
    (a1.emit1 0x31).emit1 (modrm 3 (regLow dst) (regLow dst))
  else if u64Eq (imm >>> 32) 0 then
    -- `mov r32, imm32` (zero-extends to 64 bits!)
    let b := regHi dst
    let a1 := if !u8Eq b 0 then a.emit1 (rex 0 0 0 b) else a
    (a1.emit1 (0xB8 + regLow dst)).emitU32 imm
  else
    -- `movabs r64, imm64`
    ((a.emit1 (rex 1 0 0 (regHi dst))).emit1 (0xB8 + regLow dst)).emitU64 imm

/-- Always-fixed-width `mov r32, imm32` (for linker-patched 32-bit `fnId` constants!).
Returns `(patchOffset, asm')`. -/
def movImm32Patchable (a : AsmBuf) (dst : UInt64) : UInt64 × AsmBuf :=
  let b := regHi dst
  let a1 := if !u8Eq b 0 then a.emit1 (rex 0 0 0 b) else a
  let a2 := a1.emit1 (0xB8 + regLow dst)
  let patchOff := a2.pos
  (patchOff, a2.emitU32 0)

/-- `mov dst, [base + disp]` (64-bit load) -/
def load64 (a : AsmBuf) (dst base disp : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi dst) 0 (regHi base))
  let a2 := a1.emit1 0x8B
  emitMemModRM a2 (regLow dst) base disp

/-- `movzx dst, word ptr [base + disp]` (16-bit zero-extended load, for header `tag` at `+2`!) -/
def loadU16 (a : AsmBuf) (dst base disp : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi dst) 0 (regHi base))
  let a2 := a1.emitBytes [0x0F, 0xB7]
  emitMemModRM a2 (regLow dst) base disp

/-- `mov [base + disp], src` (64-bit store) -/
def store64 (a : AsmBuf) (base disp src : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi src) 0 (regHi base))
  let a2 := a1.emit1 0x89
  emitMemModRM a2 (regLow src) base disp

/-- `lea dst, [base + disp]` -/
def leaDisp (a : AsmBuf) (dst base disp : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi dst) 0 (regHi base))
  let a2 := a1.emit1 0x8D
  emitMemModRM a2 (regLow dst) base disp

/-- `lea dst, [rip + disp32]` targeting this unit's `.rodata` at `rodataOff`. -/
def leaRodata (a : AsmBuf) (dst rodataOff : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi dst) 0 0)
  let a2 := a1.emit1 0x8D
  let a3 := a2.emit1 (modrm 0 (regLow dst) 5) -- mod=00, rm=101 => RIP+disp32
  let patchOff := a3.pos
  let a4 := a3.emitU32 0
  a4.addUnitFixup fixRodataRel patchOff rodataOff 0

/-- 64-bit ALU `op dst, imm32` (`ext`: 0=add, 1=or, 4=and, 5=sub, 6=xor, 7=cmp). -/
def aluImm (a : AsmBuf) (ext : UInt8) (dst imm : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 0 0 (regHi dst))
  if fitsDisp8 imm then
    ((a1.emit1 0x83).emit1 (modrm 3 ext (regLow dst))).emit1 (imm &&& 0xFF).toUInt8
  else
    ((a1.emit1 0x81).emit1 (modrm 3 ext (regLow dst))).emitU32 imm

def addImm (a : AsmBuf) (dst imm : UInt64) : AsmBuf :=
  if u64Eq imm 0 then a else aluImm a 0 dst imm

def subImm (a : AsmBuf) (dst imm : UInt64) : AsmBuf :=
  if u64Eq imm 0 then a else aluImm a 5 dst imm

def andImm (a : AsmBuf) (dst imm : UInt64) : AsmBuf := aluImm a 4 dst imm
def orImm  (a : AsmBuf) (dst imm : UInt64) : AsmBuf := aluImm a 1 dst imm
def cmpImm (a : AsmBuf) (dst imm : UInt64) : AsmBuf := aluImm a 7 dst imm

/-- `sub qword ptr [base + disp], imm8` (for `--ixos-fuel` `subq $cost, -16(%r15)`!) -/
def subMemImm8 (a : AsmBuf) (base disp imm8 : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 0 0 (regHi base))
  let a2 := a1.emit1 0x83
  let a3 := emitMemModRM a2 5 base disp
  a3.emit1 (imm8 &&& 0xFF).toUInt8

/-- 64-bit `op dst, src` (`opcode`: 0x01=add, 0x29=sub, 0x21=and, 0x09=or, 0x31=xor, 0x39=cmp, 0x85=test). -/
def aluReg (a : AsmBuf) (opcode : UInt8) (dst src : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 (regHi src) 0 (regHi dst))
  (a1.emit1 opcode).emit1 (modrm 3 (regLow src) (regLow dst))

def addReg  (a : AsmBuf) (dst src : UInt64) : AsmBuf := aluReg a 0x01 dst src
def subReg  (a : AsmBuf) (dst src : UInt64) : AsmBuf := aluReg a 0x29 dst src
def cmpReg  (a : AsmBuf) (dst src : UInt64) : AsmBuf := aluReg a 0x39 dst src
def testReg (a : AsmBuf) (dst src : UInt64) : AsmBuf := aluReg a 0x85 dst src

/-- `test r64, imm32` (low-bit immediate test: `test rax, 1`) -/
def testImm (a : AsmBuf) (dst imm : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 0 0 (regHi dst))
  ((a1.emit1 0xF7).emit1 (modrm 3 0 (regLow dst))).emitU32 imm

/-- `shl/shr r64, imm8` (`ext`: 4=shl, 5=shr) -/
def shiftImm (a : AsmBuf) (ext : UInt8) (dst sh : UInt64) : AsmBuf :=
  let a1 := a.emit1 (rex 1 0 0 (regHi dst))
  ((a1.emit1 0xC1).emit1 (modrm 3 ext (regLow dst))).emit1 (sh &&& 0x3F).toUInt8

def shlImm (a : AsmBuf) (dst sh : UInt64) : AsmBuf := shiftImm a 4 dst sh
def shrImm (a : AsmBuf) (dst sh : UInt64) : AsmBuf := shiftImm a 5 dst sh

/-- `jmp rel32` to local label. -/
def jmpLabel (a : AsmBuf) (lbl : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE9
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  { a2 with localFixups := { patchOff, labelId := lbl } :: a2.localFixups }

/-- `jcc rel32` (`0F 80+cc`) to local label. -/
def jccLabel (a : AsmBuf) (cc : UInt8) (lbl : UInt64) : AsmBuf :=
  let a1 := a.emitBytes [0x0F, 0x80 + (cc &&& 0x0F)]
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  { a2 with localFixups := { patchOff, labelId := lbl } :: a2.localFixups }

/-- `call rel32` to local label inside the same unit. -/
def callLocalLabel (a : AsmBuf) (lbl : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE8
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  { a2 with localFixups := { patchOff, labelId := lbl } :: a2.localFixups }

/-- Direct `call rel32` to external `c.refs[refIdx]` at `calleeProf`. -/
def callRef (a : AsmBuf) (refIdx calleeProf : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE8
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  a2.addUnitFixup fixCallRef patchOff refIdx calleeProf

/-- Direct tail-call `jmp rel32` to external `c.refs[refIdx]` at `calleeProf`. -/
def jmpRef (a : AsmBuf) (refIdx calleeProf : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE9
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  a2.addUnitFixup fixJmpRef patchOff refIdx calleeProf

/-- Direct `call rel32` to built-in uniform runtime function `rtId`. -/
def callRt (a : AsmBuf) (rtId : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE8
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  a2.addUnitFixup fixRtCall patchOff rtId 0

/-- Direct tail-jump `jmp rel32` to built-in uniform runtime function `rtId`. -/
def jmpRt (a : AsmBuf) (rtId : UInt64) : AsmBuf :=
  let a1 := a.emit1 0xE9
  let patchOff := a1.pos
  let a2 := a1.emitU32 0
  a2.addUnitFixup fixRtJmp patchOff rtId 0

/-- Load linker-assigned `fnId` of `c.refs[refIdx]` at `calleeProf` into `dst`. -/
def movFnIdRef (a : AsmBuf) (dst refIdx calleeProf : UInt64) : AsmBuf :=
  let (patchOff, a1) := movImm32Patchable a dst
  a1.addUnitFixup fixFnIdRef patchOff refIdx calleeProf

/-- Load linker-assigned `fnId` of local lambda `entryIdx` into `dst`. -/
def movLocalFnId (a : AsmBuf) (dst entryIdx : UInt64) : AsmBuf :=
  let (patchOff, a1) := movImm32Patchable a dst
  a1.addUnitFixup fixLocalFnId patchOff entryIdx 0

/-! ## 5. Linear-Time Local Label Backpatching -/

def findLabelOff (lbl : UInt64) : List LabelBinding → Option UInt64
  | [] => none
  | b :: rest => if u64Eq b.labelId lbl then some b.offset else findLabelOff lbl rest

structure BytePatch where
  off  : UInt64
  byte : UInt8

private def insertPatchSorted (p : BytePatch) : List BytePatch → List BytePatch
  | [] => [p]
  | q :: rest =>
    if u64LtFull p.off q.off then p :: q :: rest
    else if u64Eq p.off q.off then p :: rest
    else q :: insertPatchSorted p rest

private def buildLocalPatches (labels : List LabelBinding) (acc : List BytePatch) :
    List LocalFixup → Option (List BytePatch)
  | [] => some acc
  | f :: rest =>
    match findLabelOff f.labelId labels with
    | none => none
    | some targetOff =>
      let disp : UInt64 := targetOff - (f.patchOff + 4)
      let p0 : BytePatch := { off := f.patchOff,     byte := (disp &&& 0xFF).toUInt8 }
      let p1 : BytePatch := { off := f.patchOff + 1, byte := ((disp >>> 8) &&& 0xFF).toUInt8 }
      let p2 : BytePatch := { off := f.patchOff + 2, byte := ((disp >>> 16) &&& 0xFF).toUInt8 }
      let p3 : BytePatch := { off := f.patchOff + 3, byte := ((disp >>> 24) &&& 0xFF).toUInt8 }
      let acc1 := insertPatchSorted p3 (insertPatchSorted p2 (insertPatchSorted p1 (insertPatchSorted p0 acc)))
      buildLocalPatches labels acc1 rest

private def applySortedPatchesGo (idx : UInt64) (acc : List UInt8) :
    List UInt8 → List BytePatch → List UInt8
  | [], _ => revAcc [] acc
  | b :: bs, [] => applySortedPatchesGo (idx + 1) (b :: acc) bs []
  | b :: bs, p :: ps =>
    if u64Eq idx p.off then
      applySortedPatchesGo (idx + 1) (p.byte :: acc) bs ps
    else if u64LtFull p.off idx then
      applySortedPatchesGo idx acc (b :: bs) ps
    else
      applySortedPatchesGo (idx + 1) (b :: acc) bs (p :: ps)

private def buildImmPatches (acc : List BytePatch) : List Imm32Patch → List BytePatch
  | [] => acc
  | p :: rest =>
    let p0 : BytePatch := { off := p.patchOff,     byte := (p.value &&& 0xFF).toUInt8 }
    let p1 : BytePatch := { off := p.patchOff + 1, byte := ((p.value >>> 8) &&& 0xFF).toUInt8 }
    let p2 : BytePatch := { off := p.patchOff + 2, byte := ((p.value >>> 16) &&& 0xFF).toUInt8 }
    let p3 : BytePatch := { off := p.patchOff + 3, byte := ((p.value >>> 24) &&& 0xFF).toUInt8 }
    let acc1 := insertPatchSorted p3 (insertPatchSorted p2 (insertPatchSorted p1 (insertPatchSorted p0 acc)))
    buildImmPatches acc1 rest

/-- Finalize an `AsmBuf`: reverse bytes, patch all local `jmp`/`jcc`/`call` rel32 slots
and `imm32` frame-size slots in one linear pass, and return `(machineBytes, orderedUnitFixups)`. -/
def AsmBuf.finish (a : AsmBuf) : Option (List UInt8 × List UnitFixup) :=
  let rawBytes := revAcc [] a.revBytes
  match buildLocalPatches a.labels [] a.localFixups with
  | none => none
  | some sortedPatches =>
    let allPatches := buildImmPatches sortedPatches a.immPatches
    let patched := applySortedPatchesGo 0 [] rawBytes allPatches
    some (patched, revAcc [] a.unitFixups)

end IxOS.DevCompiler.X86Emit
