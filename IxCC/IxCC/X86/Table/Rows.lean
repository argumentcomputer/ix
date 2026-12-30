import IxCC.X86.Table.Op

/-!
# The x86 instruction table

`desc` describes every row and `Op.rows` lists the rows the compiler may
emit and the decoder may accept. `desc` is total, but only the listed rows
are meaningful: validation (`Instr.wellFormed`) and the decoder index both
range over `Op.rows`.

Families share their semantic function across widths and encodings, so an
ALU row's typed, byte and encoded meanings come from one place.
-/

namespace IxCC.X86

namespace Table

def rmSlot (width : Width) (role : Role) : Slot := ⟨[.reg, .mem], width, role, false⟩
def regSlot (width : Width) (role : Role) : Slot := ⟨[.reg], width, role, false⟩
def immSlot (kind : ArgKind) (width : Width) : Slot := ⟨[kind], width, .read, false⟩
def xmmSlot (role : Role) : Slot := ⟨[.xmm], .w64, role, true⟩
def mem128Slot (role : Role) : Slot := ⟨[.mem], .w64, role, true⟩

def ImmKind.argKind : ImmKind → ArgKind
  | .imm8 => .imm8
  | .imm16 => .imm16
  | .imm32 => .imm32
  | .none | .imm64 => .imm64

/-- The full-size immediate of an `MI`/`RMI` row: 8 or 16 bits at those
widths, otherwise a sign-extended imm32. -/
def fullImm : Width → ImmKind
  | .w8 => .imm8
  | .w16 => .imm16
  | .w32 | .w64 => .imm32

/-- The immediate of a `mov r, imm` row: its full width, imm64 included. -/
def moveImm : Width → ImmKind
  | .w8 => .imm8
  | .w16 => .imm16
  | .w32 => .imm32
  | .w64 => .imm64

/-- Operand-size prefix and REX.W from the width. -/
def sized (width : Width) (enc : EncDesc) : EncDesc :=
  { enc with lprefix := if width == .w16 then .p66 else .none, rexW := width == .w64 }

/-! ## Semantic functions -/

def aluSem (operation : AluOp) (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], _⟩ =>
      .ok { results := [operation.eval left right], flags := ByteEval.aluFlags operation width left right }
  | _ => .ok { results := [] }

def cmpSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], _⟩ => .ok { results := [], flags := ByteEval.aluFlags .sub width left right }
  | _ => .ok { results := [] }

def moveSem : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ => .ok { results := [value] }
  | _ => .ok { results := [] }

def zeroExtendSem (source : Width) : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ => .ok { results := [source.truncate value] }
  | _ => .ok { results := [] }

def signExtendSem (source : Width) : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ => .ok { results := [source.signExtend value] }
  | _ => .ok { results := [] }

def notSem : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ => .ok { results := [~~~value] }
  | _ => .ok { results := [] }

def negSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ =>
      .ok { results := [0 - value]
            flags := ByteEval.aluFlags .sub width 0 value }
  | _ => .ok { results := [] }

/-- Flag-preserving decrement (`dec r/m`): decrements by 1, sets `ZF`/`SF`/`OF` as for
`sub value 1`, and leaves `CF` unchanged. -/
def decSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ =>
      let subF := ByteEval.aluFlags .sub width value 1
      .ok { results := [value - 1]
            flags := { carry := none, zero := subF.zero, sign := subF.sign, overflow := subF.overflow } }
  | _ => .ok { results := [] }

def bswapSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[value], _⟩ => .ok { results := [width.bswap value] }
  | _ => .ok { results := [] }

/-- Add with carry (`adc`): adds `left + right + CF` and sets all four flags.
Faults if `CF` is undefined. -/
def adcSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], flags⟩ =>
      match flags.carry with
      | some cf =>
          let c : Word := if cf then 1 else 0
          .ok { results := [left + right + c], flags := ByteEval.adcFlags width left right cf }
      | none => .error (.undefinedCondition .unsignedLt)
  | _ => .ok { results := [] }

/-- Subtract with borrow (`sbb`): computes `left - right - CF` and sets all four
flags. Faults if `CF` is undefined. -/
def sbbSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], flags⟩ =>
      match flags.carry with
      | some cf =>
          let c : Word := if cf then 1 else 0
          .ok { results := [left - right - c], flags := ByteEval.sbbFlags width left right cf }
      | none => .error (.undefinedCondition .unsignedLt)
  | _ => .ok { results := [] }

/-- Bit-scan-reverse (`bsr`): index of the most significant set bit (`log2`)
of `src` when nonzero (`ZF = 0`, `CF`/`SF`/`OF` undefined). When `src = 0`,
Intel SDM Vol. 2A leaves the destination register and `CF`/`PF`/`AF`/`SF`/`OF`
architecturally undefined (with `ZF = 1`, no hardware exception); `IxCC`
deliberately enforces `bsrSafe` (`src ≠ 0`) by raising `.undefinedCondition .eq`
instead of promising `dst = oldDst` across Intel/AMD silicon, matching
`Lir.Rhs.eval` where `.bsr64 0` is stuck (`ROW [273] bsr w64 RM`). -/
def bsrSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[_, src], _⟩ =>
      let v := (width.truncate src).toNat
      if v == 0 then
        .error (.undefinedCondition .eq)
      else
        .ok { results := [UInt64.ofNat v.log2], flags := { zero := some false } }
  | _ => .ok { results := [] }

/-- `bsr` cannot fault: a nonzero source operand at `width`. -/
def bsrSafe (width : Width) (input : SemIn) : Bool :=
  match input.args with
  | [_, src] => (width.truncate src).toNat != 0
  | _ => true

def mulSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], _⟩ =>
      .ok { results := [left * right], flags := ByteEval.mulFlags width left right }
  | _ => .ok { results := [] }

/-- Widening unsigned `mul`: `rdx:rax := factor * rax` at `width`. Sets `CF`
and `OF` to whether the high half `rdx` is nonzero; `ZF` and `SF` are
undefined. -/
def umulSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[factor, low], _⟩ =>
      let product := (width.truncate factor).toNat * (width.truncate low).toNat
      let lowOut := UInt64.ofNat (product % 2 ^ width.bits)
      let highOut := UInt64.ofNat (product / 2 ^ width.bits)
      .ok { results := []
            implicit := [lowOut, highOut]
            flags := ByteEval.umulFlags (product / 2 ^ width.bits) }
  | _ => .ok { results := [] }

def jccSem (condition : Condition) : SemIn → Except SemFault SemOut
  | ⟨_, flags⟩ =>
      match flags.test condition with
      | some taken => .ok { results := [], taken := some taken }
      | none => .error (.undefinedCondition condition)

def controlSem : SemIn → Except SemFault SemOut := fun _ => .ok { results := [] }

/-- `test`: the flags of `and`, no result. -/
def testSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], _⟩ => .ok { results := [], flags := ByteEval.aluFlags .and width left right }
  | _ => .ok { results := [] }

/-- A shift of the destination by an imm8 or `cl` count. -/
def shiftSem (operation : ShiftOp) (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[value, count], _⟩ =>
      let count := shiftCount width count
      .ok { results := [⟨(operation.apply width value count).setWidth 64⟩]
            flags := ByteEval.shiftFlags operation width value count }
  | _ => .ok { results := [] }

/-- A rotation of the destination by an imm8 or `cl` count. -/
def rotateSem (operation : RotateOp) (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[value, count], _⟩ =>
      let count := shiftCount width count
      .ok { results := [⟨(operation.apply width value count).setWidth 64⟩]
            flags := ByteEval.rotateFlags operation width value count }
  | _ => .ok { results := [] }

/-- Unsigned `div`: the dividend is `rdx:rax` at the width, the divisor the
slot. `#DE` when the divisor is zero or the quotient does not fit, which is
exactly when the high half is not below the divisor. -/
def divSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[divisor, low, high], _⟩ =>
      let divisor := (width.truncate divisor).toNat
      let high := (width.truncate high).toNat
      if divisor == 0 || divisor ≤ high then .error .divideError
      else
        let dividend := high * 2 ^ width.bits + (width.truncate low).toNat
        .ok { results := [], implicit := [UInt64.ofNat (dividend / divisor), UInt64.ofNat (dividend % divisor)] }
  | _ => .ok { results := [] }

/-- `div` cannot fault: a nonzero divisor above the high half. -/
def divSafe (width : Width) (input : SemIn) : Bool :=
  match input.args with
  | [divisor, _, high] =>
      (width.truncate divisor).toNat != 0 && (width.truncate high).toNat < (width.truncate divisor).toNat
  | _ => true

/-- Sign-extend `eax`/`rax` into `edx`/`rdx` (`CDQ` at `.w32`, `CQO` at `.w64`). -/
def signExtendToRdxSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[raxVal], _⟩ =>
      let neg := (raxVal.toBitVec.setWidth width.bits).msb
      let high : Word := if neg then 0xffffffffffffffff else 0
      .ok { results := [], implicit := [high] }
  | _ => .ok { results := [] }

/-- Signed `idiv` quotient and remainder using truncating-toward-zero division
(`Int.tdiv` / `Int.tmod`, matching `Init/Data/SInt`), returning `none` on `#DE`
(zero divisor or quotient outside `[-2^(bits-1), 2^(bits-1) - 1]`). -/
def idivResult (width : Width) (divisorWord low high : Word) : Option (Word × Word) :=
  let bits := width.bits
  let divisor : Int := (divisorWord.toBitVec.setWidth bits).toInt
  if divisor == 0 then none
  else
    let hiInt : Int := (high.toBitVec.setWidth bits).toInt
    let loNat : Nat := (width.truncate low).toNat
    let dividend : Int := hiInt * ((2 ^ bits : Nat) : Int) + (loNat : Int)
    let q : Int := Int.tdiv dividend divisor
    let r : Int := Int.tmod dividend divisor
    let half : Int := (2 ^ (bits - 1) : Nat)
    if -half ≤ q && q < half then
      some (UInt64.ofBitVec (BitVec.ofInt 64 q), UInt64.ofBitVec (BitVec.ofInt 64 r))
    else none

/-- Signed `idiv`: the dividend is signed `rdx:rax` at `width`, the divisor the slot.
`#DE` when the divisor is zero or the T-rounded quotient does not fit in signed `width` bits. -/
def idivSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[divisor, low, high], _⟩ =>
      match idivResult width divisor low high with
      | some (q, r) => .ok { results := [], implicit := [q, r] }
      | none => .error .divideError
  | _ => .ok { results := [] }

/-- `idiv` cannot fault: a nonzero divisor whose T-rounded quotient fits in signed `width` bits. -/
def idivSafe (width : Width) (input : SemIn) : Bool :=
  match input.args with
  | [divisor, low, high] => (idivResult width divisor low high).isSome
  | _ => true

/-- `setcc`: one if the condition holds on the flags, else zero. -/
def setccSem (condition : Condition) : SemIn → Except SemFault SemOut
  | ⟨_, flags⟩ =>
      match flags.test condition with
      | some holds => .ok { results := [if holds then 1 else 0] }
      | none => .error (.undefinedCondition condition)

/-- `cmovcc`: the source if the condition holds, else the destination. The
destination is written either way, so a 32-bit destination is zero-extended
even when the condition fails, and a memory source is always read. -/
def cmovSem (condition : Condition) : SemIn → Except SemFault SemOut
  | ⟨[destination, source], flags⟩ =>
      match flags.test condition with
      | some holds => .ok { results := [if holds then source else destination] }
      | none => .error (.undefinedCondition condition)
  | _ => .ok { results := [] }

def allSet : Flag → FlagEffect := fun _ => .set

def allUndefined : Flag → FlagEffect := fun _ => .undefined

def mulEffect : Flag → FlagEffect
  | .cf | .of => .set
  | .zf | .sf => .undefined

def rotateEffect : Flag → FlagEffect
  | .cf | .of => .set
  | .zf | .sf => .unchanged

def bsrEffect : Flag → FlagEffect
  | .zf => .set
  | .cf | .sf | .of => .undefined

def cfOnlyEffect : Flag → FlagEffect
  | .cf => .set
  | .zf | .sf | .of => .unchanged

def ofOnlyEffect : Flag → FlagEffect
  | .of => .set
  | .cf | .zf | .sf => .unchanged

def decEffect : Flag → FlagEffect
  | .cf => .unchanged
  | .zf | .sf | .of => .set

def cfZfEffect : Flag → FlagEffect
  | .cf | .zf => .set
  | .sf | .of => .undefined

/-! ## Row families -/

structure Arith where
  operation : Option AluOp
  digit : Nat
  wide : UInt8
  name : String

def addArith : Arith := ⟨some .add, 0, 0x01, "add"⟩
def orArith : Arith := ⟨some .or, 1, 0x09, "or"⟩
def andArith : Arith := ⟨some .and, 4, 0x21, "and"⟩
def subArith : Arith := ⟨some .sub, 5, 0x29, "sub"⟩
def xorArith : Arith := ⟨some .xor, 6, 0x31, "xor"⟩
def cmpArith : Arith := ⟨none, 7, 0x39, "cmp"⟩

def Arith.sem (arith : Arith) (width : Width) : SemIn → Except SemFault SemOut :=
  match arith.operation with
  | some operation => aluSem operation width
  | none => cmpSem width

def Arith.role (arith : Arith) : Role :=
  if arith.operation.isSome then .readWrite else .read


/-- `op r/m, r` (00–39), `op r, r/m` (02–3B), `op r/m, imm` (80/81 /d) and
`op r/m, imm8` (83 /d). -/
def arithDesc (arith : Arith) (width : Width) : OpEn → OpDesc
  | .MR =>
      { slots := [rmSlot width arith.role, regSlot width .read]
        sem := arith.sem width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then arith.wide - 1 else arith.wide
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := arith.name }
  | .RM =>
      { slots := [regSlot width arith.role, rmSlot width .read]
        sem := arith.sem width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then arith.wide + 1 else arith.wide + 2
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := arith.name }
  | .MI8 =>
      { slots := [rmSlot width arith.role, immSlot .imm8 width]
        sem := arith.sem width
        flagsOut := allSet
        enc := sized width { opcode := 0x83, modrm := .digit arith.digit, imm := .imm8 }
        mnemonic := arith.name }
  | _ =>
      { slots := [rmSlot width arith.role, immSlot (ImmKind.argKind (fullImm width)) width]
        sem := arith.sem width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then 0x80 else 0x81
            modrm := .digit arith.digit
            imm := fullImm width
            byteRM := width == .w8 }
        mnemonic := arith.name }

/-- `adc`/`sbb` carry-consuming ALU rows: `MR` (`10/11`, `18/19`), `RM`
(`12/13`, `1A/1B`), `MI` (`80/81 /2,/3`), `MI8` (`83 /2,/3`). -/
def carryArithDesc (name : String) (digit : Nat) (wide : UInt8)
    (sem : Width → SemIn → Except SemFault SemOut) (width : Width) : OpEn → OpDesc
  | .MR =>
      { slots := [rmSlot width .readWrite, regSlot width .read]
        sem := sem width
        flagsOut := allSet
        flagsIn := [.cf]
        safe := fun input => input.flags.carry.isSome
        enc := sized width
          { opcode := if width == .w8 then wide - 1 else wide
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := name }
  | .RM =>
      { slots := [regSlot width .readWrite, rmSlot width .read]
        sem := sem width
        flagsOut := allSet
        flagsIn := [.cf]
        safe := fun input => input.flags.carry.isSome
        enc := sized width
          { opcode := if width == .w8 then wide + 1 else wide + 2
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := name }
  | .MI8 =>
      { slots := [rmSlot width .readWrite, immSlot .imm8 width]
        sem := sem width
        flagsOut := allSet
        flagsIn := [.cf]
        safe := fun input => input.flags.carry.isSome
        enc := sized width { opcode := 0x83, modrm := .digit digit, imm := .imm8 }
        mnemonic := name }
  | _ =>
      { slots := [rmSlot width .readWrite, immSlot (ImmKind.argKind (fullImm width)) width]
        sem := sem width
        flagsOut := allSet
        flagsIn := [.cf]
        safe := fun input => input.flags.carry.isSome
        enc := sized width
          { opcode := if width == .w8 then 0x80 else 0x81
            modrm := .digit digit
            imm := fullImm width
            byteRM := width == .w8 }
        mnemonic := name }

def adcDesc (width : Width) : OpEn → OpDesc := carryArithDesc "adc" 2 0x11 adcSem width
def sbbDesc (width : Width) : OpEn → OpDesc := carryArithDesc "sbb" 3 0x19 sbbSem width

/-- `bsr r, r/m` (`0F BD /r`). -/
def bsrDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .readWrite, rmSlot width .read]
    sem := bsrSem width
    flagsOut := bsrEffect
    safe := bsrSafe width
    enc := sized width { map := .x0F, opcode := 0xbd, modrm := .reg }
    mnemonic := "bsr" }

/-- `mov r/m, r` (88/89), `mov r, r/m` (8A/8B), `mov r, imm` (B0/B8+r) and
`mov r/m, imm` (C6/C7 /0). -/
def movDesc (width : Width) : OpEn → OpDesc
  | .RM =>
      { slots := [regSlot width .write, rmSlot width .read]
        sem := moveSem
        enc := sized width
          { opcode := if width == .w8 then 0x8a else 0x8b
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := "mov" }
  | .OI =>
      { slots := [regSlot width .write, immSlot (ImmKind.argKind (moveImm width)) width]
        sem := moveSem
        enc := sized width
          { opcode := if width == .w8 then 0xb0 else 0xb8
            emb := .regLow3
            imm := moveImm width
            byteReg := width == .w8 }
        mnemonic := if width == .w64 then "movabs" else "mov" }
  | .MI =>
      { slots := [rmSlot width .write, immSlot (ImmKind.argKind (fullImm width)) width]
        sem := moveSem
        enc := sized width
          { opcode := if width == .w8 then 0xc6 else 0xc7
            modrm := .digit 0
            imm := fullImm width
            byteRM := width == .w8 }
        mnemonic := "mov" }
  | _ =>
      { slots := [rmSlot width .write, regSlot width .read]
        sem := moveSem
        enc := sized width
          { opcode := if width == .w8 then 0x88 else 0x89
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := "mov" }

/-- `movzx r, r/m8` (0F B6) and `movzx r, r/m16` (0F B7). -/
def movzxDesc (width source : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot source .read]
    sem := zeroExtendSem source
    enc := sized width
      { map := .x0F
        opcode := if source == .w8 then 0xb6 else 0xb7
        modrm := .reg
        byteRM := source == .w8 }
    mnemonic := "movzx" }

/-- `movsx r, r/m8` (0F BE) and `movsx r, r/m16` (0F BF). -/
def movsxDesc (width source : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot source .read]
    sem := signExtendSem source
    enc := sized width
      { map := .x0F
        opcode := if source == .w8 then 0xbe else 0xbf
        modrm := .reg
        byteRM := source == .w8 }
    mnemonic := "movsx" }

/-- `movsxd r64, r/m32` (REX.W + 63 /r). -/
def movsxdDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot .w32 .read]
    sem := signExtendSem .w32
    enc := sized width { opcode := 0x63, modrm := .reg }
    mnemonic := "movsxd" }

/-- `not r/m` (F6/F7 /2). -/
def notDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .readWrite]
    sem := notSem
    enc := sized width
      { opcode := if width == .w8 then 0xf6 else 0xf7
        modrm := .digit 2
        byteRM := width == .w8 }
    mnemonic := "not" }

/-- `neg r/m` (F6/F7 /3). -/
def negDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .readWrite]
    sem := negSem width
    flagsOut := allSet
    enc := sized width
      { opcode := if width == .w8 then 0xf6 else 0xf7
        modrm := .digit 3
        byteRM := width == .w8 }
    mnemonic := "neg" }

/-- `dec r/m` (`FE /1` at `.w8`, `FF /1` at `.w16`/`.w32`, `REX.W FF /1` at `.w64`);
sets `ZF`/`SF`/`OF` and leaves `CF` unchanged. -/
def decDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .readWrite]
    sem := decSem width
    flagsOut := decEffect
    enc := sized width
      { opcode := if width == .w8 then 0xfe else 0xff
        modrm := .digit 1
        byteRM := width == .w8 }
    mnemonic := "dec" }

/-- `bswap r32` (0F C8+rd) and `bswap r64` (REX.W + 0F C8+rd). -/
def bswapDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .readWrite]
    sem := bswapSem width
    enc := sized width { map := .x0F, opcode := 0xc8, emb := .regLow3 }
    mnemonic := "bswap" }

/-- `lea r, m` (8D); the memory slot contributes its address. -/
def leaDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, ⟨[.mem], width, .address, false⟩]
    sem := moveSem
    enc := sized width { opcode := 0x8d, modrm := .reg }
    mnemonic := "lea" }

/-- `imul r, r/m` (0F AF), `imul r, r/m, imm8` (6B) and `imul r, r/m, imm` (69). -/
def imulDesc (width : Width) : OpEn → OpDesc
  | .RMI8 =>
      { slots := [regSlot width .write, rmSlot width .read, immSlot .imm8 width]
        sem := mulSem width
        flagsOut := mulEffect
        enc := sized width { opcode := 0x6b, modrm := .reg, imm := .imm8 }
        mnemonic := "imul" }
  | .RMI =>
      { slots := [regSlot width .write, rmSlot width .read, immSlot (ImmKind.argKind (fullImm width)) width]
        sem := mulSem width
        flagsOut := mulEffect
        enc := sized width { opcode := 0x69, modrm := .reg, imm := fullImm width }
        mnemonic := "imul" }
  | _ =>
      { slots := [regSlot width .readWrite, rmSlot width .read]
        sem := mulSem width
        flagsOut := mulEffect
        enc := sized width { map := .x0F, opcode := 0xaf, modrm := .reg }
        mnemonic := "imul" }

/-- `test r/m, r` (84/85) and `test r/m, imm` (F6/F7 /0). -/
def testDesc (width : Width) : OpEn → OpDesc
  | .MR =>
      { slots := [rmSlot width .read, regSlot width .read]
        sem := testSem width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then 0x84 else 0x85
            modrm := .reg
            byteReg := width == .w8
            byteRM := width == .w8 }
        mnemonic := "test" }
  | _ =>
      { slots := [rmSlot width .read, immSlot (ImmKind.argKind (fullImm width)) width]
        sem := testSem width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then 0xf6 else 0xf7
            modrm := .digit 0
            imm := fullImm width
            byteRM := width == .w8 }
        mnemonic := "test" }

def _root_.IxCC.X86.ShiftOp.digit : ShiftOp → Nat
  | .shl => 4
  | .shr => 5
  | .sar => 7

def _root_.IxCC.X86.ShiftOp.name : ShiftOp → String
  | .shl => "shl"
  | .shr => "shr"
  | .sar => "sar"

/-- `shl`/`shr`/`sar r/m, imm8` (C0/C1 /4,/5,/7) and `r/m, cl` (D2/D3 /4,/5,/7,
with `cl` implicit). -/
def shiftDesc (operation : ShiftOp) (width : Width) : OpEn → OpDesc
  | .MC =>
      { slots := [rmSlot width .readWrite]
        implicit := [⟨.rcx, .w8, .read⟩]
        sem := shiftSem operation width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then 0xd2 else 0xd3
            modrm := .digit operation.digit
            byteRM := width == .w8 }
        mnemonic := operation.name }
  | _ =>
      { slots := [rmSlot width .readWrite, immSlot .imm8 width]
        sem := shiftSem operation width
        flagsOut := allSet
        enc := sized width
          { opcode := if width == .w8 then 0xc0 else 0xc1
            modrm := .digit operation.digit
            imm := .imm8
            byteRM := width == .w8 }
        mnemonic := operation.name }

def _root_.IxCC.X86.RotateOp.digit : RotateOp → Nat
  | .rol => 0
  | .ror => 1

def _root_.IxCC.X86.RotateOp.name : RotateOp → String
  | .rol => "rol"
  | .ror => "ror"

/-- `rol`/`ror r/m, imm8` (C0/C1 /0,/1) and `r/m, cl` (D2/D3 /0,/1, with `cl`
implicit). -/
def rotateDesc (operation : RotateOp) (width : Width) : OpEn → OpDesc
  | .MC =>
      { slots := [rmSlot width .readWrite]
        implicit := [⟨.rcx, .w8, .read⟩]
        sem := rotateSem operation width
        flagsOut := rotateEffect
        enc := sized width
          { opcode := if width == .w8 then 0xd2 else 0xd3
            modrm := .digit operation.digit
            byteRM := width == .w8 }
        mnemonic := operation.name }
  | _ =>
      { slots := [rmSlot width .readWrite, immSlot .imm8 width]
        sem := rotateSem operation width
        flagsOut := rotateEffect
        enc := sized width
          { opcode := if width == .w8 then 0xc0 else 0xc1
            modrm := .digit operation.digit
            imm := .imm8
            byteRM := width == .w8 }
        mnemonic := operation.name }

/-- Unsigned widening `mul r/m` (F7 /4): implicit `rax` (factor and low half)
and `rdx` (high half) at the width. -/
def umulDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .read]
    implicit := [⟨.rax, width, .readWrite⟩, ⟨.rdx, width, .write⟩]
    sem := umulSem width
    flagsOut := mulEffect
    enc := sized width { opcode := 0xf7, modrm := .digit 4 }
    mnemonic := "mul" }

/-- Unsigned `div r/m` (F7 /6): implicit `rax` and `rdx` at the width. -/
def divDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .read]
    implicit := [⟨.rax, width, .readWrite⟩, ⟨.rdx, width, .readWrite⟩]
    sem := divSem width
    flagsOut := allUndefined
    safe := divSafe width
    enc := sized width { opcode := 0xf7, modrm := .digit 6 }
    mnemonic := "div" }

/-- Signed `idiv r/m` (`F7 /7`, `REX.W F7 /7`): implicit `rax` and `rdx` at the width. -/
def idivDesc (width : Width) : OpDesc :=
  { slots := [rmSlot width .read]
    implicit := [⟨.rax, width, .readWrite⟩, ⟨.rdx, width, .readWrite⟩]
    sem := idivSem width
    flagsOut := allUndefined
    safe := idivSafe width
    enc := sized width { opcode := 0xf7, modrm := .digit 7 }
    mnemonic := "idiv" }

/-- `cdq` (`99`): sign-extend `eax` into `edx:eax` without modifying flags. -/
def cdqDesc : OpDesc :=
  { slots := []
    implicit := [⟨.rax, .w32, .read⟩, ⟨.rdx, .w32, .write⟩]
    sem := signExtendToRdxSem .w32
    enc := { opcode := 0x99 }
    mnemonic := "cdq" }

/-- `cqo` (`REX.W 99`): sign-extend `rax` into `rdx:rax` without modifying flags. -/
def cqoDesc : OpDesc :=
  { slots := []
    implicit := [⟨.rax, .w64, .read⟩, ⟨.rdx, .w64, .write⟩]
    sem := signExtendToRdxSem .w64
    enc := { rexW := true, opcode := 0x99 }
    mnemonic := "cqo" }

def pushDesc : OpDesc :=
  { slots := [regSlot .w64 .read]
    stack := .push
    sem := moveSem
    enc := { opcode := 0x50, emb := .regLow3 }
    mnemonic := "push" }

def popDesc : OpDesc :=
  { slots := [regSlot .w64 .write]
    stack := .pop
    sem := moveSem
    enc := { opcode := 0x58, emb := .regLow3 }
    mnemonic := "pop" }

def relSlot : Slot := ⟨[.rel32], .w64, .read, false⟩
def rel8Slot : Slot := ⟨[.imm8], .w64, .read, false⟩

def callDesc : OpDesc :=
  { slots := [relSlot]
    stack := .push
    sem := controlSem
    enc := { opcode := 0xe8, imm := .imm32 }
    mnemonic := "call" }

/-- Direct `jmp rel32` (`E9 cd`), short `jmp rel8` (`EB cb`), and canonical
multi-byte `nop` rows (`66 90`, `0F 1F /0`, `66 0F 1F /0`). All share
`controlSem` definitionally. -/
def jmpDesc (width src : Width) : OpDesc :=
  { slots := match width, src with
      | .w8, _ => [rel8Slot]
      | .w16, .w16 => [rmSlot .w16 .address]
      | .w16, _ => []
      | .w32, _ => [rmSlot .w32 .address]
      | .w64, _ => [relSlot]
    sem := controlSem
    enc := match width, src with
      | .w8, _ => { opcode := 0xeb, imm := .imm8 }
      | .w16, .w16 => { lprefix := .p66, map := .x0F, opcode := 0x1f, modrm := .digit 0 }
      | .w16, _ => { lprefix := .p66, opcode := 0x90 }
      | .w32, _ => { map := .x0F, opcode := 0x1f, modrm := .digit 0 }
      | .w64, _ => { opcode := 0xe9, imm := .imm32 }
    mnemonic := match width with
      | .w8 | .w64 => "jmp"
      | .w16 | .w32 => "nop" }

def retDesc : OpDesc :=
  { slots := []
    stack := .pop
    sem := controlSem
    enc := { opcode := 0xc3 }
    mnemonic := "ret" }

end Table

/-- The low nibble of `Jcc` (0F 80+cc). -/
def Condition.code : Condition → UInt8
  | .eq => 0x4
  | .ne => 0x5
  | .unsignedLt => 0x2
  | .unsignedLe => 0x6
  | .unsignedGt => 0x7
  | .unsignedGe => 0x3
  | .signedLt => 0xc
  | .signedLe => 0xe
  | .signedGt => 0xf
  | .signedGe => 0xd

def Condition.suffix : Condition → String
  | .eq => "e"
  | .ne => "ne"
  | .unsignedLt => "b"
  | .unsignedLe => "be"
  | .unsignedGt => "a"
  | .unsignedGe => "ae"
  | .signedLt => "l"
  | .signedLe => "le"
  | .signedGt => "g"
  | .signedGe => "ge"

namespace Table

def jccDesc (condition : Condition) (width : Width := .w64) : OpDesc :=
  { slots := [match width with | .w8 => rel8Slot | _ => relSlot]
    sem := jccSem condition
    flagsIn := condition.reads
    safe := fun input => (input.flags.test condition).isSome
    enc := match width with
      | .w8 => { opcode := 0x70 + condition.code, imm := .imm8 }
      | _ => { map := .x0F, opcode := 0x80 + condition.code, imm := .imm32 }
    mnemonic := "j" ++ condition.suffix }

/-- `setcc r/m8` (0F 90+cc /0). -/
def setccDesc (condition : Condition) : OpDesc :=
  { slots := [rmSlot .w8 .write]
    sem := setccSem condition
    flagsIn := condition.reads
    safe := fun input => (input.flags.test condition).isSome
    enc := { map := .x0F, opcode := 0x90 + condition.code, modrm := .digit 0, byteRM := true }
    mnemonic := "set" ++ condition.suffix }

/-- `cmovcc r, r/m` (0F 40+cc). -/
def cmovDesc (condition : Condition) (width : Width) : OpDesc :=
  { slots := [regSlot width .readWrite, rmSlot width .read]
    sem := cmovSem condition
    flagsIn := condition.reads
    safe := fun input => (input.flags.test condition).isSome
    enc := sized width { map := .x0F, opcode := 0x40 + condition.code, modrm := .reg }
    mnemonic := "cmov" ++ condition.suffix }

/-! ## Baseline SSE2 (`x86-64-v1`) vector rows -/

/-- Extract byte `i` (`0..15`) from a 128-bit little-endian vector. -/
def vecByte (v : Vec128) (i : Nat) : UInt8 :=
  UInt8.ofNat ((v >>> (8 * i)).toNat)

/-- Extract 32-bit lane `i` (`0..3`) from a 128-bit little-endian vector. -/
def vecLane32 (v : Vec128) (i : Nat) : UInt32 :=
  UInt32.ofNat ((v >>> (32 * i)).toNat)

/-- Assemble 4 little-endian 32-bit lanes into `Vec128`. -/
def pack4U32 (l0 l1 l2 l3 : UInt32) : Vec128 :=
  BitVec.ofNat 128
    (l0.toNat + l1.toNat * 2 ^ 32 + l2.toNat * 2 ^ 64 + l3.toNat * 2 ^ 96)

/-- Packed 16×`u8` wrapping addition (`PADDB`). -/
def vecAdd8 (a b : Vec128) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (vecByte a k + vecByte b k).toNat)
  BitVec.ofNat 128 (go 16 0)

/-- Packed 4×`u32` wrapping addition (`PADDD`). -/
def vecAdd32 (a b : Vec128) : Vec128 :=
  pack4U32
    (vecLane32 a 0 + vecLane32 b 0)
    (vecLane32 a 1 + vecLane32 b 1)
    (vecLane32 a 2 + vecLane32 b 2)
    (vecLane32 a 3 + vecLane32 b 3)

/-- Packed 2×`u64` wrapping addition (`PADDQ`). -/
def vecAdd64 (a b : Vec128) : Vec128 :=
  Vec128.ofWords (a.lo + b.lo) (a.hi + b.hi)

/-- Packed 16×`u8` wrapping subtraction (`PSUBB`). -/
def vecSub8 (a b : Vec128) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (vecByte a k - vecByte b k).toNat)
  BitVec.ofNat 128 (go 16 0)

/-- Packed 4×`u32` wrapping subtraction (`PSUBD`). -/
def vecSub32 (a b : Vec128) : Vec128 :=
  pack4U32
    (vecLane32 a 0 - vecLane32 b 0)
    (vecLane32 a 1 - vecLane32 b 1)
    (vecLane32 a 2 - vecLane32 b 2)
    (vecLane32 a 3 - vecLane32 b 3)

/-- Interleave low 32-bit lanes (`PUNPCKLDQ`): `[a0, b0, a1, b1]`. -/
def vecUnpackLo32 (a b : Vec128) : Vec128 :=
  pack4U32 (vecLane32 a 0) (vecLane32 b 0) (vecLane32 a 1) (vecLane32 b 1)

/-- Interleave high 32-bit lanes (`PUNPCKHDQ`): `[a2, b2, a3, b3]`. -/
def vecUnpackHi32 (a b : Vec128) : Vec128 :=
  pack4U32 (vecLane32 a 2) (vecLane32 b 2) (vecLane32 a 3) (vecLane32 b 3)

/-- Packed 4×`u32` permutation by 2-bit lane selectors in `imm8` (`PSHUFD`). -/
def vecShuf32 (a : Vec128) (imm : Word) : Vec128 :=
  let m := imm.toUInt8.toNat
  pack4U32
    (vecLane32 a (m % 4))
    (vecLane32 a ((m / 4) % 4))
    (vecLane32 a ((m / 16) % 4))
    (vecLane32 a ((m / 64) % 4))

/-- Packed 16×`u8` byte shuffle with zeroing on bit 7 (`PSHUFB`, SSSE3). -/
def vecShufB (a b : Vec128) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
        let ctrl := vecByte b k
        let out : UInt8 := if (ctrl &&& 0x80) != 0 then 0 else vecByte a (ctrl &&& 0x0f).toNat
        go k (acc * 256 + out.toNat)
  BitVec.ofNat 128 (go 16 0)

/-- Packed 16×`u8` equality comparison (`PCMPEQB`): `0xff` per equal byte, else `0x00`. -/
def vecEq8 (a b : Vec128) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + if vecByte a k == vecByte b k then 0xff else 0)
  BitVec.ofNat 128 (go 16 0)

/-- Packed 4×`u32` equality comparison (`PCMPEQD`): `0xffffffff` per equal lane, else `0`. -/
def vecEq32 (a b : Vec128) : Vec128 :=
  pack4U32
    (if vecLane32 a 0 == vecLane32 b 0 then 0xffffffff else 0)
    (if vecLane32 a 1 == vecLane32 b 1 then 0xffffffff else 0)
    (if vecLane32 a 2 == vecLane32 b 2 then 0xffffffff else 0)
    (if vecLane32 a 3 == vecLane32 b 3 then 0xffffffff else 0)

/-- Extract the MSB of each of the 16 bytes into bits `0..15` (`PMOVMSKB`). -/
def vecMovMask8 (v : Vec128) : Word :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
        let b := if (vecByte v k &&& 0x80) != 0 then 1 else 0
        go k (acc * 2 + b)
  UInt64.ofNat (go 16 0)

def vecMovMask8Sem : List RegVal → List RegVal
  | [.vec v] => [.word (vecMovMask8 v)]
  | _ => []

def vecMovdToXmmSem : List RegVal → List RegVal
  | [.word w] => [.vec (BitVec.ofNat 128 (w &&& 0xffffffff).toNat)]
  | _ => []

def vecMovdFromXmmSem : List RegVal → List RegVal
  | [.vec v] => [.word (UInt64.ofNat (vecLane32 v 0).toNat)]
  | _ => []

def vecMovqToXmmSem : List RegVal → List RegVal
  | [.word w] => [.vec (Vec128.ofWords w 0)]
  | _ => []

def vecMovqFromXmmSem : List RegVal → List RegVal
  | [.vec v] => [.word v.lo]
  | _ => []

/-- Count set bits in a 64-bit word (`POPCNT`). -/
def popcntWord (w : Word) : Word :=
  let rec go : Nat → Word → Nat → Nat
    | 0, _, acc => acc
    | n + 1, x, acc => go n (x >>> 1) (acc + (x &&& 1).toNat)
  UInt64.ofNat (go 64 w 0)

/-- `POPCNT r, r/m`: counts 1-bits of truncated source; sets `ZF := (src == 0)` and clears `CF/OF/SF`. -/
def popcntSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[src], _⟩ =>
      let v := width.truncate src
      .ok { results := [popcntWord v]
            flags := { carry := some false, zero := some (v == 0), sign := some false, overflow := some false } }
  | _ => .ok { results := [] }

/-- Count leading zero bits in the low `width` bits of `w` (`LZCNT`); returns `width.bits` when zero. -/
def lzcntWord (width : Width) (w : Word) : Word :=
  let v := width.truncate w
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc =>
        if ((v >>> UInt64.ofNat k) &&& 1) != 0 then acc
        else go k (acc + 1)
  UInt64.ofNat (go width.bits 0)

/-- `LZCNT r, r/m`: counts leading zeros of truncated source; sets `CF := (src == 0)` and
`ZF := (result == 0)`; `SF` and `OF` are undefined. -/
def lzcntSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[src], _⟩ =>
      let v := width.truncate src
      let cnt := lzcntWord width v
      .ok { results := [cnt]
            flags := { carry := some (v == 0), zero := some (cnt == 0) } }
  | _ => .ok { results := [] }

/-- Count trailing zero bits in the low `width` bits of `w` (`TZCNT`); returns `width.bits` when zero. -/
def tzcntWord (width : Width) (w : Word) : Word :=
  let v := width.truncate w
  let rec go : Nat → Word → Nat → Nat
    | 0, _, acc => acc
    | n + 1, x, acc =>
        if (x &&& 1) != 0 then acc
        else go n (x >>> 1) (acc + 1)
  UInt64.ofNat (go width.bits v 0)

/-- `TZCNT r, r/m`: counts trailing zeros of truncated source; sets `CF := (src == 0)` and
`ZF := (result == 0)`; `SF` and `OF` are undefined. -/
def tzcntSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[src], _⟩ =>
      let v := width.truncate src
      let cnt := tzcntWord width v
      .ok { results := [cnt]
            flags := { carry := some (v == 0), zero := some (cnt == 0) } }
  | _ => .ok { results := [] }

/-- Packed 4×`u32` logical left shift by unsigned `imm8` (`PSLLD`, saturating: `c ≥ 32 → 0`). -/
def vecShl32 (a : Vec128) (imm : Word) : Vec128 :=
  let c := imm.toUInt8.toNat
  if 32 ≤ c then 0
  else
    let s := UInt32.ofNat c
    pack4U32
      (vecLane32 a 0 <<< s)
      (vecLane32 a 1 <<< s)
      (vecLane32 a 2 <<< s)
      (vecLane32 a 3 <<< s)

/-- Packed 4×`u32` logical right shift by unsigned `imm8` (`PSRLD`, saturating: `c ≥ 32 → 0`). -/
def vecShr32 (a : Vec128) (imm : Word) : Vec128 :=
  let c := imm.toUInt8.toNat
  if 32 ≤ c then 0
  else
    let s := UInt32.ofNat c
    pack4U32
      (vecLane32 a 0 >>> s)
      (vecLane32 a 1 >>> s)
      (vecLane32 a 2 >>> s)
      (vecLane32 a 3 >>> s)

def vecMoveSem : List RegVal → List RegVal
  | [.vec v] => [.vec v]
  | _ => []

def vecBinSem (f : Vec128 → Vec128 → Vec128) : List RegVal → List RegVal
  | [.vec a, .vec b] => [.vec (f a b)]
  | _ => []

def vecShiftSem (f : Vec128 → Word → Vec128) : List RegVal → List RegVal
  | [.vec a, .word imm] => [.vec (f a imm)]
  | _ => []

/-- Unaligned 128-bit load (`F3 0F 6F /r`) and store (`F3 0F 7F /r`). Zero
alignment fault preconditions on x86-64. -/
def movdquDesc : OpEn → OpDesc
  | .RM =>
      { slots := [xmmSlot .write, mem128Slot .read]
        sem := controlSem
        vecSem := some vecMoveSem
        enc := { lprefix := .pF3, map := .x0F, opcode := 0x6f, modrm := .reg }
        mnemonic := "movdqu" }
  | _ =>
      { slots := [mem128Slot .write, xmmSlot .read]
        sem := controlSem
        vecSem := some vecMoveSem
        enc := { lprefix := .pF3, map := .x0F, opcode := 0x7f, modrm := .reg }
        mnemonic := "movdqu" }

/-- Register-only 128-bit XMM copy (`66 0F 6F /r`). -/
def movdqaDesc : OpDesc :=
  { slots := [xmmSlot .write, xmmSlot .read]
    sem := controlSem
    vecSem := some vecMoveSem
    enc := { lprefix := .p66, map := .x0F, opcode := 0x6f, modrm := .reg }
    mnemonic := "movdqa" }

/-- Register-only 128-bit binary SSE2 op (`66 0F <op> /r`). -/
def vecBinDesc (opcode : UInt8) (name : String) (f : Vec128 → Vec128 → Vec128) : OpDesc :=
  { slots := [xmmSlot .readWrite, xmmSlot .read]
    sem := controlSem
    vecSem := some (vecBinSem f)
    enc := { lprefix := .p66, map := .x0F, opcode, modrm := .reg }
    mnemonic := name }

/-- Register-only packed 4×`u32` immediate shift (`66 0F 72 /d ib`). -/
def vecShift32Desc (digit : Nat) (name : String) (f : Vec128 → Word → Vec128) : OpDesc :=
  { slots := [xmmSlot .readWrite, immSlot .imm8 .w8]
    sem := controlSem
    vecSem := some (vecShiftSem f)
    enc := { lprefix := .p66, map := .x0F, opcode := 0x72, modrm := .digit digit, imm := .imm8 }
    mnemonic := name }

/-- Register-only packed 4×`u32` shuffle (`66 0F 70 /r ib`, SSE2). -/
def pshufdDesc : OpDesc :=
  { slots := [xmmSlot .write, xmmSlot .read, immSlot .imm8 .w8]
    sem := controlSem
    vecSem := some (vecShiftSem vecShuf32)
    enc := { lprefix := .p66, map := .x0F, opcode := 0x70, modrm := .reg, imm := .imm8 }
    mnemonic := "pshufd" }

/-- 32-bit scalar transfer between GPR/`m32` and low lane of XMM (`66 0F 6E /r` and `66 0F 7E /r`, SSE2). -/
def movdDesc : OpEn → OpDesc
  | .RM =>
      { slots := [xmmSlot .write, rmSlot .w32 .read]
        sem := controlSem
        vecSem := some vecMovdToXmmSem
        enc := { lprefix := .p66, map := .x0F, opcode := 0x6e, modrm := .reg }
        mnemonic := "movd" }
  | _ =>
      { slots := [rmSlot .w32 .write, xmmSlot .read]
        sem := controlSem
        vecSem := some vecMovdFromXmmSem
        enc := { lprefix := .p66, map := .x0F, opcode := 0x7e, modrm := .reg }
        mnemonic := "movd" }

/-- 64-bit scalar transfer between GPR/`m64` and low half of XMM (`66 REX.W 0F 6E /r` and `66 REX.W 0F 7E /r`, SSE2). -/
def movqDesc : OpEn → OpDesc
  | .RM =>
      { slots := [xmmSlot .write, rmSlot .w64 .read]
        sem := controlSem
        vecSem := some vecMovqToXmmSem
        enc := { lprefix := .p66, rexW := true, map := .x0F, opcode := 0x6e, modrm := .reg }
        mnemonic := "movq" }
  | _ =>
      { slots := [rmSlot .w64 .write, xmmSlot .read]
        sem := controlSem
        vecSem := some vecMovqFromXmmSem
        enc := { lprefix := .p66, rexW := true, map := .x0F, opcode := 0x7e, modrm := .reg }
        mnemonic := "movq" }

/-- Extract 16-bit byte-MSB mask from XMM into 32-bit GPR (`66 0F D7 /r`, SSE2). -/
def pmovmskbDesc : OpDesc :=
  { slots := [regSlot .w32 .write, xmmSlot .read]
    sem := controlSem
    vecSem := some vecMovMask8Sem
    enc := { lprefix := .p66, map := .x0F, opcode := 0xd7, modrm := .reg }
    mnemonic := "pmovmskb" }

/-- Register-only packed 16×`u8` byte shuffle (`66 0F 38 00 /r`, SSSE3). -/
def pshufbDesc : OpDesc :=
  { slots := [xmmSlot .readWrite, xmmSlot .read]
    sem := controlSem
    vecSem := some (vecBinSem vecShufB)
    enc := { lprefix := .p66, map := .x0F38, opcode := 0x00, modrm := .reg }
    mnemonic := "pshufb" }

/-- Scalar population count (`F3 0F B8 /r`, SSE4.2/POPCNT) at 32-bit or 64-bit width. -/
def popcntDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot width .read]
    sem := popcntSem width
    flagsOut := allSet
    enc := { lprefix := .pF3, rexW := width == .w64, map := .x0F, opcode := 0xb8, modrm := .reg }
    mnemonic := "popcnt" }

/-- Leading zero count (`F3 [REX.W] 0F BD /r`, LZCNT) at 32-bit or 64-bit width. -/
def lzcntDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot width .read]
    sem := lzcntSem width
    flagsOut := cfZfEffect
    enc := { lprefix := .pF3, rexW := width == .w64, map := .x0F, opcode := 0xbd, modrm := .reg }
    mnemonic := "lzcnt" }

/-- Trailing zero count (`F3 [REX.W] 0F BC /r`, BMI1/TZCNT) at 32-bit or 64-bit width. -/
def tzcntDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot width .read]
    sem := tzcntSem width
    flagsOut := cfZfEffect
    enc := { lprefix := .pF3, rexW := width == .w64, map := .x0F, opcode := 0xbc, modrm := .reg }
    mnemonic := "tzcnt" }

/-! ## AES-NI (128-bit XMM, FIPS-197) and BMI2 (VEX 3-byte GPR) rows -/

/-- Multiplication by `x` in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1` (`0x11b`). -/
def xtime (b : UInt8) : UInt8 :=
  let s := b <<< 1
  if (b &&& 0x80) != 0 then s ^^^ 0x1b else s

/-- Multiplication in `GF(2^8)` modulo `0x11b`. -/
def gfMul (a b : UInt8) : UInt8 :=
  let rec go : Nat → UInt8 → UInt8 → UInt8 → UInt8
    | 0, _, _, acc => acc
    | n + 1, x, y, acc =>
        let acc' := if (y &&& 1) != 0 then acc ^^^ x else acc
        go n (xtime x) (y >>> 1) acc'
  go 8 a b 0

/-- Multiplicative inverse in `GF(2^8)` (`a^254`, with `0 ↦ 0` per FIPS-197). -/
def gfInv (a : UInt8) : UInt8 :=
  let a2 := gfMul a a
  let a3 := gfMul a2 a
  let a6 := gfMul a3 a3
  let a12 := gfMul a6 a6
  let a14 := gfMul a12 a2
  let a15 := gfMul a14 a
  let a30 := gfMul a15 a15
  let a60 := gfMul a30 a30
  let a120 := gfMul a60 a60
  let a240 := gfMul a120 a120
  gfMul a240 a14

def rotl8 (b k : UInt8) : UInt8 :=
  (b <<< k) ||| (b >>> (8 - k))

/-- FIPS-197 forward AES S-box. -/
def aesSbox (b : UInt8) : UInt8 :=
  let x := gfInv b
  x ^^^ rotl8 x 1 ^^^ rotl8 x 2 ^^^ rotl8 x 3 ^^^ rotl8 x 4 ^^^ 0x63

/-- FIPS-197 inverse AES S-box. -/
def aesInvSbox (b : UInt8) : UInt8 :=
  gfInv (rotl8 b 1 ^^^ rotl8 b 3 ^^^ rotl8 b 6 ^^^ 0x05)

def pack16Bytes (f : Nat → UInt8) : Vec128 :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc * 256 + (f k).toNat)
  BitVec.ofNat 128 (go 16 0)

def pack4Bytes (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

def aesShiftRows (v : Vec128) : Vec128 :=
  pack16Bytes fun i =>
    let col := i / 4
    let row := i % 4
    vecByte v (4 * ((col + row) % 4) + row)

def aesInvShiftRows (v : Vec128) : Vec128 :=
  pack16Bytes fun i =>
    let col := i / 4
    let row := i % 4
    vecByte v (4 * ((col + 4 - row) % 4) + row)

def aesSubBytes (v : Vec128) : Vec128 :=
  pack16Bytes fun i => aesSbox (vecByte v i)

def aesInvSubBytes (v : Vec128) : Vec128 :=
  pack16Bytes fun i => aesInvSbox (vecByte v i)

def aesMixCol (a0 a1 a2 a3 : UInt8) : UInt32 :=
  let m2 := xtime
  let m3 (x : UInt8) := xtime x ^^^ x
  pack4Bytes
    (m2 a0 ^^^ m3 a1 ^^^ a2 ^^^ a3)
    (a0 ^^^ m2 a1 ^^^ m3 a2 ^^^ a3)
    (a0 ^^^ a1 ^^^ m2 a2 ^^^ m3 a3)
    (m3 a0 ^^^ a1 ^^^ a2 ^^^ m2 a3)

def aesInvMixCol (a0 a1 a2 a3 : UInt8) : UInt32 :=
  let m9 (x : UInt8) := xtime (xtime (xtime x)) ^^^ x
  let mB (x : UInt8) := xtime (xtime (xtime x)) ^^^ xtime x ^^^ x
  let mD (x : UInt8) := xtime (xtime (xtime x)) ^^^ xtime (xtime x) ^^^ x
  let mE (x : UInt8) := xtime (xtime (xtime x)) ^^^ xtime (xtime x) ^^^ xtime x
  pack4Bytes
    (mE a0 ^^^ mB a1 ^^^ mD a2 ^^^ m9 a3)
    (m9 a0 ^^^ mE a1 ^^^ mB a2 ^^^ mD a3)
    (mD a0 ^^^ m9 a1 ^^^ mE a2 ^^^ mB a3)
    (mB a0 ^^^ mD a1 ^^^ m9 a2 ^^^ mE a3)

def aesMixColumns (v : Vec128) : Vec128 :=
  pack4U32
    (aesMixCol (vecByte v 0) (vecByte v 1) (vecByte v 2) (vecByte v 3))
    (aesMixCol (vecByte v 4) (vecByte v 5) (vecByte v 6) (vecByte v 7))
    (aesMixCol (vecByte v 8) (vecByte v 9) (vecByte v 10) (vecByte v 11))
    (aesMixCol (vecByte v 12) (vecByte v 13) (vecByte v 14) (vecByte v 15))

def aesInvMixColumns (v : Vec128) : Vec128 :=
  pack4U32
    (aesInvMixCol (vecByte v 0) (vecByte v 1) (vecByte v 2) (vecByte v 3))
    (aesInvMixCol (vecByte v 4) (vecByte v 5) (vecByte v 6) (vecByte v 7))
    (aesInvMixCol (vecByte v 8) (vecByte v 9) (vecByte v 10) (vecByte v 11))
    (aesInvMixCol (vecByte v 12) (vecByte v 13) (vecByte v 14) (vecByte v 15))

def aesEnc (state rk : Vec128) : Vec128 :=
  aesMixColumns (aesSubBytes (aesShiftRows state)) ^^^ rk

def aesEncLast (state rk : Vec128) : Vec128 :=
  aesSubBytes (aesShiftRows state) ^^^ rk

def aesDec (state rk : Vec128) : Vec128 :=
  aesInvMixColumns (aesInvSubBytes (aesInvShiftRows state)) ^^^ rk

def aesDecLast (state rk : Vec128) : Vec128 :=
  aesInvSubBytes (aesInvShiftRows state) ^^^ rk

def aesSubWord (w : UInt32) : UInt32 :=
  pack4Bytes
    (aesSbox (UInt8.ofNat w.toNat))
    (aesSbox (UInt8.ofNat (w >>> 8).toNat))
    (aesSbox (UInt8.ofNat (w >>> 16).toNat))
    (aesSbox (UInt8.ofNat (w >>> 24).toNat))

def aesRotWord (w : UInt32) : UInt32 :=
  (w >>> 8) ||| (w <<< 24)

def aesKeygenAssist (src : Vec128) (imm : Word) : Vec128 :=
  let rcon := UInt32.ofNat imm.toUInt8.toNat
  let x1 := aesSubWord (vecLane32 src 1)
  let x3 := aesSubWord (vecLane32 src 3)
  pack4U32 x1 (aesRotWord x1 ^^^ rcon) x3 (aesRotWord x3 ^^^ rcon)

def vecUnarySem (f : Vec128 → Vec128) : List RegVal → List RegVal
  | [.vec v] => [.vec (f v)]
  | _ => []

/-- Register-only 128-bit AES-NI round op (`66 0F 38 DC..DF /r`). -/
def aesBinDesc (opcode : UInt8) (name : String) (f : Vec128 → Vec128 → Vec128) : OpDesc :=
  { slots := [xmmSlot .readWrite, xmmSlot .read]
    sem := controlSem
    vecSem := some (vecBinSem f)
    enc := { lprefix := .p66, map := .x0F38, opcode, modrm := .reg }
    mnemonic := name }

/-- Register-only 128-bit `AESIMC` (`66 0F 38 DB /r`). -/
def aesImcDesc : OpDesc :=
  { slots := [xmmSlot .write, xmmSlot .read]
    sem := controlSem
    vecSem := some (vecUnarySem aesInvMixColumns)
    enc := { lprefix := .p66, map := .x0F38, opcode := 0xdb, modrm := .reg }
    mnemonic := "aesimc" }

/-- Register-only 128-bit `AESKEYGENASSIST` (`66 0F 3A DF /r ib`). -/
def aesKeygenAssistDesc : OpDesc :=
  { slots := [xmmSlot .write, xmmSlot .read, immSlot .imm8 .w8]
    sem := controlSem
    vecSem := some (vecShiftSem aesKeygenAssist)
    enc := { lprefix := .p66, map := .x0F3A, opcode := 0xdf, modrm := .reg, imm := .imm8 }
    mnemonic := "aeskeygenassist" }

/-- Carryless multiplication in `GF(2)[t]` of two 64-bit words (`PCLMULQDQ`). -/
def clmul64 (x y : Word) : Vec128 :=
  let x128 : Vec128 := BitVec.ofNat 128 x.toNat
  let rec go : Nat → Word → Vec128 → Vec128 → Vec128
    | 0, _, _, acc => acc
    | n + 1, curY, shiftedX, acc =>
        let acc' := if (curY &&& 1) != 0 then acc ^^^ shiftedX else acc
        go n (curY >>> 1) (shiftedX <<< 1) acc'
  go 64 y x128 0

/-- `PCLMULQDQ dst, src, imm8`: bit 0 of `imm8` selects `dst.lo`/`dst.hi`;
bit 4 (`0x10`) selects `src.lo`/`src.hi`; remaining bits are ignored. -/
def pclmulqdqOp (a b : Vec128) (imm : Word) : Vec128 :=
  let x := if (imm.toUInt8 &&& 0x01) == 0 then a.lo else a.hi
  let y := if (imm.toUInt8 &&& 0x10) == 0 then b.lo else b.hi
  clmul64 x y

def vecBinImmSem (f : Vec128 → Vec128 → Word → Vec128) : List RegVal → List RegVal
  | [.vec a, .vec b, .word imm] => [.vec (f a b imm)]
  | _ => []

/-- Register-only 128-bit `PCLMULQDQ` (`66 0F 3A 44 /r ib`). -/
def pclmulqdqDesc : OpDesc :=
  { slots := [xmmSlot .readWrite, xmmSlot .read, immSlot .imm8 .w8]
    sem := controlSem
    vecSem := some (vecBinImmSem pclmulqdqOp)
    enc := { lprefix := .p66, map := .x0F3A, opcode := 0x44, modrm := .reg, imm := .imm8 }
    mnemonic := "pclmulqdq" }

/-- `RORX r, r/m, imm8` (BMI2): non-destructive flag-preserving right rotate. -/
def rorxSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[src, imm], _⟩ =>
      let count := shiftCount width imm
      .ok { results := [UInt64.ofNat (RotateOp.ror.apply width src count).toNat] }
  | _ => .ok { results := [] }

/-- `SHLX`/`SHRX`/`SARX r, r/m, r` (BMI2): non-destructive flag-preserving shift. -/
def vexShiftSem (op : ShiftOp) (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[src, cnt], _⟩ =>
      let count := shiftCount width cnt
      .ok { results := [UInt64.ofNat (op.apply width src count).toNat] }
  | _ => .ok { results := [] }

/-- `RORX r, r/m, imm8` (`VEX.LZ.F2.0F3A.W0/W1 F0 /r ib`, BMI2). -/
def rorxDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot width .read, immSlot .imm8 .w8]
    sem := rorxSem width
    enc := { lprefix := .pF2, rexW := width == .w64, map := .vex0F3A, opcode := 0xf0, modrm := .reg, imm := .imm8 }
    mnemonic := "rorx" }

/-- `SHLX`/`SHRX`/`SARX r, r/m, r` (`VEX.LZ.{66,F2,F3}.0F38.W0/W1 F7 /r`, BMI2). -/
def vexShiftDesc (op : ShiftOp) (lp : LegacyPrefix) (name : String) (width : Width) : OpDesc :=
  { slots := [regSlot width .write, rmSlot width .read, regSlot width .read]
    sem := vexShiftSem op width
    enc := { lprefix := lp, rexW := width == .w64, map := .vex0F38, opcode := 0xf7, modrm := .reg }
    mnemonic := name }

/-- Unsigned widening multiply without affecting flags (`MULX`, BMI2):
`hi:lo := factor * rdx` at `width`. Returns `[lowOut, highOut]` matching slot
order `[lo (VEX.vvvv), hi (ModRM.reg), rm]`, so `lo == hi` writes `highOut`
last, matching hardware. -/
def mulxSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[factor, low], _⟩ =>
      let product := (width.truncate factor).toNat * (width.truncate low).toNat
      let lowOut := UInt64.ofNat (product % 2 ^ width.bits)
      let highOut := UInt64.ofNat (product / 2 ^ width.bits)
      .ok { results := [lowOut, highOut] }
  | _ => .ok { results := [] }

/-- `MULX r_hi, r_lo, r/m` (`VEX.LZ.F2.0F38.W0/W1 F6 /r`, BMI2). Slots are
ordered `[r_lo (VEX.vvvv), r_hi (ModRM.reg), r/m]` (`.VRM`). Implicitly reads
`rdx` and leaves all flags unchanged. -/
def mulxDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .write, regSlot width .write, rmSlot width .read]
    implicit := [⟨.rdx, width, .read⟩]
    sem := mulxSem width
    enc := { lprefix := .pF2, rexW := width == .w64, map := .vex0F38, opcode := 0xf6, modrm := .reg }
    mnemonic := "mulx" }

/-- Add with carry flag (`ADCX`, ADX): adds `left + right + CF`, updates only
`CF` with the unsigned carry-out, and leaves `OF`/`ZF`/`SF` unchanged. -/
def adcxSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], flags⟩ =>
      match flags.carry with
      | some cf =>
          let c : Word := if cf then 1 else 0
          .ok { results := [left + right + c]
                flags := { carry := (ByteEval.adcFlags width left right cf).carry } }
      | none => .error (.undefinedCondition .unsignedLt)
  | _ => .ok { results := [] }

/-- Add with overflow flag (`ADOX`, ADX): adds `left + right + OF`, updates
only `OF` with the unsigned carry-out, and leaves `CF`/`ZF`/`SF` unchanged. -/
def adoxSem (width : Width) : SemIn → Except SemFault SemOut
  | ⟨[left, right], flags⟩ =>
      match flags.overflow with
      | some of_ =>
          let c : Word := if of_ then 1 else 0
          .ok { results := [left + right + c]
                flags := { overflow := (ByteEval.adcFlags width left right of_).carry } }
      | none => .error (.undefinedCondition .signedLt)
  | _ => .ok { results := [] }

/-- `ADCX r, r/m` (`66 [REX.W] 0F 38 F6 /r`, ADX). -/
def adcxDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .readWrite, rmSlot width .read]
    sem := adcxSem width
    flagsIn := [.cf]
    flagsOut := cfOnlyEffect
    safe := fun input => input.flags.carry.isSome
    enc := { lprefix := .p66, rexW := width == .w64, map := .x0F38, opcode := 0xf6, modrm := .reg }
    mnemonic := "adcx" }

/-- `ADOX r, r/m` (`F3 [REX.W] 0F 38 F6 /r`, ADX). -/
def adoxDesc (width : Width) : OpDesc :=
  { slots := [regSlot width .readWrite, rmSlot width .read]
    sem := adoxSem width
    flagsIn := [.of]
    flagsOut := ofOnlyEffect
    safe := fun input => input.flags.overflow.isSome
    enc := { lprefix := .pF3, rexW := width == .w64, map := .x0F38, opcode := 0xf6, modrm := .reg }
    mnemonic := "adox" }

end Table


open Table in
/-- The table. Meaningful on `Op.rows`. -/
def desc (o : Op) : OpDesc :=
  match o.mn with
  | .add => arithDesc addArith o.w o.form
  | .adc => adcDesc o.w o.form
  | .or => arithDesc orArith o.w o.form
  | .and => arithDesc andArith o.w o.form
  | .sub => arithDesc subArith o.w o.form
  | .sbb => sbbDesc o.w o.form
  | .xor => arithDesc xorArith o.w o.form
  | .cmp => arithDesc cmpArith o.w o.form
  | .not => notDesc o.w
  | .neg => negDesc o.w
  | .dec => decDesc o.w
  | .mov => movDesc o.w o.form
  | .movzx => movzxDesc o.w o.src
  | .movsx => movsxDesc o.w o.src
  | .movsxd => movsxdDesc o.w
  | .lea => leaDesc o.w
  | .imul => imulDesc o.w o.form
  | .mul => umulDesc o.w
  | .test => testDesc o.w o.form
  | .shl => shiftDesc .shl o.w o.form
  | .shr => shiftDesc .shr o.w o.form
  | .sar => shiftDesc .sar o.w o.form
  | .rol => rotateDesc .rol o.w o.form
  | .ror => rotateDesc .ror o.w o.form
  | .bswap => bswapDesc o.w
  | .bsr => bsrDesc o.w
  | .lzcnt => lzcntDesc o.w
  | .tzcnt => tzcntDesc o.w
  | .div => divDesc o.w
  | .idiv => idivDesc o.w
  | .cdq => cdqDesc
  | .cqo => cqoDesc
  | .setcc condition => setccDesc condition
  | .cmovcc condition => cmovDesc condition o.w
  | .push => pushDesc
  | .pop => popDesc
  | .call => callDesc
  | .jmp => jmpDesc o.w o.src
  | .jcc condition => jccDesc condition o.w
  | .ret => retDesc
  | .movdqu => movdquDesc o.form
  | .movdqa => movdqaDesc
  | .pxor => vecBinDesc 0xef "pxor" (· ^^^ ·)
  | .por => vecBinDesc 0xeb "por" (· ||| ·)
  | .pand => vecBinDesc 0xdb "pand" (· &&& ·)
  | .paddb => vecBinDesc 0xfc "paddb" vecAdd8
  | .paddd => vecBinDesc 0xfe "paddd" vecAdd32
  | .paddq => vecBinDesc 0xd4 "paddq" vecAdd64
  | .psubb => vecBinDesc 0xf8 "psubb" vecSub8
  | .psubd => vecBinDesc 0xfa "psubd" vecSub32
  | .pslld => vecShift32Desc 6 "pslld" vecShl32
  | .psrld => vecShift32Desc 2 "psrld" vecShr32
  | .punpckldq => vecBinDesc 0x62 "punpckldq" vecUnpackLo32
  | .punpckhdq => vecBinDesc 0x6a "punpckhdq" vecUnpackHi32
  | .pshufd => pshufdDesc
  | .pcmpeqb => vecBinDesc 0x74 "pcmpeqb" vecEq8
  | .pcmpeqd => vecBinDesc 0x76 "pcmpeqd" vecEq32
  | .pmovmskb => pmovmskbDesc
  | .movd => movdDesc o.form
  | .movq => movqDesc o.form
  | .pshufb => pshufbDesc
  | .popcnt => popcntDesc o.w
  | .aesenc => aesBinDesc 0xdc "aesenc" aesEnc
  | .aesenclast => aesBinDesc 0xdd "aesenclast" aesEncLast
  | .aesdec => aesBinDesc 0xde "aesdec" aesDec
  | .aesdeclast => aesBinDesc 0xdf "aesdeclast" aesDecLast
  | .aesimc => aesImcDesc
  | .aeskeygenassist => aesKeygenAssistDesc
  | .pclmulqdq => pclmulqdqDesc
  | .rorx => rorxDesc o.w
  | .shlx => vexShiftDesc .shl .p66 "shlx" o.w
  | .shrx => vexShiftDesc .shr .pF2 "shrx" o.w
  | .sarx => vexShiftDesc .sar .pF3 "sarx" o.w
  | .mulx => mulxDesc o.w
  | .adcx => adcxDesc o.w
  | .adox => adoxDesc o.w

def Condition.all : List Condition :=
  [.eq, .ne, .unsignedLt, .unsignedLe, .unsignedGt, .unsignedGe,
    .signedLt, .signedLe, .signedGt, .signedGe]

/-- The rows the compiler may emit and the decoder accepts. -/
def Op.rows : List Op :=
  let widths : List Width := [.w8, .w16, .w32, .w64]
  let arith : List Mnemonic := [.add, .or, .and, .sub, .xor, .cmp]
  arith.flatMap (fun mn => widths.map fun w => { mn, w, form := .MR }) ++
  arith.flatMap (fun mn => widths.map fun w => { mn, w, form := .MI }) ++
  arith.flatMap (fun mn => ([.w16, .w32, .w64] : List Width).map fun w => { mn, w, form := .MI8 }) ++
  widths.map (fun w => { mn := .mov, w, form := .MR }) ++
  widths.map (fun w => { mn := .mov, w, form := .RM }) ++
  widths.map (fun w => { mn := .mov, w, form := .OI }) ++
  widths.map (fun w => { mn := .mov, w, form := .MI }) ++
  [{ mn := .movzx, w := .w32, form := .RM, src := .w8 },
    { mn := .movzx, w := .w32, form := .RM, src := .w16 },
    { mn := .movzx, w := .w64, form := .RM, src := .w8 },
    { mn := .movzx, w := .w64, form := .RM, src := .w16 },
    { mn := .movsx, w := .w16, form := .RM, src := .w8 },
    { mn := .movsx, w := .w32, form := .RM, src := .w8 },
    { mn := .movsx, w := .w64, form := .RM, src := .w8 },
    { mn := .movsx, w := .w32, form := .RM, src := .w16 },
    { mn := .movsx, w := .w64, form := .RM, src := .w16 },
    { mn := .movsxd, w := .w64, form := .RM, src := .w32 },
    { mn := .lea, w := .w64, form := .RM }] ++
  ([.w16, .w32, .w64] : List Width).flatMap (fun w =>
    [{ mn := .imul, w, form := .RM }, { mn := .imul, w, form := .RMI8 }, { mn := .imul, w, form := .RMI }]) ++
  [{ mn := .push, w := .w64, form := .O }, { mn := .pop, w := .w64, form := .O },
    { mn := .call, w := .w64, form := .D32 }, { mn := .jmp, w := .w64, form := .D32 }] ++
  Condition.all.map (fun condition => { mn := .jcc condition, w := .w64, form := .D32 }) ++
  [{ mn := .ret, w := .w64, form := .ZO }] ++
  arith.flatMap (fun mn => widths.map fun w => { mn, w, form := .RM }) ++
  widths.map (fun w => { mn := .not, w, form := .M }) ++
  widths.map (fun w => { mn := .neg, w, form := .M }) ++
  widths.map (fun w => { mn := .test, w, form := .MR }) ++
  widths.map (fun w => { mn := .test, w, form := .MI }) ++
  ([.shl, .shr, .sar, .rol, .ror] : List Mnemonic).flatMap (fun mn =>
    widths.flatMap fun w => [{ mn, w, form := .MI }, { mn, w, form := .MC }]) ++
  ([.w32, .w64] : List Width).map (fun w => { mn := .bswap, w, form := .O }) ++
  ([.w32, .w64] : List Width).map (fun w => { mn := .mul, w, form := .M }) ++
  ([.w32, .w64] : List Width).map (fun w => { mn := .div, w, form := .M }) ++
  Condition.all.map (fun condition => { mn := .setcc condition, w := .w8, form := .M }) ++
  Condition.all.flatMap (fun condition =>
    ([.w16, .w32, .w64] : List Width).map fun w => { mn := .cmovcc condition, w, form := .RM }) ++
  ([.adc, .sbb] : List Mnemonic).flatMap (fun mn =>
    widths.map (fun w => { mn, w, form := .MR }) ++
    widths.map (fun w => { mn, w, form := .RM }) ++
    widths.map (fun w => { mn, w, form := .MI }) ++
    ([.w16, .w32, .w64] : List Width).map (fun w => { mn, w, form := .MI8 })) ++
  [{ mn := .bsr, w := .w64, form := .RM },
    { mn := .jmp, w := .w8, form := .D32 }] ++
  Condition.all.map (fun condition => { mn := .jcc condition, w := .w8, form := .D32 }) ++
  [{ mn := .jmp, w := .w16, form := .D32, src := .w8 },
    { mn := .jmp, w := .w32, form := .D32 },
    { mn := .jmp, w := .w16, form := .D32 },
    { mn := .movdqu, w := .w64, form := .RM },
    { mn := .movdqu, w := .w64, form := .MR },
    { mn := .movdqa, w := .w64, form := .RM },
    { mn := .pxor, w := .w64, form := .RM },
    { mn := .por, w := .w64, form := .RM },
    { mn := .pand, w := .w64, form := .RM },
    { mn := .paddb, w := .w64, form := .RM },
    { mn := .paddd, w := .w64, form := .RM },
    { mn := .paddq, w := .w64, form := .RM },
    { mn := .psubb, w := .w64, form := .RM },
    { mn := .psubd, w := .w64, form := .RM },
    { mn := .pslld, w := .w64, form := .MI8 },
    { mn := .psrld, w := .w64, form := .MI8 },
    { mn := .punpckldq, w := .w64, form := .RM },
    { mn := .punpckhdq, w := .w64, form := .RM },
    { mn := .pshufd, w := .w64, form := .RMI8 },
    { mn := .pcmpeqb, w := .w64, form := .RM },
    { mn := .pcmpeqd, w := .w64, form := .RM },
    { mn := .pmovmskb, w := .w32, form := .RM },
    { mn := .movd, w := .w32, form := .RM },
    { mn := .movd, w := .w32, form := .MR },
    { mn := .movq, w := .w64, form := .RM },
    { mn := .movq, w := .w64, form := .MR },
    { mn := .pshufb, w := .w64, form := .RM },
    { mn := .popcnt, w := .w32, form := .RM },
    { mn := .popcnt, w := .w64, form := .RM },
    { mn := .aesenc, w := .w64, form := .RM },
    { mn := .aesenclast, w := .w64, form := .RM },
    { mn := .aesdec, w := .w64, form := .RM },
    { mn := .aesdeclast, w := .w64, form := .RM },
    { mn := .aesimc, w := .w64, form := .RM },
    { mn := .aeskeygenassist, w := .w64, form := .RMI8 },
    { mn := .rorx, w := .w32, form := .RMI8 },
    { mn := .rorx, w := .w64, form := .RMI8 },
    { mn := .shlx, w := .w32, form := .RMV },
    { mn := .shlx, w := .w64, form := .RMV },
    { mn := .shrx, w := .w32, form := .RMV },
    { mn := .shrx, w := .w64, form := .RMV },
    { mn := .sarx, w := .w32, form := .RMV },
    { mn := .sarx, w := .w64, form := .RMV },
    { mn := .mulx, w := .w32, form := .VRM },
    { mn := .mulx, w := .w64, form := .VRM },
    { mn := .adcx, w := .w32, form := .RM },
    { mn := .adcx, w := .w64, form := .RM },
    { mn := .adox, w := .w32, form := .RM },
    { mn := .adox, w := .w64, form := .RM },
    { mn := .cdq, w := .w32, form := .ZO },
    { mn := .cqo, w := .w64, form := .ZO },
    { mn := .idiv, w := .w32, form := .M },
    { mn := .idiv, w := .w64, form := .M },
    { mn := .lzcnt, w := .w32, form := .RM },
    { mn := .lzcnt, w := .w64, form := .RM },
    { mn := .tzcnt, w := .w32, form := .RM },
    { mn := .tzcnt, w := .w64, form := .RM },
    { mn := .pclmulqdq, w := .w64, form := .RMI8 },
    { mn := .dec, w := .w32, form := .M },
    { mn := .dec, w := .w64, form := .M }]

/-- Baseline SSE2 rows selected by name. -/
def Op.movdquLoad : Op := { mn := .movdqu, w := .w64, form := .RM }
def Op.movdquStore : Op := { mn := .movdqu, w := .w64, form := .MR }
def Op.movdqaRR : Op := { mn := .movdqa, w := .w64, form := .RM }
def Op.pxorRR : Op := { mn := .pxor, w := .w64, form := .RM }
def Op.porRR : Op := { mn := .por, w := .w64, form := .RM }
def Op.pandRR : Op := { mn := .pand, w := .w64, form := .RM }
def Op.paddbRR : Op := { mn := .paddb, w := .w64, form := .RM }
def Op.padddRR : Op := { mn := .paddd, w := .w64, form := .RM }
def Op.paddqRR : Op := { mn := .paddq, w := .w64, form := .RM }
def Op.psubbRR : Op := { mn := .psubb, w := .w64, form := .RM }
def Op.psubdRR : Op := { mn := .psubd, w := .w64, form := .RM }
def Op.pslldMI8 : Op := { mn := .pslld, w := .w64, form := .MI8 }
def Op.psrldMI8 : Op := { mn := .psrld, w := .w64, form := .MI8 }
def Op.punpckldqRR : Op := { mn := .punpckldq, w := .w64, form := .RM }
def Op.punpckhdqRR : Op := { mn := .punpckhdq, w := .w64, form := .RM }
def Op.pshufdRRI8 : Op := { mn := .pshufd, w := .w64, form := .RMI8 }
def Op.pcmpeqbRR : Op := { mn := .pcmpeqb, w := .w64, form := .RM }
def Op.pcmpeqdRR : Op := { mn := .pcmpeqd, w := .w64, form := .RM }
def Op.pmovmskbRM : Op := { mn := .pmovmskb, w := .w32, form := .RM }
def Op.movdToXmm : Op := { mn := .movd, w := .w32, form := .RM }
def Op.movdFromXmm : Op := { mn := .movd, w := .w32, form := .MR }
def Op.movqToXmm : Op := { mn := .movq, w := .w64, form := .RM }
def Op.movqFromXmm : Op := { mn := .movq, w := .w64, form := .MR }

/-- SSSE3 / SSE4.2 / AES-NI / BMI2 rows selected by name. -/
def Op.pshufbRR : Op := { mn := .pshufb, w := .w64, form := .RM }
def Op.popcntRM (w : Width) : Op := { mn := .popcnt, w, form := .RM }
def Op.aesencRR : Op := { mn := .aesenc, w := .w64, form := .RM }
def Op.aesenclastRR : Op := { mn := .aesenclast, w := .w64, form := .RM }
def Op.aesdecRR : Op := { mn := .aesdec, w := .w64, form := .RM }
def Op.aesdeclastRR : Op := { mn := .aesdeclast, w := .w64, form := .RM }
def Op.aesimcRR : Op := { mn := .aesimc, w := .w64, form := .RM }
def Op.aeskeygenassistRRI8 : Op := { mn := .aeskeygenassist, w := .w64, form := .RMI8 }
def Op.rorxRMI8 (w : Width) : Op := { mn := .rorx, w, form := .RMI8 }
def Op.shlxRMV (w : Width) : Op := { mn := .shlx, w, form := .RMV }
def Op.shrxRMV (w : Width) : Op := { mn := .shrx, w, form := .RMV }
def Op.sarxRMV (w : Width) : Op := { mn := .sarx, w, form := .RMV }
def Op.mulxVRM (w : Width) : Op := { mn := .mulx, w, form := .VRM }
def Op.adcxRM (w : Width) : Op := { mn := .adcx, w, form := .RM }
def Op.adoxRM (w : Width) : Op := { mn := .adox, w, form := .RM }
def Op.cdqZO : Op := { mn := .cdq, w := .w32, form := .ZO }
def Op.cqoZO : Op := { mn := .cqo, w := .w64, form := .ZO }
def Op.idivM (w : Width) : Op := { mn := .idiv, w, form := .M }
def Op.lzcntRM (w : Width) : Op := { mn := .lzcnt, w, form := .RM }
def Op.tzcntRM (w : Width) : Op := { mn := .tzcnt, w, form := .RM }
def Op.pclmulqdqRRI8 : Op := { mn := .pclmulqdq, w := .w64, form := .RMI8 }
def Op.decM (w : Width) : Op := { mn := .dec, w, form := .M }

/-- Minimum hardware ISA tier required to execute a table row.
All portable x86-64/SSE2 rows return `.base`; extensions return their exact CPUID feature tier. -/
def Op.isaTier (o : Op) : IsaTier :=
  match o.mn with
  | .pshufb => .ssse3
  | .popcnt => .sse42
  | .aesenc | .aesenclast | .aesdec | .aesdeclast | .aesimc | .aeskeygenassist => .aesni
  | .pclmulqdq => .pclmulqdq
  | .lzcnt => .abm
  | .tzcnt => .bmi1
  | .rorx | .shlx | .shrx | .sarx | .mulx => .bmi2
  | .adcx | .adox => .adx
  | _ => .base

/-- Whether a row executes on every portable baseline x86-64/SSE2 processor. -/
def Op.isBase (o : Op) : Bool := o.isaTier == .base

/-- Control rows. -/
def Op.callRel32 : Op := { mn := .call, w := .w64, form := .D32 }
def Op.jmpRel32 : Op := { mn := .jmp, w := .w64, form := .D32 }
def Op.jccRel32 (condition : Condition) : Op := { mn := .jcc condition, w := .w64, form := .D32 }
def Op.jmpRel8 : Op := { mn := .jmp, w := .w8, form := .D32 }
def Op.jccRel8 (condition : Condition) : Op := { mn := .jcc condition, w := .w8, form := .D32 }
def Op.retZO : Op := { mn := .ret, w := .w64, form := .ZO }

/-- Canonical multi-byte NOP rows: 2-byte (`66 90`), 3–8-byte (`0F 1F /0`),
and 4–9-byte (`66 0F 1F /0`). Single-byte `0x90` is intentionally omitted so
the decoder rejects lone `0x90` bytes as unsupported. -/
def Op.nop2 : Op := { mn := .jmp, w := .w16, form := .D32, src := .w8 }
def Op.nopM32 : Op := { mn := .jmp, w := .w32, form := .D32 }
def Op.nopM16 : Op := { mn := .jmp, w := .w16, form := .D32 }

/-- Rows the backend selects by name. -/
def Op.mulM (width : Width) : Op := { mn := .mul, w := width, form := .M }
def Op.divM (width : Width) : Op := { mn := .div, w := width, form := .M }
def Op.setccM (condition : Condition) : Op := { mn := .setcc condition, w := .w8, form := .M }
def Op.cmovRM (condition : Condition) (width : Width) : Op := { mn := .cmovcc condition, w := width, form := .RM }

/-- A producer defines every flag its consumer reads: the
consumer of a fused pair, or the `jcc` of a branch, sees only flags the
producer has just computed, never older ones. -/
def FusedOk (producer consumer : Op) : Bool :=
  (desc consumer).flagsIn.all fun flag => (desc producer).flagsOut flag == .set

/-- A row that writes nothing but flags (`cmp`, `test`): no written slot,
implicit register or stack traffic. Only these produce a fused pair's
flags, so the consumer runs on the unchanged core. -/
def Op.flagsOnly (o : Op) : Bool :=
  (desc o).slots.all (fun slot => !slot.role.writes) &&
    (desc o).implicit.all (fun implicit => !implicit.role.writes) && (desc o).stack == .none

def slotsAccept : List Slot → List Arg → Bool
  | [], [] => true
  | slot :: slots, arg :: args => slot.kinds.any (·.accepts arg) && slotsAccept slots args
  | _, _ => false

/-- The operands have the row's slot kinds, with canonical immediates and
addresses. -/
def Op.argsOk (o : Op) (args : List Arg) : Bool := slotsAccept (desc o).slots args

/-- Whether a row's ModRM.reg / opcode-embedded register operand is an XMM register. -/
def Op.regIsXmm (o : Op) : Bool :=
  match o.form, (desc o).slots with
  | .MR, [_, reg] => reg.isXmm
  | .RM, [reg, _] | .OI, [reg, _] | .O, [reg] | .RMI, [reg, _, _] | .RMI8, [reg, _, _]
  | .RMV, [reg, _, _] | .VRM, [_, reg, _] => reg.isXmm
  | _, _ => false

/-- Whether a row's ModRM.rm register operand (when mod = 3) is an XMM register. -/
def Op.rmIsXmm (o : Op) : Bool :=
  match o.form, (desc o).slots with
  | .RM, [_, rm] | .RMI, [_, rm, _] | .RMI8, [_, rm, _] | .RMV, [_, rm, _] | .VRM, [_, _, rm] => rm.isXmm
  | .MR, [rm, _] | .MI, [rm, _] | .MI8, [rm, _] | .M, [rm] | .MC, [rm] | .D32, [rm] => rm.isXmm
  | _, _ => false

/-- Whether a VEX `.RMV`/`.VRM` row's `VEX.vvvv` register operand is an XMM register. -/
def Op.vvvvIsXmm (o : Op) : Bool :=
  match o.form, (desc o).slots with
  | .RMV, [_, _, vvvv] | .VRM, [vvvv, _, _] => vvvv.isXmm
  | _, _ => false

end IxCC.X86
