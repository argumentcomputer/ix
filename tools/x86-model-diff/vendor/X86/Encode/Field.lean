-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Form
public import X86.Syntax.VecShape

/-! Writers for the operand types. Each undoes the reader of the same name in `Decode`. -/

@[expose] public section
namespace X86.Encode
open Insn Decode
variable {α β : Type} {sz : Size}

def needing (n : Need) : Operands := { blank with needs := [n] }
def impossible : Operands := needing .impossible
def require (ok : Bool) : Operands := if ok then blank else impossible

/-! ## Sizes -/

def opSize16or32 (s : Size16To32) : Operands := { blank with size := some s }

def opSize : Size16Up → Operands
  | .b16 => opSize16or32 .b16
  | .b32 => opSize16or32 .b32
  | .b64 => { needing (.holds .only64) with w := true }

def opSizeOrByte : Size → Operands
  | .b8 => blank
  | .b16 => { opSize .b16 with low := 1 }
  | .b32 => { opSize .b32 with low := 1 }
  | .b64 => { opSize .b64 with low := 1 }

def opSize32or64 : Size32Up → Operands
  | .b32 => needing (.holds (.w .size32))
  | .b64 => opSize .b64

def tableOpSize : Size16Up → Operands
  | .b64 => needing (.holds .only64)
  | s => { opSize s with needs := [.holds .not64] }

def stackOpSize : Size16Up → Operands
  | .b16 => opSize .b16
  | .b32 => { opSize .b32 with needs := [.holds .not64] }
  | .b64 => needing (.holds .only64)

def branchOpSize : Size16Up → Operands
  | .b16 => { opSize .b16 with needs := [.either .not64 .amd] }
  | s => stackOpSize s

def length (l : Length) : Operands := { blank with length := some l }
def vexLength (l : VexLength) : Operands := length l.length

/-! ## Addresses -/

def addressSize : Size16Up → Operands
  | .b16 => { needing (.holds .not64) with addressSize := some .b16 }
  | .b32 => { blank with addressSize := some .b32 }
  | .b64 => { needing (.holds .only64) with addressSize := some .b64 }

def dataSeg (s : Seg) : Operands := { blank with seg := some s }

def mem (a : Address) : Operands :=
  { addressSize a.addressSize with seg := some a.seg, rm := some (.mem a.origin a.disp false) }

def vsib (a : Vsib) : Operands :=
  { join [require (a.addressSize != .b16), addressSize a.addressSize] with
    seg := some a.seg, rm := some (.vsib a.base a.index.toNat a.scale a.disp) }

def signed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
  match signedBytes bits v with
  | some bytes => { blank with imm := bytes }
  | none => impossible

def moffs (a : Address) : Operands :=
  match a.origin with
  | .regs none none =>
    join [addressSize a.addressSize, dataSeg a.seg, signed a.addressSize.bits a.disp]
  | _ => impossible

/-- Operands for instructions that ignore them. -/
def anyRegister : Operands := { blank with rm := some (.reg (.plain 0)) }
def memoryAt (origin : AddrOrigin) : Operands := { blank with rm := some (.mem origin 0#64 false) }
def anyMemory : Operands := memoryAt (.regs (some .rbx) none)

/-! ## Integer operands -/

def inReg (r : RegField) : Operands := { blank with reg := some r }
def inRm (r : RegField) : Operands := { blank with rm := some (.reg r) }
def inVvvv (r : RegField) : Operands := { blank with vvvv := some r }
def inOpcode (r : RegField) : Operands :=
  { blank with rm := some (.inOpcode r), low := r.number % 8 }

def gpr (r : Gpr) : RegField := .gpr r.number

def highNumber : HighByte → Nat
  | .ah => 4
  | .ch => 5
  | .dh => 6
  | .bh => 7

def register : Reg sz → RegField
  | .high r => .noRex (highNumber r)
  | .low r =>
    if sz != .b8 then gpr r
    else if r.number / 4 == 1 then .withRex r.number else .plain r.number

def reg (r : Reg sz) : Operands := inReg (register r)
def regGpr (r : Gpr) : Operands := inReg (gpr r)
def vvvvGpr (r : Gpr) : Operands := inVvvv (gpr r)
def rmGpr (r : Gpr) : Operands := inRm (gpr r)
def opcodeGpr (r : Gpr) : Operands := inOpcode (gpr r)
def rmReg (r : Reg sz) : Operands := inRm (register r)
def opcodeReg (r : Reg sz) : Operands := inOpcode (register r)

def rm : RegMem sz → Operands
  | .reg r => rmReg r
  | .mem a => mem a

def rmSource : RegMemImm sz → Operands
  | .reg r => rmReg r
  | .mem a => mem a
  | .imm _ => impossible

def regMem16 : RegMem16 → Operands
  | .reg s r => join [opSize s, rmGpr r]
  | .mem a => mem a

/-- `anyRsp` is RSP with EVEX.X set, which are the bits of vector register 20. -/
def vectorGpr : GprMem → Operands
  | .reg r => rmGpr r
  | .mem _ => impossible
  | .anyRsp => { inRm (.vec 20) with needs := [.holds .amd] }

def gprMem : GprMem → Operands
  | .mem a => mem a
  | r => vectorGpr r

def unsigned {n : Nat} (v : Bits n) : Operands := { blank with imm := v.toBytes }

/-- The low bits of `v`, if the others are clear. -/
def narrowed {n : Nat} (bits : Nat) (v : Bits n) : Operands :=
  join [unsigned (v.zext bits), require ((v.zext bits).zext n == v)]

def imm8 (v : Byte) : Operands := unsigned v

def signedFor (sz : Size) (v : Bits 64) : Operands := signed (min sz.bits 32) v
def imm (sz : Size) (v : Bits sz.bits) : Operands := signed (min sz.bits 32) v
def signedImm8 (sz : Size) (v : Bits sz.bits) : Operands := signed 8 v

def regSource : RegImm sz → Operands
  | .reg r => reg r
  | .imm _ => impossible

def immSource (write : Bits sz.bits → Operands) : RegImm sz → Operands
  | .reg _ => impossible
  | .imm v => write v

def fullImm : RegImm sz → Operands := immSource (imm sz)
def byteImm : RegImm sz → Operands := immSource (signedImm8 sz)

def lock (l : Lock) : Operands := { blank with lock := l == .locked }

def rmwDest : RmwDest sz → Operands
  | .reg r => rmReg r
  | .mem l a => join [lock l, mem a]

def rmOperands (right : RegImm sz → Operands) : TwoOperands sz → Operands
  | .reg left (.reg r) => join [rmReg left, right (.reg r)]
  | .reg left (.imm v) => join [rmReg left, right (.imm v)]
  | .reg _ (.mem _) => impossible
  | .mem left r => join [mem left, right r]

def condCode : Cond → Nat
  | .overflow => 0
  | .noOverflow => 1
  | .below => 2
  | .aboveOrEqual => 3
  | .equal => 4
  | .notEqual => 5
  | .belowOrEqual => 6
  | .above => 7
  | .negative => 8
  | .nonNegative => 9
  | .parityEven => 10
  | .parityOdd => 11
  | .less => 12
  | .greaterOrEqual => 13
  | .lessOrEqual => 14
  | .greater => 15

def cond (c : Cond) : Operands := { blank with low := condCode c }

/-! ## The two bits of APX -/

def nd : Operands := { needing (.holds (.has .apxNciNddNf)) with nd := true }
def nf : Operands := { needing (.holds (.has .apxNciNddNf)) with mask := some 4#3 }

def flagEffect : FlagEffect → Operands
  | .set => blank
  | .keep => nf

def ndd (same : α → Operands) : Ndd α (RegMem sz) → Operands
  | .inPlace x => same x
  | .into dst src => join [nd, vvvvGpr dst, rm src]

def gprDest : Ndd Gpr Gpr → Operands
  | .inPlace dst => regGpr dst
  | .into dst left => join [nd, vvvvGpr dst, regGpr left]

def unlocked : RmwOperands sz → TwoOperands sz
  | .reg dst src => .reg dst src
  | .mem _ dst src => .mem dst src

def inPlace : RmwOperands sz → Operands
  | .reg _ _ => blank
  | .mem l _ _ => lock l

def rmwOperands (right : RegImm sz → Operands) (x : RmwOperands sz) : Operands :=
  join [rmOperands right (unlocked x), inPlace x]

def sources : Ndd (RmwOperands sz) (TwoOperands sz) → TwoOperands sz
  | .inPlace x => unlocked x
  | .into _ x => x

/-- What the operands add to their `sources`. -/
def nddOperands : Ndd (RmwOperands sz) (TwoOperands sz) → Operands
  | .inPlace x => inPlace x
  | .into dst _ => join [nd, vvvvGpr dst]

/-! ## Vector operands -/

def vecReg (v : VReg) : Operands := inReg (.vec v.toNat)
def vvvvVec (v : VReg) : Operands := inVvvv (.vec v.toNat)
def vecRm (v : VReg) : Operands := inRm (.vec v.toNat)

def is4 (v : VReg) : Operands :=
  join [imm8 (byte (16 * v.toNat)), require (v.toNat <ᵇ 16),
    if v.toNat <ᵇ 8 then blank else needing (.holds .only64)]

def vecMem : VecMem → Operands
  | .reg v => vecRm v
  | .mem a => mem a

def mmxReg (m : MReg) : Operands := inReg (.plain m.number.toNat)
def mmxRm (m : MReg) : Operands := inRm (.plain m.number.toNat)

def mmxMem : MmxMem → Operands
  | .reg m => mmxRm m
  | .mem a => mem a

def maskReg (k : KReg) : Operands := inReg (.plain k.number.toNat)
def vvvvMask (k : KReg) : Operands := inVvvv (.plain k.number.toNat)
def maskRm (k : KReg) : Operands := inRm (.plain k.number.toNat)

def mergeMask (k : Option Writemask) : Operands := { blank with mask := k.map (·.reg.number) }

def masking : Masking → Operands
  | .none => blank
  | .merge k => mergeMask (some k)
  | .zero k => { mergeMask (some k) with zeroing := true }

def broadcast (a : Address) : Operands := { mem a with broadcast := true }

def vecSource : VecSource → Operands
  | .reg v => vecRm v
  | .mem a => mem a
  | .broadcast a => broadcast a

def noEr : Rounding → Operands
  | .mxcsr => blank
  | _ => impossible

def ignoredEr : Rounding → Operands := noEr

def er : Rounding → Operands
  | .static mode => { blank with rounding := some (.static mode) }
  | r => noEr r

def sae : Rounding → Operands
  | .sae => { blank with rounding := some .sae }
  | r => noEr r

def modeByte : Option RoundMode → Byte
  | some mode => mode.toBits.zext 8
  | none => 4#8

def floatSource (rounding : Rounding → Operands) : FloatSource → Operands
  | .reg r v => join [rounding r, vecRm v]
  | .mem a => mem a
  | .broadcast a => broadcast a

def floatScalar (rounding : Rounding → Operands) : FloatScalar → Operands
  | .reg r v => join [rounding r, vecRm v]
  | .mem a => mem a

def encoding (e : Encoding) : Operands := needing (.encoding e)

/-- For the shapes that have no EVEX form. -/
def invalid (_ : α) : Operands := impossible

def form (mask : α → Operands) : VecForm α → Operands
  | .legacy => join [encoding .legacy]
  | .vex l => join [encoding .vex, vexLength l]
  | .evex l k => join [encoding .evex, length l, mask k]

def unary (last : α → Operands) : Unary α → Operands
  | .legacy dst src => join [encoding .legacy, vecReg dst, vecMem src]
  | .vex l dst src => join [encoding .vex, vexLength l, vecReg dst, vecMem src]
  | .evex l k dst src => join [encoding .evex, length l, masking k, vecReg dst, last src]

def packed (last : α → Operands) : Packed α → Operands
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .vex l dst left right =>
    join [encoding .vex, vexLength l, vecReg dst, vvvvVec left, vecMem right]
  | .evex l k dst left right =>
    join [encoding .evex, length l, masking k, vecReg dst, vvvvVec left, last right]

def unmasked : Unmasked → Operands
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .vex l dst left right =>
    join [encoding .vex, vexLength l, vecReg dst, vvvvVec left, vecMem right]
  | .evex l dst left right =>
    join [encoding .evex, length l, vecReg dst, vvvvVec left, vecMem right]

def scalarSource (rounding : Rounding → Operands) : ScalarSource → Operands
  | .legacy src => join [encoding .legacy, vecMem src]
  | .vex src => join [encoding .vex, vecMem src]
  | .evex src => join [encoding .evex, floatScalar rounding src]

def scalar (last : α → Operands) : Scalar α → Operands
  | .legacy dst right => join [encoding .legacy, vecReg dst, vecMem right]
  | .vex dst left right => join [encoding .vex, vecReg dst, vvvvVec left, vecMem right]
  | .evex k dst left right =>
    join [encoding .evex, masking k, vecReg dst, vvvvVec left, last right]

def vecDest : VecDest → Operands
  | .reg f dst src => join [form masking f, vecRm dst, vecReg src]
  | .mem f dst src => join [form mergeMask f, mem dst, vecReg src]

def maskOperands (last : α → Operands) (x : MaskOperands α) : Operands :=
  join [length x.length, mergeMask x.mask, maskReg x.dst, vvvvVec x.left, last x.right]

def merged (mask : α → Operands) (dst : VReg → Operands) (src : β → Operands) :
    Merged α β → Operands
  | .legacy d s => join [encoding .legacy, dst d, src s]
  | .vex d left s => join [encoding .vex, dst d, vvvvVec left, src s]
  | .evex k d left s => join [encoding .evex, mask k, dst d, vvvvVec left, src s]

def nothing (_ : Unit) : Operands := blank

def mergeInto (src : β → Operands) : Merged Unit β → Operands := merged nothing vecReg src

def orMmx (operands : α → Operands) : OrMmx α → Operands
  | .mmx dst src => join [needing .mmx, mmxReg dst, mmxMem src]
  | .vec x => join [needing .notMmx, operands x]

end X86.Encode
