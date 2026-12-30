-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Decode.Head

/-! Reading what follows the opcode. The ModRM byte and the address it starts are read when first
needed. A prefix field that no operand uses must be clear. -/

@[expose] public section
namespace X86.Decode
open Insn

inductive PrefixField | lock | x4 | vvvv | v4 | aaa | z | evexB | nd
  deriving DecidableEq

/-- The size of an EVEX memory operand, which scales a one-byte displacement. SDM 2A 2.7.5. -/
inductive TupleType
  /-- All, half or a quarter of the vector, or one broadcast lane. -/
  | full (laneBytes : Nat)
  | half (laneBytes : Nat)
  | quarter (laneBytes : Nat)
  /-- A part of the vector, with no broadcast. -/
  | fullMem | halfMem | quarterMem | eighthMem
  | bytes (n : Nat)
  /-- The whole vector, but 8 bytes at 128 bits. -/
  | movddup
  deriving DecidableEq

/-- The displacement is not scaled. -/
abbrev TupleType.unscaled : TupleType := .bytes 1

/-- The parts of an address. The index may number a general or a vector register. -/
structure ModrmAddress where
  ripRelative : Bool
  base : Option Gpr
  index : Option Nat
  scale : Scale
  disp : Bits 64

structure DecodeState where
  dialect : Dialect
  head : Head
  tuple : TupleType
  address : Option ModrmAddress
  unused : List PrefixField

def DecodeM (α : Type) : Type := DecodeState → Parser (α × DecodeState)

instance : Monad DecodeM where
  pure a := fun d => .ret (a, d)
  bind m f := fun d => (m d).bind fun x => f x.1 x.2

namespace DecodeM
variable {α : Type}

def state : DecodeM DecodeState := fun d => .ret (d, d)
def change (f : DecodeState → DecodeState) : DecodeM Unit := fun d => .ret ((), f d)
def parse (p : Parser α) : DecodeM α := fun d => p.bind fun a => .ret (a, d)
def invalid : DecodeM α := parse .invalid
def unmodelled : DecodeM α := parse .unmodelled
def mayReject (d : Choice) : DecodeM Unit := parse (.mayReject d (.ret ()))
def orLenient (d : Choice) (strict lenient : DecodeM α) : DecodeM α :=
  fun s => (strict s).orLenient d (lenient s)

def head : DecodeM Head := do return (← state).head
def dialect : DecodeM Dialect := do return (← state).dialect
def in64BitMode : DecodeM Bool := do return (← dialect).is64Bit
def amd : DecodeM Bool := do return (← dialect).cpu.hasQuirk .amdEncodings
def has (f : Feature) : DecodeM Bool := do return (← dialect).cpu.has f

def consume (f : PrefixField) : DecodeM Unit :=
  change fun d => { d with unused := d.unused.filter (· != f) }

def changeHead (f : Head → Head) : DecodeM Unit := change fun d => { d with head := f d.head }

def modrm : DecodeM Byte := do
  match (← head).modrm with
  | some m => pure m
  | none => do
    let m ← parse Parser.byte
    changeHead fun h => { h with modrm := some m }
    pure m

def isRegister : DecodeM Bool := do return modOf (← modrm) == 3

/-- EVEX's `b` bit on a register operand turns the length bits into a rounding mode. -/
def hasEmbeddedRounding : DecodeM Bool := do if (← head).evexB then isRegister else pure false

def require (ok : Bool) : DecodeM Unit := if ok then pure () else invalid

/-- A rule that processors that show `d` do not enforce. -/
def mayRejectUnless (d : Choice) (ok : Bool) : DecodeM Unit := if ok then pure () else mayReject d

def reservedIf (d : Choice) (b : Bool) : DecodeM Unit :=
  if b then parse (.reserved d (.ret ())) else pure ()

/-- Some AMD processors ignore the field, although it is set. -/
def amdMayIgnore (d : Choice) (f : PrefixField) : DecodeM Unit := do
  require (← amd)
  mayReject d
  consume f

def orInvalid : Option α → DecodeM α
  | some a => pure a
  | none => invalid

/-- `a`, `b`, `c` or `d`, chosen by the two bits of `x` that start at bit `lo`. -/
abbrev byTwoBits (x : Byte) (lo : Nat) (a b c d : α) : α := [a, b, c].getD (x.field lo 2) d

/-! ## Sizes -/

def addressSize : DecodeM Size16Up := do
  match (← head).prefix67, (← dialect).mode.codeSize with
  | false, sz => pure sz
  | true, .b32 => pure .b16
  | true, _ => pure .b32

def operand64 : DecodeM Bool := do return (← in64BitMode) && (← head).w

def opSize : DecodeM Size16Up := do
  let narrow := ((← dialect).mode.codeSize == .b16) != (← head).prefix66
  pure (if ← operand64 then .b64 else if narrow then .b16 else .b32)

/-- The low opcode bit picks between a byte and `opSize`. EVEX has no size prefix for a byte. -/
def opSizeOrByte : DecodeM Size := do
  let h ← head
  if h.opcode.bit 0 then do pure (← opSize).size else do
    require (h.encoding == .legacy || !h.prefix66)
    pure .b8

def opSize32or64 : DecodeM Size32Up := do return if ← operand64 then .b64 else .b32

def tableOpSize : DecodeM Size16Up := do if ← in64BitMode then pure .b64 else opSize

def stackOpSize : DecodeM Size16Up := do
  let sz ← opSize
  pure (if (← in64BitMode) && sz == .b32 then .b64 else sz)

/-- Only AMD obeys the 66 prefix on near branches in 64-bit mode. APM 3 1.2.2. -/
def branchOpSize : DecodeM Size16Up := do
  if (← in64BitMode) && !(← amd) then pure .b64 else stackOpSize

def lengthCode : DecodeM Nat := do
  if ← hasEmbeddedRounding then pure 2 else do pure (← head).ll.toNat

def length : DecodeM Length := do return ([Length.v128, .v256].getD (← lengthCode) .v512)

def vexLength : DecodeM VexLength := do return if (← lengthCode) == 0 then .v128 else .v256

/-! ## Addresses -/

def broadcastBytes : TupleType → Option Nat
  | .full lane | .half lane | .quarter lane => some lane
  | _ => none

def operandBytes (vector : Nat) : TupleType → Nat
  | .full _ | .fullMem => vector
  | .half _ | .halfMem => vector / 2
  | .quarter _ | .quarterMem => vector / 4
  | .eighthMem => vector / 8
  | .bytes n => n
  | .movddup => if vector == 16 then 8 else vector

/-- What a one-byte displacement is multiplied by. -/
abbrev dispScale (h : Head) (t : TupleType) : Nat :=
  let whole := operandBytes (16 * 2 ^ h.ll.toNat) t
  if h.evexB then (broadcastBytes t).getD whole else whole

def displacement (noBase : Bool) (bits : Nat) : DecodeM (Bits 64) := do
  let d ← state
  let scale := dispScale d.head d.tuple
  let form := modOf (← modrm)
  if form == 1 then do pure ((← parse (Parser.signed 8)) * Bits.ofNat 64 scale)
  else parse (Parser.signed (if noBase || form == 2 then bits else 0))

def modrmAddress16 : DecodeM ModrmAddress := do
  let rm := rmOf (← modrm)
  let noBase := modOf (← modrm) == 0 && rm == 6
  let base := [Gpr.rbx, .rbx, .rbp, .rbp, .rsi, .rdi, .rbp, .rbx][rm]?
  let siOrDi := [6, 7, 6, 7][rm]?
  pure ⟨false, if noBase then none else base, siOrDi, .x1, ← displacement noBase 16⟩

def modrmAddress32 : DecodeM ModrmAddress := do
  let h ← head
  let hasSib := rmOf (← modrm) == 4
  let sib ← if hasSib then parse Parser.byte else modrm
  let noBase := modOf (← modrm) == 0 && sib.field 0 3 == 5
  pure { ripRelative := noBase && (← in64BitMode) && !hasSib
         base := if noBase then none else some (.ofNumber (sib.field 0 3 + h.b))
         index := if hasSib then some (sib.field 3 3 + h.x) else none
         scale := byTwoBits sib 6 .x1 .x2 .x4 .x8
         disp := ← displacement noBase 32 }

def modrmAddress : DecodeM ModrmAddress := do
  match (← state).address with
  | some m => pure m
  | none => do
    require (!(← isRegister))
    consume .x4
    let m ← if (← addressSize) == .b16 then modrmAddress16 else modrmAddress32
    change fun d => { d with address := some m }
    pure m

abbrev usualSeg (base : Option Gpr) : Seg :=
  if base == some .rsp || base == some .rbp then .ss else .ds

def segFor (base : Option Gpr) : DecodeM Seg := do return (← head).seg.getD (usualSeg base)

def dataSeg : DecodeM Seg := segFor none

/-- The number of the stack pointer means no index. -/
def mem : DecodeM Address := do
  let m ← modrmAddress
  let high := (← head).x4
  let index := m.index.bind fun n =>
    if Gpr.ofNumber (n + high) == .rsp then none else some (Index.mk (.ofNumber (n + high)) m.scale)
  pure ⟨← segFor m.base, if m.ripRelative then .rip else .regs m.base index, m.disp, ← addressSize⟩

def vsib : DecodeM Vsib := do
  require ((← addressSize) != .b16 && rmOf (← modrm) == 4)
  let m ← modrmAddress
  consume .v4
  let index := Bits.ofNat 5 (m.index.getD 0 + (← head).v4)
  pure ⟨← segFor m.base, m.base, index, m.scale, m.disp, ← addressSize⟩

/-- An address given as a bare constant. -/
def moffs : DecodeM Address := do
  let sz ← addressSize
  pure ⟨← dataSeg, .regs none none, ← parse (Parser.signed sz.bits), sz⟩

def regOrMem (register : DecodeM α) (memory : Address → α) : DecodeM α := do
  if ← isRegister then register else do pure (memory (← mem))

def skipOperand : DecodeM Unit := regOrMem (pure ()) fun _ => ()

end DecodeM
end X86.Decode
