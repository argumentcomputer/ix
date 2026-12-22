-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Quirk
public import X86.Syntax.Operand
public import X86.Decode.Parser
public import X86.State.Mode

/-! Prefixes and the opcode byte. SDM 2A 2.1 to 2.3 and 2.7, APM 3 ch. 1, APX 3.1.2. -/

@[expose] public section
namespace X86.Decode
open Insn
open Parser (byte require)

/-- What the meaning of bytes depends on. -/
structure Dialect where
  cpu : CpuModel
  mode : Mode
  /-- CR4 and XCR0 enable APX. APX 3.1.4.2.1. -/
  apxEnabled : Bool
  /-- 64-bit code obeys every segment prefix. -/
  allSegments : Bool

def Dialect.is64Bit (d : Dialect) : Bool := d.mode.is64Bit

def Dialect.apx (d : Dialect) : Bool := d.apxEnabled && d.is64Bit && d.cpu.has .apx

/-- A prefix that selects among the instructions of an opcode. -/
inductive MandatoryPrefix | np | p66 | pF3 | pF2
  deriving DecidableEq

def MandatoryPrefix.ofBits (x : Bits 2) : MandatoryPrefix := [np, p66, pF3].getD x.toNat pF2

structure Head where
  (lock prefix66 prefix67 prefix3E : Bool)
  rep : Rep
  seg : Option Seg
  encoding : Encoding
  /-- REX, or a prefix of APX that stands in for it. -/
  rex : Bool
  (rex2 w : Bool)
  /-- Parts of register numbers, each already in its place. -/
  (r x b x4 vvvv v4 : Nat)
  /-- The prefix that VEX or EVEX stands in for. -/
  pp : MandatoryPrefix
  ll : Bits 2
  aaa : Bits 3
  z : Bool
  /-- Broadcast from memory, or rounding control on registers. -/
  evexB : Bool
  nd : Bool
  /-- Maps 1 to 3 are the escapes 0F, 0F 38 and 0F 3A. -/
  map : Nat
  opcode : Byte
  /-- The ModRM byte, once read. -/
  modrm : Option Byte

def Head.empty : Head :=
  { lock := false, prefix66 := false, prefix67 := false, prefix3E := false, rep := .none,
    seg := none, encoding := .legacy, rex := false, rex2 := false, w := false, r := 0, x := 0,
    b := 0, x4 := 0, vvvv := 0, v4 := 0, pp := .np, ll := 0#2, aaa := 0#3,
    z := false, evexB := false, nd := false, map := 0, opcode := 0#8, modrm := none }

/-! ## The three fields of a ModRM byte -/

abbrev modOf (m : Byte) : Nat := m.field 6 2
abbrev regOf (m : Byte) : Nat := m.field 3 3
abbrev rmOf (m : Byte) : Nat := m.field 0 3

/-! ## Prefixes -/

/-- The opcode with its escape bytes, or its map number: `0x0F38F9`, `0x05AE`. -/
def Head.opcodeKey (h : Head) : Nat :=
  256 * [0, 0x0F, 0x0F38, 0x0F3A].getD h.map h.map + h.opcode.toNat

def Head.mandatory (h : Head) : MandatoryPrefix :=
  match h.rep with
  | .rep => .pF3
  | .repne => .pF2
  | .none => if h.prefix66 then .p66 else h.pp

def Head.withRex (h : Head) (c : Byte) : Head :=
  { h with rex := c.bit 6, w := c.bit 3, r := 8 * c.field 2 1, x := 8 * c.field 1 1,
           b := 8 * c.field 0 1 }

/-- A REX prefix counts only directly before the opcode, so any other prefix clears it. -/
def Head.withPrefix (d : Dialect) (h : Head) (c : Byte) : Option Head :=
  let plain := h.withRex 0#8
  let legacySeg := fun (s : Seg) =>
    if d.is64Bit && !d.allSegments then plain else { plain with seg := some s }
  if d.is64Bit && c.field 4 4 == 4 then some (h.withRex c)
  else List.lookup c
    [(0xF0#8, { plain with lock := true }),
     (0xF2#8, { plain with rep := .repne }), (0xF3#8, { plain with rep := .rep }),
     (0x66#8, { plain with prefix66 := true }), (0x67#8, { plain with prefix67 := true }),
     (0x64#8, { plain with seg := some .fs }), (0x65#8, { plain with seg := some .gs }),
     (0x26#8, legacySeg .es), (0x2E#8, legacySeg .cs),
     (0x36#8, legacySeg .ss), (0x3E#8, { legacySeg .ds with prefix3E := true })]

/-- After REX2 the byte 0F and six rows of 16 opcodes are reserved, except for JMPABS. -/
def Head.allowsRex2 (h : Head) : Bool :=
  let reservedRows := [0x4, 0x7, 0xA, 0xE, 0x0F3, 0x0F8]
  h.opcodeKey == 0xA1 || (h.opcode != 0x0F#8 && !reservedRows.contains (h.opcodeKey / 16))

def Head.rex2From (h : Head) : Parser Head := do
  require (!h.rex)
  let p ← byte
  let low := h.withRex p
  let full := { low with
    rex := true, rex2 := true, map := p.field 7 1, r := low.r + 16 * p.field 6 1,
    x4 := 16 * p.field 5 1, b := low.b + 16 * p.field 4 1, opcode := ← byte }
  require full.allowsRex2
  pure full

def inverted (c : Byte) (lo len : Nat) : Nat := Bits.field (~~~c) lo len

def Head.vex2 (h : Head) (p : Byte) : Parser Head := do
  pure { h with encoding := .vex, map := 1, r := 8 * inverted p 7 1, vvvv := inverted p 3 4,
                ll := (p.slice 2 1).zext 2, pp := MandatoryPrefix.ofBits (p.slice 0 2),
                opcode := ← byte }

/-- The fields three-byte VEX and EVEX share. -/
def Head.withPayload (d : Dialect) (h : Head) (p q : Byte) : Head :=
  { h with r := 8 * inverted p 7 1, x := 8 * inverted p 6 1,
           b := if d.is64Bit then 8 * inverted p 5 1 else 0,
           w := q.bit 7, vvvv := inverted q 3 4, pp := MandatoryPrefix.ofBits (q.slice 0 2) }

/-- The maps that VEX, or EVEX without APX, may name. -/
def vectorMaps : List Nat := [1, 2, 3, 5, 6, 7]

def Head.vex3 (d : Dialect) (h : Head) (p : Byte) : Parser Head := do
  require (vectorMaps.contains (p.field 0 5))
  let q ← byte
  pure { h.withPayload d p q with
    encoding := .vex, map := p.field 0 5, ll := (q.slice 2 1).zext 2, opcode := ← byte }

def MandatoryPrefix.rep : MandatoryPrefix → Rep
  | .pF3 => .rep
  | .pF2 => .repne
  | .np | .p66 => .none

/-- Map 4 holds legacy instructions, for which EVEX stands in for REX and the other prefixes. -/
def Head.asLegacy (h : Head) : Head :=
  { h with rex := true, prefix66 := h.pp == .p66, rep := h.pp.rep, nd := h.evexB,
           evexB := false }

def Head.evex (d : Dialect) (h : Head) (p : Byte) : Parser Head := do
  require (d.apx || (d.cpu.has .avx512f && vectorMaps.contains (p.field 0 4)))
  let q ← byte
  let z ← byte
  let base := h.withPayload d p q
  require (d.apx || q.bit 2)
  let full := { base with
    encoding := .evex, map := p.field 0 3,
    r := if d.is64Bit then base.r + 16 * inverted p 4 1 else 0,
    x4 := 16 * inverted q 2 1, b := base.b + 16 * p.field 3 1,
    v4 := 16 * inverted z 3 1, z := z.bit 7, ll := z.slice 5 2,
    evexB := z.bit 4, aaa := z.slice 0 3, opcode := ← byte }
  pure (if full.map == 4 then full.asLegacy else full)

/-- Processors that hide FMA4 run some instructions of VEX map 3 despite an invalid prefix. -/
def rejectPrefix (cpu : CpuModel) (c p : Byte) : Parser Unit :=
  if cpu.hidesFma4 && c == 0xC4#8 && p.field 0 5 == 3 then .unmodelled else .invalid

def Head.vexOrEvex (d : Dialect) (h : Head) (c p : Byte) : Parser Head := do
  if h.rex || h.prefix66 || h.lock || h.rep != .none then rejectPrefix d.cpu c p else pure ()
  if c == 0xC5#8 then h.vex2 p else if c == 0xC4#8 then h.vex3 d p else h.evex d p

/-- C4, C5 and 62 start VEX or EVEX. Outside 64-bit mode they are LES, LDS and BOUND, unless the
next byte starts with 11. In a mode without VEX, only CLWB may then run. -/
def Head.vector (d : Dialect) (h : Head) (c : Byte) : Parser Head := do
  let p ← byte
  if d.is64Bit || (d.mode.hasVex && modOf p == 3) then h.vexOrEvex d c p
  else if modOf p == 3 then .mayReject .clwbUnderVex do
    let v ← h.vexOrEvex d c p
    require (v.opcodeKey == 0x0FAE && v.pp == .p66)
    pure v
  else pure { h with opcode := c, modrm := some p }

def Head.escape (h : Head) : Parser Head := do
  let c ← byte
  if c == 0x38#8 then do pure { h with map := 2, opcode := ← byte }
  else if c == 0x3A#8 then do pure { h with map := 3, opcode := ← byte }
  else pure { h with map := 1, opcode := c }

def Head.opcodeFrom (d : Dialect) (h : Head) (c : Byte) : Parser Head :=
  if c == 0xC4#8 || c == 0xC5#8 || c == 0x62#8 then h.vector d c
  else if c == 0xD5#8 && d.apx then h.rex2From
  else if c == 0x0F#8 then h.escape
  else pure { h with opcode := c }

/-- The most bytes an instruction may have. -/
def maxLength : Nat := 15

def Head.parse (d : Dialect) : (left : Nat) → Head → Parser Head
  | .zero, _ => .tooLong
  | .succ left, h => do
    let c ← byte
    match h.withPrefix d c with
    | some h' => parse d left h'
    | none => h.opcodeFrom d c

end X86.Decode
