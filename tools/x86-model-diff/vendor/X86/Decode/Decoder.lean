-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Map.OneByte
public import X86.Decode.Map.X87Escape
public import X86.Decode.Map.Map0F
public import X86.Decode.Map.Map0F38
public import X86.Decode.Map.Map0F3A
public import X86.Decode.Map.Map4
public import X86.Decode.Map.Map5
public import X86.Decode.Map.Map6
public import X86.Decode.Map.Map7
public import X86.Decode.Unmodelled

/-! From bytes to an instruction: `48 01 C8` is `add rax, rcx`.
Bytes that fit no line are invalid, unless some processors run them or they may belong to an
extension that the model omits. -/

@[expose] public section
namespace X86
namespace Decode
open Insn DecodeM

def lines : List Line :=
  oneByteLines ++ x87EscapeLines ++ map0FLines ++ map0F38Lines ++ map0F3ALines ++
  map4Lines ++ map5Lines ++ map6Lines ++ map7Lines

/-- The lines that can fit each opcode byte. -/
def linesByByte : List (List Line) :=
  (List.range 256).map fun byte =>
    lines.filter fun l => l.first % 256 ≤ᵇ byte && byte <ᵇ l.first % 256 + l.count

def candidates (h : Head) (ls : List Line) : List (Variant × DecodeM Instr) :=
  let escape := h.opcodeKey / 256
  (ls.filter fun l => l.first / 256 == escape).flatMap fun l =>
    (l.variants.filter (·.encoding == h.encoding)).map fun v => (v, l.read)

def allHold : List When → DecodeM Bool
  | [] => pure true
  | c :: rest => do
    match ← c.holds with
    | true => allHold rest
    | false => pure false

/-- The choice under which zeroing is ignored. -/
def zeroingChoice : Instr → Choice
  | .opmask _ | .simdCompare _ | .simdShuffle (.vpshufbitqmb _)
  | .simdMove (.movHalfStore _ _ _ _ _) | .simdMove (.movntdq _ _ _) | .simdMove (.movntp _ _ _ _)
  | .simdMove (.pextr _ _ (.mem _) _ _) | .simdMove (.extractps _ (.mem _) _ _)
  | .simdMove (.movToInt _ _ (.mem _) _) => .storeEvexBitIgnored
  | _ => .zeroingIgnored

/-- Every prefix field that is set was used. Some AMD processors ignore zeroing if the instruction
takes no mask. AMD erratum 1339. -/
def allUsed (i : Instr) : DecodeM Unit := do
  let unused := (← state).unused
  if unused == [.z] then amdMayIgnore (zeroingChoice i) .z else require unused.isEmpty

def firstFit : List (Variant × DecodeM Instr) → DecodeM Instr
  | [] => invalid
  | (v, read) :: rest => do
    match ← allHold v.conditions with
    | false => firstFit rest
    | true => do
      change fun d => { d with tuple := v.tuple }
      let i ← read
      allUsed i
      pure i

def byLine : DecodeM Instr := do
  let h ← head
  firstFit (candidates h (linesByByte.getD h.opcode.toNat []))

/-! ## Bytes that fit no line, yet run on some processors -/

/-- Outside 64-bit mode the fifth bit of `vvvv` or of a vector index is invalid or ignored. -/
def checkHighRegister : DecodeM Unit := do
  if (← in64BitMode) || (← head).v4 == 0 then pure () else do
    amdMayIgnore .highVectorIgnored .v4
    changeHead fun h => { h with v4 := 0 }

/-- The line, but fitting only a register operand. -/
def onRegister (x : Variant × DecodeM Instr) : Variant × DecodeM Instr :=
  ({ x.1 with conditions := x.1.conditions ++ [.register] }, x.2)

/-- AMD may ignore the broadcast bit on a register. AMD erratum 1339. -/
def withoutBroadcast : DecodeM Instr := do
  consume .evexB
  changeHead fun h => { h with evexB := false }
  let h ← head
  let i ← firstFit ((candidates h (linesByByte.getD h.opcode.toNat [])).map onRegister)
  require (broadcastBytes (← state).tuple).isSome
  pure i

/-- AMD may ignore a 66, F2 or F3 prefix that selects no form of `0F 01`. -/
def withoutPrefix : DecodeM Instr := do
  require ((← head).opcodeKey == 0x0F01 && (← head).mandatory != .np)
  changeHead fun h => { h with prefix66 := false, rep := .none }
  byLine

/-- The choice under which `onSomeAmd` applies. -/
def amdChoice : DecodeM Choice := do
  let h ← head
  if h.evexB then
    let movesMask := h.pp == .pF3 && [0x0F3838, 0x0F3839].contains h.opcodeKey
    pure (if movesMask then .storeEvexBitIgnored else .broadcastIgnored)
  else if h.opcodeKey == 0x0F01 then do
    let own := [([0xCA, 0xCB, 0xD8, 0xD9, 0xDA, 0xDB, 0xDD, 0xDF], Choice.kernelPrefixIgnored),
      ([0xC8, 0xC9, 0xFA, 0xFB], .waitPrefixIgnored), ([0xD0, 0xD1], .xcrPrefixIgnored),
      ([0xEE, 0xEF], .pkruPrefixIgnored), ([0xFC], .clzeroPrefixIgnored),
      ([0xFD], .rdpruPrefixIgnored)]
    let m := (← modrm).toNat
    pure (((own.find? (·.1.contains m)).map (·.2)).getD .systemPrefixIgnored)
  else pure .systemPrefixIgnored

def onSomeAmd : DecodeM Instr := do
  require (← amd)
  if (← head).evexB then withoutBroadcast else withoutPrefix

/-- CLWB under VEX or EVEX, which stands in for 66 and REX. Its other fields are ignored. -/
def onSomeIntel : DecodeM Instr := do
  require ((← head).opcodeKey == 0x0FAE && (← head).pp == .p66)
  require (← allHold [.intel, .has .clwb, .digit 6])
  pure (.cache (.clwb (← mem)))

/-- VEX.L is set on a scalar floating-point instruction of map 0F, other than an estimate. -/
def Head.isLongScalar (h : Head) : Bool :=
  let scalar := if h.pp.rep == .none then [0x2E, 0x2F] else
    [0x10, 0x11, 0x2A, 0x2C, 0x2D, 0x51, 0x58, 0x59, 0x5A, 0x5C, 0x5D, 0x5E, 0x5F, 0xC2]
  h.encoding == .vex && h.map == 1 && h.ll != 0#2 && scalar.contains h.opcode.toNat

def decodeLenient : DecodeM Instr := do
  let checked := do
    checkHighRegister
    orLenient (← amdChoice) byLine onSomeAmd
  let i ← orLenient .clwbUnderVex checked onSomeIntel
  reservedIf .scalarVexLength (← head).isLongScalar
  pure i

def Head.setFields (h : Head) : List PrefixField :=
  List.filterMap (fun (x : PrefixField × Bool) => if x.2 then some x.1 else none)
    [(.lock, h.lock), (.x4, h.x4 != 0 && !h.rex2), (.vvvv, h.vvvv != 0),
     (.v4, h.v4 != 0), (.aaa, h.aaa != 0#3), (.z, h.z), (.evexB, h.evexB),
     (.nd, h.nd)]

/-- UD1 and UD0 act as UD2 with an operand. -/
def Head.isUdWithOperand (h : Head) : Bool :=
  h.encoding == .legacy && [0x0FB9, 0x0FFF].contains h.opcodeKey

def afterHead (d : Dialect) (h : Head) : Parser Instr :=
  if h.isUdWithOperand then
    .reserved .udSkipsOperand
      ((skipOperand ⟨d, h, .unscaled, none, []⟩).bind fun _ => .ret (.move .ud2))
  else
    (unlessOmitted (h.mayBeOmitted d.cpu) (decodeLenient ⟨d, h, .unscaled, none, h.setFields⟩)).bind
      fun x => .ret x.1

end Decode
open Decode

def decode (d : Dialect) : Parser Instr :=
  let start := unlessOmitted d.cpu.hasLaterAvx10 (Head.parse d maxLength .empty)
  (start.bind (afterHead d)).upTo maxLength

end X86
