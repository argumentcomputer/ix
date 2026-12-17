import IxCC.X86.Table.Index

/-! Independent decoding of emitted x86-64 instructions. The parser reads
the actual legacy prefix, REX, opcode map, opcode, ModRM, SIB, displacement
and immediate fields, finds the row in the table's decoder index, and checks
the operands against the row's slot kinds. It imports neither the encoder
nor the typed evaluator. Unsupported, non-canonical-prefix or truncated
forms reject. -/

namespace IxCC.X86.Decode

/-- A decoded instruction: one table row and its operands. -/
inductive Operation where
  | op (o : Op) (args : List Arg)
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- A byte parser. Every choice it makes depends only on bytes it has
already consumed, so a decoded prefix is independent of what follows. -/
abbrev Parser := StateT (List UInt8) Option

def byte : Parser UInt8 := fun
  | head :: tail => some (head, tail)
  | [] => none

def fail : Parser α := fun _ => none

/-- A little-endian unsigned field of `count` bytes. -/
def readLE : Nat → Parser Nat
  | 0 => pure 0
  | count + 1 => do
      let head ← byte
      let value ← readLE count
      pure (head.toNat + 256 * value)

def register (extended : Bool) : Nat → Option GPR
  | 0 => some (if extended then .r8 else .rax)
  | 1 => some (if extended then .r9 else .rcx)
  | 2 => some (if extended then .r10 else .rdx)
  | 3 => some (if extended then .r11 else .rbx)
  | 4 => some (if extended then .r12 else .rsp)
  | 5 => some (if extended then .r13 else .rbp)
  | 6 => some (if extended then .r14 else .rsi)
  | 7 => some (if extended then .r15 else .rdi)
  | _ => none

def xmmRegister (extended : Bool) : Nat → Option XMM
  | 0 => some (if extended then .xmm8 else .xmm0)
  | 1 => some (if extended then .xmm9 else .xmm1)
  | 2 => some (if extended then .xmm10 else .xmm2)
  | 3 => some (if extended then .xmm11 else .xmm3)
  | 4 => some (if extended then .xmm12 else .xmm4)
  | 5 => some (if extended then .xmm13 else .xmm5)
  | 6 => some (if extended then .xmm14 else .xmm6)
  | 7 => some (if extended then .xmm15 else .xmm7)
  | _ => none

def regOp (isXmm : Bool) (extended : Bool) (low : Nat) : Option RegOp :=
  if isXmm then (xmmRegister extended low).map RegOp.xmm
  else (register extended low).map RegOp.gpr

def asIndex : GPR → Option IndexReg
  | .rax => some .rax | .rcx => some .rcx | .rdx => some .rdx
  | .rbx => some .rbx | .rsp => none | .rbp => some .rbp
  | .rsi => some .rsi | .rdi => some .rdi
  | .r8 => some .r8 | .r9 => some .r9 | .r10 => some .r10 | .r11 => some .r11
  | .r12 => some .r12 | .r13 => some .r13 | .r14 => some .r14 | .r15 => some .r15

def index (extended : Bool) (low : Nat) : Option (Option IndexReg) :=
  if low == 4 && !extended then some none else do
    let register ← register extended low
    let index ← asIndex register
    return some index

def scale : Nat → Option Scale
  | 0 => some .one | 1 => some .two | 2 => some .four | 3 => some .eight
  | _ => none

def lift : Option α → Parser α
  | some value => pure value
  | none => fail

structure Rex where
  w : Bool
  r : Bool
  x : Bool
  b : Bool
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def rex? (byte : UInt8) : Option Rex :=
  if 0x40 ≤ byte.toNat && byte.toNat < 0x50 then
    some ⟨byte.toNat / 8 % 2 == 1, byte.toNat / 4 % 2 == 1, byte.toNat / 2 % 2 == 1,
      byte.toNat % 2 == 1⟩
  else none

/-- REX bits of an optional prefix; absent means all clear. -/
def Rex.bits (rex : Option Rex) : Rex := rex.getD ⟨false, false, false, false⟩

def modMode (byte : UInt8) : Nat := byte.toNat / 64
def modReg (byte : UInt8) : Nat := byte.toNat / 8 % 8
def modRM (byte : UInt8) : Nat := byte.toNat % 8

/-- Displacement of ModRM mode 0 (none), 1 (disp8) or 2 (disp32), as the
32-bit two's-complement pattern of `MemAddr`. -/
def displacement (mode : Nat) : Parser Imm32 :=
  if mode == 0 then pure 0
  else if mode == 1 then do
    let value ← readLE 1
    pure (signExtend8 (UInt8.ofNat value)).toUInt32
  else if mode == 2 then do
    let value ← readLE 4
    pure (UInt32.ofNat value)
  else fail

/-- A memory operand after its ModRM byte. RIP-relative addressing (mode 0,
rm 5 without SIB), the mode-0 R13 base hole and non-zero SIB scale bits
without an index are rejected. -/
def memory (rex : Rex) (modrm : UInt8) : Parser MemAddr := do
  let mode := modMode modrm
  if mode == 3 then fail
  else if modRM modrm == 4 then
    let sib ← byte
    let index ← lift (index rex.x (modReg sib))
    let scale ← lift (scale (modMode sib))
    if index.isNone && scale != .one then fail
    else if mode == 0 && modRM sib == 5 then
      if rex.b then fail
      else do
        let value ← readLE 4
        pure { base := none, index, scale, displacement := UInt32.ofNat value }
    else do
      let base ← lift (register rex.b (modRM sib))
      let displacement ← displacement mode
      pure { base := some base, index, scale, displacement }
  else if rex.x then fail
  else if mode == 0 && modRM modrm == 5 then fail
  else do
    let base ← lift (register rex.b (modRM modrm))
    let displacement ← displacement mode
    pure { base := some base, displacement }

/-- Every memory operand accepted by `memory` has canonical SIB scaling. -/
theorem memory_canonical {rex : Rex} {modrm : UInt8} {input rest : List UInt8} {addr : MemAddr}
    (parsed : memory rex modrm input = some (addr, rest)) : addr.canonical = true := by
  unfold memory at parsed
  split at parsed
  · cases parsed
  · split at parsed
    · rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨sib, s1⟩, _, parsed⟩
      rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨idx, s2⟩, _, parsed⟩
      rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨sc, s3⟩, _, parsed⟩
      dsimp only at parsed
      split at parsed
      · cases parsed
      · rename_i hcanon
        have hcan : (idx.isSome || sc == .one) = true := by
          cases idx <;> cases sc <;> simp_all
        split at parsed
        · split at parsed
          · cases parsed
          · rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨val, s4⟩, _, parsed⟩
            cases parsed
            exact hcan
        · rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨b, s4⟩, _, parsed⟩
          rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨d, s5⟩, _, parsed⟩
          cases parsed
          exact hcan
    · split at parsed
      · cases parsed
      · split at parsed
        · cases parsed
        · rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨b, s1⟩, _, parsed⟩
          rcases Option.bind_eq_some_iff.mp parsed with ⟨⟨d, s2⟩, _, parsed⟩
          cases parsed
          rfl

/-- Any `MemAddr` decoded by `memory` with `index = none` has `scale = .one`. -/
theorem memory_noIndex_scale_one {rex : Rex} {modrm : UInt8} {input rest : List UInt8} {addr : MemAddr}
    (parsed : memory rex modrm input = some (addr, rest)) (noIndex : addr.index = none) :
    addr.scale = .one := by
  have h := memory_canonical parsed
  simp [MemAddr.canonical, noIndex] at h
  exact h

/-- An immediate field, sign-extended to its canonical 64-bit value. -/
def immediate : ImmKind → Parser (Option Word)
  | .none => pure none
  | kind => do
      let value ← readLE kind.bytes
      pure (some (kind.norm (UInt64.ofNat value)))

/-- Operands in slot order from the fields the class places them in. -/
def assemble (form : OpEn) (reg : Option RegOp) (rm : Option Arg) (imm : Option Word) : Option (List Arg) :=
  match form, reg, rm, imm with
  | .MR, some reg, some rm, none => some [rm, reg.toArg]
  | .RM, some reg, some rm, none => some [reg.toArg, rm]
  | .MI, none, some rm, some imm | .MI8, none, some rm, some imm => some [rm, .imm imm]
  | .M, none, some rm, none | .MC, none, some rm, none => some [rm]
  | .OI, some reg, none, some imm => some [reg.toArg, .imm imm]
  | .O, some reg, none, none => some [reg.toArg]
  | .RMI, some reg, some rm, some imm | .RMI8, some reg, some rm, some imm =>
      some [reg.toArg, rm, .imm imm]
  | .D32, none, none, some imm => some [.imm imm]
  | .D32, none, some rm, none => some [rm]
  | .D32, none, none, none => some []
  | .ZO, none, none, none => some []
  | _, _, _, _ => none

def byteRegistersOk (enc : EncDesc) (rexPresent : Bool) (reg : Option RegOp) (rm : Option Arg) : Bool :=
  rexPresent ||
    (!(enc.byteReg && reg.any RegOp.highByteCode) &&
      !(enc.byteRM && match rm with | some (.reg register) => register.highByteCode | _ => false))

/-- The ModRM.rm operand: a register (mode 3, GPR or XMM per `rmXmm`) or a memory address. -/
def rmOperand (rmXmm : Bool) (rex : Rex) (modrm : UInt8) : Parser Arg :=
  if modMode modrm == 3 then
    if rex.x then fail
    else do
      let register ← lift (regOp rmXmm rex.b (modRM modrm))
      pure register.toArg
  else do
    let address ← memory rex modrm
    pure (.mem address)

/-- Register and r/m fields of a row with a ModRM byte. The REX.R bit must
be clear when ModRM.reg is an opcode extension. -/
def modrmFields (regXmm rmXmm : Bool) (use : ModRMUse) (rex : Rex) (modrm : UInt8) :
    Parser (Option RegOp × Option Arg) := do
  let reg ← match use with
    | .reg => do
        let register ← lift (regOp regXmm rex.r (modReg modrm))
        pure (some register)
    | .none | .digit _ => if rex.r then fail else pure none
  let rm ← rmOperand rmXmm rex modrm
  pure (reg, some rm)

/-- Register field of a row without ModRM: the opcode's low bits when the
row embeds a register. Unused REX bits reject. -/
def opcodeFields (regXmm : Bool) (emb : Emb) (rex : Rex) (opcode : UInt8) :
    Parser (Option RegOp × Option Arg) :=
  if rex.r || rex.x then fail
  else match emb with
    | .regLow3 => do
        let register ← lift (regOp regXmm rex.b (opcode.toNat % 8))
        pure (some register, none)
    | .none => if rex.b then fail else pure (none, none)

/-- Parse a row's operands. `preread` is the ModRM byte when the digit
lookup already consumed it. -/
def operands (o : Op) (rexByte : Option Rex) (opcode : UInt8) (preread : Option UInt8) : Parser Operation := do
  let enc := (desc o).enc
  let rex := Rex.bits rexByte
  let fields ← match enc.modrm with
    | .none => opcodeFields o.regIsXmm enc.emb rex opcode
    | .reg | .digit _ => do
        let modrm ← match preread with
          | some modrm => pure modrm
          | none => byte
        modrmFields o.regIsXmm o.rmIsXmm enc.modrm rex modrm
  let imm ← immediate enc.imm
  let args ← lift (assemble o.form fields.1 fields.2 imm)
  if o.argsOk args && byteRegistersOk enc rexByte.isSome fields.1 fields.2 then pure (.op o args) else fail

/-- Find the row from the parsed prefix, map and opcode (and, for group
opcodes, the ModRM digit), then parse its operands. -/
def body (lp : LegacyPrefix) (rexByte : Option Rex) (map : OpMap) (opcode : UInt8) : Parser Operation :=
  match Table.lookup (Table.key lp (Rex.bits rexByte).w map opcode 8) with
  | some o => operands o rexByte opcode none
  | none => do
      let modrm ← byte
      let o ← lift (Table.lookup (Table.key lp (Rex.bits rexByte).w map opcode (modReg modrm)))
      operands o rexByte opcode (some modrm)

/-- The opcode map escape, given the first byte after the prefixes. -/
def opcodeStage (lp : LegacyPrefix) (rexByte : Option Rex) (first : UInt8) : Parser Operation :=
  if first == 0x0f then do
    let b1 ← byte
    if b1 == 0x38 then do
      let opcode ← byte
      body lp rexByte .x0F38 opcode
    else if b1 == 0x3a then do
      let opcode ← byte
      body lp rexByte .x0F3A opcode
    else
      body lp rexByte .x0F b1
  else body lp rexByte .legacy first

/-- An optional REX prefix, given the first byte after any legacy prefix. -/
def rexStage (lp : LegacyPrefix) (first : UInt8) : Parser Operation :=
  match rex? first with
  | some rex => do
      let next ← byte
      opcodeStage lp (some rex) next
  | none => opcodeStage lp none first

def vexMap? : Nat → Option OpMap
  | 1 => some .vex0F
  | 2 => some .vex0F38
  | 3 => some .vex0F3A
  | _ => none

def vexPP : Nat → LegacyPrefix
  | 1 => .p66
  | 2 => .pF3
  | 3 => .pF2
  | _ => .none

/-- Operands in slot order for VEX rows (including 3-operand `.RMV` via `VEX.vvvv`). -/
def assembleVex (form : OpEn) (reg : Option RegOp) (rm : Option Arg) (vvvv : Option RegOp)
    (imm : Option Word) : Option (List Arg) :=
  match form, reg, rm, vvvv, imm with
  | .RMV, some reg, some rm, some vvvv, none => some [reg.toArg, rm, vvvv.toArg]
  | .VRM, some reg, some rm, some vvvv, none => some [vvvv.toArg, reg.toArg, rm]
  | _, _, _, none, _ => assemble form reg rm imm
  | _, _, _, some _, _ => none

/-- Parse the `VEX.vvvv` operand for `.RMV` rows, or enforce `vvvvCode = 0`
(`~vvvv = 1111b`) for all other VEX rows. -/
def vexVvvv (o : Op) (vvvvCode : Nat) : Parser (Option RegOp) :=
  match o.form with
  | .RMV | .VRM => do
      let r ← lift (regOp o.vvvvIsXmm (decide (8 ≤ vvvvCode)) (vvvvCode % 8))
      pure (some r)
  | _ => if vvvvCode == 0 then pure none else fail

/-- Parse a VEX row's operands, enforcing `VEX.vvvv = 1111b` (`vvvvCode = 0`)
when the row does not use `.RMV`. -/
def vexOperands (o : Op) (rex : Rex) (vvvvCode : Nat) (opcode : UInt8) (preread : Option UInt8) :
    Parser Operation := do
  let enc := (desc o).enc
  let fields ← match enc.modrm with
    | .none => opcodeFields o.regIsXmm enc.emb rex opcode
    | .reg | .digit _ => do
        let modrm ← match preread with
          | some modrm => pure modrm
          | none => byte
        modrmFields o.regIsXmm o.rmIsXmm enc.modrm rex modrm
  let vvvv ← vexVvvv o vvvvCode
  let imm ← immediate enc.imm
  let args ← lift (assembleVex o.form fields.1 fields.2 vvvv imm)
  if o.argsOk args then pure (.op o args) else fail

/-- Find a VEX row from the parsed VEX fields and opcode, then parse its operands. -/
def vexBody (lp : LegacyPrefix) (rex : Rex) (vvvvCode : Nat) (map : OpMap) (opcode : UInt8) :
    Parser Operation :=
  match Table.lookup (Table.key lp rex.w map opcode 8) with
  | some o => vexOperands o rex vvvvCode opcode none
  | none => do
      let modrm ← byte
      let o ← lift (Table.lookup (Table.key lp rex.w map opcode (modReg modrm)))
      vexOperands o rex vvvvCode opcode (some modrm)

/-- Parse a 3-byte VEX (`0xC4`) prefix (`L = 0`), then its opcode and operands. -/
def vexStage : Parser Operation := do
  let b1 ← byte
  let b2 ← byte
  let map ← lift (vexMap? (b1.toNat % 32))
  let vexL := b2.toNat / 4 % 2 == 1
  if vexL then fail
  else do
    let rex : Rex := ⟨b2.toNat / 128 == 1, b1.toNat / 128 == 0,
      b1.toNat / 64 % 2 == 0, b1.toNat / 32 % 2 == 0⟩
    let vvvvCode := 15 - (b2.toNat / 8 % 16)
    let lp := vexPP (b2.toNat % 4)
    let opcode ← byte
    vexBody lp rex vvvvCode map opcode

/-- Decode one instruction: `[66|F2|F3] [REX] [0F [38|3A]] opcode ...` or `C4 b1 b2 opcode ...`. -/
def one : Parser Operation := do
  let first ← byte
  if first == 0x66 then do
    let next ← byte
    rexStage .p66 next
  else if first == 0xf2 then do
    let next ← byte
    rexStage .pF2 next
  else if first == 0xf3 then do
    let next ← byte
    rexStage .pF3 next
  else if first == 0xc4 then
    vexStage
  else rexStage .none first

/-- Decode an explicitly bounded instruction recipe, preserving its suffix. -/
def sequence : Nat → List UInt8 → Option (List Operation × List UInt8)
  | 0, input => some ([], input)
  | count + 1, input => do
      let (operation, rest) ← one input
      let (operations, rest) ← sequence count rest
      return (operation :: operations, rest)

structure Decoded where
  operation : Operation
  length : Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

def decodeAt (text : ByteArray) (offset : Nat) : Option Decoded := do
  if offset ≥ text.size then none else do
    let input := text.data.toList.drop offset
    let (operation, rest) ← one input
    let length := input.length - rest.length
    if 0 < length && length ≤ 15 then some ⟨operation, length⟩ else none

end IxCC.X86.Decode
