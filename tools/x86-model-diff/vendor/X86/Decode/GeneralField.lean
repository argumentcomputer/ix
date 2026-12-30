-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Field
public import X86.Syntax.General

/-! Readers that only a few general-purpose instructions use. -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def halfOf : Size16Up → Size32Down
  | .b16 => .b8
  | .b32 => .b16
  | .b64 => .b32

/-- The register form, which only EVEX has, swaps into the `rm` register. -/
def movbeStore (sz : Size16Up) : DecodeM Move := do
  let src ← regGpr
  regOrMem (do return .movbeLoad sz (← rmGpr) (.reg (.low src))) (.movbeStore sz · src)

/-- In map 4 ND and NF select one of four moves. APX 3.1.3.2.2. -/
def promotedMove (c : Cond) (sz : Size16Up) : DecodeM Move := do
  let r ← regGpr
  match ← nd, ← nf with
  | false, false => do return .cfcmovcc c sz (.toReg r (← rm))
  | false, true => do
    let toReg := do return CfcmovOperands.toReg (← rmGpr) (.reg (.low r))
    pure (.cfcmovcc c sz (← regOrMem toReg (.toMem · r)))
  | true, false => do return .cmovcc c sz (.into (← vvvvGpr) r) (← rm)
  | true, true => do return .cfcmovcc c sz (.select (← vvvvGpr) r (← rm))

/-- Memory is always locked, so the prefix changes nothing. -/
def exchanged {sz : Size} : DecodeM (RegMem sz) := do
  if ← isRegister then rm else do
    consume .lock
    rm

/-- Two registers other than RSP. APX 3.1.3.1.1. -/
def registerPair : DecodeM (Gpr × Gpr) := do
  consume .nd
  let first ← vvvvGpr
  let second ← rmGpr
  require ((← head).nd && first != .rsp && second != .rsp)
  pure (first, second)

/-- `vvvv` holds the default flags value (dfv); its fifth bit and the mask hold the condition.
APX 3.1.3.2.1. -/
def dfv : DecodeM Guard := do
  consume .aaa
  let v := ~~~Bits.ofNat 5 (← vvvvNumber)
  let code := 8 * v.field 4 1 + (← head).aaa.toNat
  let premise := (List.lookup code [(10, .always), (11, .never)]).getD (.cond (condOf code))
  pure ⟨premise, v.bit 3, v.bit 2, v.bit 1, v.bit 0⟩

def multiplyBy (factor : (sz : Size) → DecodeM (Bits sz.bits)) (sz : Size16Up) :
    DecodeM Arithmetic := do
  if (← nd) && sz == .b16 then do pure (.imulzu (← regGpr) (← rm) (← factor .b16) (← flagEffect))
  else do pure (.imulImm sz (← regGpr) (← rm) (← factor sz.size) (← flagEffect))

def bitIndex {sz : Size} : DecodeM (RegImm sz) := immSource do return Bits.zext sz.bits (← imm8)

def setOrSetzu : DecodeM BitOps := do
  if (← nd) && (← isRegister) then do pure (.setzucc (← cond) (← rmGpr))
  else do pure (.setcc (← cond) (← rm))

/-- Prefix 3E exempts a branch unless another prefix selects the segment. SDM 1 18.3.1. -/
def tracking : DecodeM Tracking := do
  pure (if (← head).prefix3E && (← dataSeg) == .ds then .noTrack else .tracked)

def farConstant (sz : Size) : DecodeM (FarPointer sz) := do
  let offset ← unsigned sz.bits
  pure (.imm (← unsigned 16) offset)

def rep : DecodeM Rep := do return (← head).rep

/-- REPNE repeats like REP where nothing is compared. -/
def times : DecodeM Times := do return if (← rep) == .none then .once else .counted

def portSize : DecodeM Size32Down := do
  let sz ← opSizeOrByte
  pure (if sz == .b8 then .b8 else if sz == .b16 then .b16 else .b32)

def loadableSeg : DecodeM LoadableSeg := do
  orInvalid (List.lookup (regOf (← modrm)) [(0, .es), (2, .ss), (3, .ds), (4, .fs), (5, .gs)])

def segReg : DecodeM Seg := do orInvalid [Seg.es, .cs, .ss, .ds, .fs, .gs][regOf (← modrm)]?

end X86.Decode
