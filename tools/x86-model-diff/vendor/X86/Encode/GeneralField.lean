-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field
public import X86.Decode.GeneralField

/-! Writers that only a few general-purpose instructions use. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

variable {sz : Size}

/-- The forms for operands wider than a byte. -/
def wide (forms : Size16Up → List Form) : Size → List Form
  | .b8 => []
  | .b16 => forms .b16
  | .b32 => forms .b32
  | .b64 => forms .b64

def exchanged : RegMem sz → Operands := rm

def registerPair (first second : Gpr) : Operands :=
  { join [vvvvGpr first, rmGpr second, require (first != .rsp && second != .rsp)] with nd := true }

/-- The codes of the two parity conditions stand for always and never. -/
def sourceCode : SourceCond → Option Nat
  | .always => some 10
  | .never => some 11
  | .cond .parityEven | .cond .parityOdd => none
  | .cond c => some (condCode c)

def dfv (g : Guard) : Operands :=
  match sourceCode g.cond with
  | some code =>
    let flags := 8 * flag g.of + 4 * flag g.sf + 2 * flag g.zf + flag g.cf
    { inVvvv (.plain (31 - (16 * (code / 8) + flags))) with mask := some (Bits.ofNat 3 code) }
  | none => impossible

def bitIndex : RegImm sz → Operands := immSource (narrowed 8)

def tracking : Tracking → Operands
  | .tracked => needing .tracked
  | .noTrack => { blank with noTrack := true }

def farConstant : FarPointer sz → Operands
  | .imm selector offset => join [unsigned offset, unsigned selector]
  | .mem _ => impossible

def rep (r : Rep) : Operands := { blank with rep := some r }

def times : Times → Operands
  | .once => rep .none
  | .counted => rep .rep

def portSize (s : Size32Down) : Operands := opSizeOrByte s.size

def segReg : Seg → Operands
  | .es => inReg (.plain 0)
  | .cs => inReg (.plain 1)
  | .ss => inReg (.plain 2)
  | .ds => inReg (.plain 3)
  | .fs => inReg (.plain 4)
  | .gs => inReg (.plain 5)

def loadableSeg : LoadableSeg → Operands
  | .es => segReg .es
  | .ss => segReg .ss
  | .ds => segReg .ds
  | .fs => segReg .fs
  | .gs => segReg .gs

end X86.Encode
