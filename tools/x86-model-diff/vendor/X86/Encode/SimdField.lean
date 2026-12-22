-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Encode.Field
public import X86.Decode.SimdField
public import X86.Syntax.LaneSize

/-! Writers that only a few vector, mask and tile instructions use. -/

@[expose] public section
namespace X86.Encode
open Insn Decode

variable {α : Type}

def bfloat16Op (p : MandatoryPrefix) (code : Nat) (parts : List Operands) : List Form :=
  vector p code [evexWhen .avx10v2 .w0 (.full 2)] (needing .noRounding :: parts)

def scalarForm (mask : α → Operands) : ScalarForm α → Operands
  | .legacy => join [encoding .legacy]
  | .vex => join [encoding .vex]
  | .evex k => join [encoding .evex, mask k]

def imm6 (v : Bits 6) : Operands := imm8 (v.zext 8)

def neededMask (k : Writemask) : Operands := mergeMask (some k)

def shifted : Shifted → Operands
  | .mmx dst => join [needing .mmx, mmxRm dst]
  | .legacy dst => join [needing .notMmx, encoding .legacy, vecRm dst]
  | .vex l dst src => join [needing .notMmx, encoding .vex, vexLength l, vvvvVec dst, vecRm src]
  | .evex l k dst src =>
    join [needing .notMmx, encoding .evex, length l, masking k, vvvvVec dst, vecSource src]

def signedPredicate : IntPredicate → Operands
  | .equal => imm8 0#8
  | .less => imm8 1#8
  | .lessOrEqual => imm8 2#8
  | .never => imm8 3#8
  | .notEqual => imm8 4#8
  | .greaterOrEqual => imm8 5#8
  | .greater => imm8 6#8
  | .always => imm8 7#8
  | _ => impossible

def unsignedPredicate : IntPredicate → Operands
  | .equal => imm8 0#8
  | .below => imm8 1#8
  | .belowOrEqual => imm8 2#8
  | .never => imm8 3#8
  | .notEqual => imm8 4#8
  | .aboveOrEqual => imm8 5#8
  | .above => imm8 6#8
  | .always => imm8 7#8
  | _ => impossible

def maskPair (pair : Bits 2) : Operands := inReg (.plain (2 * pair.toNat))

def charBit : Size16Down → Nat
  | .b8 => 0
  | .b16 => 1

def aggregationBits : Aggregation → Nat
  | .equalAny => 0
  | .ranges .unsigned => 4
  | .ranges .signed => 6
  | .equalEach => 8
  | .equalOrdered => 12

def polarityBits : Polarity → Nat
  | .positive => 0
  | .negative => 0x10
  | .maskedNegative => 0x30

def outputBit : StrOutput → Nat
  | .firstIndex | .bitMask => 0
  | .lastIndex | .charMask => 0x40

/-- The immediate. The opcode, not this byte, says whether lengths are explicit and whether the
result is an index or a mask. -/
def strControl (c : StrCompare) : Operands :=
  imm8 (byte
    (charBit c.char + aggregationBits c.aggregation + polarityBits c.polarity + outputBit c.output))

def shiftedUnmasked : Shifted → Operands
  | .legacy dst => join [encoding .legacy, vecRm dst]
  | .vex l dst src => join [encoding .vex, vexLength l, vvvvVec dst, vecRm src]
  | .evex l .none dst src => join [encoding .evex, length l, vvvvVec dst, vecSource src]
  | _ => impossible

def signals : CompareKind → Bool
  | .quiet => false
  | .signaling => true

/-- Undoes `FloatPredicate.ofByte`. -/
def predicateCode (q : FloatPredicate) : Nat :=
  let less := q.less != q.greater
  let bit0 := q.equal == q.greater
  let bit1 := bit0 != less
  let flipped := q.unordered != ((bit0 && bit1) != q.greater)
  flag bit0 + 2 * flag bit1 + 4 * flag q.greater + 8 * flag flipped +
    16 * flag (less != signals q.kind)

def floatPredicate (q : FloatPredicate) : Operands :=
  join [if predicateCode q <ᵇ 8 then blank else needing (.notEncoding .legacy),
    imm8 (byte (predicateCode q))]

def suppresses : Inexact → Bool
  | .reported => false
  | .suppressed => true

def grid : Precision → RoundGrid → Operands
  | .bfloat16, g =>
    join [imm8 (byte (16 * g.places.toNat)),
      require (g.mode == some .nearest && suppresses g.inexact)]
  | _, g =>
    join [if g.places == 0#4 then blank else encoding .evex,
      imm8 (byte (16 * g.places.toNat + 8 * flag (suppresses g.inexact)) + modeByte g.mode)]

def intervalBits : Interval → Nat
  | .oneToTwo => 0
  | .halfToTwo => 1
  | .halfToOne => 2
  | .aroundOne => 3

def signBit : SignKept → Nat
  | .kept => 0
  | .cleared => 4

def negativesBit : Negatives → Nat
  | .allowed => 0
  | .invalid => 8

def getmantOp (interval : Interval) (sign : SignKept) (negatives : Negatives) : Operands :=
  imm8 (byte (intervalBits interval + signBit sign + negativesBit negatives))

def rangeBits : RangeOp → Nat
  | .min => 0
  | .max => 1
  | .minAbs => 2
  | .maxAbs => 3

def rangeSignBits : RangeSign → Nat
  | .left => 0
  | .selected => 4
  | .positive => 8
  | .negative => 12

def nanBit : NanRule → Nat
  | .nan => 0
  | .number => 16

def minmaxOp (o : RangeOp) (sign : RangeSign) (rule : NanRule) : Operands :=
  imm8 (byte (rangeBits o + rangeSignBits sign + nanBit rule))

def rangeOp (o : RangeOp) (sign : RangeSign) : Operands := minmaxOp o sign .nan

def bf16Sae : Rounding → Operands := noEr

def fromGprRounding : Size32Up → IeeePrecision → Rounding → Operands
  | .b32, .double => ignoredEr
  | _, _ => er

def sha1Stage : Sha1Stage → Operands
  | .first => imm8 0#8
  | .second => imm8 1#8
  | .third => imm8 2#8
  | .fourth => imm8 3#8

def tileReg (t : TReg) : Operands := inReg (.plain t.number.toNat)
def tileRm (t : TReg) : Operands := inRm (.plain t.number.toNat)
def vvvvTile (t : TReg) : Operands := inVvvv (.plain t.number.toNat)
def evexTileRm : TReg → Operands := tileRm

def tileAddress (a : TileAddress) : Operands :=
  { addressSize a.addressSize with
    seg := some a.seg, rm := some (.mem (.regs a.base a.stride) a.disp true) }

def rowInReg : RegImm .b32 → Operands
  | .reg (.low r) => join [vvvvGpr r, require (r.number <ᵇ 16)]
  | .imm _ => impossible

def rowInImm : RegImm .b32 → Operands := immSource (narrowed 8)

end X86.Encode
