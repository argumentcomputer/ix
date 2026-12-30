-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! Lane sizes and precisions that the syntax implies. -/

@[expose] public section
namespace X86.Insn

abbrev Lane.size : Lane → Size
  | .b8 => .b8
  | .b16 => .b16
  | .b32 | .single => .b32
  | .b64 | .double => .b64

abbrev Lane.bits (lane : Lane) : Nat := lane.size.bits

abbrev Lane32Up.size : Lane32Up → Size
  | .b32 | .single => .b32
  | .b64 | .double => .b64

abbrev Precision.lane : Precision → Size
  | .half | .bfloat16 => .b16
  | .single => .b32
  | .double => .b64

abbrev IeeePrecision.precision : IeeePrecision → Precision
  | .half => .half
  | .single => .single
  | .double => .double

abbrev SsePrecision.ieee : SsePrecision → IeeePrecision
  | .single => .single
  | .double => .double

abbrev SsePrecision.precision (p : SsePrecision) : Precision := p.ieee.precision

def Conversion.source : Conversion → Size
  | .float src _ | .toInt _ src _ _ => src.precision.lane
  | .toSaturated src _ _ => src.precision.lane
  | .toByte _ src _ => src.lane
  | .fromInt _ src _ => src.size

def Conversion.target : Conversion → Size
  | .float _ dst | .fromInt _ _ dst => dst.precision.lane
  | .toInt _ _ _ dst => dst.size
  | .toSaturated _ _ dst => dst.size
  | .toByte _ src _ => src.lane

def Widths.narrow : Widths → Size
  | .bw | .bd | .bq => .b8
  | .wd | .wq => .b16
  | .dq => .b32

def Widths.wide : Widths → Size
  | .bw => .b16
  | .bd | .wd => .b32
  | .bq | .wq | .dq => .b64

/-- The width of the narrow operand when the wide one has `n` bits. -/
def Widths.narrowBits (widths : Widths) (n : Nat) : Nat := n / widths.wide.bits * widths.narrow.bits

abbrev PackSize.narrow : PackSize → Size
  | .wb => .b8
  | .dw => .b16

abbrev PackSize.wide : PackSize → Size
  | .wb => .b16
  | .dw => .b32

def ShuffleOp.lane : ShuffleOp → Size
  | .pshuflw | .pshufhw => .b16
  | .pshufd | .vpermilps => .b32
  | .vpermilpd | .vpermq | .vpermpd => .b64

def PairwiseOp.lane : PairwiseOp → Size
  | .phaddd | .phsubd => .b32
  | .phaddw | .phaddsw | .phsubw | .phsubsw => .b16

def PmaddOp.lane : PmaddOp → Size
  | .pmaddwd => .b32
  | .pmaddubsw => .b16

end X86.Insn
