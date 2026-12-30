-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Arith.FloatArith
public import X86.Arith.Packed
public import X86.Syntax.LaneSize

/-! Results of conversions between number formats. -/

@[expose] public section
namespace X86.Insn
variable {n : Nat}

def Conversion.reporting (encoded : Rounding) : Conversion → Rounding
  | .toByte _ src _ => src.rounding encoded
  | .float _ _ | .fromInt _ _ _ | .toInt _ _ _ _ | .toSaturated _ _ _ => encoded

/-- The wider of source and result fills the vector length. -/
def Conversion.count (k : Conversion) (bits : Nat) : Nat := bits / max k.source.bits k.target.bits

def Fraction.control (c : Mxcsr) : Fraction → Mxcsr
  | .rounded => c
  | .truncated => { c with mode := .towardZero }

/-- The source format decides how denormals are read, and the target how they are written. -/
def convertFloat (src dst : Precision) (c : Mxcsr) (x : Bits n) : FloatResult dst.format.width :=
  Ieee.convert src.format dst.format
    { src.control c with flushToZero := (dst.control c).flushToZero } (Bits.zext src.format.width x)

def floatToInt (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) : Sign → FloatResult m
  | .signed => Ieee.toSigned t c m (Bits.zext t.width x)
  | .unsigned => Ieee.toUnsigned t c m (Bits.zext t.width x)

/-- The result for a number out of range. -/
def Sign.limit (sign : Sign) (m : Nat) : FloatValue → Bits m
  | .finite false _ | .infinity false => sign.saturate m (Int.ofNat (2 ^ m))
  | .finite true _ | .infinity true => sign.saturate m (-Int.ofNat (2 ^ m))
  | .nan _ => 0#m

def floatToSaturated (t : FloatFormat) (c : Mxcsr) (m : Nat) (x : Bits n) (sign : Sign) :
    FloatResult m :=
  let r := floatToInt t c m x sign
  let limit := sign.limit m (Ieee.unpack t c (Bits.zext t.width x))
  ⟨if r.raised.contains .invalid then limit else r.value, r.raised⟩

/-- From a lane of `n` bits to one of `m` bits. An integer that overflows is also inexact.
SDM 2 VCVTSI2SH. -/
def Conversion.apply (c : Mxcsr) (m : Nat) (x : Bits n) : Conversion → FloatResult m
  | .float src dst => (convertFloat src.precision dst.precision c x).resize m
  | .fromInt sign _ dst =>
    let r := (Ieee.ofInt dst.precision.format c (sign.toInt x)).resize m
    if r.raised.contains .overflow then { r with raised := .inexact :: r.raised } else r
  | .toInt fraction src sign _ =>
    floatToInt src.precision.format (fraction.control (src.precision.control c)) m x sign
  | .toSaturated src sign _ =>
    floatToSaturated src.precision.format (Fraction.truncated.control c) m x sign
  | .toByte fraction src sign =>
    (floatToSaturated src.format (fraction.control (src.control c)) 8 x sign).resize m

def toBfloat16 (x : Bits 32) : Bits 16 :=
  (Ieee.convert Ieee.single Ieee.bfloat16 Mxcsr.flushing x).value

def toBfloat16Lanes (m : Nat) (x : Bits n) : Bits m :=
  Bits.ofLanes m 16 fun i => toBfloat16 (x.lane 32 i)

/-- Widening a bfloat16 only appends zeros, so even a signaling NaN is kept. -/
def Format16.toSingle (x : Bits 16) : Format16 → Bits 32
  | .half => (Ieee.convert Ieee.half Ieee.single Mxcsr.initial x).value
  | .bfloat16 => x ++ 0#16

def Format16.ofSingle (x : Bits 32) : Format16 → Bits 16
  | .half => (convertFloat .single .half Mxcsr.flushing x).value
  | .bfloat16 => toBfloat16 x

end X86.Insn
