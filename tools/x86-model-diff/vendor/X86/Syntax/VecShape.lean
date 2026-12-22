-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Syntax.Simd

/-! The common form of vector operands. A vector is a row of lanes; an EVEX mask register selects
the active lanes. -/

@[expose] public section
namespace X86.Insn

abbrev Length.bits : Length → Nat
  | .v128 => 128
  | .v256 => 256
  | .v512 => 512

def VexLength.length : VexLength → Length
  | .v128 => .v128
  | .v256 => .v256

def Half.index : Half → Nat
  | .low => 0
  | .high => 1

def xmm0 : VReg := 0#5

def Writemask.reg : Writemask → KReg
  | .k1 => ⟨1#3⟩
  | .k2 => ⟨2#3⟩
  | .k3 => ⟨3#3⟩
  | .k4 => ⟨4#3⟩
  | .k5 => ⟨5#3⟩
  | .k6 => ⟨6#3⟩
  | .k7 => ⟨7#3⟩

/-- What every vector operation needs to know about its operands. -/
structure Shape where
  encoding : Encoding
  length : Length
  lane : Size
  masking : Masking

abbrev Shape.bits (s : Shape) : Nat := s.length.bits

def Shape.bytes (s : Shape) : Nat := s.bits / 8

def Shape.lanes (s : Shape) : List Nat := List.range (s.bits / s.lane.bits)

/-- A shape without a mask. -/
abbrev Shape.whole (encoding : Encoding) (length : Length) (lane : Size) : Shape :=
  ⟨encoding, length, lane, .none⟩

def VecForm.shape {Mask : Type} (masking : Mask → Masking) (lane : Size) : VecForm Mask → Shape
  | .legacy => .whole .legacy .v128 lane
  | .vex length => .whole .vex length.length lane
  | .evex length mask => ⟨.evex, length, lane, masking mask⟩

def merging (k : Option Writemask) : Masking := (k.map .merge).getD .none

def VecMem.source : VecMem → VecSource
  | .reg v => .reg v
  | .mem a => .mem a

def FloatSource.source : FloatSource → VecSource
  | .reg _ v => .reg v
  | .mem a => .mem a
  | .broadcast a => .broadcast a

def FloatScalar.source : FloatScalar → VecSource
  | .reg _ v => .reg v
  | .mem a => .mem a

def VecSource.names (v : VReg) : VecSource → Bool
  | .reg u => u == v
  | _ => false

/-- The common form of `Unary`, `Packed`, `Unmasked` and `Scalar`. -/
structure Operands where
  shape : Shape
  (dst left : VReg)
  right : VecSource

variable {Last Mask Source : Type}

def Unary.operands (source : Last → VecSource) (lane : Size) : Unary Last → Operands
  | .legacy dst src => ⟨.whole .legacy .v128 lane, dst, dst, src.source⟩
  | .vex length dst src => ⟨.whole .vex length.length lane, dst, dst, src.source⟩
  | .evex length masking dst src => ⟨⟨.evex, length, lane, masking⟩, dst, dst, source src⟩

def Packed.operands (source : Last → VecSource) (lane : Size) : Packed Last → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .vex length dst left right => ⟨.whole .vex length.length lane, dst, left, right.source⟩
  | .evex length masking dst left right => ⟨⟨.evex, length, lane, masking⟩, dst, left, source right⟩

def Unmasked.operands : Unmasked → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 .b64, dst, dst, right.source⟩
  | .vex length dst left right => ⟨.whole .vex length.length .b64, dst, left, right.source⟩
  | .evex length dst left right => ⟨.whole .evex length .b64, dst, left, right.source⟩

def Scalar.operands (source : Last → VecSource) (lane : Size) : Scalar Last → Operands
  | .legacy dst right => ⟨.whole .legacy .v128 lane, dst, dst, right.source⟩
  | .vex dst left right => ⟨.whole .vex .v128 lane, dst, left, right.source⟩
  | .evex masking dst left right => ⟨⟨.evex, .v128, lane, masking⟩, dst, left, source right⟩

def ScalarSource.shape (lane : Size) : ScalarSource → Shape
  | .legacy _ => .whole .legacy .v128 lane
  | .vex _ => .whole .vex .v128 lane
  | .evex _ => .whole .evex .v128 lane

def ScalarSource.source : ScalarSource → VecSource
  | .legacy src | .vex src => src.source
  | .evex src => src.source

def ScalarForm.shape (masking : Mask → Masking) (lane : Size) : ScalarForm Mask → Shape
  | .legacy => .whole .legacy .v128 lane
  | .vex => .whole .vex .v128 lane
  | .evex mask => ⟨.evex, .v128, lane, masking mask⟩

def Merged.form : Merged Mask Source → ScalarForm Mask
  | .legacy _ _ => .legacy
  | .vex _ _ _ => .vex
  | .evex mask _ _ _ => .evex mask

def Merged.dst : Merged Mask Source → VReg
  | .legacy dst _ | .vex dst _ _ | .evex _ dst _ _ => dst

/-- The register whose other lanes are kept: in the legacy form, the destination. -/
def Merged.left : Merged Mask Source → VReg
  | .legacy left _ | .vex _ left _ | .evex _ _ left _ => left

def Merged.src : Merged Mask Source → Source
  | .legacy _ src | .vex _ _ src | .evex _ _ _ src => src

def VecDest.shape (lane : Size) : VecDest → Shape
  | .reg form _ _ => form.shape id lane
  | .mem form _ _ => form.shape merging lane

def VecDest.src : VecDest → VReg
  | .reg _ _ src | .mem _ _ src => src

def MaskOperands.shape (lane : Size) (t : MaskOperands Last) : Shape :=
  ⟨.evex, t.length, lane, merging t.mask⟩

def Shifted.embed : Shifted → OrMmx (Unary VecSource)
  | .mmx dst => .mmx dst (.reg dst)
  | .legacy dst => .vec (.legacy dst (.reg dst))
  | .vex length dst src => .vec (.vex length dst (.reg src))
  | .evex length masking dst src => .vec (.evex length masking dst src)

def SignBlend.sources : SignBlend → Unmasked
  | .legacy dst right => .legacy dst right
  | .vex length dst left right _ => .vex length dst left right

def SignBlend.selector : SignBlend → VReg
  | .legacy _ _ => xmm0
  | .vex _ _ _ _ selector => selector

/-! ## Encodings -/

def VecForm.encoding : VecForm Mask → Encoding
  | .legacy => .legacy
  | .vex _ => .vex
  | .evex _ _ => .evex

def Unary.encoding : Unary Last → Encoding
  | .legacy _ _ => .legacy
  | .vex _ _ _ => .vex
  | .evex _ _ _ _ => .evex

def Packed.encoding : Packed Last → Encoding
  | .legacy _ _ => .legacy
  | .vex _ _ _ _ => .vex
  | .evex _ _ _ _ _ => .evex

def Unmasked.encoding : Unmasked → Encoding
  | .legacy _ _ => .legacy
  | .vex _ _ _ _ => .vex
  | .evex _ _ _ _ => .evex

def Scalar.encoding : Scalar Last → Encoding
  | .legacy _ _ => .legacy
  | .vex _ _ _ => .vex
  | .evex _ _ _ _ => .evex

def ScalarSource.encoding : ScalarSource → Encoding
  | .legacy _ => .legacy
  | .vex _ => .vex
  | .evex _ => .evex

def Merged.encoding : Merged Mask Last → Encoding
  | .legacy _ _ => .legacy
  | .vex _ _ _ => .vex
  | .evex _ _ _ _ => .evex

def VecDest.encoding : VecDest → Encoding
  | .reg form _ _ => form.encoding
  | .mem form _ _ => form.encoding

/-! Only the last source of an EVEX form sets rounding. -/

def FloatSource.rounding : FloatSource → Rounding
  | .reg rounding _ => rounding
  | _ => .mxcsr

def FloatScalar.rounding : FloatScalar → Rounding
  | .reg rounding _ => rounding
  | .mem _ => .mxcsr

def Unary.rounding (rounding : Last → Rounding) : Unary Last → Rounding
  | .evex _ _ _ src => rounding src
  | _ => .mxcsr

def Packed.rounding : Packed FloatSource → Rounding
  | .evex _ _ _ _ right => right.rounding
  | _ => .mxcsr

def Scalar.rounding : Scalar FloatScalar → Rounding
  | .evex _ _ _ right => right.rounding
  | _ => .mxcsr

def ScalarSource.rounding : ScalarSource → Rounding
  | .evex src => src.rounding
  | _ => .mxcsr

end X86.Insn
