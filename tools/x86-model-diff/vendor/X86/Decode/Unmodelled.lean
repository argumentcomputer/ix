-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Decode.Head

/-! Opcodes that may belong to extensions the model omits. -/

@[expose] public section
namespace X86.Decode

def xeonPhiFeatures : List Feature := [.avx512pf, .avx512er, .avx512x4vnniw, .avx512x4fmaps]

/-- Retired extensions. -/
def retiredFeatures : List Feature := [.xop, .lwp, .fma4, .tbm, .amd3dNow] ++ xeonPhiFeatures

/-- Where retired extensions had opcodes: the XOP prefix, 3DNow!, VEX map 3 (FMA4 and XOP) and EVEX
map 2 (Xeon Phi). -/
def Head.amongOmitted (h : Head) (c : CpuModel) : Bool :=
  match h.encoding with
  | .legacy => [0x8F, 0x0F0E, 0x0F0F].contains h.opcodeKey
  | .vex => h.map == 3
  | .evex => h.map == 2 && xeonPhiFeatures.any c.has

/-- The span of AMD's FMA4 opcodes, with the string comparisons that lie inside it. -/
def Head.amongFma4 (h : Head) : Bool := 0x0F3A5C ≤ᵇ h.opcodeKey && h.opcodeKey ≤ᵇ 0x0F3A7F

/-- Whether the processor may give this opcode a meaning that the model omits. Those without
CLFLUSHOPT may ignore prefixes that later select other forms of `0F AE`. -/
def Head.mayBeOmitted (h : Head) (c : CpuModel) : Bool :=
  c.hasLaterAvx10 || (retiredFeatures.any c.has && h.amongOmitted c)
    || (c.hidesFma4 && h.encoding != .evex && h.amongFma4)
    || (!c.has .clflushopt && h.opcodeKey == 0x0FAE)

/-- Rejected bytes may be valid in an extension that the model omits. -/
def unlessOmitted {α : Type} (omits : Bool) : Parser α → Parser α
  | .invalid => if omits then .unmodelled else .invalid
  | .mayReject d rest => .mayReject d (unlessOmitted omits rest)
  | .reserved d rest => .reserved d (unlessOmitted omits rest)
  | .next k => .next fun b => unlessOmitted omits (k b)
  | p => p

end X86.Decode
