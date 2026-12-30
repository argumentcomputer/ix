-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Insn.Simd.MmxOperand
public import X86.Insn.Simd.SimdMove
public import X86.Syntax.Instr

/-! The registers that each instruction uses beyond the general ones. The operating system must
have enabled them. -/

@[expose] public section
namespace X86
namespace Insn
open Sem

inductive ExecUnit
  | general
  | x87
  | fwait
  | mmx
  | simd (encoding : Encoding)
  /-- Naming a register twice gives #UD, before or after the other faults. -/
  | simdDistinct (encoding : Encoding) (repeated : Bool)
  | sseAndMmx
  /-- MMX counts as used under `choice`. -/
  | sseAndMmxIf (choice : Choice)
  /-- MMX, and on some processors SSE. -/
  | maskmovq
  /-- VLDMXCSR and VSTMXCSR, which some processors run without AVX state. -/
  | vexMxcsr
  | amx
  | xsave
  /-- XGETBV and XSETBV ignore CR0.TS. -/
  | xcr

def requireXsave : Sem Unit := do udIf (!(← regs).cr4.osxsave)

/-- Fault if the registers are disabled. MMX then takes over the x87 registers. SDM 3A 2.5. -/
def ExecUnit.enter : ExecUnit → Sem Unit
  | .general => pure ()
  | .x87 => do
    let r ← regs
    nmIf (r.cr0.em || r.cr0.ts)
  | .fwait => do
    let r ← regs
    nmIf (r.cr0.mp && r.cr0.ts)
  | .mmx => beginMmx
  | .simd encoding | .simdDistinct encoding false => requireSimd encoding
  | .simdDistinct encoding true => do
    whenShown .repeatCheckedLast (requireSimd encoding)
    ud
  | .sseAndMmx => do
    requireSimd .legacy
    beginMmx
  | .sseAndMmxIf choice => do
    requireSimd .legacy
    whenShown choice beginMmx
  | .maskmovq => do
    whenShownIf .maskmovqNeedsSse (!(← regs).cr4.osfxsr) (requireSimd .legacy)
    beginMmx
  | .vexMxcsr => do
    let r ← regs
    -- Where VEX may need SSE, CR0.EM usually bars these forms.
    udIf (← usuallyIf .vexMxcsrIgnoresEm true (r.cr0.em && (← quirk .avxMayNeedSse)))
    if r.cr4.osxsave && !r.xcr0.avx && (← quirk .mxcsrIgnoresXcr0) then do
      udIf (← shows .vexMxcsrNeedsAvx)
      nmIf r.cr0.ts
    else requireSimd .vex
  | .amx => do
    let r ← regs
    udIf (!(r.cr4.osxsave && r.xcr0.tilecfg && r.xcr0.tiledata))
  | .xsave => do
    requireXsave
    nmIf (← regs).cr0.ts
  | .xcr => requireXsave

/-! ## The unit of each instruction -/

def OrMmx.unit {α : Type} (encoding : α → Encoding) : OrMmx α → ExecUnit
  | .mmx _ _ => .mmx
  | .vec v => .simd (encoding v)

def Operands.sharesDst (v : Operands) : Bool := v.left == v.dst || v.right.names v.dst

def MmxMove.unit : MmxMove → ExecUnit
  | .movq2dq _ _ | .movdq2q _ _ => .sseAndMmx
  | .maskmovq _ _ _ _ => .maskmovq
  | _ => .mmx

def SimdMove.unit : SimdMove → ExecUnit
  | .vgatherVex _ _ _ dst src mask =>
    .simdDistinct .vex (dst == src.index || mask == dst || mask == src.index)
  | .vgather _ _ _ dst src _ => .simdDistinct .evex (dst == src.index)
  | i => .simd i.shape.encoding

def SimdInt.unit : SimdInt → ExecUnit
  | .binary _ _ v => v.unit Packed.encoding
  | .unary _ _ v => v.unit Unary.encoding
  | .horizontal _ v => v.unit Packed.encoding
  | .shift _ _ v | .pmadd _ v => v.unit Packed.encoding
  | .shiftImm _ _ v _ => v.embed.unit Unary.encoding
  | .psadbw v => v.unit Unmasked.encoding
  | .floatLogic _ _ v => .simd v.encoding
  | .doubleShift _ _ v | .doubleShiftImm _ _ v _ | .vpdp _ _ _ _ v | .vpmadd52 _ v
  | .vpternlog _ v _ => .simd v.encoding
  | .slidingSum _ v _ => .simd v.encoding
  | .vbmac _ v => .simd v.encoding
  | .phminposuw encoding _ _ => .simd encoding

def SimdCompare.unit : SimdCompare → ExecUnit
  | .pcmpeq _ v | .pcmpgt _ v => v.unit Packed.encoding
  | .ptest form _ _ => .simd form.encoding
  | .vpconflict _ v => .simd v.encoding
  | .pcmpstr encoding _ _ _ => .simd encoding
  | .vtest _ _ _ _ => .simd .vex
  | .vpcmp _ _ _ | .vp2intersect _ _ _ _ _ => .simd .evex

def SimdShuffle.unit : SimdShuffle → ExecUnit
  | .pack _ _ v | .unpck _ _ v => v.unit Packed.encoding
  | .pshufb v | .palignr v _ => v.unit Packed.encoding
  | .shuffle _ v _ => v.unit Unary.encoding
  | .shiftBytes _ v _ => v.embed.unit Unary.encoding
  | .shufp _ v _ | .vshuf _ v _ | .vpermil _ v | .vperm _ _ v | .vpmultishiftqb v | .valign _ v _
  | .vblendm _ v => .simd v.encoding
  | .blend _ v _ => .simd v.encoding
  | .blendv _ v => .simd v.sources.encoding
  | .vbroadcast _ v => .simd v.encoding
  | .vbroadcastBlock _ _ form _ _ => .simd form.encoding
  | .vcompress _ v => .simd v.encoding
  | .vperm2 _ _ _ _ _ => .simd .vex
  | .vpshufbitqmb _ | .vpbroadcastGpr _ _ _ _ _
  | .vbroadcast32x2 _ _ _ _ _ | .vexpand _ _ _ _ _ => .simd .evex

def SimdFloat.unit : SimdFloat → ExecUnit
  | .scalar _ _ v | .sqrtScalar _ v | .fmaScalar _ _ _ v => .simd v.encoding
  | .packed _ _ v | .fmaPacked _ _ _ v | .fmaAlternating _ _ _ v => .simd v.encoding
  | .sqrtPacked _ v => .simd v.encoding
  -- The destination may not be a source. SDM 2 VFMULCPH.
  | .complexScalar _ v => .simdDistinct v.encoding (v.operands FloatScalar.source .b32).sharesDst
  | .complexPacked _ v => .simdDistinct v.encoding (v.operands FloatSource.source .b32).sharesDst
  | .addsub _ v | .horizontal _ _ v | .dpp _ v _ _ | .cmpPacked _ _ v => .simd v.encoding
  | .dotPairs _ v => .simd v.encoding
  | .cmpScalar _ _ v => .simd v.encoding
  | .comis _ _ _ right => .simd right.encoding
  | .cmpScalarToMask _ _ _ _ _ _ | .cmpPackedToMask _ _ _ | .vcomx _ _ _ _ => .simd .evex

def SimdMath.unit : SimdMath → ExecUnit
  | .unaryScalar _ _ v | .binaryScalar _ _ v => .simd v.encoding
  | .unaryPacked _ _ v => .simd v.encoding
  | .binaryPacked _ _ v => .simd v.encoding
  | .estimateScalar _ v => .simd v.encoding
  | .estimatePacked _ v => .simd v.encoding
  | .fineEstimateScalar _ _ v => .simd v.encoding
  | .fineEstimatePacked _ _ v => .simd v.encoding
  | .fpclassScalar _ _ _ _ _ | .fpclassPacked _ _ _ _ _ _ => .simd .evex

def SimdConvert.unit : SimdConvert → ExecUnit
  | .packed _ v => .simd v.encoding
  | .scalar _ _ v => .simd v.encoding
  | .fromGpr _ _ _ v => .simd v.encoding
  | .toGpr _ _ _ _ _ src => .simd src.encoding
  | .fromMmx _ _ (.reg _) | .toMmx _ _ _ _ => .sseAndMmx
  | .fromMmx .single _ (.mem _) => .sseAndMmxIf .cvtpi2psEntersMmx
  | .fromMmx .double _ (.mem _) => .sseAndMmxIf .cvtpi2pdEntersMmx
  | .vcvtph2ps v => .simd v.encoding
  | .vcvtps2ph v _ => .simd v.encoding
  | .vcvtneps2bf16 v | .halfToFp8 _ _ v => .simd v.encoding
  | .vcvtne2ps2bf16 v | .halfPairToFp8 _ _ v | .biasedToFp8 _ _ v => .simd v.encoding
  | .vcvt2ps2phx v => .simd v.encoding
  | .vcvthf82ph v => .simd v.encoding
  | .loadSingles _ _ _ _ _ => .simd .vex
  | .fromGprStatic _ _ _ _ _ _ _ | .toGprSaturated _ _ _ _ _ | .vcvtps2phSae _ _ _ _ => .simd .evex

def Crypto.unit : Crypto → ExecUnit
  | .aes _ v | .sm4 _ v | .pclmulqdq v _ _ => .simd v.encoding
  | .gf2p8mulb v => .simd v.encoding
  | .gf2p8affine _ v _ => .simd v.encoding
  | .aesimc encoding _ _ | .aeskeygenassist encoding _ _ _ => .simd encoding
  | .sha _ _ _ => .simd .legacy
  | .sha512msg _ _ _ | .sha512rnds2 _ _ _ | .sm3 _ _ _ _ => .simd .vex

def StateInstr.unit : StateInstr → ExecUnit
  | .ldmxcsr _ | .stmxcsr _ => .simd .legacy
  | .vldmxcsr _ | .vstmxcsr _ => .vexMxcsr
  | .vzeroupper | .vzeroall => .simd .vex
  | .emms => .mmx
  | .fxsave _ _ | .fxrstor _ _ => .x87
  | .xsave _ _ _ | .xrstor _ _ _ => .xsave
  | .xgetbv | .xsetbv => .xcr

end Insn
open Insn

def Instr.unit : Instr → ExecUnit
  | .x87 .fwait => .fwait
  | .x87 _ => .x87
  | .mmxMove i => i.unit
  | .simdMove i => i.unit
  | .simdInt i => i.unit
  | .simdCompare i => i.unit
  | .simdShuffle i => i.unit
  -- Mask registers are part of the AVX-512 state, whatever the encoding.
  | .opmask _ => .simd .evex
  | .simdFloat i => i.unit
  | .simdMath i => i.unit
  | .simdConvert i => i.unit
  | .crypto i => i.unit
  | .amx _ => .amx
  | .state i => i.unit
  | .move _ | .exchange _ | .stack _ | .arithmetic _ | .shift _ | .bitOps _ | .branch _ | .far _
  | .string _ | .port _ | .flag _ | .segment _ | .cache _ | .system _ | .privileged _ | .wait _
  | .tsx _ | .cet _ | .uintr _ | .vmx _ | .svm _ | .confidential _ => .general

end X86
