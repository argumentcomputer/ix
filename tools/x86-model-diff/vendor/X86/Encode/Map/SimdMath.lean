-- Copyright (c) 2016 Intel Corporation
-- Copyright (c) 2019 Intel Corporation
-- Copyright (c) 2020 Intel Corporation
-- Copyright (c) 2021 Intel Corporation
-- Copyright (c) 2022 Intel Corporation
-- Copyright (c) 2023 Intel Corporation
-- Copyright (c) 2024 Intel Corporation
--
--   Licensed under the Apache License, Version 2.0 (the "License");
--   you may not use this file except in compliance with the License.
--   You may obtain a copy of the License at
--
--       http://www.apache.org/licenses/LICENSE-2.0
--
--   Unless required by applicable law or agreed to in writing, software
--   distributed under the License is distributed on an "AS IS" BASIS,
--   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
--   See the License for the specific language governing permissions and
--   limitations under the License.
-- Modified by Anthropic, 2026-12-13
module

public import X86.Encode.SimdField

/-! Forms of rounding, scaling, decomposition, selection, classification and estimates.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Encode
open Insn Decode

def roundScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A0A [evexScalar16] x  -- VRNDSCALESH
  | .single => vector .p66 0x0F3A0A [sse [.sse41], vexAvx, evexScalar32] x  -- ROUNDSS VRNDSCALESS
  | .double => vector .p66 0x0F3A0B [sse [.sse41], vexAvx, evexScalar64] x  -- ROUNDSD VRNDSCALESD

def reduceScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A57 [evexScalar16] x  -- VREDUCESH
  | .single => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VREDUCESS
  | .double => vector .p66 0x0F3A57 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VREDUCESD

def getexpScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 0x0643 [evexScalar16] x  -- VGETEXPSH
  | .single => vector .p66 0x0F3843 [evexScalar32] x  -- VGETEXPSS
  | .double => vector .p66 0x0F3843 [evexScalar64] x  -- VGETEXPSD

def getmantScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A27 [evexScalar16] x  -- VGETMANTSH
  | .single => vector .p66 0x0F3A27 [evexScalar32] x  -- VGETMANTSS
  | .double => vector .p66 0x0F3A27 [evexScalar64] x  -- VGETMANTSD

def scalefScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .p66 0x062D [evexScalar16] x  -- VSCALEFSH
  | .single => vector .p66 0x0F382D [evexScalar32] x  -- VSCALEFSS
  | .double => vector .p66 0x0F382D [evexScalar64] x  -- VSCALEFSD

def rangeScalar (x : List Operands) : IeeePrecision → List Form
  | .single => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VRANGESS
  | .double => vector .p66 0x0F3A51 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VRANGESD
  | _ => []

def minmaxScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vectorIf [.avx10v2] .np 0x0F3A53 [evexScalar16] x  -- VMINMAXSH
  | .single =>  -- VMINMAXSS
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w0 (.bytes 4)] x
  | .double =>  -- VMINMAXSD
    vectorIf [.avx10v2] .p66 0x0F3A53 [evexScalar [.avx10] .w1 (.bytes 8)] x

def fixupimmScalar (x : List Operands) : IeeePrecision → List Form
  | .single => vector .p66 0x0F3A55 [evexScalar32] x  -- VFIXUPIMMSS
  | .double => vector .p66 0x0F3A55 [evexScalar64] x  -- VFIXUPIMMSD
  | _ => []

def roundPacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A08 [evex16] x  -- VRNDSCALEPH
  | .single => vector .p66 0x0F3A08 [sse [.sse41], vexAvx, evex32] x  -- ROUNDPS VRNDSCALEPS
  | .double => vector .p66 0x0F3A09 [sse [.sse41], vexAvx, evex64] x  -- ROUNDPD VRNDSCALEPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A08 x  -- VRNDSCALEBF16

def reducePacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A56 [evex16] x  -- VREDUCEPH
  | .single => vector .p66 0x0F3A56 [evex [.avx512dq] .w0 (.full 4)] x  -- VREDUCEPS
  | .double => vector .p66 0x0F3A56 [evex [.avx512dq] .w1 (.full 8)] x  -- VREDUCEPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A56 x  -- VREDUCEBF16

def getexpPacked (x : List Operands) : Precision → List Form
  | .half => vector .p66 0x0642 [evex16] x  -- VGETEXPPH
  | .single => vector .p66 0x0F3842 [evex32] x  -- VGETEXPPS
  | .double => vector .p66 0x0F3842 [evex64] x  -- VGETEXPPD
  | .bfloat16 => bfloat16Op .np 0x0642 x  -- VGETEXPBF16

def getmantPacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A26 [evex16] x  -- VGETMANTPH
  | .single => vector .p66 0x0F3A26 [evex32] x  -- VGETMANTPS
  | .double => vector .p66 0x0F3A26 [evex64] x  -- VGETMANTPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A26 x  -- VGETMANTBF16

def scalefPacked (x : List Operands) : Precision → List Form
  | .half => vector .p66 0x062C [evex16] x  -- VSCALEFPH
  | .single => vector .p66 0x0F382C [evex32] x  -- VSCALEFPS
  | .double => vector .p66 0x0F382C [evex64] x  -- VSCALEFPD
  | .bfloat16 => bfloat16Op .np 0x062C x  -- VSCALEFBF16

def rangePacked (x : List Operands) : Precision → List Form
  | .single => vector .p66 0x0F3A50 [evex [.avx512dq] .w0 (.full 4)] x  -- VRANGEPS
  | .double => vector .p66 0x0F3A50 [evex [.avx512dq] .w1 (.full 8)] x  -- VRANGEPD
  | _ => []

def minmaxPacked (x : List Operands) : Precision → List Form
  | .half => vectorIf [.avx10v2] .np 0x0F3A52 [evex16] x  -- VMINMAXPH
  | .single => vectorIf [.avx10v2] .p66 0x0F3A52 [evex [.avx10] .w0 (.full 4)] x  -- VMINMAXPS
  | .double => vectorIf [.avx10v2] .p66 0x0F3A52 [evex [.avx10] .w1 (.full 8)] x  -- VMINMAXPD
  | .bfloat16 =>  -- VMINMAXBF16
    vectorIf [.avx10v2] .pF2 0x0F3A52 [evexWhen .avx10v2 .w0 (.full 2)] (needing .noRounding :: x)

def fixupimmPacked (x : List Operands) : Precision → List Form
  | .single => vector .p66 0x0F3A54 [evex32] x  -- VFIXUPIMMPS
  | .double => vector .p66 0x0F3A54 [evex64] x  -- VFIXUPIMMPD
  | _ => []

def fineEstimateScalar (x : List Operands) : EstimateOp → IeeePrecision → List Form
  | .rcp, .half => vector .p66 0x064D [evexScalar16] x  -- VRCPSH
  | .rcp, .single => vector .p66 0x0F384D [evexScalar32] x  -- VRCP14SS
  | .rcp, .double => vector .p66 0x0F384D [evexScalar64] x  -- VRCP14SD
  | .rsqrt, .half => vector .p66 0x064F [evexScalar16] x  -- VRSQRTSH
  | .rsqrt, .single => vector .p66 0x0F384F [evexScalar32] x  -- VRSQRT14SS
  | .rsqrt, .double => vector .p66 0x0F384F [evexScalar64] x  -- VRSQRT14SD

def fineEstimatePacked (x : List Operands) : EstimateOp → Precision → List Form
  | .rcp, .half => vector .p66 0x064C [evex16] x  -- VRCPPH
  | .rcp, .single => vector .p66 0x0F384C [evex32] x  -- VRCP14PS
  | .rcp, .double => vector .p66 0x0F384C [evex64] x  -- VRCP14PD
  | .rcp, .bfloat16 => bfloat16Op .np 0x064C x  -- VRCPBF16
  | .rsqrt, .half => vector .p66 0x064E [evex16] x  -- VRSQRTPH
  | .rsqrt, .single => vector .p66 0x0F384E [evex32] x  -- VRSQRT14PS
  | .rsqrt, .double => vector .p66 0x0F384E [evex64] x  -- VRSQRT14PD
  | .rsqrt, .bfloat16 => bfloat16Op .np 0x064E x  -- VRSQRTBF16

def fpclassScalar (x : List Operands) : IeeePrecision → List Form
  | .half => vector .np 0x0F3A67 [evexScalar16] x  -- VFPCLASSSH
  | .single => vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w0 (.bytes 4)] x  -- VFPCLASSSS
  | .double => vector .p66 0x0F3A67 [evexScalar [.avx512dq] .w1 (.bytes 8)] x  -- VFPCLASSSD

def fpclassPacked (x : List Operands) : Precision → List Form
  | .half => vector .np 0x0F3A66 [evex16] x  -- VFPCLASSPH
  | .single => vector .p66 0x0F3A66 [evex [.avx512dq] .w0 (.full 4)] x  -- VFPCLASSPS
  | .double => vector .p66 0x0F3A66 [evex [.avx512dq] .w1 (.full 8)] x  -- VFPCLASSPD
  | .bfloat16 => bfloat16Op .pF2 0x0F3A66 x  -- VFPCLASSBF16

def simdMathForms : SimdMath → List Form
  | .unaryScalar (.round g) p x => roundScalar [scalar (floatScalar sae) x, grid p.precision g] p
  | .unaryScalar (.reduce g) p x => reduceScalar [scalar (floatScalar sae) x, grid p.precision g] p
  | .unaryScalar .getexp p x => getexpScalar [scalar (floatScalar sae) x] p
  | .unaryScalar (.getmant interval sign negatives) p x =>
    getmantScalar [scalar (floatScalar sae) x, getmantOp interval sign negatives] p
  | .unaryPacked (.round g) p x => roundPacked [unary (floatSource sae) x, grid p g] p
  | .unaryPacked (.reduce g) p x => reducePacked [unary (floatSource sae) x, grid p g] p
  | .unaryPacked .getexp p x => getexpPacked [unary (floatSource sae) x] p
  | .unaryPacked (.getmant interval sign negatives) p x =>
    getmantPacked [unary (floatSource sae) x, getmantOp interval sign negatives] p
  | .binaryScalar .scalef p x => scalefScalar [scalar (floatScalar er) x] p
  | .binaryScalar (.range o sign) p x => rangeScalar [scalar (floatScalar sae) x, rangeOp o sign] p
  | .binaryScalar (.minmax o sign rule) p x =>
    minmaxScalar [scalar (floatScalar sae) x, minmaxOp o sign rule] p
  | .binaryScalar (.fixupimm raises) p x =>
    fixupimmScalar [scalar (floatScalar sae) x, imm8 raises] p
  | .binaryPacked .scalef p x => scalefPacked [packed (floatSource er) x] p
  | .binaryPacked (.range o sign) p x => rangePacked [packed (floatSource sae) x, rangeOp o sign] p
  | .binaryPacked (.minmax o sign rule) p x =>
    minmaxPacked [packed (floatSource sae) x, minmaxOp o sign rule] p
  | .binaryPacked (.fixupimm raises) p x =>
    fixupimmPacked [packed (floatSource sae) x, imm8 raises] p
  | .estimateScalar .rcp x => vector .pF3 0x0F53 [sse [.sse], vexAvx] [scalar invalid x]  -- RCPSS
  | .estimateScalar .rsqrt x =>  -- RSQRTSS
    vector .pF3 0x0F52 [sse [.sse], vexAvx] [scalar invalid x]
  | .estimatePacked .rcp x => vector .np 0x0F53 [sse [.sse], vexAvx] [unary invalid x]  -- RCPPS
  | .estimatePacked .rsqrt x => vector .np 0x0F52 [sse [.sse], vexAvx] [unary invalid x]  -- RSQRTPS
  | .fineEstimateScalar o p x => fineEstimateScalar [scalar vecMem x] o p
  | .fineEstimatePacked o p x => fineEstimatePacked [unary vecSource x] o p
  | .fpclassScalar p k dst src classes =>
    fpclassScalar [mergeMask k, maskReg dst, vecMem src, imm8 classes] p
  | .fpclassPacked p l k dst src classes =>
    fpclassPacked [length l, mergeMask k, maskReg dst, vecSource src, imm8 classes] p

end X86.Encode
