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

public import X86.Decode.Line
public import X86.Decode.GeneralField
public import X86.Decode.SimdField

/-! Opcodes after 0F 38. SDM 2D Table A-4.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0F380x : List Line :=
  [vector .p66 0x0F3800 [sinceSsse3, evexBw] do  -- PSHUFB
     return .simdShuffle (.pshufb (← orMmx (packed vecMem))),
   vector .p66 0x0F3801 [sinceSsse3] do  -- PHADDW
     return .simdInt (.horizontal .phaddw (← orMmx (packed invalid))),
   vector .p66 0x0F3802 [sinceSsse3] do  -- PHADDD
     return .simdInt (.horizontal .phaddd (← orMmx (packed invalid))),
   vector .p66 0x0F3803 [sinceSsse3] do  -- PHADDSW
     return .simdInt (.horizontal .phaddsw (← orMmx (packed invalid))),
   vector .p66 0x0F3804 [sinceSsse3, evexBw] do  -- PMADDUBSW
     return .simdInt (.pmadd .pmaddubsw (← orMmx (packed vecMem))),
   vector .p66 0x0F3805 [sinceSsse3] do  -- PHSUBW
     return .simdInt (.horizontal .phsubw (← orMmx (packed invalid))),
   vector .p66 0x0F3806 [sinceSsse3] do  -- PHSUBD
     return .simdInt (.horizontal .phsubd (← orMmx (packed invalid))),
   vector .p66 0x0F3807 [sinceSsse3] do  -- PHSUBSW
     return .simdInt (.horizontal .phsubsw (← orMmx (packed invalid))),
   vector .p66 0x0F3808 [sinceSsse3] do  -- PSIGNB
     return .simdInt (.binary .psign .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F3809 [sinceSsse3] do  -- PSIGNW
     return .simdInt (.binary .psign .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F380A [sinceSsse3] do  -- PSIGND
     return .simdInt (.binary .psign .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F380B [sinceSsse3, evexBw] do  -- PMULHRSW
     return .simdInt (.binary .pmulhrs .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F380C [vex [.avx] .w0, evex32] do  -- VPERMILPS
     return .simdShuffle (.vpermil .b32 (← packed vecSource)),
   vector .p66 0x0F380D [vex [.avx] .w0, evex64] do  -- VPERMILPD
     return .simdShuffle (.vpermil .b64 (← packed vecSource)),
   vector .p66 0x0F380E [vex [.avx] .w0] do  -- VTESTPS
     return .simdCompare (.vtest .b32 (← vexLength) (← vecReg) (← vecMem)),
   vector .p66 0x0F380F [vex [.avx] .w0] do  -- VTESTPD
     return .simdCompare (.vtest .b64 (← vexLength) (← vecReg) (← vecMem))]

def row0F381x : List Line :=
  [vector .p66 0x0F3810 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRLVW
     return .simdInt (.binary (.shiftv .shr) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F3810 [sse [.sse41]] do  -- PBLENDVB
     return .simdShuffle (.blendv .b8 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3810 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVUSWB
     return .simdMove (.narrow (.saturate .unsigned) .bw (← vecDest)),
   vector .p66 0x0F3811 [evex [.avx512bw] .w1 .fullMem] do  -- VPSRAVW
     return .simdInt (.binary (.shiftv .sar) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3811 [evex [] .w0 .quarterMem] do  -- VPMOVUSDB
     return .simdMove (.narrow (.saturate .unsigned) .bd (← vecDest)),
   vector .p66 0x0F3812 [evex [.avx512bw] .w1 .fullMem] do  -- VPSLLVW
     return .simdInt (.binary (.shiftv .shl) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3812 [evex [] .w0 .eighthMem] do  -- VPMOVUSQB
     return .simdMove (.narrow (.saturate .unsigned) .bq (← vecDest)),
   vector .p66 0x0F3813 [vex [.f16c] .w0, evex [] .w0 .halfMem] do  -- VCVTPH2PS
     return .simdConvert (.vcvtph2ps (← unary (floatScalar sae))),
   vector .pF3 0x0F3813 [evex [] .w0 .halfMem] do  -- VPMOVUSDW
     return .simdMove (.narrow (.saturate .unsigned) .wd (← vecDest)),
   vector .p66 0x0F3814 [evex32] do  -- VPRORVD
     return .simdInt (.binary (.shiftv .ror) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3814 [evex64] do  -- VPRORVQ
     return .simdInt (.binary (.shiftv .ror) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3814 [sse [.sse41]] do  -- BLENDVPS
     return .simdShuffle (.blendv .b32 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3814 [evex [] .w0 .quarterMem] do  -- VPMOVUSQW
     return .simdMove (.narrow (.saturate .unsigned) .wq (← vecDest)),
   vector .p66 0x0F3815 [evex32] do  -- VPROLVD
     return .simdInt (.binary (.shiftv .rol) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3815 [evex64] do  -- VPROLVQ
     return .simdInt (.binary (.shiftv .rol) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3815 [sse [.sse41]] do  -- BLENDVPD
     return .simdShuffle (.blendv .b64 (.legacy (← vecReg) (← vecMem))),
   vector .pF3 0x0F3815 [evex [] .w0 .halfMem] do  -- VPMOVUSQD
     return .simdMove (.narrow (.saturate .unsigned) .dq (← vecDest)),
   vector .p66 0x0F3816 [evex256Up [] .w0 (.full 4)] do  -- VPERMPS
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
   vector .p66 0x0F3816 [evex256Up [] .w1 (.full 8)] do  -- VPERMPD
     return .simdShuffle (.vperm .vperm .double (← packed vecSource)),
   vector .p66 0x0F3816 [vex256 [.avx2] .w0] do  -- VPERMPS
     return .simdShuffle (.vperm .vperm .single (← packed vecSource)),
   vector .p66 0x0F3817 [sse [.sse41], vexAvx] do  -- PTEST
     return .simdCompare (.ptest (← form invalid) (← vecReg) (← vecMem)),
   given [.memory] <| vector .p66 0x0F3818 [vex [.avx] .w0] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   given [.register] <| vector .p66 0x0F3818 [vex [.avx2] .w0] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   vector .p66 0x0F3818 [evex [] .w0 (.bytes 4)] do  -- VBROADCASTSS
     return .simdShuffle (.vbroadcast .single (← unary vecMem)),
   given [.memory] <| vector .p66 0x0F3819 [vex256 [.avx] .w0] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   given [.register] <| vector .p66 0x0F3819 [vex256 [.avx2] .w0] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   vector .p66 0x0F3819 [evex256Up [] .w1 (.bytes 8)] do  -- VBROADCASTSD
     return .simdShuffle (.vbroadcast .double (← unary vecMem)),
   vector .p66 0x0F3819 [evex256Up [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTF32X2
     return .simdShuffle (.vbroadcast32x2 .float (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F381A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTF32X4
     return .simdShuffle (.vbroadcastBlock .single .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381A  -- VBROADCASTF128 VBROADCASTF64X2
       [vex256 [.avx] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdShuffle (.vbroadcastBlock .double .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTF32X8
     return .simdShuffle (.vbroadcastBlock .single .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTF64X4
     return .simdShuffle (.vbroadcastBlock .double .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F381C [sinceSsse3, evexBw] do  -- PABSB
     return .simdInt (.unary .pabs .b8 (← orMmx (unary vecSource))),
   vector .p66 0x0F381D [sinceSsse3, evexBw] do  -- PABSW
     return .simdInt (.unary .pabs .b16 (← orMmx (unary vecSource))),
   vector .p66 0x0F381E [sinceSsse3, evex32] do  -- PABSD
     return .simdInt (.unary .pabs .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F381F [evex64] do  -- VPABSQ
     return .simdInt (.unary .pabs .b64 (← orMmx (unary vecSource)))]

def row0F382x : List Line :=
  [vector .p66 0x0F3820 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVSXBW
     return .simdMove (.widen .signed .bw (← unary vecMem)),
   vector .pF3 0x0F3820 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVSWB
     return .simdMove (.narrow (.saturate .signed) .bw (← vecDest)),
   vector .p66 0x0F3821 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXBD
     return .simdMove (.widen .signed .bd (← unary vecMem)),
   vector .pF3 0x0F3821 [evex [] .w0 .quarterMem] do  -- VPMOVSDB
     return .simdMove (.narrow (.saturate .signed) .bd (← vecDest)),
   vector .p66 0x0F3822 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVSXBQ
     return .simdMove (.widen .signed .bq (← unary vecMem)),
   vector .pF3 0x0F3822 [evex [] .w0 .eighthMem] do  -- VPMOVSQB
     return .simdMove (.narrow (.saturate .signed) .bq (← vecDest)),
   vector .p66 0x0F3823 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVSXWD
     return .simdMove (.widen .signed .wd (← unary vecMem)),
   vector .pF3 0x0F3823 [evex [] .w0 .halfMem] do  -- VPMOVSDW
     return .simdMove (.narrow (.saturate .signed) .wd (← vecDest)),
   vector .p66 0x0F3824 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVSXWQ
     return .simdMove (.widen .signed .wq (← unary vecMem)),
   vector .pF3 0x0F3824 [evex [] .w0 .quarterMem] do  -- VPMOVSQW
     return .simdMove (.narrow (.saturate .signed) .wq (← vecDest)),
   vector .p66 0x0F3825 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVSXDQ
     return .simdMove (.widen .signed .dq (← unary vecMem)),
   vector .pF3 0x0F3825 [evex [] .w0 .halfMem] do  -- VPMOVSQD
     return .simdMove (.narrow (.saturate .signed) .dq (← vecDest)),
   vector .p66 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTMB
     return .simdCompare (.vpcmp .overlap .b8 (← maskOperands vecSource)),
   vector .p66 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTMW
     return .simdCompare (.vpcmp .overlap .b16 (← maskOperands vecSource)),
   vector .pF3 0x0F3826 [evex [.avx512bw] .w0 .fullMem] do  -- VPTESTNMB
     return .simdCompare (.vpcmp .disjoint .b8 (← maskOperands vecSource)),
   vector .pF3 0x0F3826 [evex [.avx512bw] .w1 .fullMem] do  -- VPTESTNMW
     return .simdCompare (.vpcmp .disjoint .b16 (← maskOperands vecSource)),
   vector .p66 0x0F3827 [evex32] do  -- VPTESTMD
     return .simdCompare (.vpcmp .overlap .b32 (← maskOperands vecSource)),
   vector .p66 0x0F3827 [evex64] do  -- VPTESTMQ
     return .simdCompare (.vpcmp .overlap .b64 (← maskOperands vecSource)),
   vector .pF3 0x0F3827 [evex32] do  -- VPTESTNMD
     return .simdCompare (.vpcmp .disjoint .b32 (← maskOperands vecSource)),
   vector .pF3 0x0F3827 [evex64] do  -- VPTESTNMQ
     return .simdCompare (.vpcmp .disjoint .b64 (← maskOperands vecSource)),
   vector .p66 0x0F3828 [sinceSse41, evex64] do  -- PMULDQ
     return .simdInt (.binary (.pmuldq .signed) .b64 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3828 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVM2B
     return .opmask (.maskToLanes .b8 (← length) (← vecReg) (← maskRm)),
   vector .pF3 0x0F3828 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVM2W
     return .opmask (.maskToLanes .b16 (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F3829 [sinceSse41] do  -- PCMPEQQ
     return .simdCompare (.pcmpeq .b64 (← orMmx (packed invalid))),
   vector .p66 0x0F3829 [evex64] do  -- VPCMPEQQ
     return .simdCompare (.vpcmp .equal .b64 (← maskOperands vecSource)),
   vector .pF3 0x0F3829 [evex [.avx512bw] .w0 .fullMem] do  -- VPMOVB2M
     return .opmask (.signsToMask .b8 (← length) (← maskReg) (← vecRm)),
   vector .pF3 0x0F3829 [evex [.avx512bw] .w1 .fullMem] do  -- VPMOVW2M
     return .opmask (.signsToMask .b16 (← length) (← maskReg) (← vecRm)),
   vector .p66 0x0F382A [sinceSse41, evex [] .w0 .fullMem] do  -- MOVNTDQA
     return .simdMove (.movntdqa (← form (pure ())) (← vecReg) (← mem)),
   vector .pF3 0x0F382A [evex [.avx512cd] .w1 .fullMem] do  -- VPBROADCASTMB2Q
     return .opmask (.vpbroadcastmb2q (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F382B [sinceSse41, evex [.avx512bw] .w0 (.full 4)] do  -- PACKUSDW
     return .simdShuffle (.pack .unsigned .dw (← orMmx (packed vecSource))),
   vector .p66 0x0F382C [vex [.avx] .w0] do  -- VMASKMOVPS
     return .simdMove (.vmaskmovLoad .single (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F382C [evex32] do  -- VSCALEFPS
     return .simdMath (.binaryPacked .scalef .single (← packed (floatSource er))),
   vector .p66 0x0F382C [evex64] do  -- VSCALEFPD
     return .simdMath (.binaryPacked .scalef .double (← packed (floatSource er))),
   vector .p66 0x0F382D [vex [.avx] .w0] do  -- VMASKMOVPD
     return .simdMove (.vmaskmovLoad .double (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F382D [evexScalar32] do  -- VSCALEFSS
     return .simdMath (.binaryScalar .scalef .single (← scalar (floatScalar er))),
   vector .p66 0x0F382D [evexScalar64] do  -- VSCALEFSD
     return .simdMath (.binaryScalar .scalef .double (← scalar (floatScalar er))),
   vector .p66 0x0F382E [vex [.avx] .w0] do  -- VMASKMOVPS
     return .simdMove (.vmaskmovStore .single (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
   vector .p66 0x0F382F [vex [.avx] .w0] do  -- VMASKMOVPD
     return .simdMove (.vmaskmovStore .double (← vexLength) (← mem) (← vvvvVec) (← vecReg))]

def row0F383x : List Line :=
  [vector .p66 0x0F3830 [sinceSse41, evex [.avx512bw] .wig .halfMem] do  -- PMOVZXBW
     return .simdMove (.widen .unsigned .bw (← unary vecMem)),
   vector .pF3 0x0F3830 [evex [.avx512bw] .w0 .halfMem] do  -- VPMOVWB
     return .simdMove (.narrow .truncate .bw (← vecDest)),
   vector .p66 0x0F3831 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXBD
     return .simdMove (.widen .unsigned .bd (← unary vecMem)),
   vector .pF3 0x0F3831 [evex [] .w0 .quarterMem] do  -- VPMOVDB
     return .simdMove (.narrow .truncate .bd (← vecDest)),
   vector .p66 0x0F3832 [sinceSse41, evex [] .wig .eighthMem] do  -- PMOVZXBQ
     return .simdMove (.widen .unsigned .bq (← unary vecMem)),
   vector .pF3 0x0F3832 [evex [] .w0 .eighthMem] do  -- VPMOVQB
     return .simdMove (.narrow .truncate .bq (← vecDest)),
   vector .p66 0x0F3833 [sinceSse41, evex [] .wig .halfMem] do  -- PMOVZXWD
     return .simdMove (.widen .unsigned .wd (← unary vecMem)),
   vector .pF3 0x0F3833 [evex [] .w0 .halfMem] do  -- VPMOVDW
     return .simdMove (.narrow .truncate .wd (← vecDest)),
   vector .p66 0x0F3834 [sinceSse41, evex [] .wig .quarterMem] do  -- PMOVZXWQ
     return .simdMove (.widen .unsigned .wq (← unary vecMem)),
   vector .pF3 0x0F3834 [evex [] .w0 .quarterMem] do  -- VPMOVQW
     return .simdMove (.narrow .truncate .wq (← vecDest)),
   vector .p66 0x0F3835 [sinceSse41, evex [] .w0 .halfMem] do  -- PMOVZXDQ
     return .simdMove (.widen .unsigned .dq (← unary vecMem)),
   vector .pF3 0x0F3835 [evex [] .w0 .halfMem] do  -- VPMOVQD
     return .simdMove (.narrow .truncate .dq (← vecDest)),
   vector .p66 0x0F3836 [evex256Up [] .w0 (.full 4)] do  -- VPERMD
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
   vector .p66 0x0F3836 [evex256Up [] .w1 (.full 8)] do  -- VPERMQ
     return .simdShuffle (.vperm .vperm .b64 (← packed vecSource)),
   vector .p66 0x0F3836 [vex256 [.avx2] .w0] do  -- VPERMD
     return .simdShuffle (.vperm .vperm .b32 (← packed vecSource)),
   vector .p66 0x0F3837 [sse [.sse42], vexInt .wig] do  -- PCMPGTQ
     return .simdCompare (.pcmpgt .b64 (← orMmx (packed invalid))),
   vector .p66 0x0F3837 [evex64] do  -- VPCMPGTQ
     return .simdCompare (.vpcmp .greater .b64 (← maskOperands vecSource)),
   vector .p66 0x0F3838 [sinceSse41, evexBw] do  -- PMINSB
     return .simdInt (.binary (.pmin .signed) .b8 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3838 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVM2D
     return .opmask (.maskToLanes .b32 (← length) (← vecReg) (← maskRm)),
   vector .pF3 0x0F3838 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVM2Q
     return .opmask (.maskToLanes .b64 (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F3839 [sinceSse41, evex32] do  -- PMINSD
     return .simdInt (.binary (.pmin .signed) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3839 [evex64] do  -- VPMINSQ
     return .simdInt (.binary (.pmin .signed) .b64 (← orMmx (packed vecSource))),
   vector .pF3 0x0F3839 [evex [.avx512dq] .w0 (.full 4)] do  -- VPMOVD2M
     return .opmask (.signsToMask .b32 (← length) (← maskReg) (← vecRm)),
   vector .pF3 0x0F3839 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMOVQ2M
     return .opmask (.signsToMask .b64 (← length) (← maskReg) (← vecRm)),
   vector .p66 0x0F383A [sinceSse41, evexBw] do  -- PMINUW
     return .simdInt (.binary (.pmin .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .pF3 0x0F383A [evex [.avx512cd] .w0 .fullMem] do  -- VPBROADCASTMW2D
     return .opmask (.vpbroadcastmw2d (← length) (← vecReg) (← maskRm)),
   vector .p66 0x0F383B [sinceSse41, evex32] do  -- PMINUD
     return .simdInt (.binary (.pmin .unsigned) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383B [evex64] do  -- VPMINUQ
     return .simdInt (.binary (.pmin .unsigned) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F383C [sinceSse41, evexBw] do  -- PMAXSB
     return .simdInt (.binary (.pmax .signed) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F383D [sinceSse41, evex32] do  -- PMAXSD
     return .simdInt (.binary (.pmax .signed) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383D [evex64] do  -- VPMAXSQ
     return .simdInt (.binary (.pmax .signed) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F383E [sinceSse41, evexBw] do  -- PMAXUW
     return .simdInt (.binary (.pmax .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F383F [sinceSse41, evex32] do  -- PMAXUD
     return .simdInt (.binary (.pmax .unsigned) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F383F [evex64] do  -- VPMAXUQ
     return .simdInt (.binary (.pmax .unsigned) .b64 (← orMmx (packed vecSource)))]

def row0F384x : List Line :=
  [vector .p66 0x0F3840 [sinceSse41, evex32] do  -- PMULLD
     return .simdInt (.binary .pmull .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3840 [evex [.avx512dq] .w1 (.full 8)] do  -- VPMULLQ
     return .simdInt (.binary .pmull .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3841 [sse [.sse41], vexAvx128] do  -- PHMINPOSUW
     return .simdInt (.phminposuw (← encoding) (← vecReg) (← vecMem)),
   vector .p66 0x0F3842 [evex32] do  -- VGETEXPPS
     return .simdMath (.unaryPacked .getexp .single (← unary (floatSource sae))),
   vector .p66 0x0F3842 [evex64] do  -- VGETEXPPD
     return .simdMath (.unaryPacked .getexp .double (← unary (floatSource sae))),
   vector .p66 0x0F3843 [evexScalar32] do  -- VGETEXPSS
     return .simdMath (.unaryScalar .getexp .single (← scalar (floatScalar sae))),
   vector .p66 0x0F3843 [evexScalar64] do  -- VGETEXPSD
     return .simdMath (.unaryScalar .getexp .double (← scalar (floatScalar sae))),
   vector .p66 0x0F3844 [evex [.avx512cd] .w0 (.full 4)] do  -- VPLZCNTD
     return .simdInt (.unary .vplzcnt .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F3844 [evex [.avx512cd] .w1 (.full 8)] do  -- VPLZCNTQ
     return .simdInt (.unary .vplzcnt .b64 (← orMmx (unary vecSource))),
   vector .p66 0x0F3845 [vex [.avx2] .w0, evex32] do  -- VPSRLVD
     return .simdInt (.binary (.shiftv .shr) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3845 [vex [.avx2] .w1, evex64] do  -- VPSRLVQ
     return .simdInt (.binary (.shiftv .shr) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3846 [vex [.avx2] .w0, evex32] do  -- VPSRAVD
     return .simdInt (.binary (.shiftv .sar) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3846 [evex64] do  -- VPSRAVQ
     return .simdInt (.binary (.shiftv .sar) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F3847 [vex [.avx2] .w0, evex32] do  -- VPSLLVD
     return .simdInt (.binary (.shiftv .shl) .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F3847 [vex [.avx2] .w1, evex64] do  -- VPSLLVQ
     return .simdInt (.binary (.shiftv .shl) .b64 (← orMmx (packed vecSource))),
   given [.digit 0, .only64, .memory] <| vector .np 0x0F3849  -- LDTILECFG
       [vexOrApx [.amxTile] .w0] do
     return .amx (.ldtilecfg (← mem)),
   given [.digit 0, .only64, .memory] <| vector .p66 0x0F3849  -- STTILECFG
       [vexOrApx [.amxTile] .w0] do
     return .amx (.sttilecfg (← mem)),
   given [.modrm 0xC0, .only64] <| vector .np 0x0F3849 [vex128 [.amxTile] .w0]  -- TILERELEASE
     (pure (.amx .tilerelease)),
   given [.register, .only64] <| vector .pF2 0x0F3849 [vex128 [.amxTile] .w0] do  -- TILEZERO
     require (rmOf (← modrm) == 0)
     return .amx (.tilezero (← tileReg)),
   given [.only64] <| vector .p66 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TILEMOVROW
     let src ← evexTileRm
     return .amx (.rowToVector .tilemovrow (← vecReg) src (← rowInReg)),
   given [.only64, .memory] <| vector .p66 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRST1
     return .amx (.tileloadd .rst1 (← tileReg) (← tileAddress)),
   given [.only64] <| vector .pF3 0x0F384A [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWD2PS
     let src ← evexTileRm
     return .amx (.rowToVector .tcvtrowd2ps (← vecReg) src (← rowInReg)),
   given [.only64, .memory] <| vector .pF2 0x0F384A [vexOrApx [.amxMovrs] .w0] do  -- TILELOADDRS
     return .amx (.tileloadd .rs (← tileReg) (← tileAddress)),
   given [.only64, .memory] <| vector .p66 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADDT1
     return .amx (.tileloadd .t1 (← tileReg) (← tileAddress)),
   given [.only64, .memory] <| vector .pF3 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILESTORED
     return .amx (.tilestored (← tileAddress) (← tileReg)),
   given [.only64, .memory] <| vector .pF2 0x0F384B [vexOrApx [.amxTile] .w0] do  -- TILELOADD
     return .amx (.tileloadd .none (← tileReg) (← tileAddress)),
   vector .p66 0x0F384C [evex32] do  -- VRCP14PS
     return .simdMath (.fineEstimatePacked .rcp .single (← unary vecSource)),
   vector .p66 0x0F384C [evex64] do  -- VRCP14PD
     return .simdMath (.fineEstimatePacked .rcp .double (← unary vecSource)),
   vector .p66 0x0F384D [evexScalar32] do  -- VRCP14SS
     return .simdMath (.fineEstimateScalar .rcp .single (← scalar vecMem)),
   vector .p66 0x0F384D [evexScalar64] do  -- VRCP14SD
     return .simdMath (.fineEstimateScalar .rcp .double (← scalar vecMem)),
   vector .p66 0x0F384E [evex32] do  -- VRSQRT14PS
     return .simdMath (.fineEstimatePacked .rsqrt .single (← unary vecSource)),
   vector .p66 0x0F384E [evex64] do  -- VRSQRT14PD
     return .simdMath (.fineEstimatePacked .rsqrt .double (← unary vecSource)),
   vector .p66 0x0F384F [evexScalar32] do  -- VRSQRT14SS
     return .simdMath (.fineEstimateScalar .rsqrt .single (← scalar vecMem)),
   vector .p66 0x0F384F [evexScalar64] do  -- VRSQRT14SD
     return .simdMath (.fineEstimateScalar .rsqrt .double (← scalar vecMem))]

def row0F385x : List Line :=
  [vector .np 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUD
     return .simdInt (.vpdp .b8 .unsigned .unsigned .wrap (← packed vecSource)),
   vector .p66 0x0F3850 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSD
     return .simdInt (.vpdp .b8 .unsigned .signed .wrap (← packed vecSource)),
   vector .pF3 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUD
     return .simdInt (.vpdp .b8 .signed .unsigned .wrap (← packed vecSource)),
   vector .pF2 0x0F3850 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSD
     return .simdInt (.vpdp .b8 .signed .signed .wrap (← packed vecSource)),
   vector .np 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBUUDS
     return .simdInt (.vpdp .b8 .unsigned .unsigned .saturate (← packed vecSource)),
   vector .p66 0x0F3851 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPBUSDS
     return .simdInt (.vpdp .b8 .unsigned .signed .saturate (← packed vecSource)),
   vector .pF3 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSUDS
     return .simdInt (.vpdp .b8 .signed .unsigned .saturate (← packed vecSource)),
   vector .pF2 0x0F3851 [vex [.avxVnniInt8] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPBSSDS
     return .simdInt (.vpdp .b8 .signed .signed .saturate (← packed vecSource)),
   vector .np 0x0F3852 [evexWhen .avx10v2 .w0 (.full 4)] do  -- VDPPHPS
     return .simdFloat (.dotPairs .half (← packed vecSource)),
   vector .p66 0x0F3852 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSD
     return .simdInt (.vpdp .b16 .signed .signed .wrap (← packed vecSource)),
   vector .pF3 0x0F3852 [evex [.avx512bf16] .w0 (.full 4)] do  -- VDPBF16PS
     return .simdFloat (.dotPairs .bfloat16 (← packed vecSource)),
   vector .p66 0x0F3853 [vex [.avxVnni] .w0, evex [.avx512vnni] .w0 (.full 4)] do  -- VPDPWSSDS
     return .simdInt (.vpdp .b16 .signed .signed .saturate (← packed vecSource)),
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w0 .fullMem] do  -- VPOPCNTB
     return .simdInt (.unary .vpopcnt .b8 (← orMmx (unary vecSource))),
   vector .p66 0x0F3854 [evex [.avx512bitalg] .w1 .fullMem] do  -- VPOPCNTW
     return .simdInt (.unary .vpopcnt .b16 (← orMmx (unary vecSource))),
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w0 (.full 4)] do  -- VPOPCNTD
     return .simdInt (.unary .vpopcnt .b32 (← orMmx (unary vecSource))),
   vector .p66 0x0F3855 [evex [.avx512vpopcntdq] .w1 (.full 8)] do  -- VPOPCNTQ
     return .simdInt (.unary .vpopcnt .b64 (← orMmx (unary vecSource))),
   vector .p66 0x0F3858 [vex [.avx2] .w0, evex [] .w0 (.bytes 4)] do  -- VPBROADCASTD
     return .simdShuffle (.vbroadcast .b32 (← unary vecMem)),
   vector .p66 0x0F3859 [vex [.avx2] .w0, evex [] .w1 (.bytes 8)] do  -- VPBROADCASTQ
     return .simdShuffle (.vbroadcast .b64 (← unary vecMem)),
   vector .p66 0x0F3859 [evex [.avx512dq] .w0 (.bytes 8)] do  -- VBROADCASTI32X2
     return .simdShuffle (.vbroadcast32x2 .int (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F385A [evex256Up [] .w0 (.bytes 16)] do  -- VBROADCASTI32X4
     return .simdShuffle (.vbroadcastBlock .b32 .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385A  -- VBROADCASTI128 VBROADCASTI64X2
       [vex256 [.avx2] .w0, evex256Up [.avx512dq] .w1 (.bytes 16)] do
     return .simdShuffle (.vbroadcastBlock .b64 .v128 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385B [evex512 [.avx512dq] .w0 (.bytes 32)] do  -- VBROADCASTI32X8
     return .simdShuffle (.vbroadcastBlock .b32 .v256 (← form masking) (← vecReg) (← mem)),
   vector .p66 0x0F385B [evex512 [] .w1 (.bytes 32)] do  -- VBROADCASTI64X4
     return .simdShuffle (.vbroadcastBlock .b64 .v256 (← form masking) (← vecReg) (← mem)),
   given [.only64] <| vector .pF3 0x0F385C [vex128 [.amxTile, .amxBf16] .w0] do  -- TDPBF16PS
     return .amx (.multiplyAdd .tdpbf16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF2 0x0F385C [vex128 [.amxTile, .amxFp16] .w0] do  -- TDPFP16PS
     return .amx (.multiplyAdd .tdpfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .np 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUUD
     return .amx (.multiplyAdd (.int8 .unsigned .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .p66 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBUSD
     return .amx (.multiplyAdd (.int8 .unsigned .signed) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF3 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSUD
     return .amx (.multiplyAdd (.int8 .signed .unsigned) (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .pF2 0x0F385E [vex128 [.amxTile, .amxInt8] .w0] do  -- TDPBSSD
     return .amx (.multiplyAdd (.int8 .signed .signed) (← tileReg) (← tileRm) (← vvvvTile))]

def row0F386x : List Line :=
  [vector .p66 0x0F3862 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPEXPANDB
     return .simdShuffle (.vexpand .b8 (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3862 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPEXPANDW
     return .simdShuffle (.vexpand .b16 (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w0 (.bytes 1)] do  -- VPCOMPRESSB
     return .simdShuffle (.vcompress .b8 (← vecDest)),
   vector .p66 0x0F3863 [evex [.avx512vbmi2] .w1 (.bytes 2)] do  -- VPCOMPRESSW
     return .simdShuffle (.vcompress .b16 (← vecDest)),
   vector .p66 0x0F3864 [evex32] do  -- VPBLENDMD
     return .simdShuffle (.vblendm .b32 (← packed vecSource)),
   vector .p66 0x0F3864 [evex64] do  -- VPBLENDMQ
     return .simdShuffle (.vblendm .b64 (← packed vecSource)),
   vector .p66 0x0F3865 [evex32] do  -- VBLENDMPS
     return .simdShuffle (.vblendm .single (← packed vecSource)),
   vector .p66 0x0F3865 [evex64] do  -- VBLENDMPD
     return .simdShuffle (.vblendm .double (← packed vecSource)),
   vector .p66 0x0F3866 [evex [.avx512bw] .w0 .fullMem] do  -- VPBLENDMB
     return .simdShuffle (.vblendm .b8 (← packed vecSource)),
   vector .p66 0x0F3866 [evex [.avx512bw] .w1 .fullMem] do  -- VPBLENDMW
     return .simdShuffle (.vblendm .b16 (← packed vecSource)),
   vector .p66 0x0F3867 [evexWhen .avx10Aux .w0 (.full 4)] do  -- VCVT2PS2PHX
     return .simdConvert (.vcvt2ps2phx (← packed (floatSource er))),
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w0 (.full 4)] do  -- VP2INTERSECTD
     return .simdCompare (.vp2intersect .b32 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
   vector .pF2 0x0F3868 [evex [.avx512vp2intersect] .w1 (.full 8)] do  -- VP2INTERSECTQ
     return .simdCompare (.vp2intersect .b64 (← length) (← maskPair) (← vvvvVec) (← vecSource)),
   given [.only64] <| vector .np 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMRLFP16PS
     return .amx (.multiplyAdd .tcmmrlfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .p66 0x0F386C [vex128 [.amxComplex] .w0] do  -- TCMMIMFP16PS
     return .amx (.multiplyAdd .tcmmimfp16ps (← tileReg) (← tileRm) (← vvvvTile)),
   given [.only64] <| vector .np 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHH
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .half .high) (← vecReg) src (← rowInReg)),
   given [.only64] <| vector .p66 0x0F386D [evex512 [.amxAvx512] .w0 .fullMem] do  -- TCVTROWPS2PHL
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .half .low) (← vecReg) src (← rowInReg)),
   given [.only64] <| vector .pF3 0x0F386D  -- TCVTROWPS2BF16L
       [evex512 [.amxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .low) (← vecReg) src (← rowInReg)),
   given [.only64] <| vector .pF2 0x0F386D  -- TCVTROWPS2BF16H
       [evex512 [.amxAvx512] .w0 .fullMem] do
     let src ← evexTileRm
     return .amx (.rowToVector (.tcvtrowps2 .bfloat16 .high) (← vecReg) src (← rowInReg))]

def row0F387x : List Line :=
  [vector .p66 0x0F3870 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHLDVW
     return .simdInt (.doubleShift .left .b16 (← packed vecSource)),
   vector .p66 0x0F3871 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHLDVD
     return .simdInt (.doubleShift .left .b32 (← packed vecSource)),
   vector .p66 0x0F3871 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHLDVQ
     return .simdInt (.doubleShift .left .b64 (← packed vecSource)),
   vector .p66 0x0F3872 [evex [.avx512vbmi2] .w1 .fullMem] do  -- VPSHRDVW
     return .simdInt (.doubleShift .right .b16 (← packed vecSource)),
   vector .pF3 0x0F3872  -- VCVTNEPS2BF16
       [vex [.avxNeConvert] .w0, evex [.avx512bf16] .w0 (.full 4)] do
     return .simdConvert (.vcvtneps2bf16 (← unary vecSource)),
   vector .pF2 0x0F3872 [evex [.avx512bf16] .w0 (.full 4)] do  -- VCVTNE2PS2BF16
     return .simdConvert (.vcvtne2ps2bf16 (← packed vecSource)),
   vector .p66 0x0F3873 [evex [.avx512vbmi2] .w0 (.full 4)] do  -- VPSHRDVD
     return .simdInt (.doubleShift .right .b32 (← packed vecSource)),
   vector .p66 0x0F3873 [evex [.avx512vbmi2] .w1 (.full 8)] do  -- VPSHRDVQ
     return .simdInt (.doubleShift .right .b64 (← packed vecSource)),
   vector .np 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTBIASPH2BF8
     return .simdConvert (.biasedToFp8 .bf8 .notFinite (← packed vecSource)),
   vector .pF3 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVTPH2BF8
     return .simdConvert (.halfToFp8 .bf8 .notFinite (← unary vecSource)),
   vector .pF2 0x0F3874 [evexWhen .avx10Aux .w0 (.full 2)] do  -- VCVT2PH2BF8
     return .simdConvert (.halfPairToFp8 .bf8 .notFinite (← packed vecSource)),
   vector .p66 0x0F3875 [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMI2B
     return .simdShuffle (.vperm .vpermi2 .b8 (← packed vecSource)),
   vector .p66 0x0F3875 [evex [.avx512bw] .w1 .fullMem] do  -- VPERMI2W
     return .simdShuffle (.vperm .vpermi2 .b16 (← packed vecSource)),
   vector .p66 0x0F3876 [evex32] do  -- VPERMI2D
     return .simdShuffle (.vperm .vpermi2 .b32 (← packed vecSource)),
   vector .p66 0x0F3876 [evex64] do  -- VPERMI2Q
     return .simdShuffle (.vperm .vpermi2 .b64 (← packed vecSource)),
   vector .p66 0x0F3877 [evex32] do  -- VPERMI2PS
     return .simdShuffle (.vperm .vpermi2 .single (← packed vecSource)),
   vector .p66 0x0F3877 [evex64] do  -- VPERMI2PD
     return .simdShuffle (.vperm .vpermi2 .double (← packed vecSource)),
   vector .p66 0x0F3878 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 1)] do  -- VPBROADCASTB
     return .simdShuffle (.vbroadcast .b8 (← unary vecMem)),
   vector .p66 0x0F3879 [vex [.avx2] .w0, evex [.avx512bw] .w0 (.bytes 2)] do  -- VPBROADCASTW
     return .simdShuffle (.vbroadcast .b16 (← unary vecMem)),
   vector .p66 0x0F387A [evex [.avx512bw] .w0 .unscaled] do  -- VPBROADCASTB
     return .simdShuffle (.vpbroadcastGpr .b8 (← length) (← masking) (← vecReg) (← vectorGpr)),
   vector .p66 0x0F387B [evex [.avx512bw] .w0 .unscaled] do  -- VPBROADCASTW
     return .simdShuffle (.vpbroadcastGpr .b16 (← length) (← masking) (← vecReg) (← vectorGpr)),
   vector .p66 0x0F387C [evex [] .size32 .unscaled] do  -- VPBROADCASTD
     return .simdShuffle (.vpbroadcastGpr .b32 (← length) (← masking) (← vecReg) (← vectorGpr)),
   vector .p66 0x0F387C [evex [] .size64 .unscaled] do  -- VPBROADCASTQ
     return .simdShuffle (.vpbroadcastGpr .b64 (← length) (← masking) (← vecReg) (← vectorGpr)),
   vector .p66 0x0F387D [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMT2B
     return .simdShuffle (.vperm .vpermt2 .b8 (← packed vecSource)),
   vector .p66 0x0F387D [evex [.avx512bw] .w1 .fullMem] do  -- VPERMT2W
     return .simdShuffle (.vperm .vpermt2 .b16 (← packed vecSource)),
   vector .p66 0x0F387E [evex32] do  -- VPERMT2D
     return .simdShuffle (.vperm .vpermt2 .b32 (← packed vecSource)),
   vector .p66 0x0F387E [evex64] do  -- VPERMT2Q
     return .simdShuffle (.vperm .vpermt2 .b64 (← packed vecSource)),
   vector .p66 0x0F387F [evex32] do  -- VPERMT2PS
     return .simdShuffle (.vperm .vpermt2 .single (← packed vecSource)),
   vector .p66 0x0F387F [evex64] do  -- VPERMT2PD
     return .simdShuffle (.vperm .vpermt2 .double (← packed vecSource))]

def row0F388x : List Line :=
  [op 0x0F3880 [.mandatory .p66, .has .vmx, .memory] do  -- INVEPT
     return .vmx (.invept (← regGpr) (← mem)),
   op 0x0F3881 [.mandatory .p66, .has .vmx, .memory] do  -- INVVPID
     return .vmx (.invvpid (← regGpr) (← mem)),
   op 0x0F3882 [.mandatory .p66, .memory, .has .invpcid] do  -- INVPCID
     return .privileged (.invpcid (← regGpr) (← mem)),
   vector .p66 0x0F3883 [evex [.avx512vbmi] .w1 (.full 8)] do  -- VPMULTISHIFTQB
     return .simdShuffle (.vpmultishiftqb (← packed vecSource)),
   vector .p66 0x0F3888 [evex [] .w0 (.bytes 4)] do  -- VEXPANDPS
     return .simdShuffle (.vexpand .single (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3888 [evex [] .w1 (.bytes 8)] do  -- VEXPANDPD
     return .simdShuffle (.vexpand .double (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3889 [evex [] .w0 (.bytes 4)] do  -- VPEXPANDD
     return .simdShuffle (.vexpand .b32 (← length) (← masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F3889 [evex [] .w1 (.bytes 8)] do  -- VPEXPANDQ
     return .simdShuffle (.vexpand .b64 (← length) (← masking) (← vecReg) (← vecMem)),
   ops 0x0F388A 2 [.only64, .noRep, .has .movrs] do  -- MOVRS
     return .move (.movrs (← opSizeOrByte) (← reg) (← mem)),
   vector .p66 0x0F388A [evex [] .w0 (.bytes 4)] do  -- VCOMPRESSPS
     return .simdShuffle (.vcompress .single (← vecDest)),
   vector .p66 0x0F388A [evex [] .w1 (.bytes 8)] do  -- VCOMPRESSPD
     return .simdShuffle (.vcompress .double (← vecDest)),
   vector .p66 0x0F388B [evex [] .w0 (.bytes 4)] do  -- VPCOMPRESSD
     return .simdShuffle (.vcompress .b32 (← vecDest)),
   vector .p66 0x0F388B [evex [] .w1 (.bytes 8)] do  -- VPCOMPRESSQ
     return .simdShuffle (.vcompress .b64 (← vecDest)),
   vector .p66 0x0F388C [vex [.avx2] .w0] do  -- VPMASKMOVD
     return .simdMove (.vmaskmovLoad .b32 (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F388C [vex [.avx2] .w1] do  -- VPMASKMOVQ
     return .simdMove (.vmaskmovLoad .b64 (← vexLength) (← vecReg) (← vvvvVec) (← mem)),
   vector .p66 0x0F388D [evex [.avx512vbmi] .w0 .fullMem] do  -- VPERMB
     return .simdShuffle (.vperm .vperm .b8 (← packed vecSource)),
   vector .p66 0x0F388D [evex [.avx512bw] .w1 .fullMem] do  -- VPERMW
     return .simdShuffle (.vperm .vperm .b16 (← packed vecSource)),
   vector .p66 0x0F388E [vex [.avx2] .w0] do  -- VPMASKMOVD
     return .simdMove (.vmaskmovStore .b32 (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
   vector .p66 0x0F388E [vex [.avx2] .w1] do  -- VPMASKMOVQ
     return .simdMove (.vmaskmovStore .b64 (← vexLength) (← mem) (← vvvvVec) (← vecReg)),
   vector .p66 0x0F388F [evex [.avx512bitalg] .w0 .fullMem] do  -- VPSHUFBITQMB
     return .simdShuffle (.vpshufbitqmb (← maskOperands vecMem))]

def row0F389x : List Line :=
  [vector .p66 0x0F3890 [vex [.avx2] .w0] do  -- VPGATHERDD
     return .simdMove (.vgatherVex .b32 .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3890 [evex [] .w0 (.bytes 4)] do  -- VPGATHERDD
     return .simdMove (.vgather .b32 .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3890 [vex [.avx2] .w1] do  -- VPGATHERDQ
     return .simdMove (.vgatherVex .b64 .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3890 [evex [] .w1 (.bytes 8)] do  -- VPGATHERDQ
     return .simdMove (.vgather .b64 .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3891 [vex [.avx2] .w0] do  -- VPGATHERQD
     return .simdMove (.vgatherVex .b32 .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3891 [evex [] .w0 (.bytes 4)] do  -- VPGATHERQD
     return .simdMove (.vgather .b32 .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3891 [vex [.avx2] .w1] do  -- VPGATHERQQ
     return .simdMove (.vgatherVex .b64 .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3891 [evex [] .w1 (.bytes 8)] do  -- VPGATHERQQ
     return .simdMove (.vgather .b64 .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3892 [vex [.avx2] .w0] do  -- VGATHERDPS
     return .simdMove (.vgatherVex .single .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3892 [evex [] .w0 (.bytes 4)] do  -- VGATHERDPS
     return .simdMove (.vgather .single .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3892 [vex [.avx2] .w1] do  -- VGATHERDPD
     return .simdMove (.vgatherVex .double .b32 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3892 [evex [] .w1 (.bytes 8)] do  -- VGATHERDPD
     return .simdMove (.vgather .double .b32 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3893 [vex [.avx2] .w0] do  -- VGATHERQPS
     return .simdMove (.vgatherVex .single .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3893 [evex [] .w0 (.bytes 4)] do  -- VGATHERQPS
     return .simdMove (.vgather .single .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3893 [vex [.avx2] .w1] do  -- VGATHERQPD
     return .simdMove (.vgatherVex .double .b64 (← vexLength) (← vecReg) (← vsib) (← vvvvVec)),
   vector .p66 0x0F3893 [evex [] .w1 (.bytes 8)] do  -- VGATHERQPD
     return .simdMove (.vgather .double .b64 (← length) (← vecReg) (← vsib) (← neededMask)),
   vector .p66 0x0F3896 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB132PS
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F3896 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB132PD
     return .simdFloat (.fmaAlternating .fmaddsub .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F3897 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD132PS
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F3897 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD132PD
     return .simdFloat (.fmaAlternating .fmsubadd .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F3898 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD132PS
     return .simdFloat (.fmaPacked .fmadd .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F3898 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD132PD
     return .simdFloat (.fmaPacked .fmadd .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F3899 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD132SS
     return .simdFloat (.fmaScalar .fmadd .o132 .single (← scalar (floatScalar er))),
   vector .p66 0x0F3899 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD132SD
     return .simdFloat (.fmaScalar .fmadd .o132 .double (← scalar (floatScalar er))),
   vector .p66 0x0F389A [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB132PS
     return .simdFloat (.fmaPacked .fmsub .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F389A [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB132PD
     return .simdFloat (.fmaPacked .fmsub .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F389B [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB132SS
     return .simdFloat (.fmaScalar .fmsub .o132 .single (← scalar (floatScalar er))),
   vector .p66 0x0F389B [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB132SD
     return .simdFloat (.fmaScalar .fmsub .o132 .double (← scalar (floatScalar er))),
   vector .p66 0x0F389C [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD132PS
     return .simdFloat (.fmaPacked .fnmadd .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F389C [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD132PD
     return .simdFloat (.fmaPacked .fnmadd .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F389D [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD132SS
     return .simdFloat (.fmaScalar .fnmadd .o132 .single (← scalar (floatScalar er))),
   vector .p66 0x0F389D [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD132SD
     return .simdFloat (.fmaScalar .fnmadd .o132 .double (← scalar (floatScalar er))),
   vector .p66 0x0F389E [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB132PS
     return .simdFloat (.fmaPacked .fnmsub .o132 .single (← packed (floatSource er))),
   vector .p66 0x0F389E [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB132PD
     return .simdFloat (.fmaPacked .fnmsub .o132 .double (← packed (floatSource er))),
   vector .p66 0x0F389F [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB132SS
     return .simdFloat (.fmaScalar .fnmsub .o132 .single (← scalar (floatScalar er))),
   vector .p66 0x0F389F [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB132SD
     return .simdFloat (.fmaScalar .fnmsub .o132 .double (← scalar (floatScalar er)))]

def row0F38Ax : List Line :=
  [vector .p66 0x0F38A0 [evex [] .w0 (.bytes 4)] do  -- VPSCATTERDD
     return .simdMove (.vscatter .b32 .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A0 [evex [] .w1 (.bytes 8)] do  -- VPSCATTERDQ
     return .simdMove (.vscatter .b64 .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A1 [evex [] .w0 (.bytes 4)] do  -- VPSCATTERQD
     return .simdMove (.vscatter .b32 .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A1 [evex [] .w1 (.bytes 8)] do  -- VPSCATTERQQ
     return .simdMove (.vscatter .b64 .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A2 [evex [] .w0 (.bytes 4)] do  -- VSCATTERDPS
     return .simdMove (.vscatter .single .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A2 [evex [] .w1 (.bytes 8)] do  -- VSCATTERDPD
     return .simdMove (.vscatter .double .b32 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A3 [evex [] .w0 (.bytes 4)] do  -- VSCATTERQPS
     return .simdMove (.vscatter .single .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A3 [evex [] .w1 (.bytes 8)] do  -- VSCATTERQPD
     return .simdMove (.vscatter .double .b64 (← length) (← vsib) (← vecReg) (← neededMask)),
   vector .p66 0x0F38A6 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB213PS
     return .simdFloat (.fmaAlternating .fmaddsub .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38A6 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB213PD
     return .simdFloat (.fmaAlternating .fmaddsub .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38A7 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD213PS
     return .simdFloat (.fmaAlternating .fmsubadd .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38A7 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD213PD
     return .simdFloat (.fmaAlternating .fmsubadd .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38A8 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD213PS
     return .simdFloat (.fmaPacked .fmadd .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38A8 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD213PD
     return .simdFloat (.fmaPacked .fmadd .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38A9 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD213SS
     return .simdFloat (.fmaScalar .fmadd .o213 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38A9 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD213SD
     return .simdFloat (.fmaScalar .fmadd .o213 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38AA [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB213PS
     return .simdFloat (.fmaPacked .fmsub .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38AA [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB213PD
     return .simdFloat (.fmaPacked .fmsub .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38AB [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB213SS
     return .simdFloat (.fmaScalar .fmsub .o213 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38AB [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB213SD
     return .simdFloat (.fmaScalar .fmsub .o213 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38AC [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD213PS
     return .simdFloat (.fmaPacked .fnmadd .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38AC [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD213PD
     return .simdFloat (.fmaPacked .fnmadd .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38AD [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD213SS
     return .simdFloat (.fmaScalar .fnmadd .o213 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38AD [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD213SD
     return .simdFloat (.fmaScalar .fnmadd .o213 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38AE [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB213PS
     return .simdFloat (.fmaPacked .fnmsub .o213 .single (← packed (floatSource er))),
   vector .p66 0x0F38AE [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB213PD
     return .simdFloat (.fmaPacked .fnmsub .o213 .double (← packed (floatSource er))),
   vector .p66 0x0F38AF [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB213SS
     return .simdFloat (.fmaScalar .fnmsub .o213 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38AF [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB213SD
     return .simdFloat (.fmaScalar .fnmsub .o213 .double (← scalar (floatScalar er)))]

def row0F38Bx : List Line :=
  [vector .np 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEOPH2PS
     return .simdConvert (.loadSingles .half .odd (← vexLength) (← vecReg) (← mem)),
   vector .p66 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEEPH2PS
     return .simdConvert (.loadSingles .half .even (← vexLength) (← vecReg) (← mem)),
   vector .pF3 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEEBF162PS
     return .simdConvert (.loadSingles .bfloat16 .even (← vexLength) (← vecReg) (← mem)),
   vector .pF2 0x0F38B0 [vex [.avxNeConvert] .w0] do  -- VCVTNEOBF162PS
     return .simdConvert (.loadSingles .bfloat16 .odd (← vexLength) (← vecReg) (← mem)),
   vector .p66 0x0F38B1 [vex [.avxNeConvert] .w0] do  -- VBCSTNESH2PS
     return .simdConvert (.loadSingles .half .broadcast (← vexLength) (← vecReg) (← mem)),
   vector .pF3 0x0F38B1 [vex [.avxNeConvert] .w0] do  -- VBCSTNEBF162PS
     return .simdConvert (.loadSingles .bfloat16 .broadcast (← vexLength) (← vecReg) (← mem)),
   vector .p66 0x0F38B4 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] do  -- VPMADD52LUQ
     return .simdInt (.vpmadd52 .low (← packed vecSource)),
   vector .p66 0x0F38B5 [vex [.avxIfma] .w1, evex [.avx512ifma] .w1 (.full 8)] do  -- VPMADD52HUQ
     return .simdInt (.vpmadd52 .high (← packed vecSource)),
   vector .p66 0x0F38B6 [vex [.avx, .fma] .w0, evex32] do  -- VFMADDSUB231PS
     return .simdFloat (.fmaAlternating .fmaddsub .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38B6 [vex [.avx, .fma] .w1, evex64] do  -- VFMADDSUB231PD
     return .simdFloat (.fmaAlternating .fmaddsub .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38B7 [vex [.avx, .fma] .w0, evex32] do  -- VFMSUBADD231PS
     return .simdFloat (.fmaAlternating .fmsubadd .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38B7 [vex [.avx, .fma] .w1, evex64] do  -- VFMSUBADD231PD
     return .simdFloat (.fmaAlternating .fmsubadd .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38B8 [vex [.avx, .fma] .w0, evex32] do  -- VFMADD231PS
     return .simdFloat (.fmaPacked .fmadd .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38B8 [vex [.avx, .fma] .w1, evex64] do  -- VFMADD231PD
     return .simdFloat (.fmaPacked .fmadd .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38B9 [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMADD231SS
     return .simdFloat (.fmaScalar .fmadd .o231 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38B9 [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMADD231SD
     return .simdFloat (.fmaScalar .fmadd .o231 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38BA [vex [.avx, .fma] .w0, evex32] do  -- VFMSUB231PS
     return .simdFloat (.fmaPacked .fmsub .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38BA [vex [.avx, .fma] .w1, evex64] do  -- VFMSUB231PD
     return .simdFloat (.fmaPacked .fmsub .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38BB [vex [.avx, .fma] .w0, evexScalar32] do  -- VFMSUB231SS
     return .simdFloat (.fmaScalar .fmsub .o231 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38BB [vex [.avx, .fma] .w1, evexScalar64] do  -- VFMSUB231SD
     return .simdFloat (.fmaScalar .fmsub .o231 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38BC [vex [.avx, .fma] .w0, evex32] do  -- VFNMADD231PS
     return .simdFloat (.fmaPacked .fnmadd .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38BC [vex [.avx, .fma] .w1, evex64] do  -- VFNMADD231PD
     return .simdFloat (.fmaPacked .fnmadd .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38BD [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMADD231SS
     return .simdFloat (.fmaScalar .fnmadd .o231 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38BD [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMADD231SD
     return .simdFloat (.fmaScalar .fnmadd .o231 .double (← scalar (floatScalar er))),
   vector .p66 0x0F38BE [vex [.avx, .fma] .w0, evex32] do  -- VFNMSUB231PS
     return .simdFloat (.fmaPacked .fnmsub .o231 .single (← packed (floatSource er))),
   vector .p66 0x0F38BE [vex [.avx, .fma] .w1, evex64] do  -- VFNMSUB231PD
     return .simdFloat (.fmaPacked .fnmsub .o231 .double (← packed (floatSource er))),
   vector .p66 0x0F38BF [vex [.avx, .fma] .w0, evexScalar32] do  -- VFNMSUB231SS
     return .simdFloat (.fmaScalar .fnmsub .o231 .single (← scalar (floatScalar er))),
   vector .p66 0x0F38BF [vex [.avx, .fma] .w1, evexScalar64] do  -- VFNMSUB231SD
     return .simdFloat (.fmaScalar .fnmsub .o231 .double (← scalar (floatScalar er)))]

def row0F38Cx : List Line :=
  [vector .p66 0x0F38C4 [evex [.avx512cd] .w0 (.full 4)] do  -- VPCONFLICTD
     return .simdCompare (.vpconflict .b32 (← unary vecSource)),
   vector .p66 0x0F38C4 [evex [.avx512cd] .w1 (.full 8)] do  -- VPCONFLICTQ
     return .simdCompare (.vpconflict .b64 (← unary vecSource)),
   vector .np 0x0F38C8 [sse [.sha]] do  -- SHA1NEXTE
     let src ← vecMem
     return .crypto (.sha .sha1nexte (← vecReg) src),
   vector .np 0x0F38C9 [sse [.sha]] do  -- SHA1MSG1
     let src ← vecMem
     return .crypto (.sha (.sha1msg .msg1) (← vecReg) src),
   vector .np 0x0F38CA [sse [.sha]] do  -- SHA1MSG2
     let src ← vecMem
     return .crypto (.sha (.sha1msg .msg2) (← vecReg) src),
   vector .np 0x0F38CB [sse [.sha]] do  -- SHA256RNDS2
     let src ← vecMem
     return .crypto (.sha .sha256rnds2 (← vecReg) src),
   vector .pF2 0x0F38CB [vex256 [.sha512, .avx] .w0] do  -- VSHA512RNDS2
     return .crypto (.sha512rnds2 (← vecReg) (← vvvvVec) (← vecRm)),
   vector .np 0x0F38CC [sse [.sha]] do  -- SHA256MSG1
     let src ← vecMem
     return .crypto (.sha (.sha256msg .msg1) (← vecReg) src),
   vector .pF2 0x0F38CC [vex256 [.sha512, .avx] .w0] do  -- VSHA512MSG1
     return .crypto (.sha512msg .msg1 (← vecReg) (← vecRm)),
   vector .np 0x0F38CD [sse [.sha]] do  -- SHA256MSG2
     let src ← vecMem
     return .crypto (.sha (.sha256msg .msg2) (← vecReg) src),
   vector .pF2 0x0F38CD [vex256 [.sha512, .avx] .w0] do  -- VSHA512MSG2
     return .crypto (.sha512msg .msg2 (← vecReg) (← vecRm)),
   vector .p66 0x0F38CF  -- GF2P8MULB
       [sse [.gfni], vex [.gfni, .avx] .w0, evex [.gfni] .w0 .fullMem] do
     return .crypto (.gf2p8mulb (← packed vecMem))]

def row0F38Dx : List Line :=
  [vector .np 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUUD
     return .simdInt (.vpdp .b16 .unsigned .unsigned .wrap (← packed vecSource)),
   vector .p66 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUSD
     return .simdInt (.vpdp .b16 .unsigned .signed .wrap (← packed vecSource)),
   vector .pF3 0x0F38D2 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWSUD
     return .simdInt (.vpdp .b16 .signed .unsigned .wrap (← packed vecSource)),
   vector .np 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUUDS
     return .simdInt (.vpdp .b16 .unsigned .unsigned .saturate (← packed vecSource)),
   vector .p66 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWUSDS
     return .simdInt (.vpdp .b16 .unsigned .signed .saturate (← packed vecSource)),
   vector .pF3 0x0F38D3 [vex [.avxVnniInt16] .w0, evexWhen .avx10Aux .w0 (.full 4)] do  -- VPDPWSUDS
     return .simdInt (.vpdp .b16 .signed .unsigned .saturate (← packed vecSource)),
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 0]  -- AESENCWIDE128KL
     (ignoringOperand (.confidential (.keyLocker .aesencwide128kl))),
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 1]  -- AESDECWIDE128KL
     (ignoringOperand (.confidential (.keyLocker .aesdecwide128kl))),
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 2]  -- AESENCWIDE256KL
     (ignoringOperand (.confidential (.keyLocker .aesencwide256kl))),
   op 0x0F38D8 [.mandatory .pF3, .has .keyLocker, .memory, .digit 3]  -- AESDECWIDE256KL
     (ignoringOperand (.confidential (.keyLocker .aesdecwide256kl))),
   vector .np 0x0F38DA [vex128 [.sm3, .avx] .w0] do  -- VSM3MSG1
     let src ← vecMem
     return .crypto (.sm3 (.msg .msg1) (← vecReg) (← vvvvVec) src),
   vector .p66 0x0F38DA [vex128 [.sm3, .avx] .w0] do  -- VSM3MSG2
     let src ← vecMem
     return .crypto (.sm3 (.msg .msg2) (← vecReg) (← vvvvVec) src),
   vector .pF3 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] do  -- VSM4KEY4
     return .crypto (.sm4 .key4 (← unmasked)),
   vector .pF2 0x0F38DA [vex [.sm4, .avx] .w0, evex [.sm4, .avx10] .w0 .fullMem] do  -- VSM4RNDS4
     return .crypto (.sm4 .rnds4 (← unmasked)),
   vector .p66 0x0F38DB [sse [.aes], vex128 [.aes, .avx] .wig] do  -- AESIMC
     return .crypto (.aesimc (← encoding) (← vecReg) (← vecMem)),
   op 0x0F38DC [.mandatory .pF3, .has .keyLocker, .memory]  -- AESENC128KL
     (ignoringOperand (.confidential (.keyLocker .aesenc128kl))),
   op 0x0F38DC [.mandatory .pF3, .has .keyLocker, .register] do  -- LOADIWKEY
     return .confidential (.keyLocker (.loadiwkey (← vecReg) (← vecRm))),
   vector .p66 0x0F38DC  -- AESENC
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
     return .crypto (.aes .aesenc (← unmasked)),
   op 0x0F38DD [.mandatory .pF3, .has .keyLocker, .memory]  -- AESDEC128KL
     (ignoringOperand (.confidential (.keyLocker .aesdec128kl))),
   vector .p66 0x0F38DD  -- AESENCLAST
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
     return .crypto (.aes .aesenclast (← unmasked)),
   op 0x0F38DE [.mandatory .pF3, .has .keyLocker, .memory]  -- AESENC256KL
     (ignoringOperand (.confidential (.keyLocker .aesenc256kl))),
   vector .p66 0x0F38DE  -- AESDEC
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
     return .crypto (.aes .aesdec (← unmasked)),
   op 0x0F38DF [.mandatory .pF3, .has .keyLocker, .memory]  -- AESDEC256KL
     (ignoringOperand (.confidential (.keyLocker .aesdec256kl))),
   vector .p66 0x0F38DF  -- AESDECLAST
       [sse [.aes], vex128 [.aes, .avx] .wig, vex256 [.vaes] .wig, evex [.vaes] .wig .fullMem] do
     return .crypto (.aes .aesdeclast (← unmasked))]

def row0F38Ex : List Line :=
  [given [.only64] <| vectors .p66 0x0F38E0 16 [vexOrApx [.cmpccxadd] .wig] do  -- CMPccXADD
     return .exchange (.cmpccxadd (← cond) (← opSize32or64) (← mem) (← regGpr) (← vvvvGpr))]

/-- Some Intel processors reject MOVBE with both 66 and REX.W. -/
def row0F38Fx : List Line :=
  [lenient .movbeTwoSizes <|  -- MOVBE
       op 0x0F38F0 [.intel, .mandatory .p66, .noRep, .w .size64, .has .movbe, .memory] do
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
   op 0x0F38F0 [.noRep, .has .movbe, .memory] do  -- MOVBE
     return .move (.movbeLoad (← opSize) (← regGpr) (← rm)),
   ops 0x0F38F0 2 [.mandatory .pF2, .has .sse42] do  -- CRC32
     return .bitOps (.crc32 (← opSizeOrByte) (← regGpr) (← rm)),
   lenient .movbeTwoSizes <|  -- MOVBE
       op 0x0F38F1 [.intel, .mandatory .p66, .noRep, .w .size64, .has .movbe, .memory] do
     return .move (← movbeStore (← opSize)),
   op 0x0F38F1 [.noRep, .has .movbe, .memory] do return .move (← movbeStore (← opSize)),  -- MOVBE
   vector .np 0x0F38F2 [vexOrApx [.bmi1] .wig] do  -- ANDN
     return .bitOps (.andn (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm) (← flagEffect)),
   given [.digit 1] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSR
     return .bitOps (.bls .blsr (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
   given [.digit 2] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSMSK
     return .bitOps (.bls .blsmsk (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
   given [.digit 3] <| vector .np 0x0F38F3 [vexOrApx [.bmi1] .wig] do  -- BLSI
     return .bitOps (.bls .blsi (← opSize32or64) (← vvvvGpr) (← rm) (← flagEffect)),
   vector .np 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- BZHI
     return .bitOps (.bzhi (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr) (← flagEffect)),
   op 0x0F38F5 [.mandatory .p66, .memory, .has .cetSs] do  -- WRUSS
     return .cet (.wruss (← opSize32or64) (← mem) (← regGpr)),
   vector .pF3 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- PEXT
     return .bitOps (.pext (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
   vector .pF2 0x0F38F5 [vexOrApx [.bmi2] .wig] do  -- PDEP
     return .bitOps (.pdep (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
   op 0x0F38F6 [.mandatory .p66, .has .adx] do  -- ADCX
     return .arithmetic (.adx .adcx (← opSize32or64) (.inPlace (← regGpr)) (← rm)),
   op 0x0F38F6 [.mandatory .pF3, .has .adx] do  -- ADOX
     return .arithmetic (.adx .adox (← opSize32or64) (.inPlace (← regGpr)) (← rm)),
   op 0x0F38F6 [.mandatory .np, .memory, .has .cetSs] do  -- WRSS
     return .cet (.wrss (← opSize32or64) (← mem) (← regGpr)),
   vector .pF2 0x0F38F6 [vexOrApx [.bmi2] .wig] do  -- MULX
     return .arithmetic (.mulx (← opSize32or64) (← regGpr) (← vvvvGpr) (← rm)),
   vector .np 0x0F38F7 [vexOrApx [.bmi1] .wig] do  -- BEXTR
     return .bitOps (.bextr (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr) (← flagEffect)),
   vector .p66 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SHLX
     return .shift (.shiftx .shl (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
   vector .pF3 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SARX
     return .shift (.shiftx .sar (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
   vector .pF2 0x0F38F7 [vexOrApx [.bmi2] .wig] do  -- SHRX
     return .shift (.shiftx .shr (← opSize32or64) (← regGpr) (← rm) (← vvvvGpr)),
   op 0x0F38F8 [.mandatory .p66, .has .movdir64b] do  -- MOVDIR64B
     return .move (.movdir64b (← regGpr) (← mem)),
   op 0x0F38F8 [.mandatory .pF2, .memory, .has .enqcmd] do  -- ENQCMD
     return .move (.enqcmd .enqcmd (← regGpr) (← mem)),
   op 0x0F38F8 [.mandatory .pF3, .memory, .has .enqcmd] do  -- ENQCMDS
     return .move (.enqcmd .enqcmds (← regGpr) (← mem)),
   op 0x0F38F8 [.only64, .mandatory .pF2, .register, .has .userMsr] do  -- URDMSR
     return .system (.urdmsr (← rmGpr) (← regSource)),
   op 0x0F38F8 [.only64, .mandatory .pF3, .register, .has .userMsr] do  -- UWRMSR
     let src ← rmGpr
     return .system (.uwrmsr (← regSource) src),
   op 0x0F38F9 [.mandatory .np, .has .movdiri] do  -- MOVDIRI
     return .move (.movdiri (← opSize32or64) (← mem) (← regGpr)),
   op 0x0F38FA [.mandatory .pF3, .has .keyLocker, .register]  -- ENCODEKEY128
     (ignoringOperand (.confidential (.keyLocker .encodekey128))),
   op 0x0F38FB [.mandatory .pF3, .has .keyLocker, .register]  -- ENCODEKEY256
     (ignoringOperand (.confidential (.keyLocker .encodekey256))),
   op 0x0F38FC [.mandatory .np, .has .raoInt] do  -- AADD
     return .exchange (.rao .aadd (← opSize32or64) (← mem) (← regGpr)),
   op 0x0F38FC [.mandatory .p66, .has .raoInt] do  -- AAND
     return .exchange (.rao .aand (← opSize32or64) (← mem) (← regGpr)),
   op 0x0F38FC [.mandatory .pF2, .has .raoInt] do  -- AOR
     return .exchange (.rao .aor (← opSize32or64) (← mem) (← regGpr)),
   op 0x0F38FC [.mandatory .pF3, .has .raoInt] do  -- AXOR
     return .exchange (.rao .axor (← opSize32or64) (← mem) (← regGpr))]

def map0F38Lines : List Line :=
  row0F380x ++ row0F381x ++ row0F382x ++ row0F383x ++ row0F384x ++ row0F385x ++ row0F386x ++
  row0F387x ++ row0F388x ++ row0F389x ++ row0F38Ax ++ row0F38Bx ++ row0F38Cx ++ row0F38Dx ++
  row0F38Ex ++ row0F38Fx

end X86.Decode
