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
public import X86.Decode.SystemField

/-! Opcodes after 0F. SDM 2D Table A-3.

Modified from the data files of Intel XED, Copyright (c) 2016-2024 Intel Corporation (NOTICE). -/

@[expose] public section
namespace X86.Decode
open Insn DecodeM Field

def row0F0x : List Line :=
  [op 0x0F00 [.digit 0] do return .system (.sldt (← regMem16)),  -- SLDT
   op 0x0F00 [.digit 1] do return .system (.str (← regMem16)),  -- STR
   op 0x0F00 [.digit 2] do return .privileged (.lldt (← rm)),  -- LLDT
   op 0x0F00 [.digit 3] do return .privileged (.ltr (← rm)),  -- LTR
   op 0x0F00 [.digit 4] do return .segment (.verr (← rm)),  -- VERR
   op 0x0F00 [.locked, .memory, .digit 5] do  -- VERW
     amdMayIgnore .lockedVerw .lock
     return .segment (.verw (← rm)),
   op 0x0F00 [.digit 5] do return .segment (.verw (← rm)),  -- VERW
   op 0x0F00 [.only64, .mandatory .pF2, .digit 6, .has .lkgs] do  -- LKGS
     return .privileged (.lkgs (← rm)),
   op 0x0F01 [.memory, .digit 0] do return .system (.sgdt (← tableOpSize) (← mem)),  -- SGDT
   op 0x0F01 [.memory, .digit 1] do return .system (.sidt (← tableOpSize) (← mem)),  -- SIDT
   op 0x0F01 [.memory, .digit 2] do return .privileged (.lgdt (← tableOpSize) (← mem)),  -- LGDT
   op 0x0F01 [.memory, .digit 3] do return .privileged (.lidt (← tableOpSize) (← mem)),  -- LIDT
   op 0x0F01 [.digit 4] do return .system (.smsw (← regMem16)),  -- SMSW
   op 0x0F01 [.mandatory .pF3, .memory, .digit 5, .has .cetSs] do  -- RSTORSSP
     return .cet (.rstorssp (← mem)),
   op 0x0F01 [.digit 6] do return .privileged (.lmsw (← rm)),  -- LMSW
   op 0x0F01 [.memory, .digit 7] do return .privileged (.invlpg (← mem)),  -- INVLPG
   op 0x0F01 [.mandatory .np, .modrm 0xC0, .has .vmx] (pure (.vmx .enclv)),  -- ENCLV
   op 0x0F01 [.mandatory .np, .modrm 0xC1, .has .vmx] (pure (.vmx .vmcall)),  -- VMCALL
   op 0x0F01 [.modrm 0xC1, .has .hypervisor] unmodelled,  -- VMCALL is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xC2, .has .vmx] (pure (.vmx .vmlaunch)),  -- VMLAUNCH
   op 0x0F01 [.mandatory .np, .modrm 0xC3, .has .vmx] (pure (.vmx .vmresume)),  -- VMRESUME
   op 0x0F01 [.mandatory .np, .modrm 0xC4, .has .vmx] (pure (.vmx .vmxoff)),  -- VMXOFF
   op 0x0F01 [.mandatory .np, .modrm 0xC5, .has .pconfig]  -- PCONFIG
     (pure (.confidential .pconfig)),
   op 0x0F01 [.mandatory .np, .modrm 0xC6, .has .wrmsrns] (pure (.privileged .wrmsrns)),  -- WRMSRNS
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xC6, .has .msrlist]  -- RDMSRLIST
     (pure (.privileged .rdmsrlist)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xC6, .has .msrlist]  -- WRMSRLIST
     (pure (.privileged .wrmsrlist)),
   op 0x0F01 [.only64, .mandatory .np, .modrm 0xC7, .has .pbndkb]  -- PBNDKB
     (pure (.confidential .pbndkb)),
   op 0x0F01 [.mandatory .np, .modrm 0xC8, .has .monitor] do  -- MONITOR
     return .wait (.monitor (← dataSeg) (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .monitor] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xC9, .has .mwait] (pure (.wait .mwait)),  -- MWAIT
   op 0x0F01 [.mandatory .np, .modrm 0xCA, .has .smap] (pure (.privileged .clac)),  -- CLAC
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xCA, .has .fred]  -- ERETS
     (pure (.privileged .erets)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xCA, .has .fred]  -- ERETU
     (pure (.privileged .eretu)),
   op 0x0F01 [.mandatory .np, .modrm 0xCB, .has .smap] (pure (.privileged .stac)),  -- STAC
   lenient .tdcallInGuest <|  -- TDCALL
       op 0x0F01 [.intel, .mandatory .p66, .modrm 0xCC, .has .hypervisor]
     (pure (.confidential .tdcall)),
   op 0x0F01 [.mandatory .p66, .modrm 0xCC, .has .vmx] (pure (.confidential .tdcall)),  -- TDCALL
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCD, .has .vmx] (pure (.vmx .seamret)),  -- SEAMRET
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCE, .has .vmx] (pure (.vmx .seamops)),  -- SEAMOPS
   op 0x0F01 [.only64, .mandatory .p66, .modrm 0xCF, .has .vmx]  -- SEAMCALL
     (pure (.vmx .seamcall)),
   op 0x0F01 [.mandatory .np, .modrm 0xCF, .has .sgx] (pure (.confidential .encls)),  -- ENCLS
   op 0x0F01 [.mandatory .np, .modrm 0xD0, .has .xsave] (pure (.state .xgetbv)),  -- XGETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD1, .has .xsave] (pure (.state .xsetbv)),  -- XSETBV
   op 0x0F01 [.mandatory .np, .modrm 0xD4, .has .vmx] (pure (.vmx .vmfunc)),  -- VMFUNC
   op 0x0F01 [.modrm 0xD4, .has .hypervisor] unmodelled,  -- VMFUNC is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xD5, .has .rtm] (pure (.tsx .xend)),  -- XEND
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .rtm] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD6, .has .hle] (pure (.tsx .xtest)),  -- XTEST
   op 0x0F01 [.mandatory .np, .modrm 0xD7, .has .sgx] (pure (.confidential .enclu)),  -- ENCLU
   op 0x0F01 [.mandatory .np, .modrm 0xD8, .has .svm] do  -- VMRUN
     return .svm (.vmrun (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF2, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.mandatory .pF3, .modrm 0xD9, .has .svm] (pure (.svm .vmmcall)),  -- VMMCALL
   op 0x0F01 [.modrm 0xD9, .has .hypervisor] unmodelled,  -- VMMCALL is left to the hypervisor.
   op 0x0F01 [.mandatory .np, .modrm 0xDA, .has .svm] do  -- VMLOAD
     return .svm (.vmload (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xDB, .has .svm] do  -- VMSAVE
     return .svm (.vmsave (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svm] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .svmLock] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDC, .has .skinit] (pure (.svm .stgi)),  -- STGI
   op 0x0F01 [.mandatory .np, .modrm 0xDD, .has .svm] (pure (.svm .clgi)),  -- CLGI
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .skinit] (pure (.svm .skinit)),  -- SKINIT
   lenient .skinitWithSvmLock <| op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svmLock]  -- SKINIT
     (pure (.svm .skinit)),
   op 0x0F01 [.mandatory .np, .modrm 0xDE, .has .svm] (pure (.svm .skinit)),  -- SKINIT
   op 0x0F01 [.mandatory .np, .modrm 0xDF, .has .svm] do  -- INVLPGA
     return .privileged (.invlpga (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xE8, .has .serialize]  -- SERIALIZE
     (pure (.cache .serialize)),
   op 0x0F01 [.mandatory .pF2, .modrm 0xE8, .has .tsxLdtrk] (pure (.tsx .xsusldtrk)),  -- XSUSLDTRK
   op 0x0F01 [.mandatory .pF3, .modrm 0xE8, .has .cetSs] (pure (.cet .setssbsy)),  -- SETSSBSY
   op 0x0F01 [.mandatory .pF2, .modrm 0xE9, .has .tsxLdtrk] (pure (.tsx .xresldtrk)),  -- XRESLDTRK
   op 0x0F01 [.mandatory .pF3, .modrm 0xEA, .has .cetSs] (pure (.cet .saveprevssp)),  -- SAVEPREVSSP
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEC, .has .uintr] (pure (.uintr .uiret)),  -- UIRET
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xED, .has .uintr]  -- TESTUI
     (pure (.uintr .testui)),
   op 0x0F01 [.mandatory .np, .modrm 0xEE, .has .pku] (pure (.system .rdpkru)),  -- RDPKRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEE, .has .uintr] (pure (.uintr .clui)),  -- CLUI
   op 0x0F01 [.mandatory .np, .modrm 0xEF, .has .pku] (pure (.system .wrpkru)),  -- WRPKRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xEF, .has .uintr] (pure (.uintr .stui)),  -- STUI
   op 0x0F01 [.only64, .modrm 0xF8] (pure (.privileged .swapgs)),  -- SWAPGS
   op 0x0F01 [.modrm 0xF9, .has .rdtscp] (pure (.system .rdtscp)),  -- RDTSCP
   op 0x0F01 [.mandatory .pF3, .modrm 0xFA, .has .mcommit] (pure (.cache .mcommit)),  -- MCOMMIT
   op 0x0F01 [.mandatory .np, .modrm 0xFA, .has .monitorx] do  -- MONITORX
     return .wait (.monitorx (← dataSeg) (← addressSize)),
   op 0x0F01 [.mandatory .np, .modrm 0xFB, .has .monitorx] (pure (.wait .mwaitx)),  -- MWAITX
   op 0x0F01 [.noRep, .modrm 0xFC, .has .clzero] do  -- CLZERO
     return .cache (.clzero (← dataSeg) (← addressSize)),
   op 0x0F01 [.noRep, .modrm 0xFD, .has .rdpru] (pure (.system .rdpru)),  -- RDPRU
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFD, .has .rmpquery]  -- RMPQUERY
     (pure (.confidential (.snp .rmpquery))),
   op 0x0F01 [.only64, .mandatory .pF2, .modrm 0xFD, .has .rmpread]  -- RMPREAD
     (pure (.confidential (.snp .rmpread))),
   op 0x0F01 [.mandatory .np, .modrm 0xFE, .has .invlpgb] do  -- INVLPGB
     return .privileged (.invlpgb (← addressSize)),
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFE, .has .snp]  -- RMPADJUST
     (pure (.confidential (.snp .rmpadjust))),
   op 0x0F01 [.not64, .locked, .mandatory .pF2, .modrm 0xFE, .has .snp] do  -- RMPUPDATE
     amdMayIgnore .lockedRmpupdate .lock
     return .confidential (.snp .rmpupdate),
   op 0x0F01 [.mandatory .pF2, .modrm 0xFE, .has .snp]  -- RMPUPDATE
     (pure (.confidential (.snp .rmpupdate))),
   op 0x0F01 [.mandatory .np, .modrm 0xFF, .has .invlpgb] (pure (.privileged .tlbsync)),  -- TLBSYNC
   op 0x0F01 [.only64, .mandatory .pF3, .modrm 0xFF, .has .snp]  -- PSMASH
     (pure (.confidential (.snp .psmash))),
   op 0x0F01 [.mandatory .pF2, .modrm 0xFF, .has .snp] do  -- PVALIDATE
     return .confidential (.pvalidate (← dataSeg) (← addressSize)),
   op 0x0F02 [] do return .segment (.lar (← opSize) (← regGpr) (← rm)),  -- LAR
   op 0x0F03 [] do return .segment (.lsl (← opSize) (← regGpr) (← rm)),  -- LSL
   op 0x0F05 [.only64] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F05 [.amd] (pure (.far .syscall)),  -- SYSCALL
   op 0x0F06 [] (pure (.privileged .clts)),  -- CLTS
   op 0x0F07 [.only64] do return .privileged (.sysret (← opSize32or64)),  -- SYSRET
   op 0x0F07 [.amd, .not64] (pure (.privileged (.sysret .b32))),  -- SYSRET
   op 0x0F08 [] (pure (.privileged .invd)),  -- INVD
   op 0x0F09 [.mandatory .pF2, .has .wbnoinvd] (pure (.privileged .repneWbinvd)),  -- WBINVD
   op 0x0F09 [.mandatory .pF3, .has .wbnoinvd] (pure (.privileged .wbnoinvd)),  -- WBNOINVD
   op 0x0F09 [] (pure (.privileged .wbinvd)),  -- WBINVD
   op 0x0F0B [] (pure (.move .ud2)),  -- UD2
   op 0x0F0D [.memory, .digit 1] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   op 0x0F0D [.memory, .digit 3] do return .cache (.prefetch .w (← mem)),  -- PREFETCHW
   -- AMD refuses the register form.
   op 0x0F0D [.amd, .register] (pure (.move .ud2)),
   op 0x0F0D [.memory] do return .cache (.prefetch .none (← mem)),  -- PREFETCH
   op 0x0F0D [.register] (ignoringOperand (.move .nop))]  -- NOP

def row0F1x : List Line :=
  [vector .np 0x0F10 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.mov .unaligned .single (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F10 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.mov .unaligned .double (← form masking) (← vecReg) (← vecMem)),
   given [.register] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalar .b32 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF3 0x0F10 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalarLoad .b32 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalar .b64 (← merged masking vecReg vecRm)),
   given [.memory] <| vector .pF2 0x0F10 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalarLoad .b64 (← scalarForm masking) (← vecReg) (← mem)),
   given [.register] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.mov .unaligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .np 0x0F11 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVUPS
     return .simdMove (.movStore .unaligned .single (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.mov .unaligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F11 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVUPD
     return .simdMove (.movStore .unaligned .double (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalar .b32 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF3 0x0F11 [sse [.sse], vexAvx, evexScalar32] do  -- MOVSS
     return .simdMove (.movScalarStore .b32 (← scalarForm mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalar .b64 (← merged masking vecRm vecReg)),
   given [.memory] <| vector .pF2 0x0F11 [sse [.sse2], vexAvx, evexScalar64] do  -- MOVSD
     return .simdMove (.movScalarStore .b64 (← scalarForm mergeMask) (← mem) (← vecReg)),
   vector .np 0x0F12 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS MOVHLPS
     return .simdMove (.movHalf .single .low (← mergeInto vecMem)),
   given [.memory] <| vector .p66 0x0F12  -- MOVLPD
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movHalf .double .low (← mergeInto vecMem)),
   vector .pF3 0x0F12 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSLDUP
     return .simdMove (.duplicateHalf .low (← unary vecMem)),
   vector .pF2 0x0F12 [sse [.sse3], vexAvx, evex [] .w1 .movddup] do  -- MOVDDUP
     return .simdMove (.movddup (← unary vecMem)),
   vector .np 0x0F13 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVLPS
     return .simdMove (.movHalfStore .single .low (← encoding) (← mem) (← vecReg)),
   vector .p66 0x0F13 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVLPD
     return .simdMove (.movHalfStore .double .low (← encoding) (← mem) (← vecReg)),
   vector .np 0x0F14 [sse [.sse], vexAvx, evex32] do  -- UNPCKLPS
     return .simdShuffle (.unpck .low .single (.vec (← packed vecSource))),
   vector .p66 0x0F14 [sse [.sse2], vexAvx, evex64] do  -- UNPCKLPD
     return .simdShuffle (.unpck .low .double (.vec (← packed vecSource))),
   vector .np 0x0F15 [sse [.sse], vexAvx, evex32] do  -- UNPCKHPS
     return .simdShuffle (.unpck .high .single (.vec (← packed vecSource))),
   vector .p66 0x0F15 [sse [.sse2], vexAvx, evex64] do  -- UNPCKHPD
     return .simdShuffle (.unpck .high .double (.vec (← packed vecSource))),
   vector .np 0x0F16 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS MOVLHPS
     return .simdMove (.movHalf .single .high (← mergeInto vecMem)),
   given [.memory] <| vector .p66 0x0F16  -- MOVHPD
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movHalf .double .high (← mergeInto vecMem)),
   vector .pF3 0x0F16 [sse [.sse3], vexAvx, evex [] .w0 .fullMem] do  -- MOVSHDUP
     return .simdMove (.duplicateHalf .high (← unary vecMem)),
   vector .np 0x0F17 [sse [.sse], vexAvx128, evex128 [] .w0 (.bytes 8)] do  -- MOVHPS
     return .simdMove (.movHalfStore .single .high (← encoding) (← mem) (← vecReg)),
   vector .p66 0x0F17 [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do  -- MOVHPD
     return .simdMove (.movHalfStore .double .high (← encoding) (← mem) (← vecReg)),
   op 0x0F18 [.memory, .digit 0] do return .cache (.prefetch .nta (← mem)),  -- PREFETCHNTA
   op 0x0F18 [.memory, .digit 1] do return .cache (.prefetch .t0 (← mem)),  -- PREFETCHT0
   op 0x0F18 [.memory, .digit 2] do return .cache (.prefetch .t1 (← mem)),  -- PREFETCHT1
   op 0x0F18 [.memory, .digit 3] do return .cache (.prefetch .t2 (← mem)),  -- PREFETCHT2
   op 0x0F18 [.memory, .digit 4, .has .movrs] do  -- PREFETCHRST2
     return .cache (.prefetch .rst2 (← mem)),
   op 0x0F18 [.memory, .digit 6] do return .cache (.prefetch .it1 (← mem)),  -- PREFETCHIT1
   op 0x0F18 [.memory, .digit 7] do return .cache (.prefetch .it0 (← mem)),  -- PREFETCHIT0
   op 0x0F1C [.mandatory .np, .memory, .digit 0, .has .cldemote] do  -- CLDEMOTE
     return .cache (.cldemote (← mem)),
   op 0x0F1E [.mandatory .pF3, .register, .digit 1] do  -- RDSSP
     return .cet (.rdssp (← opSize32or64) (← rmGpr)),
   op 0x0F1E [.mandatory .pF3, .modrm 0xFA] (pure (.cet .endbr64)),  -- ENDBR64
   op 0x0F1E [.mandatory .pF3, .modrm 0xFB] (pure (.cet .endbr32)),  -- ENDBR32
   -- What 0F 18 to 0F 1F mean when no line above claims them.
   ops 0x0F18 8 [] (ignoringOperand (.move .nop))]  -- NOP

def row0F2x : List Line :=
  [op 0x0F20 [] do return .privileged (.movFromCr (← rmGpr) (← controlReg)),  -- MOV
   op 0x0F21 [] do return .privileged (.movFromDr (← rmGpr) (← debugReg)),  -- MOV
   op 0x0F22 [] do return .privileged (.movToCr (← controlReg) (← rmGpr)),  -- MOV
   op 0x0F23 [] do return .privileged (.movToDr (← debugReg) (← rmGpr)),  -- MOV
   vector .np 0x0F28 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.mov .aligned .single (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F28 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.mov .aligned .double (← form masking) (← vecReg) (← vecMem)),
   given [.register] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.mov .aligned .single (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .np 0x0F29 [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVAPS
     return .simdMove (.movStore .aligned .single (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.mov .aligned .double (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F29 [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVAPD
     return .simdMove (.movStore .aligned .double (← form mergeMask) (← mem) (← vecReg)),
   vector .np 0x0F2A [sse [.sse]] do  -- CVTPI2PS
     return .simdConvert (.fromMmx .single (← vecReg) (← mmxMem)),
   vector .p66 0x0F2A [sse [.sse2]] do  -- CVTPI2PD
     return .simdConvert (.fromMmx .double (← vecReg) (← mmxMem)),
   vector .pF3 0x0F2A  -- CVTSI2SS
       [sse [.sse], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .single),
   vector .pF2 0x0F2A  -- CVTSI2SD
       [sse [.sse2], vexAvx, evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .signed .double),
   vector .np 0x0F2B [sse [.sse], vexAvx, evex [] .w0 .fullMem] do  -- MOVNTPS
     return .simdMove (.movntp .single (← form (pure ())) (← mem) (← vecReg)),
   vector .p66 0x0F2B [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVNTPD
     return .simdMove (.movntp .double (← form (pure ())) (← mem) (← vecReg)),
   vector .pF3 0x0F2B [sse [.sse4a]] do  -- MOVNTSS
     return .simdMove (.movntScalar .b32 (← mem) (← vecReg)),
   vector .pF2 0x0F2B [sse [.sse4a]] do  -- MOVNTSD
     return .simdMove (.movntScalar .b64 (← mem) (← vecReg)),
   vector .np 0x0F2C [sse [.sse]] do  -- CVTTPS2PI
     return .simdConvert (.toMmx .truncated .single (← mmxReg) (← vecMem)),
   vector .p66 0x0F2C [sse [.sse2]] do  -- CVTTPD2PI
     return .simdConvert (.toMmx .truncated .double (← mmxReg) (← vecMem)),
   vector .pF3 0x0F2C [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTTSS2SI
     return .simdConvert
       (.toGpr .truncated .single .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .pF2 0x0F2C [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTTSD2SI
     return .simdConvert
       (.toGpr .truncated .double .signed (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .np 0x0F2D [sse [.sse]] do  -- CVTPS2PI
     return .simdConvert (.toMmx .rounded .single (← mmxReg) (← vecMem)),
   vector .p66 0x0F2D [sse [.sse2]] do  -- CVTPD2PI
     return .simdConvert (.toMmx .rounded .double (← mmxReg) (← vecMem)),
   vector .pF3 0x0F2D [sse [.sse], vexAvx, evexScalar [] .wig (.bytes 4)] do  -- CVTSS2SI
     return .simdConvert
       (.toGpr .rounded .single .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .pF2 0x0F2D [sse [.sse2], vexAvx, evexScalar [] .wig (.bytes 8)] do  -- CVTSD2SI
     return .simdConvert
       (.toGpr .rounded .double .signed (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .np 0x0F2E [sse [.sse], vexAvx, evexScalar32] do  -- UCOMISS
     return .simdFloat (.comis .quiet .single (← vecReg) (← scalarSource sae)),
   vector .p66 0x0F2E [sse [.sse2], vexAvx, evexScalar64] do  -- UCOMISD
     return .simdFloat (.comis .quiet .double (← vecReg) (← scalarSource sae)),
   vector .pF3 0x0F2E [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VUCOMXSS
     checkComxLength
     return .simdFloat (.vcomx .quiet .single (← vecReg) (← floatScalar sae)),
   vector .pF2 0x0F2E [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VUCOMXSD
     checkComxLength
     return .simdFloat (.vcomx .quiet .double (← vecReg) (← floatScalar sae)),
   vector .np 0x0F2F [sse [.sse], vexAvx, evexScalar32] do  -- COMISS
     return .simdFloat (.comis .signaling .single (← vecReg) (← scalarSource sae)),
   vector .p66 0x0F2F [sse [.sse2], vexAvx, evexScalar64] do  -- COMISD
     return .simdFloat (.comis .signaling .double (← vecReg) (← scalarSource sae)),
   vector .pF3 0x0F2F [evexWhen .avx10v2 .w0 (.bytes 4)] do  -- VCOMXSS
     checkComxLength
     return .simdFloat (.vcomx .signaling .single (← vecReg) (← floatScalar sae)),
   vector .pF2 0x0F2F [evexWhen .avx10v2 .w1 (.bytes 8)] do  -- VCOMXSD
     checkComxLength
     return .simdFloat (.vcomx .signaling .double (← vecReg) (← floatScalar sae))]

def row0F3x : List Line :=
  [op 0x0F30 [] (pure (.privileged .wrmsr)),  -- WRMSR
   op 0x0F31 [] (pure (.system .rdtsc)),  -- RDTSC
   op 0x0F32 [] (pure (.privileged .rdmsr)),  -- RDMSR
   op 0x0F33 [] (pure (.system .rdpmc)),  -- RDPMC
   op 0x0F34 [.has .sep] (pure (.far .sysenter)),  -- SYSENTER
   op 0x0F35 [.has .sep] do return .privileged (.sysexit (← opSize32or64)),  -- SYSEXIT
   op 0x0F37 [.mandatory .np, .has .smx] (pure (.confidential .getsec))]  -- GETSEC

def row0F4x : List Line :=
  [ops 0x0F40 16 [.has .cmov] do  -- CMOVcc
     return .move (.cmovcc (← cond) (← opSize) (.inPlace (← regGpr)) (← rm)),
   vector .np 0x0F41 [vex256 [.avx512f] .w0] do  -- KANDW
     return .opmask (.binary .kand .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDQ
     return .opmask (.binary .kand .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F41 [vex256 [.avx512dq] .w0] do  -- KANDB
     return .opmask (.binary .kand .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F41 [vex256 [.avx512bw] .w1] do  -- KANDD
     return .opmask (.binary .kand .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F42 [vex256 [.avx512f] .w0] do  -- KANDNW
     return .opmask (.binary .kandn .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDNQ
     return .opmask (.binary .kandn .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F42 [vex256 [.avx512dq] .w0] do  -- KANDNB
     return .opmask (.binary .kandn .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F42 [vex256 [.avx512bw] .w1] do  -- KANDND
     return .opmask (.binary .kandn .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F44 [vex128 [.avx512f] .w0] do  -- KNOTW
     return .opmask (.knot .b16 (← maskReg) (← maskRm)),
   vector .np 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTQ
     return .opmask (.knot .b64 (← maskReg) (← maskRm)),
   vector .p66 0x0F44 [vex128 [.avx512dq] .w0] do  -- KNOTB
     return .opmask (.knot .b8 (← maskReg) (← maskRm)),
   vector .p66 0x0F44 [vex128 [.avx512bw] .w1] do  -- KNOTD
     return .opmask (.knot .b32 (← maskReg) (← maskRm)),
   vector .np 0x0F45 [vex256 [.avx512f] .w0] do  -- KORW
     return .opmask (.binary .kor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORQ
     return .opmask (.binary .kor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F45 [vex256 [.avx512dq] .w0] do  -- KORB
     return .opmask (.binary .kor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F45 [vex256 [.avx512bw] .w1] do  -- KORD
     return .opmask (.binary .kor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F46 [vex256 [.avx512f] .w0] do  -- KXNORW
     return .opmask (.binary .kxnor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORQ
     return .opmask (.binary .kxnor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F46 [vex256 [.avx512dq] .w0] do  -- KXNORB
     return .opmask (.binary .kxnor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F46 [vex256 [.avx512bw] .w1] do  -- KXNORD
     return .opmask (.binary .kxnor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F47 [vex256 [.avx512f] .w0] do  -- KXORW
     return .opmask (.binary .kxor .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORQ
     return .opmask (.binary .kxor .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F47 [vex256 [.avx512dq] .w0] do  -- KXORB
     return .opmask (.binary .kxor .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F47 [vex256 [.avx512bw] .w1] do  -- KXORD
     return .opmask (.binary .kxor .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDW
     return .opmask (.binary .kadd .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDQ
     return .opmask (.binary .kadd .b64 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4A [vex256 [.avx512dq] .w0] do  -- KADDB
     return .opmask (.binary .kadd .b8 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4A [vex256 [.avx512bw] .w1] do  -- KADDD
     return .opmask (.binary .kadd .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4B [vex256 [.avx512bw] .w0] do  -- KUNPCKWD
     return .opmask (.kunpck .b16 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .np 0x0F4B [vex256 [.avx512bw] .w1] do  -- KUNPCKDQ
     return .opmask (.kunpck .b32 (← maskReg) (← vvvvMask) (← maskRm)),
   vector .p66 0x0F4B [vex256 [.avx512f] .w0] do  -- KUNPCKBW
     return .opmask (.kunpck .b8 (← maskReg) (← vvvvMask) (← maskRm))]

def row0F5x : List Line :=
  [vector .np 0x0F50 [sse [.sse], vexAvx] do  -- MOVMSKPS
     return .simdMove (.movmsk .b32 (← form invalid) (← regGpr) (← vecRm)),
   vector .p66 0x0F50 [sse [.sse2], vexAvx] do  -- MOVMSKPD
     return .simdMove (.movmsk .b64 (← form invalid) (← regGpr) (← vecRm)),
   vector .np 0x0F51 [sse [.sse], vexAvx, evex32] do  -- SQRTPS
     return .simdFloat (.sqrtPacked .single (← unary (floatSource er))),
   vector .p66 0x0F51 [sse [.sse2], vexAvx, evex64] do  -- SQRTPD
     return .simdFloat (.sqrtPacked .double (← unary (floatSource er))),
   vector .pF3 0x0F51 [sse [.sse], vexAvx, evexScalar32] do  -- SQRTSS
     return .simdFloat (.sqrtScalar .single (← scalar (floatScalar er))),
   vector .pF2 0x0F51 [sse [.sse2], vexAvx, evexScalar64] do  -- SQRTSD
     return .simdFloat (.sqrtScalar .double (← scalar (floatScalar er))),
   vector .np 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTPS
     return .simdMath (.estimatePacked .rsqrt (← unary invalid)),
   vector .pF3 0x0F52 [sse [.sse], vexAvx] do  -- RSQRTSS
     return .simdMath (.estimateScalar .rsqrt (← scalar invalid)),
   vector .np 0x0F53 [sse [.sse], vexAvx] do  -- RCPPS
     return .simdMath (.estimatePacked .rcp (← unary invalid)),
   vector .pF3 0x0F53 [sse [.sse], vexAvx] do  -- RCPSS
     return .simdMath (.estimateScalar .rcp (← scalar invalid)),
   vector .np 0x0F54 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDPS
     return .simdInt (.floatLogic .and .single (← packed vecSource)),
   vector .p66 0x0F54 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDPD
     return .simdInt (.floatLogic .and .double (← packed vecSource)),
   vector .np 0x0F55 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ANDNPS
     return .simdInt (.floatLogic .andn .single (← packed vecSource)),
   vector .p66 0x0F55 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ANDNPD
     return .simdInt (.floatLogic .andn .double (← packed vecSource)),
   vector .np 0x0F56 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- ORPS
     return .simdInt (.floatLogic .or .single (← packed vecSource)),
   vector .p66 0x0F56 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- ORPD
     return .simdInt (.floatLogic .or .double (← packed vecSource)),
   vector .np 0x0F57 [sse [.sse], vexAvx, evex [.avx512dq] .w0 (.full 4)] do  -- XORPS
     return .simdInt (.floatLogic .xor .single (← packed vecSource)),
   vector .p66 0x0F57 [sse [.sse2], vexAvx, evex [.avx512dq] .w1 (.full 8)] do  -- XORPD
     return .simdInt (.floatLogic .xor .double (← packed vecSource)),
   vector .np 0x0F58 [sse [.sse], vexAvx, evex32] do  -- ADDPS
     return .simdFloat (.packed .add .single (← packed (floatSource er))),
   vector .p66 0x0F58 [sse [.sse2], vexAvx, evex64] do  -- ADDPD
     return .simdFloat (.packed .add .double (← packed (floatSource er))),
   vector .pF3 0x0F58 [sse [.sse], vexAvx, evexScalar32] do  -- ADDSS
     return .simdFloat (.scalar .add .single (← scalar (floatScalar er))),
   vector .pF2 0x0F58 [sse [.sse2], vexAvx, evexScalar64] do  -- ADDSD
     return .simdFloat (.scalar .add .double (← scalar (floatScalar er))),
   vector .np 0x0F59 [sse [.sse], vexAvx, evex32] do  -- MULPS
     return .simdFloat (.packed .mul .single (← packed (floatSource er))),
   vector .p66 0x0F59 [sse [.sse2], vexAvx, evex64] do  -- MULPD
     return .simdFloat (.packed .mul .double (← packed (floatSource er))),
   vector .pF3 0x0F59 [sse [.sse], vexAvx, evexScalar32] do  -- MULSS
     return .simdFloat (.scalar .mul .single (← scalar (floatScalar er))),
   vector .pF2 0x0F59 [sse [.sse2], vexAvx, evexScalar64] do  -- MULSD
     return .simdFloat (.scalar .mul .double (← scalar (floatScalar er))),
   vector .np 0x0F5A [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] do  -- CVTPS2PD
     return .simdConvert (.packed (.float .single .double) (← unary (floatSource sae))),
   vector .p66 0x0F5A [sse [.sse2], vexAvx, evex64] do  -- CVTPD2PS
     return .simdConvert (.packed (.float .double .single) (← unary (floatSource er))),
   vector .pF3 0x0F5A [sse [.sse2], vexAvx, evexScalar32] do  -- CVTSS2SD
     return .simdConvert (.scalar .single .double (← scalar (floatScalar sae))),
   vector .pF2 0x0F5A [sse [.sse2], vexAvx, evexScalar64] do  -- CVTSD2SS
     return .simdConvert (.scalar .double .single (← scalar (floatScalar er))),
   vector .np 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTDQ2PS
     return .simdConvert (.packed (.fromInt .signed .b32 .single) (← unary (floatSource er))),
   vector .np 0x0F5B [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTQQ2PS
     return .simdConvert (.packed (.fromInt .signed .b64 .single) (← unary (floatSource er))),
   vector .p66 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTPS2DQ
     return .simdConvert
       (.packed (.toInt .rounded .single .signed .b32) (← unary (floatSource er))),
   vector .pF3 0x0F5B [sse [.sse2], vexAvx, evex32] do  -- CVTTPS2DQ
     return .simdConvert
       (.packed (.toInt .truncated .single .signed .b32) (← unary (floatSource sae))),
   vector .np 0x0F5C [sse [.sse], vexAvx, evex32] do  -- SUBPS
     return .simdFloat (.packed .sub .single (← packed (floatSource er))),
   vector .p66 0x0F5C [sse [.sse2], vexAvx, evex64] do  -- SUBPD
     return .simdFloat (.packed .sub .double (← packed (floatSource er))),
   vector .pF3 0x0F5C [sse [.sse], vexAvx, evexScalar32] do  -- SUBSS
     return .simdFloat (.scalar .sub .single (← scalar (floatScalar er))),
   vector .pF2 0x0F5C [sse [.sse2], vexAvx, evexScalar64] do  -- SUBSD
     return .simdFloat (.scalar .sub .double (← scalar (floatScalar er))),
   vector .np 0x0F5D [sse [.sse], vexAvx, evex32] do  -- MINPS
     return .simdFloat (.packed .min .single (← packed (floatSource sae))),
   vector .p66 0x0F5D [sse [.sse2], vexAvx, evex64] do  -- MINPD
     return .simdFloat (.packed .min .double (← packed (floatSource sae))),
   vector .pF3 0x0F5D [sse [.sse], vexAvx, evexScalar32] do  -- MINSS
     return .simdFloat (.scalar .min .single (← scalar (floatScalar sae))),
   vector .pF2 0x0F5D [sse [.sse2], vexAvx, evexScalar64] do  -- MINSD
     return .simdFloat (.scalar .min .double (← scalar (floatScalar sae))),
   vector .np 0x0F5E [sse [.sse], vexAvx, evex32] do  -- DIVPS
     return .simdFloat (.packed .div .single (← packed (floatSource er))),
   vector .p66 0x0F5E [sse [.sse2], vexAvx, evex64] do  -- DIVPD
     return .simdFloat (.packed .div .double (← packed (floatSource er))),
   vector .pF3 0x0F5E [sse [.sse], vexAvx, evexScalar32] do  -- DIVSS
     return .simdFloat (.scalar .div .single (← scalar (floatScalar er))),
   vector .pF2 0x0F5E [sse [.sse2], vexAvx, evexScalar64] do  -- DIVSD
     return .simdFloat (.scalar .div .double (← scalar (floatScalar er))),
   vector .np 0x0F5F [sse [.sse], vexAvx, evex32] do  -- MAXPS
     return .simdFloat (.packed .max .single (← packed (floatSource sae))),
   vector .p66 0x0F5F [sse [.sse2], vexAvx, evex64] do  -- MAXPD
     return .simdFloat (.packed .max .double (← packed (floatSource sae))),
   vector .pF3 0x0F5F [sse [.sse], vexAvx, evexScalar32] do  -- MAXSS
     return .simdFloat (.scalar .max .single (← scalar (floatScalar sae))),
   vector .pF2 0x0F5F [sse [.sse2], vexAvx, evexScalar64] do  -- MAXSD
     return .simdFloat (.scalar .max .double (← scalar (floatScalar sae)))]

def row0F6x : List Line :=
  [vector .p66 0x0F60 [sinceMmx, evexBw] do  -- PUNPCKLBW
     return .simdShuffle (.unpck .low .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F61 [sinceMmx, evexBw] do  -- PUNPCKLWD
     return .simdShuffle (.unpck .low .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F62 [sinceMmx, evex32] do  -- PUNPCKLDQ
     return .simdShuffle (.unpck .low .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F63 [sinceMmx, evexBw] do  -- PACKSSWB
     return .simdShuffle (.pack .signed .wb (← orMmx (packed vecSource))),
   vector .p66 0x0F64 [sinceMmx] do  -- PCMPGTB
     return .simdCompare (.pcmpgt .b8 (← orMmx (packed invalid))),
   vector .p66 0x0F64 [evexBw] do  -- VPCMPGTB
     return .simdCompare (.vpcmp .greater .b8 (← maskOperands vecSource)),
   vector .p66 0x0F65 [sinceMmx] do  -- PCMPGTW
     return .simdCompare (.pcmpgt .b16 (← orMmx (packed invalid))),
   vector .p66 0x0F65 [evexBw] do  -- VPCMPGTW
     return .simdCompare (.vpcmp .greater .b16 (← maskOperands vecSource)),
   vector .p66 0x0F66 [sinceMmx] do  -- PCMPGTD
     return .simdCompare (.pcmpgt .b32 (← orMmx (packed invalid))),
   vector .p66 0x0F66 [evex32] do  -- VPCMPGTD
     return .simdCompare (.vpcmp .greater .b32 (← maskOperands vecSource)),
   vector .p66 0x0F67 [sinceMmx, evexBw] do  -- PACKUSWB
     return .simdShuffle (.pack .unsigned .wb (← orMmx (packed vecSource))),
   vector .p66 0x0F68 [sinceMmx, evexBw] do  -- PUNPCKHBW
     return .simdShuffle (.unpck .high .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0F69 [sinceMmx, evexBw] do  -- PUNPCKHWD
     return .simdShuffle (.unpck .high .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0F6A [sinceMmx, evex32] do  -- PUNPCKHDQ
     return .simdShuffle (.unpck .high .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0F6B [sinceMmx, evex [.avx512bw] .w0 (.full 4)] do  -- PACKSSDW
     return .simdShuffle (.pack .signed .dw (← orMmx (packed vecSource))),
   vector .p66 0x0F6C [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKLQDQ
     return .simdShuffle (.unpck .low .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0F6D [sse [.sse2], vexInt .wig, evex64] do  -- PUNPCKHQDQ
     return .simdShuffle (.unpck .high .b64 (← orMmx (packed vecSource))),
   vector .np 0x0F6E [mmx [.mmx]] do  -- MOVD MOVQ
     return .mmxMove (.movFromInt (← opSize32or64) (← mmxReg) (← gprMem)),
   given [.w .size32] <| vector .p66 0x0F6E  -- MOVD
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 4)] do
     return .simdMove (.movFromInt (← encoding) .b32 (← vecReg) (← gprMem)),
   given [.w .size64] <| vector .p66 0x0F6E  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 8)] do
     return .simdMove (.movFromInt (← encoding) .b64 (← vecReg) (← gprMem)),
   given [.register] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movq (← mmxReg) (← mmxRm)),
   given [.memory] <| vector .np 0x0F6F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movFromInt .b64 (← mmxReg) (← gprMem)),
   vector .p66 0x0F6F [evex [] .w0 .fullMem] do  -- VMOVDQA32
     return .simdMove (.mov .aligned .b32 (← form masking) (← vecReg) (← vecMem)),
   vector .p66 0x0F6F [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVDQA VMOVDQA64
     return .simdMove (.mov .aligned .b64 (← form masking) (← vecReg) (← vecMem)),
   vector .pF3 0x0F6F [evex [] .w0 .fullMem] do  -- VMOVDQU32
     return .simdMove (.mov .unaligned .b32 (← form masking) (← vecReg) (← vecMem)),
   vector .pF3 0x0F6F [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do  -- MOVDQU VMOVDQU64
     return .simdMove (.mov .unaligned .b64 (← form masking) (← vecReg) (← vecMem)),
   vector .pF2 0x0F6F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
     return .simdMove (.mov .unaligned .b8 (← form masking) (← vecReg) (← vecMem)),
   vector .pF2 0x0F6F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
     return .simdMove (.mov .unaligned .b16 (← form masking) (← vecReg) (← vecMem))]

def row0F7x : List Line :=
  [vector .p66 0x0F70 [sse [.sse2], vexInt .wig, evex32] do  -- PSHUFD
     return .simdShuffle (.shuffle .pshufd (← orMmx (unary vecSource)) (← imm8)),
   vector .pF3 0x0F70 [sse [.sse2], vexInt .wig, evexBw] do  -- PSHUFHW
     return .simdShuffle (.shuffle .pshufhw (← orMmx (unary vecSource)) (← imm8)),
   vector .pF2 0x0F70 [sinceSse1, evexBw] do  -- PSHUFW PSHUFLW
     return .simdShuffle (.shuffle .pshuflw (← orMmx (unary vecSource)) (← imm8)),
   given [.digit 2] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSRLW
     return .simdInt (.shiftImm .shr .b16 (← shifted) (← imm8)),
   given [.digit 4] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSRAW
     return .simdInt (.shiftImm .sar .b16 (← shifted) (← imm8)),
   given [.digit 6] <| vector .p66 0x0F71 [sinceMmx, evexBw] do  -- PSLLW
     return .simdInt (.shiftImm .shl .b16 (← shifted) (← imm8)),
   given [.digit 0] <| vector .p66 0x0F72 [evex32] do  -- VPRORD
     return .simdInt (.shiftImm .ror .b32 (← shifted) (← imm8)),
   given [.digit 0] <| vector .p66 0x0F72 [evex64] do  -- VPRORQ
     return .simdInt (.shiftImm .ror .b64 (← shifted) (← imm8)),
   given [.digit 1] <| vector .p66 0x0F72 [evex32] do  -- VPROLD
     return .simdInt (.shiftImm .rol .b32 (← shifted) (← imm8)),
   given [.digit 1] <| vector .p66 0x0F72 [evex64] do  -- VPROLQ
     return .simdInt (.shiftImm .rol .b64 (← shifted) (← imm8)),
   given [.digit 2] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSRLD
     return .simdInt (.shiftImm .shr .b32 (← shifted) (← imm8)),
   given [.digit 4] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSRAD
     return .simdInt (.shiftImm .sar .b32 (← shifted) (← imm8)),
   given [.digit 4] <| vector .p66 0x0F72 [evex64] do  -- VPSRAQ
     return .simdInt (.shiftImm .sar .b64 (← shifted) (← imm8)),
   given [.digit 6] <| vector .p66 0x0F72 [sinceMmx, evex32] do  -- PSLLD
     return .simdInt (.shiftImm .shl .b32 (← shifted) (← imm8)),
   given [.digit 2] <| vector .p66 0x0F73 [sinceMmx, evex64] do  -- PSRLQ
     return .simdInt (.shiftImm .shr .b64 (← shifted) (← imm8)),
   given [.digit 3] <| vector .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw] do  -- PSRLDQ
     return .simdShuffle (.shiftBytes .right (← shiftedUnmasked) (← imm8)),
   given [.digit 6] <| vector .p66 0x0F73 [sinceMmx, evex64] do  -- PSLLQ
     return .simdInt (.shiftImm .shl .b64 (← shifted) (← imm8)),
   given [.digit 7] <| vector .p66 0x0F73 [sse [.sse2], vexInt .wig, evexBw] do  -- PSLLDQ
     return .simdShuffle (.shiftBytes .left (← shiftedUnmasked) (← imm8)),
   vector .p66 0x0F74 [sinceMmx] do  -- PCMPEQB
     return .simdCompare (.pcmpeq .b8 (← orMmx (packed invalid))),
   vector .p66 0x0F74 [evexBw] do  -- VPCMPEQB
     return .simdCompare (.vpcmp .equal .b8 (← maskOperands vecSource)),
   vector .p66 0x0F75 [sinceMmx] do  -- PCMPEQW
     return .simdCompare (.pcmpeq .b16 (← orMmx (packed invalid))),
   vector .p66 0x0F75 [evexBw] do  -- VPCMPEQW
     return .simdCompare (.vpcmp .equal .b16 (← maskOperands vecSource)),
   vector .p66 0x0F76 [sinceMmx] do  -- PCMPEQD
     return .simdCompare (.pcmpeq .b32 (← orMmx (packed invalid))),
   vector .p66 0x0F76 [evex32] do  -- VPCMPEQD
     return .simdCompare (.vpcmp .equal .b32 (← maskOperands vecSource)),
   vector .np 0x0F77 [mmx [.mmx]] (pure (.state .emms)),  -- EMMS
   vector .np 0x0F77 [vexAvx128] do return .state (← zeroUpper),  -- VZEROUPPER
   vector .np 0x0F77 [vex256 [.avx] .wig] (pure (.state .vzeroall)),  -- VZEROALL
   given [.digit 0] <| vector .p66 0x0F78 [sse [.sse4a]] do  -- EXTRQ
     return .simdMove (.extrqImm (← vecRm) (← imm6) (← imm6)),
   vector .np 0x0F78 [evex64] do  -- VCVTTPD2UDQ
     return .simdConvert
       (.packed (.toInt .truncated .double .unsigned .b32) (← unary (floatSource sae))),
   vector .np 0x0F78 [evex32] do  -- VCVTTPS2UDQ
     return .simdConvert
       (.packed (.toInt .truncated .single .unsigned .b32) (← unary (floatSource sae))),
   op 0x0F78 [.mandatory .np, .has .vmx] do  -- VMREAD
     return .vmx (.vmread (← modeSize) (← rm) (← regGpr)),
   vector .p66 0x0F78 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTTPD2UQQ
     return .simdConvert
       (.packed (.toInt .truncated .double .unsigned .b64) (← unary (floatSource sae))),
   vector .p66 0x0F78 [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTTPS2UQQ
     return .simdConvert
       (.packed (.toInt .truncated .single .unsigned .b64) (← unary (floatSource sae))),
   vector .pF3 0x0F78 [evexScalar [] .wig (.bytes 4)] do  -- VCVTTSS2USI
     return .simdConvert
       (.toGpr .truncated .single .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .pF2 0x0F78 [sse [.sse4a]] do  -- INSERTQ
     return .simdMove (.insertqImm (← vecReg) (← vecRm) (← imm6) (← imm6)),
   vector .pF2 0x0F78 [evexScalar [] .wig (.bytes 8)] do  -- VCVTTSD2USI
     return .simdConvert
       (.toGpr .truncated .double .unsigned (← opSize32or64) (← regGpr) (← scalarSource sae)),
   vector .np 0x0F79 [evex64] do  -- VCVTPD2UDQ
     return .simdConvert
       (.packed (.toInt .rounded .double .unsigned .b32) (← unary (floatSource er))),
   vector .np 0x0F79 [evex32] do  -- VCVTPS2UDQ
     return .simdConvert
       (.packed (.toInt .rounded .single .unsigned .b32) (← unary (floatSource er))),
   op 0x0F79 [.mandatory .np, .has .vmx] do  -- VMWRITE
     return .vmx (.vmwrite (← modeSize) (← regGpr) (← rm)),
   vector .p66 0x0F79 [sse [.sse4a]] do return .simdMove (.extrq (← vecReg) (← vecRm)),  -- EXTRQ
   vector .p66 0x0F79 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTPD2UQQ
     return .simdConvert
       (.packed (.toInt .rounded .double .unsigned .b64) (← unary (floatSource er))),
   vector .p66 0x0F79 [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTPS2UQQ
     return .simdConvert
       (.packed (.toInt .rounded .single .unsigned .b64) (← unary (floatSource er))),
   vector .pF3 0x0F79 [evexScalar [] .wig (.bytes 4)] do  -- VCVTSS2USI
     return .simdConvert
       (.toGpr .rounded .single .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .pF2 0x0F79 [sse [.sse4a]] do  -- INSERTQ
     return .simdMove (.insertq (← vecReg) (← vecRm)),
   vector .pF2 0x0F79 [evexScalar [] .wig (.bytes 8)] do  -- VCVTSD2USI
     return .simdConvert
       (.toGpr .rounded .double .unsigned (← opSize32or64) (← regGpr) (← scalarSource er)),
   vector .p66 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTTPD2QQ
     return .simdConvert
       (.packed (.toInt .truncated .double .signed .b64) (← unary (floatSource sae))),
   vector .p66 0x0F7A [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTTPS2QQ
     return .simdConvert
       (.packed (.toInt .truncated .single .signed .b64) (← unary (floatSource sae))),
   vector .pF3 0x0F7A [evex [] .w0 (.half 4)] do  -- VCVTUDQ2PD
     return .simdConvert
       (.packed (.fromInt .unsigned .b32 .double) (← unary (floatSource ignoredEr))),
   vector .pF3 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTUQQ2PD
     return .simdConvert (.packed (.fromInt .unsigned .b64 .double) (← unary (floatSource er))),
   vector .pF2 0x0F7A [evex32] do  -- VCVTUDQ2PS
     return .simdConvert (.packed (.fromInt .unsigned .b32 .single) (← unary (floatSource er))),
   vector .pF2 0x0F7A [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTUQQ2PS
     return .simdConvert (.packed (.fromInt .unsigned .b64 .single) (← unary (floatSource er))),
   vector .p66 0x0F7B [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTPD2QQ
     return .simdConvert
       (.packed (.toInt .rounded .double .signed .b64) (← unary (floatSource er))),
   vector .p66 0x0F7B [evex [.avx512dq] .w0 (.half 4)] do  -- VCVTPS2QQ
     return .simdConvert
       (.packed (.toInt .rounded .single .signed .b64) (← unary (floatSource er))),
   vector .pF3 0x0F7B  -- VCVTUSI2SS
       [evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .unsigned .single),
   vector .pF2 0x0F7B  -- VCVTUSI2SD
       [evexScalar [] .size32 (.bytes 4), evexScalar [] .size64 (.bytes 8)] do
     return .simdConvert (← convertFromGpr .unsigned .double),
   vector .p66 0x0F7C [sse [.sse3], vexAvx] do  -- HADDPD
     return .simdFloat (.horizontal .hadd .double (← packed invalid)),
   vector .pF2 0x0F7C [sse [.sse3], vexAvx] do  -- HADDPS
     return .simdFloat (.horizontal .hadd .single (← packed invalid)),
   vector .p66 0x0F7D [sse [.sse3], vexAvx] do  -- HSUBPD
     return .simdFloat (.horizontal .hsub .double (← packed invalid)),
   vector .pF2 0x0F7D [sse [.sse3], vexAvx] do  -- HSUBPS
     return .simdFloat (.horizontal .hsub .single (← packed invalid)),
   vector .np 0x0F7E [mmx [.mmx]] do  -- MOVD MOVQ
     return .mmxMove (.movToInt (← opSize32or64) (← gprMem) (← mmxReg)),
   given [.w .size32] <| vector .p66 0x0F7E  -- MOVD
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 4)] do
     return .simdMove (.movToInt (← encoding) .b32 (← gprMem) (← vecReg)),
   given [.w .size64] <| vector .p66 0x0F7E  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .wig (.bytes 8)] do
     return .simdMove (.movToInt (← encoding) .b64 (← gprMem) (← vecReg)),
   given [.register] <| vector .pF3 0x0F7E  -- VMOVD
       [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do
     return .simdMove (.movLowest (← encoding) .b32 (← vecReg) (← vecRm)),
   given [.memory] <| vector .pF3 0x0F7E [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do  -- VMOVD
     return .simdMove (.movFromInt (← encoding) .b32 (← vecReg) (← gprMem)),
   given [.register] <| vector .pF3 0x0F7E  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movLowest (← encoding) .b64 (← vecReg) (← vecRm)),
   given [.memory] <| vector .pF3 0x0F7E  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movFromInt (← encoding) .b64 (← vecReg) (← gprMem)),
   given [.register] <| vector .np 0x0F7F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movq (← mmxRm) (← mmxReg)),
   given [.memory] <| vector .np 0x0F7F [mmx [.mmx]] do  -- MOVQ
     return .mmxMove (.movToInt .b64 (← gprMem) (← mmxReg)),
   given [.register] <| vector .p66 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQA32
     return .simdMove (.mov .aligned .b32 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQA32
     return .simdMove (.movStore .aligned .b32 (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .p66 0x0F7F  -- MOVDQA VMOVDQA64
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
     return .simdMove (.mov .aligned .b64 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .p66 0x0F7F  -- MOVDQA VMOVDQA64
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
     return .simdMove (.movStore .aligned .b64 (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF3 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQU32
     return .simdMove (.mov .unaligned .b32 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .pF3 0x0F7F [evex [] .w0 .fullMem] do  -- VMOVDQU32
     return .simdMove (.movStore .unaligned .b32 (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF3 0x0F7F  -- MOVDQU VMOVDQU64
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
     return .simdMove (.mov .unaligned .b64 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .pF3 0x0F7F  -- MOVDQU VMOVDQU64
       [sse [.sse2], vexAvx, evex [] .w1 .fullMem] do
     return .simdMove (.movStore .unaligned .b64 (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
     return .simdMove (.mov .unaligned .b8 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .pF2 0x0F7F [evex [.avx512bw] .w0 .fullMem] do  -- VMOVDQU8
     return .simdMove (.movStore .unaligned .b8 (← form mergeMask) (← mem) (← vecReg)),
   given [.register] <| vector .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
     return .simdMove (.mov .unaligned .b16 (← form masking) (← vecRm) (.reg (← vecReg))),
   given [.memory] <| vector .pF2 0x0F7F [evex [.avx512bw] .w1 .fullMem] do  -- VMOVDQU16
     return .simdMove (.movStore .unaligned .b16 (← form mergeMask) (← mem) (← vecReg))]

def row0F8x : List Line :=
  [ops 0x0F80 16 [] do  -- Jcc
     let sz ← branchOpSize
     return .branch (.jcc (← cond) sz (← signedFor sz.size))]

def row0F9x : List Line :=
  [ops 0x0F90 16 [] do return .bitOps (.setcc (← cond) (← rm)),  -- SETcc
   vector .np 0x0F90 [vexOrApx [.avx512f] .w0] do  -- KMOVW
     return .opmask (.kmov .b16 (← intoMask)),
   vector .np 0x0F90 [vexOrApx [.avx512bw] .w1] do  -- KMOVQ
     return .opmask (.kmov .b64 (← intoMask)),
   vector .p66 0x0F90 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
     return .opmask (.kmov .b8 (← intoMask)),
   vector .p66 0x0F90 [vexOrApx [.avx512bw] .w1] do  -- KMOVD
     return .opmask (.kmov .b32 (← intoMask)),
   vector .np 0x0F91 [vexOrApx [.avx512f] .w0] do  -- KMOVW
     return .opmask (.kmov .b16 (.toMem (← mem) (← maskReg))),
   vector .np 0x0F91 [vexOrApx [.avx512bw] .w1] do  -- KMOVQ
     return .opmask (.kmov .b64 (.toMem (← mem) (← maskReg))),
   vector .p66 0x0F91 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
     return .opmask (.kmov .b8 (.toMem (← mem) (← maskReg))),
   vector .p66 0x0F91 [vexOrApx [.avx512bw] .w1] do  -- KMOVD
     return .opmask (.kmov .b32 (.toMem (← mem) (← maskReg))),
   vector .np 0x0F92 [vexOrApx [.avx512f] .w0] do  -- KMOVW
     return .opmask (.kmov .b16 (← gprToMask)),
   vector .p66 0x0F92 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
     return .opmask (.kmov .b8 (← gprToMask)),
   vector .pF2 0x0F92 [vexOrApx [.avx512bw] .size32] do  -- KMOVD
     return .opmask (.kmov .b32 (← gprToMask)),
   vector .pF2 0x0F92 [vexOrApx [.avx512bw] .size64] do  -- KMOVQ
     return .opmask (.kmov .b64 (← gprToMask)),
   vector .np 0x0F93 [vexOrApx [.avx512f] .w0] do  -- KMOVW
     return .opmask (.kmov .b16 (.toGpr (← regGpr) (← maskRm))),
   vector .p66 0x0F93 [vexOrApx [.avx512dq] .w0] do  -- KMOVB
     return .opmask (.kmov .b8 (.toGpr (← regGpr) (← maskRm))),
   vector .pF2 0x0F93 [vexOrApx [.avx512bw] .size32] do  -- KMOVD
     return .opmask (.kmov .b32 (.toGpr (← regGpr) (← maskRm))),
   vector .pF2 0x0F93 [vexOrApx [.avx512bw] .size64] do  -- KMOVQ
     return .opmask (.kmov .b64 (.toGpr (← regGpr) (← maskRm))),
   vector .np 0x0F98 [vex128 [.avx512f] .w0] do  -- KORTESTW
     return .opmask (.kortest .b16 (← maskReg) (← maskRm)),
   vector .np 0x0F98 [vex128 [.avx512bw] .w1] do  -- KORTESTQ
     return .opmask (.kortest .b64 (← maskReg) (← maskRm)),
   vector .p66 0x0F98 [vex128 [.avx512dq] .w0] do  -- KORTESTB
     return .opmask (.kortest .b8 (← maskReg) (← maskRm)),
   vector .p66 0x0F98 [vex128 [.avx512bw] .w1] do  -- KORTESTD
     return .opmask (.kortest .b32 (← maskReg) (← maskRm)),
   vector .np 0x0F99 [vex128 [.avx512dq] .w0] do  -- KTESTW
     return .opmask (.ktest .b16 (← maskReg) (← maskRm)),
   vector .np 0x0F99 [vex128 [.avx512bw] .w1] do  -- KTESTQ
     return .opmask (.ktest .b64 (← maskReg) (← maskRm)),
   vector .p66 0x0F99 [vex128 [.avx512dq] .w0] do  -- KTESTB
     return .opmask (.ktest .b8 (← maskReg) (← maskRm)),
   vector .p66 0x0F99 [vex128 [.avx512bw] .w1] do  -- KTESTD
     return .opmask (.ktest .b32 (← maskReg) (← maskRm))]

def row0FAx : List Line :=
  [op 0x0FA0 [] do return .segment (.pushSeg (← stackOpSize) .fs),  -- PUSH
   op 0x0FA1 [] do return .segment (.popSeg (← stackOpSize) .fs),  -- POP
   op 0x0FA2 [] (pure (.system .cpuid)),  -- CPUID
   op 0x0FA3 [] do return .bitOps (.bt (← opSize) (← rm) (← regSource)),  -- BT
   op 0x0FA4 [] do  -- SHLD
     return .shift
       (.doubleShift .left (← opSize) (.inPlace (← rm)) (← regGpr) (.imm (← imm8)) .set),
   op 0x0FA5 [] do  -- SHLD
     return .shift (.doubleShift .left (← opSize) (.inPlace (← rm)) (← regGpr) .cl .set),
   op 0x0FA8 [] do return .segment (.pushSeg (← stackOpSize) .gs),  -- PUSH
   op 0x0FA9 [] do return .segment (.popSeg (← stackOpSize) .gs),  -- POP
   op 0x0FAA [] (pure (.system .rsm)),  -- RSM
   op 0x0FAB [] do return .bitOps (.bitModify .bts (← opSize) (← rmwDest) (← regSource)),  -- BTS
   op 0x0FAC [] do  -- SHRD
     return .shift
       (.doubleShift .right (← opSize) (.inPlace (← rm)) (← regGpr) (.imm (← imm8)) .set),
   op 0x0FAD [] do  -- SHRD
     return .shift (.doubleShift .right (← opSize) (.inPlace (← rm)) (← regGpr) .cl .set),
   op 0x0FAE [.mandatory .np, .memory, .digit 0, .has .fxsave] do  -- FXSAVE
     return .state (.fxsave (← opSize32or64) (← mem)),
   op 0x0FAE [.mandatory .np, .memory, .digit 1, .has .fxsave] do  -- FXRSTOR
     return .state (.fxrstor (← opSize32or64) (← mem)),
   given [.memory, .digit 2] <| vector .np 0x0FAE [sse [.sse]] do  -- LDMXCSR
     return .state (.ldmxcsr (← mem)),
   given [.memory, .digit 2] <| vector .np 0x0FAE [vexAvx128] do  -- VLDMXCSR
     return .state (.vldmxcsr (← mem)),
   given [.memory, .digit 3] <| vector .np 0x0FAE [sse [.sse]] do  -- STMXCSR
     return .state (.stmxcsr (← mem)),
   given [.memory, .digit 3] <| vector .np 0x0FAE [vexAvx128] do  -- VSTMXCSR
     return .state (.vstmxcsr (← mem)),
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsave] do  -- XSAVE
     return .state (.xsave .xsave (← opSize32or64) (← mem)),
   op 0x0FAE [.mandatory .pF3, .digit 4, .has .ptwrite] do  -- PTWRITE
     require (!(← head).prefix66)
     return .system (.ptwrite (← opSize32or64) (← rm)),
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsave] do  -- XRSTOR
     return .state (.xrstor .xrstor (← opSize32or64) (← mem)),
   op 0x0FAE [.mandatory .p66, .memory, .digit 6, .has .clwb] do  -- CLWB
     return .cache (.clwb (← mem)),
   op 0x0FAE [.mandatory .np, .noRex2, .memory, .digit 6, .has .xsaveopt] do  -- XSAVEOPT
     return .state (.xsave .xsaveopt (← opSize32or64) (← mem)),
   op 0x0FAE [.mandatory .pF3, .memory, .digit 6, .has .cetSs] do  -- CLRSSBSY
     return .cet (.clrssbsy (← mem)),
   op 0x0FAE [.mandatory .np, .memory, .digit 7, .has .clflush] do  -- CLFLUSH
     return .cache (.clflush (← mem)),
   op 0x0FAE [.mandatory .p66, .memory, .digit 7, .has .clflushopt] do  -- CLFLUSHOPT
     return .cache (.clflushopt (← mem)),
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 0, .has .fsgsbase] do  -- RDFSBASE
     return .segment (.readBase (← opSize32or64) (← rmGpr) .fs),
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 1, .has .fsgsbase] do  -- RDGSBASE
     return .segment (.readBase (← opSize32or64) (← rmGpr) .gs),
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 2, .has .fsgsbase] do  -- WRFSBASE
     return .segment (.writeBase (← opSize32or64) .fs (← rmGpr)),
   op 0x0FAE [.only64, .mandatory .pF3, .register, .digit 3, .has .fsgsbase] do  -- WRGSBASE
     return .segment (.writeBase (← opSize32or64) .gs (← rmGpr)),
   op 0x0FAE [.mandatory .np, .register, .digit 5, .has .sse2] (pure (.cache .lfence)),  -- LFENCE
   op 0x0FAE [.mandatory .pF3, .register, .digit 5, .has .cetSs] do  -- INCSSP
     return .cet (.incssp (← opSize32or64) (← rmGpr)),
   op 0x0FAE [.mandatory .np, .register, .digit 6, .has .sse2] (pure (.cache .mfence)),  -- MFENCE
   op 0x0FAE [.mandatory .p66, .register, .digit 6, .has .waitpkg] do  -- TPAUSE
     return .wait (.tpause (← rmGpr)),
   op 0x0FAE [.mandatory .pF2, .register, .digit 6, .has .waitpkg] do  -- UMWAIT
     return .wait (.umwait (← rmGpr)),
   op 0x0FAE [.mandatory .pF3, .register, .digit 6, .has .waitpkg] do  -- UMONITOR
     return .wait (.umonitor (← dataSeg) (← addressSize) (← rmGpr)),
   op 0x0FAE [.mandatory .np, .register, .digit 7, .has .sse] (pure (.cache .sfence)),  -- SFENCE
   op 0x0FAE [.mandatory .np, .register, .digit 7, .has .mmxExt] (pure (.cache .sfence)),  -- SFENCE
   op 0x0FAF [] do return .arithmetic (.imul (← opSize) (.inPlace (← regGpr)) (← rm) .set)]  -- IMUL

def row0FBx : List Line :=
  [ops 0x0FB0 2 [] do return .exchange (.cmpxchg (← opSizeOrByte) (← rmwDest) (← reg)),  -- CMPXCHG
   op 0x0FB2 [] do return .segment (.loadFar (← opSize) .ss (← regGpr) (← mem)),  -- LSS
   op 0x0FB3 [] do return .bitOps (.bitModify .btr (← opSize) (← rmwDest) (← regSource)),  -- BTR
   op 0x0FB4 [] do return .segment (.loadFar (← opSize) .fs (← regGpr) (← mem)),  -- LFS
   op 0x0FB5 [] do return .segment (.loadFar (← opSize) .gs (← regGpr) (← mem)),  -- LGS
   op 0x0FB6 [] do return .move (.extend .unsigned (← opSize) (← regGpr) .b8 (← rm)),  -- MOVZX
   op 0x0FB7 [] do return .move (.extend .unsigned (← opSize) (← regGpr) .b16 (← rm)),  -- MOVZX
   op 0x0FB8 [.mandatory .pF3, .has .popcnt] do  -- POPCNT
     return .bitOps (.popcnt (← opSize) (← regGpr) (← rm) .set),
   op 0x0FBA [.digit 4] do return .bitOps (.bt (← opSize) (← rm) (← bitIndex)),  -- BT
   op 0x0FBA [.digit 5] do  -- BTS
     return .bitOps (.bitModify .bts (← opSize) (← rmwDest) (← bitIndex)),
   op 0x0FBA [.digit 6] do  -- BTR
     return .bitOps (.bitModify .btr (← opSize) (← rmwDest) (← bitIndex)),
   op 0x0FBA [.digit 7] do  -- BTC
     return .bitOps (.bitModify .btc (← opSize) (← rmwDest) (← bitIndex)),
   op 0x0FBB [] do return .bitOps (.bitModify .btc (← opSize) (← rmwDest) (← regSource)),  -- BTC
   -- Without their features TZCNT and LZCNT run as BSF and BSR.
   op 0x0FBC [.mandatory .pF3, .has .bmi1] do  -- TZCNT
     return .bitOps (.countZeros .low (← opSize) (← regGpr) (← rm) .set),
   op 0x0FBC [] do return .bitOps (.scan .low (← opSize) (← regGpr) (← rm)),  -- BSF
   op 0x0FBD [.mandatory .pF3, .has .lzcnt] do  -- LZCNT
     return .bitOps (.countZeros .high (← opSize) (← regGpr) (← rm) .set),
   op 0x0FBD [] do return .bitOps (.scan .high (← opSize) (← regGpr) (← rm)),  -- BSR
   op 0x0FBE [] do return .move (.extend .signed (← opSize) (← regGpr) .b8 (← rm)),  -- MOVSX
   op 0x0FBF [] do return .move (.extend .signed (← opSize) (← regGpr) .b16 (← rm))]  -- MOVSX

def row0FCx : List Line :=
  [ops 0x0FC0 2 [] do return .exchange (.xadd (← opSizeOrByte) (← rmwDest) (← reg)),  -- XADD
   vector .np 0x0FC2 [evex32] do  -- VCMPPS
     let v ← maskOperands (floatSource sae)
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .single v),
   vector .np 0x0FC2 [sse [.sse], vexAvx] do  -- CMPPS
     let v ← packed invalid
     return .simdFloat (.cmpPacked (← floatPredicate) .single v),
   vector .p66 0x0FC2 [evex64] do  -- VCMPPD
     let v ← maskOperands (floatSource sae)
     return .simdFloat (.cmpPackedToMask (← floatPredicate) .double v),
   vector .p66 0x0FC2 [sse [.sse2], vexAvx] do  -- CMPPD
     let v ← packed invalid
     return .simdFloat (.cmpPacked (← floatPredicate) .double v),
   vector .pF3 0x0FC2 [evexScalar32] do  -- VCMPSS
     let v ← maskOperands (floatScalar sae)
     return .simdFloat (.cmpScalarToMask (← floatPredicate) .single v.mask v.dst v.left v.right),
   vector .pF3 0x0FC2 [sse [.sse], vexAvx] do  -- CMPSS
     let v ← scalar invalid
     return .simdFloat (.cmpScalar (← floatPredicate) .single v),
   vector .pF2 0x0FC2 [evexScalar64] do  -- VCMPSD
     let v ← maskOperands (floatScalar sae)
     return .simdFloat (.cmpScalarToMask (← floatPredicate) .double v.mask v.dst v.left v.right),
   vector .pF2 0x0FC2 [sse [.sse2], vexAvx] do  -- CMPSD
     let v ← scalar invalid
     return .simdFloat (.cmpScalar (← floatPredicate) .double v),
   op 0x0FC3 [.mandatory .np, .has .sse2] do  -- MOVNTI
     return .move (.movnti (← opSize32or64) (← mem) (← regGpr)),
   vector .np 0x0FC4 [mmxOfSse] do  -- PINSRW
     return .mmxMove (.pinsrw (← mmxReg) (← gprMem) (← imm8)),
   vector .p66 0x0FC4 [sse [.sse2], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PINSRW
     return .simdMove (.pinsr .b16 (← mergeInto gprMem) (← imm8)),
   vector .np 0x0FC5 [mmxOfSse] do  -- PEXTRW
     return .mmxMove (.pextrw (← regGpr) (← mmxRm) (← imm8)),
   vector .p66 0x0FC5 [sse [.sse2], vexAvx128, evex128 [.avx512bw] .wig (.bytes 2)] do  -- PEXTRW
     return .simdMove (.pextr (← encoding) .b16 (.reg (← regGpr)) (← vecRm) (← imm8)),
   vector .np 0x0FC6 [sse [.sse], vexAvx, evex32] do  -- SHUFPS
     return .simdShuffle (.shufp .b32 (← packed vecSource) (← imm8)),
   vector .p66 0x0FC6 [sse [.sse2], vexAvx, evex64] do  -- SHUFPD
     return .simdShuffle (.shufp .b64 (← packed vecSource) (← imm8)),
   op 0x0FC7 [.w .size32, .digit 1] do  -- CMPXCHG8B
     return .exchange (.cmpxchg8b16b .b32 (← lock) (← mem)),
   op 0x0FC7 [.w .size64, .digit 1] do  -- CMPXCHG16B
     return .exchange (.cmpxchg8b16b .b64 (← lock) (← mem)),
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 3, .has .xsaves] do  -- XRSTORS
     return .state (.xrstor .xrstors (← opSize32or64) (← mem)),
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 4, .has .xsavec] do  -- XSAVEC
     return .state (.xsave .xsavec (← opSize32or64) (← mem)),
   op 0x0FC7 [.mandatory .np, .noRex2, .memory, .digit 5, .has .xsaves] do  -- XSAVES
     return .state (.xsave .xsaves (← opSize32or64) (← mem)),
   op 0x0FC7 [.mandatory .np, .memory, .digit 6, .has .vmx] do  -- VMPTRLD
     return .vmx (.vmptrld (← mem)),
   op 0x0FC7 [.mandatory .p66, .memory, .digit 6, .has .vmx] do  -- VMCLEAR
     return .vmx (.vmclear (← mem)),
   op 0x0FC7 [.mandatory .pF3, .memory, .digit 6, .has .vmx] do  -- VMXON
     return .vmx (.vmxon (← mem)),
   op 0x0FC7 [.mandatory .np, .memory, .digit 7, .has .vmx] do  -- VMPTRST
     return .vmx (.vmptrst (← mem)),
   op 0x0FC7 [.noRep, .register, .digit 6, .has .rdrand] do  -- RDRAND
     return .system (.random .rdrand (← opSize) (← rmGpr)),
   op 0x0FC7 [.only64, .mandatory .pF3, .register, .digit 6, .has .uintr] do  -- SENDUIPI
     return .uintr (.senduipi (← rmGpr)),
   op 0x0FC7 [.noRep, .register, .digit 7, .has .rdseed] do  -- RDSEED
     return .system (.random .rdseed (← opSize) (← rmGpr)),
   op 0x0FC7 [.mandatory .pF3, .register, .digit 7, .has .rdpid] do  -- RDPID
     return .system (.rdpid (← rmGpr)),
   ops 0x0FC8 8 [] do return .move (.bswap (← opSize) (← opcodeGpr))]  -- BSWAP

def row0FDx : List Line :=
  [vector .p66 0x0FD0 [sse [.sse3], vexAvx] do  -- ADDSUBPD
     return .simdFloat (.addsub .double (← packed invalid)),
   vector .pF2 0x0FD0 [sse [.sse3], vexAvx] do  -- ADDSUBPS
     return .simdFloat (.addsub .single (← packed invalid)),
   -- A shift count in memory is 16 bytes at every vector length.
   vector .p66 0x0FD1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSRLW
     return .simdInt (.shift .shr .b16 (← orMmx (packed vecMem))),
   vector .p66 0x0FD2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSRLD
     return .simdInt (.shift .shr .b32 (← orMmx (packed vecMem))),
   vector .p66 0x0FD3 [sinceMmx, evex [] .w1 (.bytes 16)] do  -- PSRLQ
     return .simdInt (.shift .shr .b64 (← orMmx (packed vecMem))),
   vector .p66 0x0FD4 [sinceSse2, evex64] do  -- PADDQ
     return .simdInt (.binary .padd .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0FD5 [sinceMmx, evexBw] do  -- PMULLW
     return .simdInt (.binary .pmull .b16 (← orMmx (packed vecSource))),
   given [.register] <| vector .p66 0x0FD6  -- VMOVD
       [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do
     return .simdMove (.movLowest (← encoding) .b32 (← vecRm) (← vecReg)),
   given [.memory] <| vector .p66 0x0FD6 [needing .avx10v2 (evex128 [] .w0 (.bytes 4))] do  -- VMOVD
     return .simdMove (.movToInt (← encoding) .b32 (← gprMem) (← vecReg)),
   given [.register] <| vector .p66 0x0FD6  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movLowest (← encoding) .b64 (← vecRm) (← vecReg)),
   given [.memory] <| vector .p66 0x0FD6  -- MOVQ
       [sse [.sse2], vexAvx128, evex128 [] .w1 (.bytes 8)] do
     return .simdMove (.movToInt (← encoding) .b64 (← gprMem) (← vecReg)),
   vector .pF3 0x0FD6 [sse [.sse2]] do return .mmxMove (.movq2dq (← vecReg) (← mmxRm)),  -- MOVQ2DQ
   vector .pF2 0x0FD6 [sse [.sse2]] do return .mmxMove (.movdq2q (← mmxReg) (← vecRm)),  -- MOVDQ2Q
   vector .np 0x0FD7 [mmxOfSse] do return .mmxMove (.pmovmskb (← regGpr) (← mmxRm)),  -- PMOVMSKB
   vector .p66 0x0FD7 [sse [.sse2], vexInt .wig] do  -- PMOVMSKB
     return .simdMove (.pmovmskb (← form invalid) (← regGpr) (← vecRm)),
   vector .p66 0x0FD8 [sinceMmx, evexBw] do  -- PSUBUSB
     return .simdInt (.binary (.psubs .unsigned) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FD9 [sinceMmx, evexBw] do  -- PSUBUSW
     return .simdInt (.binary (.psubs .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FDA [sinceSse1, evexBw] do  -- PMINUB
     return .simdInt (.binary (.pmin .unsigned) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FDB [evex32] do  -- VPANDD
     return .simdInt (.binary .pand .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0FDB [sinceMmx, evex64] do  -- PAND VPANDQ
     return .simdInt (.binary .pand .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0FDC [sinceMmx, evexBw] do  -- PADDUSB
     return .simdInt (.binary (.padds .unsigned) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FDD [sinceMmx, evexBw] do  -- PADDUSW
     return .simdInt (.binary (.padds .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FDE [sinceSse1, evexBw] do  -- PMAXUB
     return .simdInt (.binary (.pmax .unsigned) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FDF [evex32] do  -- VPANDND
     return .simdInt (.binary .pandn .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0FDF [sinceMmx, evex64] do  -- PANDN VPANDNQ
     return .simdInt (.binary .pandn .b64 (← orMmx (packed vecSource)))]

def row0FEx : List Line :=
  [vector .p66 0x0FE0 [sinceSse1, evexBw] do  -- PAVGB
     return .simdInt (.binary .pavg .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FE1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSRAW
     return .simdInt (.shift .sar .b16 (← orMmx (packed vecMem))),
   vector .p66 0x0FE2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSRAD
     return .simdInt (.shift .sar .b32 (← orMmx (packed vecMem))),
   vector .p66 0x0FE2 [evex [] .w1 (.bytes 16)] do  -- VPSRAQ
     return .simdInt (.shift .sar .b64 (← orMmx (packed vecMem))),
   vector .p66 0x0FE3 [sinceSse1, evexBw] do  -- PAVGW
     return .simdInt (.binary .pavg .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FE4 [sinceSse1, evexBw] do  -- PMULHUW
     return .simdInt (.binary (.pmulh .unsigned) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FE5 [sinceMmx, evexBw] do  -- PMULHW
     return .simdInt (.binary (.pmulh .signed) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FE6 [sse [.sse2], vexAvx, evex64] do  -- CVTTPD2DQ
     return .simdConvert
       (.packed (.toInt .truncated .double .signed .b32) (← unary (floatSource sae))),
   vector .pF3 0x0FE6 [sse [.sse2], vexAvx, evex [] .w0 (.half 4)] do  -- CVTDQ2PD
     return .simdConvert
       (.packed (.fromInt .signed .b32 .double) (← unary (floatSource ignoredEr))),
   vector .pF3 0x0FE6 [evex [.avx512dq] .w1 (.full 8)] do  -- VCVTQQ2PD
     return .simdConvert (.packed (.fromInt .signed .b64 .double) (← unary (floatSource er))),
   vector .pF2 0x0FE6 [sse [.sse2], vexAvx, evex64] do  -- CVTPD2DQ
     return .simdConvert
       (.packed (.toInt .rounded .double .signed .b32) (← unary (floatSource er))),
   vector .np 0x0FE7 [mmxOfSse] do return .mmxMove (.movntq (← mem) (← mmxReg)),  -- MOVNTQ
   vector .p66 0x0FE7 [sse [.sse2], vexAvx, evex [] .w0 .fullMem] do  -- MOVNTDQ
     return .simdMove (.movntdq (← form (pure ())) (← mem) (← vecReg)),
   vector .p66 0x0FE8 [sinceMmx, evexBw] do  -- PSUBSB
     return .simdInt (.binary (.psubs .signed) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FE9 [sinceMmx, evexBw] do  -- PSUBSW
     return .simdInt (.binary (.psubs .signed) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FEA [sinceSse1, evexBw] do  -- PMINSW
     return .simdInt (.binary (.pmin .signed) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FEB [evex32] do  -- VPORD
     return .simdInt (.binary .por .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0FEB [sinceMmx, evex64] do  -- POR VPORQ
     return .simdInt (.binary .por .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0FEC [sinceMmx, evexBw] do  -- PADDSB
     return .simdInt (.binary (.padds .signed) .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FED [sinceMmx, evexBw] do  -- PADDSW
     return .simdInt (.binary (.padds .signed) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FEE [sinceSse1, evexBw] do  -- PMAXSW
     return .simdInt (.binary (.pmax .signed) .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FEF [evex32] do  -- VPXORD
     return .simdInt (.binary .pxor .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0FEF [sinceMmx, evex64] do  -- PXOR VPXORQ
     return .simdInt (.binary .pxor .b64 (← orMmx (packed vecSource)))]

def row0FFx : List Line :=
  [vector .pF2 0x0FF0 [sse [.sse3], vexAvx] do  -- LDDQU
     return .simdMove (.lddqu (← form invalid) (← vecReg) (← mem)),
   vector .p66 0x0FF1 [sinceMmx, evex [.avx512bw] .wig (.bytes 16)] do  -- PSLLW
     return .simdInt (.shift .shl .b16 (← orMmx (packed vecMem))),
   vector .p66 0x0FF2 [sinceMmx, evex [] .w0 (.bytes 16)] do  -- PSLLD
     return .simdInt (.shift .shl .b32 (← orMmx (packed vecMem))),
   vector .p66 0x0FF3 [sinceMmx, evex [] .w1 (.bytes 16)] do  -- PSLLQ
     return .simdInt (.shift .shl .b64 (← orMmx (packed vecMem))),
   vector .p66 0x0FF4 [sinceSse2, evex64] do  -- PMULUDQ
     return .simdInt (.binary (.pmuldq .unsigned) .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0FF5 [sinceMmx, evexBw] do  -- PMADDWD
     return .simdInt (.pmadd .pmaddwd (← orMmx (packed vecMem))),
   vector .p66 0x0FF6 [sinceSse1, evexBw] do  -- PSADBW
     return .simdInt (.psadbw (← orMmx unmasked)),
   vector .np 0x0FF7 [mmxOfSse] do  -- MASKMOVQ
     return .mmxMove (.maskmovq (← dataSeg) (← addressSize) (← mmxReg) (← mmxRm)),
   vector .p66 0x0FF7 [sse [.sse2], vexAvx128] do  -- MASKMOVDQU
     return .simdMove (.maskmovdqu (← encoding) (← dataSeg) (← addressSize) (← vecReg) (← vecRm)),
   vector .p66 0x0FF8 [sinceMmx, evexBw] do  -- PSUBB
     return .simdInt (.binary .psub .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FF9 [sinceMmx, evexBw] do  -- PSUBW
     return .simdInt (.binary .psub .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FFA [sinceMmx, evex32] do  -- PSUBD
     return .simdInt (.binary .psub .b32 (← orMmx (packed vecSource))),
   vector .p66 0x0FFB [sinceSse2, evex64] do  -- PSUBQ
     return .simdInt (.binary .psub .b64 (← orMmx (packed vecSource))),
   vector .p66 0x0FFC [sinceMmx, evexBw] do  -- PADDB
     return .simdInt (.binary .padd .b8 (← orMmx (packed vecSource))),
   vector .p66 0x0FFD [sinceMmx, evexBw] do  -- PADDW
     return .simdInt (.binary .padd .b16 (← orMmx (packed vecSource))),
   vector .p66 0x0FFE [sinceMmx, evex32] do  -- PADDD
     return .simdInt (.binary .padd .b32 (← orMmx (packed vecSource)))]

def map0FLines : List Line :=
  row0F0x ++ row0F1x ++ row0F2x ++ row0F3x ++ row0F4x ++ row0F5x ++ row0F6x ++ row0F7x ++
  row0F8x ++ row0F9x ++ row0FAx ++ row0FBx ++ row0FCx ++ row0FDx ++ row0FEx ++ row0FFx

end X86.Decode
