-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Base.Bits

/-! The CPUID instruction reports what a processor implements, one bit per feature. -/

@[expose] public section
namespace X86

structure CpuidResult where
  (eax ebx ecx edx : Bits 32)

inductive CpuidReg | eax | ebx | ecx | edx
  deriving DecidableEq

def CpuidResult.get (r : CpuidResult) : CpuidReg → Bits 32
  | .eax => r.eax
  | .ebx => r.ebx
  | .ecx => r.ecx
  | .edx => r.edx

/-- A feature is the CPUID bit that reports it. -/
structure Feature where
  (leaf subleaf : Nat)
  reg : CpuidReg
  bit : Nat
  deriving DecidableEq

def Feature.sse3 : Feature := ⟨1, 0, .ecx, 0⟩
def Feature.pclmulqdq : Feature := ⟨1, 0, .ecx, 1⟩
def Feature.monitor : Feature := ⟨1, 0, .ecx, 3⟩
def Feature.vmx : Feature := ⟨1, 0, .ecx, 5⟩
def Feature.smx : Feature := ⟨1, 0, .ecx, 6⟩
def Feature.speedStep : Feature := ⟨1, 0, .ecx, 7⟩
def Feature.ssse3 : Feature := ⟨1, 0, .ecx, 9⟩
def Feature.fma : Feature := ⟨1, 0, .ecx, 12⟩
def Feature.cmpxchg16b : Feature := ⟨1, 0, .ecx, 13⟩
def Feature.xtpr : Feature := ⟨1, 0, .ecx, 14⟩
def Feature.pcid : Feature := ⟨1, 0, .ecx, 17⟩
def Feature.sse41 : Feature := ⟨1, 0, .ecx, 19⟩
def Feature.sse42 : Feature := ⟨1, 0, .ecx, 20⟩
def Feature.x2apic : Feature := ⟨1, 0, .ecx, 21⟩
def Feature.movbe : Feature := ⟨1, 0, .ecx, 22⟩
def Feature.popcnt : Feature := ⟨1, 0, .ecx, 23⟩
def Feature.tscDeadline : Feature := ⟨1, 0, .ecx, 24⟩
def Feature.aes : Feature := ⟨1, 0, .ecx, 25⟩
def Feature.xsave : Feature := ⟨1, 0, .ecx, 26⟩
def Feature.osxsave : Feature := ⟨1, 0, .ecx, 27⟩
def Feature.avx : Feature := ⟨1, 0, .ecx, 28⟩
def Feature.f16c : Feature := ⟨1, 0, .ecx, 29⟩
def Feature.rdrand : Feature := ⟨1, 0, .ecx, 30⟩
def Feature.hypervisor : Feature := ⟨1, 0, .ecx, 31⟩

def Feature.fpu : Feature := ⟨1, 0, .edx, 0⟩
def Feature.debugExtensions : Feature := ⟨1, 0, .edx, 2⟩
def Feature.pse : Feature := ⟨1, 0, .edx, 3⟩
def Feature.tsc : Feature := ⟨1, 0, .edx, 4⟩
def Feature.msr : Feature := ⟨1, 0, .edx, 5⟩
def Feature.pae : Feature := ⟨1, 0, .edx, 6⟩
def Feature.cmpxchg8b : Feature := ⟨1, 0, .edx, 8⟩
def Feature.apic : Feature := ⟨1, 0, .edx, 9⟩
def Feature.sep : Feature := ⟨1, 0, .edx, 11⟩
def Feature.globalPages : Feature := ⟨1, 0, .edx, 13⟩
def Feature.cmov : Feature := ⟨1, 0, .edx, 15⟩
def Feature.pat : Feature := ⟨1, 0, .edx, 16⟩
def Feature.pse36 : Feature := ⟨1, 0, .edx, 17⟩
def Feature.clflush : Feature := ⟨1, 0, .edx, 19⟩
def Feature.mmx : Feature := ⟨1, 0, .edx, 23⟩
def Feature.fxsave : Feature := ⟨1, 0, .edx, 24⟩
def Feature.sse : Feature := ⟨1, 0, .edx, 25⟩
def Feature.sse2 : Feature := ⟨1, 0, .edx, 26⟩
def Feature.thermalMonitor : Feature := ⟨1, 0, .edx, 29⟩

def Feature.maskedWake : Feature := ⟨5, 0, .ecx, 1⟩
def Feature.monitorlessWait : Feature := ⟨5, 0, .ecx, 3⟩

def Feature.turbo : Feature := ⟨6, 0, .eax, 1⟩

def Feature.fsgsbase : Feature := ⟨7, 0, .ebx, 0⟩
def Feature.tscAdjust : Feature := ⟨7, 0, .ebx, 1⟩
def Feature.sgxPresent : Feature := ⟨7, 0, .ebx, 2⟩
def Feature.bmi1 : Feature := ⟨7, 0, .ebx, 3⟩
def Feature.hle : Feature := ⟨7, 0, .ebx, 4⟩
def Feature.avx2 : Feature := ⟨7, 0, .ebx, 5⟩
def Feature.x87DataOnException : Feature := ⟨7, 0, .ebx, 6⟩
def Feature.smep : Feature := ⟨7, 0, .ebx, 7⟩
def Feature.bmi2 : Feature := ⟨7, 0, .ebx, 8⟩
def Feature.invpcid : Feature := ⟨7, 0, .ebx, 10⟩
def Feature.rtm : Feature := ⟨7, 0, .ebx, 11⟩
def Feature.x87NoSelectors : Feature := ⟨7, 0, .ebx, 13⟩
def Feature.avx512f : Feature := ⟨7, 0, .ebx, 16⟩
def Feature.avx512dq : Feature := ⟨7, 0, .ebx, 17⟩
def Feature.rdseed : Feature := ⟨7, 0, .ebx, 18⟩
def Feature.adx : Feature := ⟨7, 0, .ebx, 19⟩
def Feature.smap : Feature := ⟨7, 0, .ebx, 20⟩
def Feature.avx512ifma : Feature := ⟨7, 0, .ebx, 21⟩
def Feature.clflushopt : Feature := ⟨7, 0, .ebx, 23⟩
def Feature.clwb : Feature := ⟨7, 0, .ebx, 24⟩
def Feature.avx512pf : Feature := ⟨7, 0, .ebx, 26⟩
def Feature.avx512er : Feature := ⟨7, 0, .ebx, 27⟩
def Feature.avx512cd : Feature := ⟨7, 0, .ebx, 28⟩
def Feature.sha : Feature := ⟨7, 0, .ebx, 29⟩
def Feature.avx512bw : Feature := ⟨7, 0, .ebx, 30⟩
def Feature.avx512vl : Feature := ⟨7, 0, .ebx, 31⟩

def Feature.avx512vbmi : Feature := ⟨7, 0, .ecx, 1⟩
def Feature.umip : Feature := ⟨7, 0, .ecx, 2⟩
def Feature.pku : Feature := ⟨7, 0, .ecx, 3⟩
def Feature.ospke : Feature := ⟨7, 0, .ecx, 4⟩
def Feature.waitpkg : Feature := ⟨7, 0, .ecx, 5⟩
def Feature.avx512vbmi2 : Feature := ⟨7, 0, .ecx, 6⟩
def Feature.cetSs : Feature := ⟨7, 0, .ecx, 7⟩
def Feature.gfni : Feature := ⟨7, 0, .ecx, 8⟩
def Feature.vaes : Feature := ⟨7, 0, .ecx, 9⟩
def Feature.vpclmulqdq : Feature := ⟨7, 0, .ecx, 10⟩
def Feature.avx512vnni : Feature := ⟨7, 0, .ecx, 11⟩
def Feature.avx512bitalg : Feature := ⟨7, 0, .ecx, 12⟩
def Feature.avx512vpopcntdq : Feature := ⟨7, 0, .ecx, 14⟩
def Feature.la57 : Feature := ⟨7, 0, .ecx, 16⟩
def Feature.rdpid : Feature := ⟨7, 0, .ecx, 22⟩
def Feature.keyLocker : Feature := ⟨7, 0, .ecx, 23⟩
def Feature.busLockDetect : Feature := ⟨7, 0, .ecx, 24⟩
def Feature.cldemote : Feature := ⟨7, 0, .ecx, 25⟩
def Feature.movdiri : Feature := ⟨7, 0, .ecx, 27⟩
def Feature.movdir64b : Feature := ⟨7, 0, .ecx, 28⟩
def Feature.enqcmd : Feature := ⟨7, 0, .ecx, 29⟩
def Feature.pks : Feature := ⟨7, 0, .ecx, 31⟩

def Feature.avx512x4vnniw : Feature := ⟨7, 0, .edx, 2⟩
def Feature.avx512x4fmaps : Feature := ⟨7, 0, .edx, 3⟩
def Feature.uintr : Feature := ⟨7, 0, .edx, 5⟩
def Feature.avx512vp2intersect : Feature := ⟨7, 0, .edx, 8⟩
def Feature.rtmAlwaysAborts : Feature := ⟨7, 0, .edx, 11⟩
def Feature.serialize : Feature := ⟨7, 0, .edx, 14⟩
def Feature.hybrid : Feature := ⟨7, 0, .edx, 15⟩
def Feature.tsxLdtrk : Feature := ⟨7, 0, .edx, 16⟩
def Feature.pconfig : Feature := ⟨7, 0, .edx, 18⟩
def Feature.cetIbt : Feature := ⟨7, 0, .edx, 20⟩
def Feature.amxBf16 : Feature := ⟨7, 0, .edx, 22⟩
def Feature.avx512fp16 : Feature := ⟨7, 0, .edx, 23⟩
def Feature.amxTile : Feature := ⟨7, 0, .edx, 24⟩
def Feature.amxInt8 : Feature := ⟨7, 0, .edx, 25⟩
def Feature.ibrs : Feature := ⟨7, 0, .edx, 26⟩
def Feature.stibp : Feature := ⟨7, 0, .edx, 27⟩
def Feature.ssbd : Feature := ⟨7, 0, .edx, 31⟩

def Feature.sha512 : Feature := ⟨7, 1, .eax, 0⟩
def Feature.sm3 : Feature := ⟨7, 1, .eax, 1⟩
def Feature.sm4 : Feature := ⟨7, 1, .eax, 2⟩
def Feature.raoInt : Feature := ⟨7, 1, .eax, 3⟩
def Feature.avxVnni : Feature := ⟨7, 1, .eax, 4⟩
def Feature.avx512bf16 : Feature := ⟨7, 1, .eax, 5⟩
def Feature.lass : Feature := ⟨7, 1, .eax, 6⟩
def Feature.cmpccxadd : Feature := ⟨7, 1, .eax, 7⟩
def Feature.fred : Feature := ⟨7, 1, .eax, 17⟩
def Feature.lkgs : Feature := ⟨7, 1, .eax, 18⟩
def Feature.wrmsrns : Feature := ⟨7, 1, .eax, 19⟩
def Feature.nmiSource : Feature := ⟨7, 1, .eax, 20⟩
def Feature.amxFp16 : Feature := ⟨7, 1, .eax, 21⟩
def Feature.hreset : Feature := ⟨7, 1, .eax, 22⟩
def Feature.avxIfma : Feature := ⟨7, 1, .eax, 23⟩
def Feature.lam : Feature := ⟨7, 1, .eax, 26⟩
def Feature.msrlist : Feature := ⟨7, 1, .eax, 27⟩
def Feature.movrs : Feature := ⟨7, 1, .eax, 31⟩

def Feature.pbndkb : Feature := ⟨7, 1, .ebx, 1⟩

def Feature.msrImm : Feature := ⟨7, 1, .ecx, 5⟩

def Feature.avxVnniInt8 : Feature := ⟨7, 1, .edx, 4⟩
def Feature.avxNeConvert : Feature := ⟨7, 1, .edx, 5⟩
def Feature.amxComplex : Feature := ⟨7, 1, .edx, 8⟩
def Feature.avxVnniInt16 : Feature := ⟨7, 1, .edx, 10⟩
def Feature.userMsr : Feature := ⟨7, 1, .edx, 15⟩
def Feature.uiretUif : Feature := ⟨7, 1, .edx, 17⟩
def Feature.avx10 : Feature := ⟨7, 1, .edx, 19⟩
def Feature.apx : Feature := ⟨7, 1, .edx, 21⟩
def Feature.mwait : Feature := ⟨7, 1, .edx, 23⟩

def Feature.psfd : Feature := ⟨7, 2, .edx, 0⟩
def Feature.ipredCtrl : Feature := ⟨7, 2, .edx, 1⟩
def Feature.rrsbaCtrl : Feature := ⟨7, 2, .edx, 2⟩
def Feature.ddpdU : Feature := ⟨7, 2, .edx, 3⟩
def Feature.bhiCtrl : Feature := ⟨7, 2, .edx, 4⟩

def Feature.xsaveopt : Feature := ⟨0xD, 1, .eax, 0⟩
def Feature.xsavec : Feature := ⟨0xD, 1, .eax, 1⟩
def Feature.xgetbvInUse : Feature := ⟨0xD, 1, .eax, 2⟩
def Feature.xsaves : Feature := ⟨0xD, 1, .eax, 3⟩
def Feature.xfd : Feature := ⟨0xD, 1, .eax, 4⟩

def Feature.sgx : Feature := ⟨0x12, 0, .eax, 0⟩

def Feature.ptwrite : Feature := ⟨0x14, 0, .ebx, 4⟩

def Feature.aesKeyLocker : Feature := ⟨0x19, 0, .ebx, 0⟩

def Feature.amxFp8 : Feature := ⟨0x1E, 1, .eax, 4⟩
def Feature.amxAvx512 : Feature := ⟨0x1E, 1, .eax, 7⟩
def Feature.amxMovrs : Feature := ⟨0x1E, 1, .eax, 8⟩

/-- Bit 1 of the AVX10 version, which is set for version 2. -/
def Feature.avx10v2 : Feature := ⟨0x24, 0, .ebx, 1⟩
def Feature.avx10Aux : Feature := ⟨0x24, 1, .ecx, 2⟩

/-- Conditional instructions, new destinations and flag suppression. -/
def Feature.apxNciNddNf : Feature := ⟨0x29, 0, .ebx, 0⟩

def Feature.lahf : Feature := ⟨0x80000001, 0, .ecx, 0⟩
def Feature.svm : Feature := ⟨0x80000001, 0, .ecx, 2⟩
def Feature.altMovCr8 : Feature := ⟨0x80000001, 0, .ecx, 4⟩
def Feature.lzcnt : Feature := ⟨0x80000001, 0, .ecx, 5⟩
def Feature.sse4a : Feature := ⟨0x80000001, 0, .ecx, 6⟩
def Feature.misalignedSse : Feature := ⟨0x80000001, 0, .ecx, 7⟩
def Feature.xop : Feature := ⟨0x80000001, 0, .ecx, 11⟩
def Feature.skinit : Feature := ⟨0x80000001, 0, .ecx, 12⟩
def Feature.lwp : Feature := ⟨0x80000001, 0, .ecx, 15⟩
def Feature.fma4 : Feature := ⟨0x80000001, 0, .ecx, 16⟩
def Feature.tce : Feature := ⟨0x80000001, 0, .ecx, 17⟩
def Feature.tbm : Feature := ⟨0x80000001, 0, .ecx, 21⟩
def Feature.perfctrCore : Feature := ⟨0x80000001, 0, .ecx, 23⟩
def Feature.northbridgeCounters : Feature := ⟨0x80000001, 0, .ecx, 24⟩
def Feature.breakpointMasks : Feature := ⟨0x80000001, 0, .ecx, 26⟩
def Feature.cacheCounters : Feature := ⟨0x80000001, 0, .ecx, 28⟩
def Feature.monitorx : Feature := ⟨0x80000001, 0, .ecx, 29⟩
def Feature.wideBreakpointMasks : Feature := ⟨0x80000001, 0, .ecx, 30⟩

def Feature.syscall : Feature := ⟨0x80000001, 0, .edx, 11⟩
def Feature.nx : Feature := ⟨0x80000001, 0, .edx, 20⟩
def Feature.mmxExt : Feature := ⟨0x80000001, 0, .edx, 22⟩
def Feature.fastFxsave : Feature := ⟨0x80000001, 0, .edx, 25⟩
def Feature.page1gb : Feature := ⟨0x80000001, 0, .edx, 26⟩
def Feature.rdtscp : Feature := ⟨0x80000001, 0, .edx, 27⟩
def Feature.longMode : Feature := ⟨0x80000001, 0, .edx, 29⟩
def Feature.amd3dNow : Feature := ⟨0x80000001, 0, .edx, 31⟩

def Feature.clzero : Feature := ⟨0x80000008, 0, .ebx, 0⟩
def Feature.retiredCounter : Feature := ⟨0x80000008, 0, .ebx, 1⟩
def Feature.x87PointersZeroed : Feature := ⟨0x80000008, 0, .ebx, 2⟩
def Feature.invlpgb : Feature := ⟨0x80000008, 0, .ebx, 3⟩
def Feature.rdpru : Feature := ⟨0x80000008, 0, .ebx, 4⟩
def Feature.mcommit : Feature := ⟨0x80000008, 0, .ebx, 8⟩
def Feature.wbnoinvd : Feature := ⟨0x80000008, 0, .ebx, 9⟩
def Feature.amdIbpb : Feature := ⟨0x80000008, 0, .ebx, 12⟩
def Feature.interruptibleWbinvd : Feature := ⟨0x80000008, 0, .ebx, 13⟩
def Feature.amdIbrs : Feature := ⟨0x80000008, 0, .ebx, 14⟩
def Feature.amdStibp : Feature := ⟨0x80000008, 0, .ebx, 15⟩
def Feature.noLongModeLimits : Feature := ⟨0x80000008, 0, .ebx, 20⟩
def Feature.invlpgbNested : Feature := ⟨0x80000008, 0, .ebx, 21⟩
def Feature.amdSsbd : Feature := ⟨0x80000008, 0, .ebx, 24⟩
def Feature.amdPsfd : Feature := ⟨0x80000008, 0, .ebx, 28⟩

def Feature.pml : Feature := ⟨0x8000000A, 0, .ecx, 4⟩
def Feature.enhancedTlbi : Feature := ⟨0x8000000A, 0, .ecx, 5⟩
def Feature.x2avicExtended : Feature := ⟨0x8000000A, 0, .ecx, 6⟩

def Feature.nestedPaging : Feature := ⟨0x8000000A, 0, .edx, 0⟩
def Feature.lbrVirt : Feature := ⟨0x8000000A, 0, .edx, 1⟩
def Feature.svmLock : Feature := ⟨0x8000000A, 0, .edx, 2⟩
def Feature.nrips : Feature := ⟨0x8000000A, 0, .edx, 3⟩
def Feature.tscRatio : Feature := ⟨0x8000000A, 0, .edx, 4⟩
def Feature.vmcbClean : Feature := ⟨0x8000000A, 0, .edx, 5⟩
def Feature.flushByAsid : Feature := ⟨0x8000000A, 0, .edx, 6⟩
def Feature.decodeAssists : Feature := ⟨0x8000000A, 0, .edx, 7⟩
def Feature.pmcVirt : Feature := ⟨0x8000000A, 0, .edx, 8⟩
def Feature.pauseFilter : Feature := ⟨0x8000000A, 0, .edx, 10⟩
def Feature.pauseThreshold : Feature := ⟨0x8000000A, 0, .edx, 12⟩
def Feature.avic : Feature := ⟨0x8000000A, 0, .edx, 13⟩
def Feature.vmsaveVirt : Feature := ⟨0x8000000A, 0, .edx, 15⟩
def Feature.vgif : Feature := ⟨0x8000000A, 0, .edx, 16⟩
def Feature.gmet : Feature := ⟨0x8000000A, 0, .edx, 17⟩
def Feature.x2avic : Feature := ⟨0x8000000A, 0, .edx, 18⟩
def Feature.sssCheck : Feature := ⟨0x8000000A, 0, .edx, 19⟩
def Feature.specCtrlVirt : Feature := ⟨0x8000000A, 0, .edx, 20⟩
def Feature.rogpt : Feature := ⟨0x8000000A, 0, .edx, 21⟩
def Feature.tlbiControl : Feature := ⟨0x8000000A, 0, .edx, 24⟩
def Feature.vnmi : Feature := ⟨0x8000000A, 0, .edx, 25⟩
def Feature.ibsVirt : Feature := ⟨0x8000000A, 0, .edx, 26⟩
def Feature.avicExtendedLvt : Feature := ⟨0x8000000A, 0, .edx, 27⟩
def Feature.vmcbAddressCheck : Feature := ⟨0x8000000A, 0, .edx, 28⟩
def Feature.busLockThreshold : Feature := ⟨0x8000000A, 0, .edx, 29⟩
def Feature.idleHltIntercept : Feature := ⟨0x8000000A, 0, .edx, 30⟩

def Feature.sev : Feature := ⟨0x8000001F, 0, .eax, 1⟩
def Feature.sevEs : Feature := ⟨0x8000001F, 0, .eax, 3⟩
def Feature.snp : Feature := ⟨0x8000001F, 0, .eax, 4⟩
def Feature.rmpquery : Feature := ⟨0x8000001F, 0, .eax, 6⟩
def Feature.transparentEncryption : Feature := ⟨0x8000001F, 0, .eax, 16⟩
def Feature.rmpread : Feature := ⟨0x8000001F, 0, .eax, 21⟩

def Feature.nullSelectorClearsBase : Feature := ⟨0x80000021, 0, .eax, 6⟩
def Feature.upperAddressIgnore : Feature := ⟨0x80000021, 0, .eax, 7⟩
def Feature.automaticIbrs : Feature := ⟨0x80000021, 0, .eax, 8⟩
def Feature.cpuidFaulting : Feature := ⟨0x80000021, 0, .eax, 17⟩
def Feature.avx512Bmm : Feature := ⟨0x80000021, 0, .eax, 23⟩
def Feature.eraps : Feature := ⟨0x80000021, 0, .eax, 24⟩
def Feature.sbpb : Feature := ⟨0x80000021, 0, .eax, 27⟩

def Feature.lbrStack : Feature := ⟨0x80000022, 0, .eax, 1⟩

def CpuidResult.without (r : CpuidResult) (f : Feature) : CpuidResult :=
  match f.reg with
  | .eax => { r with eax := r.eax.setBit f.bit false }
  | .ebx => { r with ebx := r.ebx.setBit f.bit false }
  | .ecx => { r with ecx := r.ecx.setBit f.bit false }
  | .edx => { r with edx := r.edx.setBit f.bit false }

end X86
