-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Vmx

/-! What a VMX exit reports, and the numbers of exit reasons. SDM 3C 27, 3D Appendix C. -/

@[expose] public section
namespace X86

/-- What an exit reports. `none` is a value the manual leaves open. -/
structure VmxExit where
  code : Nat
  (qualification linear : Option (Bits 64))
  /-- The event that exits, with its error code in the upper half. -/
  event : Option (Bits 64)
  nextRip : Option (Bits 64)
  /-- Fields that get another value than the usual one. -/
  details : VmcsFields

def VmxExit.plain (code : Nat) : VmxExit := ⟨code, none, none, none, none, []⟩

def VmxExit.qualified (code : Nat) (info : Bits 64) : VmxExit :=
  { plain code with qualification := some info }

namespace VmxExit
def exception : Nat := 0
def interrupt : Nat := 1
def tripleFault : Nat := 2
def init : Nat := 3
def sipi : Nat := 4
def interruptWindow : Nat := 7
def nmiWindow : Nat := 8
def taskSwitch : Nat := 9
def cpuid : Nat := 10
def getsec : Nat := 11
def hlt : Nat := 12
def invd : Nat := 13
def invlpg : Nat := 14
def rdpmc : Nat := 15
def rdtsc : Nat := 16
def vmcall : Nat := 18
def vmclear : Nat := 19
def vmlaunch : Nat := 20
def vmptrld : Nat := 21
def vmptrst : Nat := 22
def vmread : Nat := 23
def vmresume : Nat := 24
def vmwrite : Nat := 25
def vmxoff : Nat := 26
def vmxon : Nat := 27
def controlReg : Nat := 28
def debugReg : Nat := 29
def io : Nat := 30
def rdmsr : Nat := 31
def wrmsr : Nat := 32
def invalidGuest : Nat := 33
def msrLoading : Nat := 34
def mwait : Nat := 36
def monitorTrap : Nat := 37
def monitor : Nat := 39
def pause : Nat := 40
def tprThreshold : Nat := 43
def apicAccess : Nat := 44
def virtualizedEoi : Nat := 45
def tableRegister : Nat := 46
def systemSegment : Nat := 47
def eptViolation : Nat := 48
def eptMisconfigured : Nat := 49
def invept : Nat := 50
def rdtscp : Nat := 51
def preemption : Nat := 52
def invvpid : Nat := 53
def wbinvd : Nat := 54
def xsetbv : Nat := 55
def apicWrite : Nat := 56
def rdrand : Nat := 57
def invpcid : Nat := 58
def vmfunc : Nat := 59
def encls : Nat := 60
def rdseed : Nat := 61
def logFull : Nat := 62
def xsaves : Nat := 63
def xrstors : Nat := 64
def pconfig : Nat := 65
def umwait : Nat := 67
def tpause : Nat := 68
def loadiwkey : Nat := 69
def busLock : Nat := 74
def instructionTimeout : Nat := 75
def seamcall : Nat := 76
def tdcall : Nat := 77
def rdmsrlist : Nat := 78
def wrmsrlist : Nat := 79
def urdmsr : Nat := 80
def uwrmsr : Nat := 81
def rdmsrImm : Nat := 84
def wrmsrnsImm : Nat := 85
end VmxExit

end X86
