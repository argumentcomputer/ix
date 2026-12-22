-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.VmxState

/-! The numbers of VMCS fields, and the layout of some. SDM 3D Appendix B. -/

@[expose] public section
namespace X86
namespace Vmcs

def get (v : Vmcs) (field : Nat) : Bits 64 := (v.fields.lookup field).getD 0#64
def set (v : Vmcs) (field : Nat) (x : Bits 64) : Vmcs :=
  { v with fields := (field, x) :: v.fields.filter (·.1 != field) }
def setAll (v : Vmcs) (xs : VmcsFields) : Vmcs := xs.foldl (fun w x => w.set x.1 x.2) v

/-! What a number says of its field. SDM 3C Table 27-22. -/

/-- The bits that a number may set. -/
def numberBits : Bits 64 := 0x6FFF#64
def widthCode (field : Nat) : Nat := field / 2 ^ 13 % 4
def typeCode (field : Nat) : Nat := field / 2 ^ 10 % 4

def width (field : Nat) : Nat := [16, 64, 32, 64].getD (widthCode field) 0
def hasUpperHalf (field : Nat) : Bool := widthCode field == 1
def reportsExit (field : Nat) : Bool := typeCode field == 1
def holdsGuest (field : Nat) : Bool := typeCode field == 2

/-! ## The fields -/

def vpid : Nat := 0x0
def notificationVector : Nat := 0x2
def eptpIndex : Nat := 0x4
def hlatPrefixSize : Nat := 0x6
def lastPidPointer : Nat := 0x8
def timerVector : Nat := 0xA
def guestInterruptStatus : Nat := 0x810
def pmlIndex : Nat := 0x812
def guestUinv : Nat := 0x814
def ioBitmapA : Nat := 0x2000
def ioBitmapB : Nat := 0x2002
def msrBitmaps : Nat := 0x2004
def exitMsrStore : Nat := 0x2006
def exitMsrLoad : Nat := 0x2008
def entryMsrLoad : Nat := 0x200A
def executiveVmcs : Nat := 0x200C
def pmlAddress : Nat := 0x200E
def tscOffset : Nat := 0x2010
def virtualApic : Nat := 0x2012
def apicAccess : Nat := 0x2014
def postedDescriptor : Nat := 0x2016
def functionControls : Nat := 0x2018
def eptPointer : Nat := 0x201A
def eoiExitBitmaps : Nat := 0x201C
def eptpList : Nat := 0x2024
def vmreadBitmap : Nat := 0x2026
def vmwriteBitmap : Nat := 0x2028
def veInformation : Nat := 0x202A
def xssExiting : Nat := 0x202C
def enclsExiting : Nat := 0x202E
def subPageTable : Nat := 0x2030
def tscMultiplier : Nat := 0x2032
def tertiaryControls : Nat := 0x2034
def lowPasidDirectory : Nat := 0x2038
def highPasidDirectory : Nat := 0x203A
def sharedEptPointer : Nat := 0x203C
def pconfigExiting : Nat := 0x203E
def hlatPointer : Nat := 0x2040
def pidPointerTable : Nat := 0x2042
def secondaryExitControls : Nat := 0x2044
def specCtrlMask : Nat := 0x204A
def specCtrlShadow : Nat := 0x204C
def deadlineShadow : Nat := 0x204E
def injectedData : Nat := 0x2052
def guestPhysical : Nat := 0x2400
def msrData : Nat := 0x2402
def originalData : Nat := 0x2404
def extendedInfo : Nat := 0x2406
def linkPointer : Nat := 0x2800
def guestDebugCtl : Nat := 0x2802
def guestPat : Nat := 0x2804
def guestEfer : Nat := 0x2806
def guestPerfControl : Nat := 0x2808
def guestPdpte0 : Nat := 0x280A
def guestBndcfgs : Nat := 0x2812
def guestRtitCtl : Nat := 0x2814
def guestLbrCtl : Nat := 0x2816
def guestPkrs : Nat := 0x2818
def guestSpecCtrl : Nat := 0x282E
def guestDeadline : Nat := 0x2830
def hostPat : Nat := 0x2C00
def hostEfer : Nat := 0x2C02
def hostPerfControl : Nat := 0x2C04
def hostPkrs : Nat := 0x2C06
def hostSpecCtrl : Nat := 0x2C1A
def pinControls : Nat := 0x4000
def primaryControls : Nat := 0x4002
def exceptionBitmap : Nat := 0x4004
def pageFaultMask : Nat := 0x4006
def pageFaultMatch : Nat := 0x4008
def cr3TargetCount : Nat := 0x400A
def exitControls : Nat := 0x400C
def exitMsrStoreCount : Nat := 0x400E
def exitMsrLoadCount : Nat := 0x4010
def entryControls : Nat := 0x4012
def entryMsrLoadCount : Nat := 0x4014
def injectedEvent : Nat := 0x4016
def injectedErrorCode : Nat := 0x4018
def injectedLength : Nat := 0x401A
def tprThreshold : Nat := 0x401C
def secondaryControls : Nat := 0x401E
def pauseGap : Nat := 0x4020
def pauseWindow : Nat := 0x4022
def timeoutControl : Nat := 0x4024
def seamKeyId : Nat := 0x4026
def instructionError : Nat := 0x4400
def exitReason : Nat := 0x4402
def exitingEvent : Nat := 0x4404
def originalEvent : Nat := 0x4408
def instructionLength : Nat := 0x440C
def instructionInfo : Nat := 0x440E
def guestGdtrLimit : Nat := 0x4810
def guestIdtrLimit : Nat := 0x4812
def interruptibility : Nat := 0x4824
def activityState : Nat := 0x4826
def guestSmbase : Nat := 0x4828
def guestSysenterCs : Nat := 0x482A
def preemptionTimer : Nat := 0x482E
def hostSysenterCs : Nat := 0x4C00
def cr0Mask : Nat := 0x6000
def cr4Mask : Nat := 0x6002
def cr0Shadow : Nat := 0x6004
def cr4Shadow : Nat := 0x6006
def cr3Targets : Nat := 0x6008
def exitQualification : Nat := 0x6400
def ioRcx : Nat := 0x6402
def ioRsi : Nat := 0x6404
def ioRdi : Nat := 0x6406
def ioRip : Nat := 0x6408
def guestLinear : Nat := 0x640A
def guestCr0 : Nat := 0x6800
def guestCr3 : Nat := 0x6802
def guestCr4 : Nat := 0x6804
def guestGdtrBase : Nat := 0x6816
def guestIdtrBase : Nat := 0x6818
def guestDr7 : Nat := 0x681A
def guestRsp : Nat := 0x681C
def guestRip : Nat := 0x681E
def guestRflags : Nat := 0x6820
def pendingDebug : Nat := 0x6822
def guestSysenterEsp : Nat := 0x6824
def guestSysenterEip : Nat := 0x6826
def guestCet : Nat := 0x6828
def guestSsp : Nat := 0x682A
def hostCr0 : Nat := 0x6C00
def hostCr3 : Nat := 0x6C02
def hostCr4 : Nat := 0x6C04
def hostFsBase : Nat := 0x6C06
def hostGsBase : Nat := 0x6C08
def hostTrBase : Nat := 0x6C0A
def hostGdtrBase : Nat := 0x6C0C
def hostIdtrBase : Nat := 0x6C0E
def hostSysenterEsp : Nat := 0x6C10
def hostSysenterEip : Nat := 0x6C12
def hostRsp : Nat := 0x6C14
def hostRip : Nat := 0x6C16
def hostCet : Nat := 0x6C18
def hostSsp : Nat := 0x6C1A

/-- The segment registers, in the order of their fields. -/
inductive Slot | es | cs | ss | ds | fs | gs | ldtr | tr
  deriving DecidableEq

def Slot.all : List Slot := [.es, .cs, .ss, .ds, .fs, .gs, .ldtr, .tr]

def Slot.number (k : Slot) : Nat := all.idxOf k

def guestSelector (k : Slot) : Nat := 0x800 + 2 * k.number
def guestLimit (k : Slot) : Nat := 0x4800 + 2 * k.number
def guestRights (k : Slot) : Nat := 0x4814 + 2 * k.number
def guestBase (k : Slot) : Nat := 0x6806 + 2 * k.number
def hostEsSelector : Nat := 0xC00
def hostTrSelector : Nat := 0xC0C
def guestPdptes : List Nat := (List.range 4).map (guestPdpte0 + 2 * ·)

/-- The bits of `guestRights` that are not reserved. -/
def definedRights : Bits 64 := 0x1F0FF#64

/-- FRED's MSRs are numbered CONFIG, RSP1 to RSP3, STKLVLS, SSP1 to SSP3. -/
def guestFred (k : Nat) : Nat := 0x281A + 2 * k
def hostFred (k : Nat) : Nat := 0x2C08 + 2 * k

end Vmcs

/-- The root of EPT, with controls in its low bits. SDM 3C 27.6.11. -/
abbrev EptPointer := Bits 64

namespace EptPointer
variable (p : EptPointer)

def memoryType : Nat := p.field 0 3
def levels : Nat := p.field 3 3 + 1
def setsFlags : Bool := p.bit 6
def checksShadowStacks : Bool := p.bit 7

end EptPointer
end X86
