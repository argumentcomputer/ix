-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Sem.Fault
public import X86.State.VmxControl
public import X86.Msr.Masks

/-! The MSRs that say what a processor's VMX allows. SDM 3D Appendix A. -/

@[expose] public section
namespace X86
open Insn Vmcs

/-- The bits that must be set, and those that may be. -/
structure AllowedBits where
  (required allowed : Bits 64)

def AllowedBits.ofHalves (x : Bits 64) : AllowedBits := ⟨x &&& ~~~high32, x >>> 32⟩

def AllowedBits.admits (s : AllowedBits) (checked v : Bits 64) : Bool :=
  ((s.required &&& ~~~v) ||| (v &&& ~~~s.allowed)) &&& checked == 0#64

/-- A field with default1 controls. `msr` reports them all as required, and `trueMsr` only those
that are. A.2. -/
structure Default1Field where
  (field msr trueMsr : Nat)
  default1 : Bits 64

def Default1Field.all : List Default1Field :=
  [⟨pinControls, 0x481, 0x48D, 0x16#64⟩, ⟨primaryControls, 0x482, 0x48E, 0x401E172#64⟩,
   ⟨exitControls, 0x483, 0x48F, 0x36DFF#64⟩, ⟨entryControls, 0x484, 0x490, 0x11FF#64⟩]

namespace VmxMsr
def basic : Nat := 0x480
def misc : Nat := 0x485
def cr0Fixed0 : Nat := 0x486
def cr0Fixed1 : Nat := 0x487
def cr4Fixed0 : Nat := 0x488
def cr4Fixed1 : Nat := 0x489
def secondary : Nat := 0x48B
def eptVpid : Nat := 0x48C
def functions : Nat := 0x491
def tertiary : Nat := 0x492
def secondaryExit : Nat := 0x493

/-- Each exists if the processor allows one of the controls. -/
def optional : List (Nat × List VmxControl) :=
  [(secondary, [.secondary]), (eptVpid, [.ept, .enableVpid]), (functions, [.functions]),
   (tertiary, [.tertiary]), (secondaryExit, [.secondaryExit])]

end VmxMsr

namespace VmxSupport
variable (x : VmxSupport)

def basic : Bits 64 := x.capability VmxMsr.basic
def misc : Bits 64 := x.capability VmxMsr.misc
def cr0 : AllowedBits := ⟨x.capability VmxMsr.cr0Fixed0, x.capability VmxMsr.cr0Fixed1⟩
def cr4 : AllowedBits := ⟨x.capability VmxMsr.cr4Fixed0, x.capability VmxMsr.cr4Fixed1⟩
def eptVpid : Bits 64 := x.capability VmxMsr.eptVpid

def revision : Bits 31 := x.basic.slice 0 31
def regionBytes : Nat := x.basic.field 32 13
def narrowAddresses : Bool := x.basic.bit 48
def dualMonitor : Bool := x.basic.bit 49
def memoryType : Nat := x.basic.field 50 4
def reportsStringPorts : Bool := x.basic.bit 54
def hasTrueMsrs : Bool := x.basic.bit 55
def freeErrorCodes : Bool := x.basic.bit 56
def nestedExceptions : Bool := x.basic.bit 58

def timerRate : Nat := x.misc.field 0 5
def savesLongMode : Bool := x.misc.bit 5
def hasActivity (state : Nat) : Bool := state == 0 || (state ≤ᵇ 3 && x.misc.bit (5 + state))
def tracesInVmx : Bool := x.misc.bit 14
def cr3TargetLimit : Nat := x.misc.field 16 9
def msrListLimit : Nat := 512 * (x.misc.field 25 3 + 1)
def writesExitFields : Bool := x.misc.bit 29
def emptyInstructions : Bool := x.misc.bit 30

/-- Each field of controls. -/
def controls : List (Nat × AllowedBits) :=
  (Default1Field.all.map fun f =>
    (f.field, .ofHalves (x.capability (if x.hasTrueMsrs then f.trueMsr else f.msr)))) ++
  [(secondaryControls, .ofHalves (x.capability VmxMsr.secondary)),
   (functionControls, ⟨0#64, x.capability VmxMsr.functions⟩),
   (tertiaryControls, ⟨0#64, x.capability VmxMsr.tertiary⟩),
   (secondaryExitControls, ⟨0#64, x.capability VmxMsr.secondaryExit⟩)]

def allows (c : VmxControl) : Bool :=
  (c :: (VmxControl.activators.lookup c.field).getD []).all fun d =>
    (x.controls.lookup d.field).any (·.allowed.bit d.bit)

def hasCapability (index : Nat) : Bool :=
  if Default1Field.all.any (·.trueMsr == index) then x.hasTrueMsrs
  else (VmxMsr.optional.lookup index).all (·.any x.allows)

def hasField (field : Nat) : Bool := x.kept field != 0#64

/-- The part of an image that lies in the region. -/
def inRegion (image : VmcsImage) : VmcsImage :=
  Bits.zext 32704 (image.slice 0 (8 * (x.regionBytes - 8)))

end VmxSupport

/-- An unrestricted guest may clear PE and PG. -/
def Vmcs.checkedInCr0 (v : Vmcs) : Bits 64 :=
  if v.has .unrestricted then ~~~bitsAt [0, 31] else everyBit

def CpuModel.describesVmx (c : CpuModel) (index : Bits 32) : Bool :=
  !c.hasQuirk .amdRegisters && VmxMsr.basic ≤ᵇ index.toNat && index.toNat ≤ᵇ VmxMsr.secondaryExit

/-! The bits of IA32_VMX_EPT_VPID_CAP. A.10. -/
namespace EptCapability
def executeOnly : Nat := 0
def fourLevels : Nat := 6
def fiveLevels : Nat := 7
def uncached : Nat := 8
def writeBack : Nat := 14
def pages2m : Nat := 16
def pages1g : Nat := 17
def invept : Nat := 20
def flags : Nat := 21
def advancedReports : Nat := 22
def shadowStacks : Nat := 23
def inveptKinds : Nat := 24
def invvpid : Nat := 32
def invvpidKinds : Nat := 40
end EptCapability

/-- SDM 3C 29.2.1.1. -/
def CpuModel.acceptsEptPointer (c : CpuModel) (p : EptPointer) : Bool :=
  let offers := c.vmx.eptVpid.bit
  ([(0, EptCapability.uncached), (6, EptCapability.writeBack)].lookup p.memoryType).any offers &&
    ([(4, EptCapability.fourLevels), (5, EptCapability.fiveLevels)].lookup p.levels).any offers &&
    (!p.setsFlags || offers EptCapability.flags) &&
    (!p.checksShadowStacks || offers EptCapability.shadowStacks) &&
    c.aligned 12 (p &&& ~~~bitsBelow 8)

end X86
