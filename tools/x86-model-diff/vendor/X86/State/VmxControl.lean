-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.State.Vmcs

/-! The controls in a VMCS, and the fields that exist only with a control.
SDM 3C 27.6 to 27.8, 3D Appendix B. -/

@[expose] public section
namespace X86

structure VmxControl where
  (field bit : Nat)

namespace VmxControl
open Vmcs

def interruptExiting : VmxControl := ⟨pinControls, 0⟩
def nmiExiting : VmxControl := ⟨pinControls, 3⟩
def virtualNmis : VmxControl := ⟨pinControls, 5⟩
def preemption : VmxControl := ⟨pinControls, 6⟩
def postedInterrupts : VmxControl := ⟨pinControls, 7⟩

def interruptWindow : VmxControl := ⟨primaryControls, 2⟩
def tscOffsetting : VmxControl := ⟨primaryControls, 3⟩
def hltExiting : VmxControl := ⟨primaryControls, 7⟩
def invlpgExiting : VmxControl := ⟨primaryControls, 9⟩
def mwaitExiting : VmxControl := ⟨primaryControls, 10⟩
def rdpmcExiting : VmxControl := ⟨primaryControls, 11⟩
def rdtscExiting : VmxControl := ⟨primaryControls, 12⟩
def cr3LoadExiting : VmxControl := ⟨primaryControls, 15⟩
def cr3StoreExiting : VmxControl := ⟨primaryControls, 16⟩
def tertiary : VmxControl := ⟨primaryControls, 17⟩
def cr8LoadExiting : VmxControl := ⟨primaryControls, 19⟩
def cr8StoreExiting : VmxControl := ⟨primaryControls, 20⟩
def tprShadow : VmxControl := ⟨primaryControls, 21⟩
def nmiWindow : VmxControl := ⟨primaryControls, 22⟩
def movDrExiting : VmxControl := ⟨primaryControls, 23⟩
def ioExiting : VmxControl := ⟨primaryControls, 24⟩
def ioBitmaps : VmxControl := ⟨primaryControls, 25⟩
def monitorTrap : VmxControl := ⟨primaryControls, 27⟩
def useMsrBitmaps : VmxControl := ⟨primaryControls, 28⟩
def monitorExiting : VmxControl := ⟨primaryControls, 29⟩
def pauseExiting : VmxControl := ⟨primaryControls, 30⟩
def secondary : VmxControl := ⟨primaryControls, 31⟩

def apicAccesses : VmxControl := ⟨secondaryControls, 0⟩
def ept : VmxControl := ⟨secondaryControls, 1⟩
def tableExiting : VmxControl := ⟨secondaryControls, 2⟩
def enableRdtscp : VmxControl := ⟨secondaryControls, 3⟩
def x2apicMode : VmxControl := ⟨secondaryControls, 4⟩
def enableVpid : VmxControl := ⟨secondaryControls, 5⟩
def wbinvdExiting : VmxControl := ⟨secondaryControls, 6⟩
def unrestricted : VmxControl := ⟨secondaryControls, 7⟩
def apicRegisters : VmxControl := ⟨secondaryControls, 8⟩
def interruptDelivery : VmxControl := ⟨secondaryControls, 9⟩
def pauseLoopExiting : VmxControl := ⟨secondaryControls, 10⟩
def rdrandExiting : VmxControl := ⟨secondaryControls, 11⟩
def enableInvpcid : VmxControl := ⟨secondaryControls, 12⟩
def functions : VmxControl := ⟨secondaryControls, 13⟩
def shadowing : VmxControl := ⟨secondaryControls, 14⟩
def enclsExits : VmxControl := ⟨secondaryControls, 15⟩
def rdseedExiting : VmxControl := ⟨secondaryControls, 16⟩
def pml : VmxControl := ⟨secondaryControls, 17⟩
def eptViolationVe : VmxControl := ⟨secondaryControls, 18⟩
def concealInGuest : VmxControl := ⟨secondaryControls, 19⟩
def enableXsaves : VmxControl := ⟨secondaryControls, 20⟩
def pasidTranslation : VmxControl := ⟨secondaryControls, 21⟩
def modeBasedExecute : VmxControl := ⟨secondaryControls, 22⟩
def subPageWrites : VmxControl := ⟨secondaryControls, 23⟩
def tracePhysical : VmxControl := ⟨secondaryControls, 24⟩
def tscScaling : VmxControl := ⟨secondaryControls, 25⟩
def enableUserWait : VmxControl := ⟨secondaryControls, 26⟩
def enablePconfig : VmxControl := ⟨secondaryControls, 27⟩
def busLockExiting : VmxControl := ⟨secondaryControls, 30⟩
def instructionTimeout : VmxControl := ⟨secondaryControls, 31⟩

def loadiwkeyExiting : VmxControl := ⟨tertiaryControls, 0⟩
def hlat : VmxControl := ⟨tertiaryControls, 1⟩
def pagingWrite : VmxControl := ⟨tertiaryControls, 2⟩
def pagingVerification : VmxControl := ⟨tertiaryControls, 3⟩
def ipiVirtualization : VmxControl := ⟨tertiaryControls, 4⟩
def seamWidth : VmxControl := ⟨tertiaryControls, 5⟩
def enableMsrLists : VmxControl := ⟨tertiaryControls, 6⟩
def virtualSpecCtrl : VmxControl := ⟨tertiaryControls, 7⟩
def apicTimer : VmxControl := ⟨tertiaryControls, 8⟩
def enablePbndkb : VmxControl := ⟨tertiaryControls, 9⟩
def pebsPhysical : VmxControl := ⟨tertiaryControls, 12⟩

def eptpSwitching : VmxControl := ⟨functionControls, 0⟩

def saveDebug : VmxControl := ⟨exitControls, 2⟩
def host64 : VmxControl := ⟨exitControls, 9⟩
def loadHostPerf : VmxControl := ⟨exitControls, 12⟩
def acknowledge : VmxControl := ⟨exitControls, 15⟩
def savePat : VmxControl := ⟨exitControls, 18⟩
def loadHostPat : VmxControl := ⟨exitControls, 19⟩
def saveEfer : VmxControl := ⟨exitControls, 20⟩
def loadHostEfer : VmxControl := ⟨exitControls, 21⟩
def saveTimer : VmxControl := ⟨exitControls, 22⟩
def clearBndcfgs : VmxControl := ⟨exitControls, 23⟩
def concealAtExit : VmxControl := ⟨exitControls, 24⟩
def clearRtitCtl : VmxControl := ⟨exitControls, 25⟩
def clearLbrCtl : VmxControl := ⟨exitControls, 26⟩
def clearUinv : VmxControl := ⟨exitControls, 27⟩
def loadHostCet : VmxControl := ⟨exitControls, 28⟩
def loadHostPkrs : VmxControl := ⟨exitControls, 29⟩
def savePerf : VmxControl := ⟨exitControls, 30⟩
def secondaryExit : VmxControl := ⟨exitControls, 31⟩

def saveFred : VmxControl := ⟨secondaryExitControls, 0⟩
def loadHostFred : VmxControl := ⟨secondaryExitControls, 1⟩
def loadHostSpecCtrl : VmxControl := ⟨secondaryExitControls, 2⟩
def reportBusyStack : VmxControl := ⟨secondaryExitControls, 3⟩

def loadDebug : VmxControl := ⟨entryControls, 2⟩
def guest64 : VmxControl := ⟨entryControls, 9⟩
def enterSmm : VmxControl := ⟨entryControls, 10⟩
def endDualMonitor : VmxControl := ⟨entryControls, 11⟩
def loadGuestPerf : VmxControl := ⟨entryControls, 13⟩
def loadGuestPat : VmxControl := ⟨entryControls, 14⟩
def loadGuestEfer : VmxControl := ⟨entryControls, 15⟩
def loadBndcfgs : VmxControl := ⟨entryControls, 16⟩
def concealAtEntry : VmxControl := ⟨entryControls, 17⟩
def loadRtitCtl : VmxControl := ⟨entryControls, 18⟩
def loadUinv : VmxControl := ⟨entryControls, 19⟩
def loadGuestCet : VmxControl := ⟨entryControls, 20⟩
def loadLbrCtl : VmxControl := ⟨entryControls, 21⟩
def loadGuestPkrs : VmxControl := ⟨entryControls, 22⟩
def loadGuestFred : VmxControl := ⟨entryControls, 23⟩
def loadGuestSpecCtrl : VmxControl := ⟨entryControls, 24⟩
def seamTelemetry : VmxControl := ⟨entryControls, 25⟩

/-- Entering with any other control changed from its default is stuck. -/
def modelled : List VmxControl :=
  [interruptExiting, nmiExiting, virtualNmis, preemption, interruptWindow, tscOffsetting,
   hltExiting, invlpgExiting, mwaitExiting, rdpmcExiting, rdtscExiting, cr3LoadExiting,
   cr3StoreExiting, tertiary, cr8LoadExiting, cr8StoreExiting, tprShadow, nmiWindow,
   movDrExiting, ioExiting, ioBitmaps, monitorTrap, useMsrBitmaps, monitorExiting, pauseExiting,
   secondary, ept, tableExiting, enableRdtscp, enableVpid, wbinvdExiting, unrestricted,
   pauseLoopExiting, rdrandExiting, enableInvpcid, functions, enclsExits, rdseedExiting,
   concealInGuest, enableXsaves, modeBasedExecute, tscScaling, enableUserWait, enablePconfig,
   busLockExiting, loadiwkeyExiting, enableMsrLists, virtualSpecCtrl, enablePbndkb,
   eptpSwitching, saveDebug, host64, loadHostPerf, acknowledge, savePat, loadHostPat, saveEfer,
   loadHostEfer, saveTimer, clearBndcfgs, concealAtExit, clearRtitCtl, clearLbrCtl, clearUinv,
   loadHostCet, loadHostPkrs, savePerf, secondaryExit, saveFred, loadHostFred, loadHostSpecCtrl,
   loadDebug, guest64, enterSmm, endDualMonitor, loadGuestPerf, loadGuestPat, loadGuestEfer,
   loadBndcfgs, concealAtEntry, loadRtitCtl, loadUinv, loadGuestCet, loadLbrCtl, loadGuestPkrs,
   loadGuestFred, loadGuestSpecCtrl, postedInterrupts, apicAccesses, x2apicMode, apicRegisters,
   interruptDelivery, shadowing, pml, eptViolationVe, ipiVirtualization, instructionTimeout,
   pagingWrite]

/-- An entry checks these, and is stuck if it passes with one of them on. -/
def checkedOnly : List VmxControl :=
  [pasidTranslation, subPageWrites, tracePhysical, hlat, pagingVerification, seamWidth,
   apicTimer, pebsPhysical, reportBusyStack, seamTelemetry]

/-- The controls that must be on for a field of controls to count. -/
def activators : List (Nat × List VmxControl) :=
  [(secondaryControls, [secondary]), (tertiaryControls, [tertiary]),
   (functionControls, [secondary, functions]), (secondaryExitControls, [secondaryExit])]

end VmxControl

namespace Vmcs

def counts (v : Vmcs) (field : Nat) : Bool :=
  ((VmxControl.activators.lookup field).getD []).all fun c => (v.get c.field).bit c.bit

def has (v : Vmcs) (c : VmxControl) : Bool := (v.get c.field).bit c.bit && v.counts c.field

/-- Consecutive fields that exist if the processor allows one of the controls. -/
structure Run where
  (first count : Nat)
  needs : List VmxControl

def Run.fields (x : Run) : List Nat := (List.range x.count).map (x.first + 2 * ·)

def basicRuns : List Run :=
  [⟨guestSelector .es, 8, []⟩, ⟨hostEsSelector, 7, []⟩, ⟨ioBitmapA, 2, []⟩, ⟨exitMsrStore, 4, []⟩,
   ⟨tscOffset, 1, []⟩, ⟨linkPointer, 2, []⟩, ⟨pinControls, 14, []⟩, ⟨instructionError, 8, []⟩,
   ⟨guestLimit .es, 22, []⟩, ⟨hostSysenterCs, 1, []⟩, ⟨cr0Mask, 8, []⟩, ⟨exitQualification, 6, []⟩,
   ⟨guestCr0, 20, []⟩, ⟨hostCr0, 12, []⟩]

def optionalRuns : List Run :=
  [⟨vpid, 1, [.enableVpid]⟩, ⟨notificationVector, 1, [.postedInterrupts]⟩,
   ⟨eptpIndex, 1, [.eptViolationVe]⟩, ⟨hlatPrefixSize, 1, [.hlat]⟩,
   ⟨lastPidPointer, 1, [.ipiVirtualization]⟩, ⟨timerVector, 1, [.apicTimer]⟩,
   ⟨guestInterruptStatus, 1, [.interruptDelivery]⟩, ⟨pmlIndex, 1, [.pml]⟩,
   ⟨guestUinv, 1, [.clearUinv, .loadUinv]⟩, ⟨msrBitmaps, 1, [.useMsrBitmaps]⟩,
   ⟨pmlAddress, 1, [.pml]⟩, ⟨virtualApic, 1, [.tprShadow]⟩, ⟨apicAccess, 1, [.apicAccesses]⟩,
   ⟨postedDescriptor, 1, [.postedInterrupts]⟩, ⟨functionControls, 1, [.functions]⟩,
   ⟨eptPointer, 1, [.ept]⟩, ⟨eoiExitBitmaps, 4, [.interruptDelivery]⟩,
   ⟨eptpList, 1, [.eptpSwitching]⟩, ⟨vmreadBitmap, 2, [.shadowing]⟩,
   ⟨veInformation, 1, [.eptViolationVe]⟩, ⟨xssExiting, 1, [.enableXsaves]⟩,
   ⟨enclsExiting, 1, [.enclsExits]⟩, ⟨subPageTable, 1, [.subPageWrites]⟩,
   ⟨tscMultiplier, 1, [.tscScaling]⟩, ⟨tertiaryControls, 1, [.tertiary]⟩,
   ⟨lowPasidDirectory, 2, [.pasidTranslation]⟩, ⟨sharedEptPointer, 1, [.seamWidth]⟩,
   ⟨pconfigExiting, 1, [.enablePconfig]⟩, ⟨hlatPointer, 1, [.hlat]⟩,
   ⟨pidPointerTable, 1, [.ipiVirtualization]⟩, ⟨secondaryExitControls, 1, [.secondaryExit]⟩,
   ⟨specCtrlMask, 2, [.virtualSpecCtrl]⟩, ⟨deadlineShadow, 1, [.apicTimer]⟩,
   ⟨guestPhysical, 1, [.ept]⟩, ⟨msrData, 1, [.enableMsrLists]⟩,
   ⟨guestPat, 1, [.loadGuestPat, .savePat]⟩, ⟨guestEfer, 1, [.loadGuestEfer, .saveEfer]⟩,
   ⟨guestPerfControl, 1, [.loadGuestPerf]⟩, ⟨guestPdpte0, 4, [.ept]⟩,
   ⟨guestBndcfgs, 1, [.loadBndcfgs, .clearBndcfgs]⟩,
   ⟨guestRtitCtl, 1, [.loadRtitCtl, .clearRtitCtl]⟩, ⟨guestLbrCtl, 1, [.loadLbrCtl, .clearLbrCtl]⟩,
   ⟨guestPkrs, 1, [.loadGuestPkrs]⟩, ⟨guestFred 0, 8, [.loadGuestFred, .saveFred]⟩,
   ⟨guestSpecCtrl, 1, [.loadGuestSpecCtrl]⟩, ⟨guestDeadline, 1, [.apicTimer]⟩,
   ⟨hostPat, 1, [.loadHostPat]⟩, ⟨hostEfer, 1, [.loadHostEfer]⟩,
   ⟨hostPerfControl, 1, [.loadHostPerf]⟩, ⟨hostPkrs, 1, [.loadHostPkrs]⟩,
   ⟨hostFred 0, 8, [.loadHostFred]⟩, ⟨hostSpecCtrl, 1, [.loadHostSpecCtrl]⟩,
   ⟨tprThreshold, 1, [.tprShadow]⟩, ⟨secondaryControls, 1, [.secondary]⟩,
   ⟨pauseGap, 2, [.pauseLoopExiting]⟩, ⟨timeoutControl, 1, [.instructionTimeout]⟩,
   ⟨seamKeyId, 1, [.seamWidth]⟩, ⟨preemptionTimer, 1, [.preemption]⟩,
   ⟨guestCet, 3, [.loadGuestCet]⟩, ⟨hostCet, 3, [.loadHostCet]⟩]

end Vmcs
end X86
