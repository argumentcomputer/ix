-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.Config

/-! Rules for one vendor's processors, chosen by `CpuModel.vendor`. Some fix a result and some leave
it open. A `Choice` in the profile can add a result: the manual's where it disagrees, or the other
vendor's where the manuals are open. -/

@[expose] public section
namespace X86

inductive Quirk
  -- ## Intel
  /-- The flags are undefined after a MOV that names CRn or DRn. SDM 2 MOV CR, MOV DR. -/
  | controlMoveClobbersFlags
  /-- 64-bit code faults on clearing CR0.PG. SDM 3A 5.1.2. -/
  | pagingModeLocked
  /-- Entering long mode faults if a 16-bit task is loaded. SDM 3A 12.8.5; APM 2 14.6.2 has no
  such check. -/
  | longModeChecksTask
  /-- No single-step trap follows an instruction that switches tasks. SDM 3B 20.4.3. -/
  | taskSwitchEndsStep
  /-- Some MSR bits that AMD uses or drops are reserved. SDM 3A 2.2.1 and 6.8.8, APM 2 6.1.1. -/
  | msrBitsReserved
  /-- IRET unblocks non-maskable interrupts even if it faults. SDM 3A 7.7.2. -/
  | faultingIretUnblocksNmi
  /-- SYSCALL and SYSRET fault on a bad target before changing level. SDM 3A 4.5.2. -/
  | syscallChecksTarget
  /-- VCVTPH2PS and VCVTPS2PH do not check alignment. SDM 2A 2.5.9, 2.8.10. -/
  | halfConversionUnchecked
  /-- A pop, or 32-bit push, of a selector may use only 16 bits of its slot. SDM 3B 25.31.1. -/
  | selectorSlotNarrow
  /-- A far transfer out of 64-bit mode drops the upper half of its target. SDM 2 CALL. -/
  | farTargetTruncated
  /-- CPUID reports SYSCALL only in 64-bit mode. SDM 1 21.1.5. -/
  | syscallBitNeeds64
  /-- An MMX store resets the x87 stack top even if it faults. -/
  | mmxStoreResetsTopFirst
  /-- MONITOR checks all of RCX in 64-bit mode. SDM 2 MONITOR. -/
  | monitorChecksRcx
  /-- VREDUCE obeys flush-to-zero even if underflow is unmasked. -/
  | reduceAlwaysFlushes
  /-- CF is undefined after SHL or SHR by the width of the operand or more. SDM 2 SAL. -/
  | longShiftFreesCarry
  /-- x87 records an opcode only when it raises an unmasked exception. SDM 1 8.1.9. -/
  | opcodeOnException
  /-- FSCALE by zero and FPREM by infinity never underflow. -/
  | identityNeverUnderflows
  /-- A logarithm with a factor other than one is less accurate. SDM 1 8.3.10. -/
  | scaledLogarithmLoose
  /-- A restore keeps all 64 bits of the x87 data pointer. SDM 1 8.1.8. -/
  | dataPointerKeptWhole
  /-- With CET a write need not mark a read-only entry dirty. SDM 3A 5.8. -/
  | readOnlyStaysClean
  /-- A register may turn split locks into faults. SDM 3A 11.1.2.3. -/
  | splitLockControl
  /-- FRED is modelled. APM 2 Appendix A only names its registers, so using it on AMD is stuck. -/
  | fredDocumented
  /-- 32-bit paging may use the upper half of CR3, against SDM 3A 5.3, as in erratum HSD64. -/
  | shortPagingWideRoot
  -- ## Intel, where the manuals are open
  /-- After INT and the fast calls and returns, the trap for held hits does not name them. -/
  | heldHitsUnnamed
  /-- A debug fault also names the hits that a load of SS held. -/
  | faultNamesHeldHits
  /-- The fault for a guarded debug register names breakpoints on its instruction. -/
  | gdFaultNamesCode
  /-- The guard of a valid debug register is checked before privilege. See `systemChecksReorder`. -/
  | gdBeforePrivilege
  /-- DR6 and DR7 keep their bits for transactions that CPUID does not list. -/
  | rtmBitsKept
  /-- MASKMOVQ and MASKMOVDQU match breakpoints on unselected bytes. -/
  | maskmovWatchedWhole
  /-- Each 8 bytes of MASKMOVQ and MASKMOVDQU have their own address. -/
  | maskmovInHalves
  /-- Each lane under an opmask has its own address. -/
  | opmaskLanesApart
  /-- A 16-bit underflow that faults also raises what it would if masked, in VCVTPS2PH only for a
  denormal operand. See `halfFaultFlagsFree`. -/
  | halfUnderflowAsMasked
  /-- BOUND compares the lower bound before the upper one can fault. -/
  | lowerBoundFirst
  /-- LTR reads both entries before it checks the first. -/
  | ltrReadsBothFirst
  /-- The fault for a table entry that only ends at a refused address names nothing. See
  `errorCodeFree`. -/
  | straddlingEntryUnnamed
  /-- The fault for a bad dedicated stack at the same level names SS. See `errorCodeFree`. -/
  | istFaultNamesSs
  /-- A call gate ignores the AC flag when it pushes parameters. See `gateRightsFree`. -/
  | gateCopiesIgnoreAc
  /-- A far RET or IRET reads the descriptor before it refuses the level. -/
  | refusedReturnReadsCode
  /-- A far RET or IRET to a 16-bit stack clears the upper half of RSP. -/
  | narrowReturnClearsRsp
  /-- Entering 64-bit code from 16-bit code or a 16-bit stack clears the upper half of RSP. See
  `upperRspFree`. -/
  | narrowEntryClearsRsp
  /-- A refused POPF reads the stack first. -/
  | refusedPopfReads
  /-- IRET to virtual-8086 mode reads the whole slots of ES, DS, FS and GS. -/
  | v86SegmentsWide
  /-- A handler refused to virtual-8086 code has its stack loaded first. -/
  | refusedHandlerTriesStack
  /-- INT n obeys the redirection map that it finds in a 16-bit task. -/
  | narrowTaskRedirects
  -- ## AMD
  /-- INIT leaves AMD's state, in which CS may hold code and TR a 16-bit task. APM 2 14.1.3. -/
  | amdInit
  /-- A call gate reads parameters with the rights of the level it enters, as if AC were set. Under
  `gateRightsFree` it may leave AC, or the level too, as it was. -/
  | gateCopiesAsCallee
  /-- Unused bits of CR0 and CR3 may fault or be kept. APM 2 3.1 against APM 3 MOV CRn. -/
  | unusedControlBitsLoose
  /-- EFER may have LMSLE, and a write must keep LMA. APM 2 3.1.7. -/
  | extendedEfer
  /-- The interrupt controller has AMD's registers, fields and errors. APM 2 16.3 to 16.6. -/
  | amdApic
  /-- A null selector for SS may request any privilege level. APM 3 MOV, IRET. -/
  | nullStackIgnoresRpl
  /-- SYSRET changes only the selector of SS. APM 3 SYSRET. -/
  | sysretKeepsStackSegment
  /-- A far pointer in memory has no 64-bit offset. APM 3 CALL (Far), LFS. -/
  | farOffsetAtMost32
  /-- An interrupt delayed by STI or a load of SS may be taken before a load of SS that follows. -/
  | stackLoadEndsDelay
  /-- SYSENTER and SYSEXIT are invalid in long mode; their registers hold 32 bits. APM 2 6.1.2. -/
  | sysenterLegacyOnly
  /-- Loading a null selector may keep or clear the base, and an interrupt from virtual-8086 mode
  loads null selectors. APM 2 4.5.1 and 4.5.3, APM 3 INT. -/
  | nullSelectorBaseLoose
  /-- RDRAND returns any value when it fails. APM 3 RDRAND. -/
  | failedRdrandUndefined
  /-- PREFETCHW may mark the page dirty. APM 3 PREFETCHW. -/
  | prefetchSetsDirty
  /-- The global bit is reserved in the two top page-table levels. APM 2 5.3.3. -/
  | topLevelGlobalReserved
  /-- A masked vector operand wider than 64 bits may be checked for alignment. APM 4 3.2.2. -/
  | maskedOperandAlignment
  /-- VEX and EVEX encodings may be invalid while SSE is disabled. APM 4 VPERMD and 3.2.1. -/
  | avxMayNeedSse
  /-- VLDMXCSR and VSTMXCSR may run while XCR0 disables AVX, against APM 4 LDMXCSR. -/
  | mxcsrIgnoresXcr0
  /-- VEX instructions clear bits 256 to 511 even while XCR0 disables them. APM 4 1.2.2. -/
  | disabledHalfCleared
  /-- XSAVES stores MXCSR even if it skips the SSE registers as unmodified. -/
  | mxcsrSavedApart
  /-- VERW on memory may run in the 8086 modes. APM 3 VERW says it is invalid. -/
  | verwWithoutProtection
  /-- Far transfers cancel MONITOR. APM 3 MWAIT. -/
  | farTransferEndsMonitor
  /-- FXSAVE and XSAVE save zero for the x87 pointers and opcode if no exception is pending. APM 2
  11.5.10. -/
  | x87PointersNeedException
  /-- Of two NaN terms of a dot product the lower lane's is kept. APM 4 DPPS. -/
  | dotProductLowestNan
  /-- BSF and BSR define only ZF. APM 3 BSF. -/
  | scanFreesFlags
  /-- SHA instructions accept a misaligned operand. APM 4 SHA1RNDS4. -/
  | shaAcceptsMisaligned
  /-- A partial remainder leaves an exponent gap that is a multiple of 32. APM 5 FPREM. -/
  | fixedPartialRemainder
  /-- A trap that a load of SS held back may also wait out the delay after STI. -/
  | stiHoldsTrap
  /-- Stepping on branches may also trap on entering a handler. APM 2 13.1.6.2. -/
  | interruptIsBranch
  /-- Outside 64-bit mode some CET checks are not Intel's. APM 3 IRET, AMD erratum 1373. -/
  | narrowCetDiffers
  /-- Task switches can corrupt TR and the shadow stack. AMD errata 1226 and 1227. -/
  | taskSwitchBreaksShadow
  /-- The top entries of PAE paging may go unchecked until they are used. APM 2 5.5.3. -/
  | pdptesOnDemand
  /-- In compatibility mode MOV to CR3 keeps translations if bit 63 of its register is set. -/
  | narrowCr3MoveKeeps
  /-- The MSRs are AMD's (APM 2 Appendix A), not Intel's. -/
  | amdRegisters
  /-- Some opcodes decode differently. APM 3 Appendix A. -/
  | amdEncodings
  -- ## AMD, where the manuals are open
  /-- Outside long mode a breakpoint of length 8 ignores only address bit 1. -/
  | longBreakpointSplit
  /-- Bit 11 of DR6 stays set while bus locks do not trap. -/
  | busLockBitStays
  /-- A VEX masked load that is tried whole matches breakpoints on unselected lanes. -/
  | maskedLoadWatchedWhole
  /-- A lane with its own address wraps in 64-bit mode and with 16-bit addresses too. See
  `wrapFree`. -/
  | lanesWrap
  /-- A ten-byte x87 store checks both parts first. See `partOrderFree`. -/
  | tenBytesCheckedFirst
  /-- A near CALL pushes to the shadow stack first. -/
  | shadowPushedFirst
  /-- The XSAVE family checks the start of its area before the end. See `areaChecksFree`, for XSAVES
  and XRSTORS `supervisorAreaChecksFree` and for FXRSTOR `accessesReorder`. -/
  | areaProbedUpwards
  /-- XRSTOR reads all of a standard header. See `areaChecksFree`, for XRSTORS
  `supervisorAreaChecksFree`. -/
  | headerReadWhole
  /-- XRSTOR checks MXCSR first in the compacted layout too. See `mxcsrCheckFree`, for XRSTORS
  `supervisorAreaChecksFree`. -/
  | compactedMxcsrFirst
  /-- The stack selector in a task faults before the pointer. -/
  | taskSelectorFirst
  /-- A task slot at a refused address raises #GP that names nothing. See `errorCodeFree`. -/
  | taskSlotUnnamed
  /-- IRET reads the saved stack before it checks the code segment. -/
  | iretReadsStackFirst
  /-- A far RET or IRET checks its target before the stack segment. -/
  | targetBeforeStackSegment
  /-- With CR4.VME a refused IRET reads its frame first. -/
  | refusedIretReads
  /-- A handler refused to virtual-8086 code is not marked accessed. -/
  | refusedHandlerUnmarked

def Quirk.vendor : Quirk → Vendor
  | .controlMoveClobbersFlags | .pagingModeLocked | .longModeChecksTask | .taskSwitchEndsStep
  | .msrBitsReserved | .faultingIretUnblocksNmi | .syscallChecksTarget | .halfConversionUnchecked
  | .selectorSlotNarrow | .farTargetTruncated | .syscallBitNeeds64 | .mmxStoreResetsTopFirst
  | .monitorChecksRcx | .reduceAlwaysFlushes | .longShiftFreesCarry | .opcodeOnException
  | .identityNeverUnderflows | .scaledLogarithmLoose | .dataPointerKeptWhole | .readOnlyStaysClean
  | .splitLockControl | .fredDocumented | .shortPagingWideRoot | .heldHitsUnnamed
  | .faultNamesHeldHits | .gdFaultNamesCode | .gdBeforePrivilege | .rtmBitsKept
  | .maskmovWatchedWhole | .maskmovInHalves | .opmaskLanesApart | .halfUnderflowAsMasked
  | .lowerBoundFirst | .ltrReadsBothFirst | .straddlingEntryUnnamed | .istFaultNamesSs
  | .gateCopiesIgnoreAc | .refusedReturnReadsCode | .narrowReturnClearsRsp | .narrowEntryClearsRsp
  | .refusedPopfReads | .v86SegmentsWide | .refusedHandlerTriesStack
  | .narrowTaskRedirects => .intel
  | .amdInit | .gateCopiesAsCallee | .unusedControlBitsLoose | .extendedEfer | .amdApic
  | .nullStackIgnoresRpl | .sysretKeepsStackSegment | .farOffsetAtMost32 | .stackLoadEndsDelay
  | .sysenterLegacyOnly | .nullSelectorBaseLoose | .failedRdrandUndefined | .prefetchSetsDirty
  | .topLevelGlobalReserved | .maskedOperandAlignment | .avxMayNeedSse | .mxcsrIgnoresXcr0
  | .disabledHalfCleared | .mxcsrSavedApart | .verwWithoutProtection | .farTransferEndsMonitor
  | .x87PointersNeedException | .dotProductLowestNan | .scanFreesFlags | .shaAcceptsMisaligned
  | .fixedPartialRemainder | .stiHoldsTrap | .interruptIsBranch | .narrowCetDiffers
  | .taskSwitchBreaksShadow | .pdptesOnDemand | .narrowCr3MoveKeeps | .amdRegisters | .amdEncodings
  | .longBreakpointSplit | .busLockBitStays | .maskedLoadWatchedWhole | .lanesWrap
  | .tenBytesCheckedFirst | .shadowPushedFirst | .areaProbedUpwards | .headerReadWhole
  | .compactedMxcsrFirst | .taskSelectorFirst | .taskSlotUnnamed | .iretReadsStackFirst
  | .targetBeforeStackSegment | .refusedIretReads | .refusedHandlerUnmarked => .amd

/-- The choice under which chips of either vendor act either way. The other quirks where the
manuals are open name their choice above. -/
abbrev Quirk.liftedBy : Quirk → Option Choice
  | .heldHitsUnnamed => some .heldTrapFree
  | .faultNamesHeldHits | .gdFaultNamesCode => some .debugTrapsInexact
  | .rtmBitsKept | .busLockBitStays => some .debugBitsFree
  | .maskmovWatchedWhole | .maskedLoadWatchedWhole => some .plainTrapsInexact
  | .maskmovInHalves | .opmaskLanesApart => some .wrapFree
  | .lowerBoundFirst => some .partOrderFree
  | .ltrReadsBothFirst | .taskSelectorFirst => some .systemChecksReorder
  | .refusedReturnReadsCode | .iretReadsStackFirst
  | .targetBeforeStackSegment => some .frameFaultsReorder
  | .narrowReturnClearsRsp => some .upperRspFree
  | .refusedPopfReads | .refusedHandlerTriesStack | .refusedIretReads
  | .refusedHandlerUnmarked => some .v86RefusalsReorder
  | .v86SegmentsWide => some .v86SlotsFree
  | .narrowTaskRedirects => some .narrowTaskMapFree
  | .longBreakpointSplit => some .longBreakpointFree
  | .shadowPushedFirst => some .shadowOrderFree
  | _ => none

/-- By the vendor alone. `Sem.quirk` also heeds `liftedBy`. -/
def CpuModel.hasQuirk (c : CpuModel) (q : Quirk) : Bool := c.vendor == q.vendor

/-- AMD processors without CLWB may run FMA4 although CPUID hides it. -/
def CpuModel.hidesFma4 (c : CpuModel) : Bool := c.hasQuirk .amdEncodings && !c.has .clwb

end X86
