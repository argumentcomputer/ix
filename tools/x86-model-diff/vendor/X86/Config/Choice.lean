-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86.Config.ChipResult

/-! Behaviours that some processors show and others need not. `Chip/Standing` says which do. A case
that the code leaves open without asking a choice is open in every profile. See docs/MEMORY.md and
docs/CLAIM.md. -/

@[expose] public section
namespace X86

inductive Choice
  /-- An undefined flag or result is any value, not the processor's function of the inputs. -/
  | free (f : ChipResult)
  -- ## Store buffers
  /-- A load combines bytes from its own buffer with bytes from memory. APM 2 7.2. -/
  | partialForwarding
  /-- Non-temporal stores pass, and are passed by, other stores. SDM 3A 11.2.2, APM 2 Table 7-4. -/
  | nonTemporalStoresReorder
  /-- Stores of one string instruction pass each other. SDM 3A 11.2.4.1. -/
  | stringStoresReorder
  /-- A string element, or a byte of VPCOMPRESSB, is stored or copied again. SDM 3A 11.2.4.1. -/
  | repeatedStores
  /-- Setting a flag in a page table or descriptor does not wait for older stores.
  SDM 3A 11.1.2.1, APM 2 7.5.1. -/
  | markKeepsBuffer
  /-- An update of posted interrupts, a virtual APIC or leased memory does not wait for older
  stores. Marking a segment's descriptor this way also needs `markKeepsBuffer`. -/
  | postingKeepsBuffer
  -- ## Page walks and cached translations
  /-- A page walk misses its own processor's buffered stores. SDM 3A 11.1.2.2, APM 2 7.3.1. -/
  | walkSkipsBuffer
  /-- A data access faults on an entry that its own buffered store replaces. APM 2 5.5.3. -/
  | faultSkipsBuffer
  /-- A walk sets a flag in an entry while the processor's store to that entry is buffered. -/
  | markPassesStore
  /-- The dirty flag is set in a step of its own, before the write. SDM 3A 5.8. -/
  | dirtyMarkedApart
  /-- The step of `dirtyMarkedApart` marks an entry that no longer permits the write. SDM 3A 5.8. -/
  | refusingEntryMarked
  /-- A stale translation denies an access the tables now allow. SDM 3A 5.10.4.3. -/
  | spuriousPageFault
  /-- A fetch faults on a walk made any time since serializing. SDM 3A 5.10.4.3. -/
  | earlyWalkFault
  /-- A load runs before the page walk of an older access. APM 2 5.4.2. -/
  | loadPassesWalk
  -- ## Code fetched early
  /-- Code is copied early and run later, but not after newer code has run. SDM 3A 11.1.3, APM 2
  7.6.1. -/
  | staleCode
  /-- Code that another agent changed runs out of order, or is stuck. SDM 3A 11.1.3. -/
  | patchUndefined
  /-- Code fetched early under `staleCode` is kept when its own processor changes it; running it
  may be stuck until it jumps or serializes. SDM 3A 11.1.3, 14.6. -/
  | staleOwnCode
  /-- Running code that its own non-temporal stores wrote may be stuck until it serializes.
  SDM 1 10.4.6.2, 3A 14.3.1, APM 2 7.5.2. -/
  | streamedCodeMissed
  -- ## Shootdowns and startup signals
  /-- Translations are dropped for INVLPGB before the issuer's stores land. APM 3 INVLPGB. -/
  | invlpgbPassesIssuer
  /-- Translations are dropped for INVLPGB while accesses still use them. APM 3 TLBSYNC. -/
  | invlpgbSplits
  /-- A processor ends its part of another's INVLPGB before its own stores reach memory.
  APM 3 TLBSYNC. -/
  | invlpgbPassesTarget
  /-- A processor keeps prefetched code when it ends its part of an INVLPGB. APM 3 INVLPGB. -/
  | invlpgbKeepsCode
  /-- INVLPGB for one context does not wait for a processor in another. APM 3 TLBSYNC. -/
  | invlpgbSkipsBystander
  /-- INVLPGB does not wait for a processor under another ASID than the one named, or for a guest in
  another context. -/
  | invlpgbSkipsOtherAsid
  /-- INVLPGB of a 32-bit or 16-bit address drops nothing if RAX sets any of bits 56 to 52,
  against APM 3 INVLPGB. -/
  | invlpgbSeesHighBits
  /-- INIT and startup signals pass older signals, and a startup signal may never arrive.
  SDM 3A 13.6.1 and 13.7. -/
  | startupUnordered
  /-- A startup signal that arrives before INIT is taken is lost. SDM 3A 13.6.1. -/
  | startupLost
  -- ## Tearing
  /-- A misaligned access of up to 8 bytes tears inside a cache line. APM 2 7.3.2. -/
  | tearInLine
  /-- With AVX, an aligned 16-byte access tears unless it is an aligned move. SDM 3A 11.1.1. -/
  | tearAligned16
  /-- An access neither manual calls atomic is made in pieces. SDM 3A 11.2.3.1. -/
  | tearUnpromised
  /-- An element of a repeated string instruction is not atomic. APM 1 3.9.1.3. -/
  | stringElementTears
  /-- An element of a gather or scatter is not atomic. SDM 3A 11.2.3.1, APM 1 3.9.1.3. -/
  | gatherElementTears
  /-- A torn access is cut inside a cache line too, not only where lines end. Without this,
  `tearAligned16` has no effect, nor has `tearInLine` on loads. SDM 3A 11.1.1. -/
  | tearInsideLine
  /-- A torn store is cut in the middle of a cache line. -/
  | storeTearsMidLine
  /-- A torn move that starts at a multiple of 8 is cut into bytes, not 8 at a time.
  SDM 3A 11.1.1. -/
  | tearInsideWord
  /-- A torn lane, or a torn access that `tearInsideWord` does not cover, is cut into bytes, not at
  multiples of 8. SDM 3A 11.2.3.1. -/
  | tearIntoBytes
  -- ## Order and repeats of the accesses of one instruction
  /-- Independent accesses of one instruction happen in any order, apart from those under
  `loadsReorder` and `storesReorder`, and a scatter skips a lane that later lanes overwrite.
  SDM 3A 11.2.3.1, 2 VPSCATTERDD. -/
  | accessesReorder
  /-- The pieces, lanes, rows or parts of one operand, the frames that ENTER, POPA, IRET and a far
  RET read, and the operands of CMPS other than a repeated CMPSB are loaded in any order. A far
  offset, a gate's second half or a task's stack pointer may be loaded after its turn, and the
  reserved words of a save area's header out of turn. See also `readingAhead`. -/
  | loadsReorder
  /-- The pieces, lanes or rows of one operand, and the fields of FSAVE and FSTENV, are stored in
  any order. -/
  | storesReorder
  /-- Of two reordered accesses, the later one faults before the earlier one is done. SDM 3A 7.9. -/
  | laterFaultFirst
  /-- BOUND, POPA and operands accessed in two steps check and access their parts in any order. -/
  | partOrderFree
  /-- Overlapping lanes of a scatter are stored in any order. APM 4 1.3.3. -/
  | scatterOverlapReorders
  /-- Loads of one string instruction pass each other. SDM 3A 11.2.3.1, APM 2 7.2. -/
  | stringLoadsReorder
  /-- A non-temporal load passes older loads. Memory keeps no old values, so it returns any value.
  APM 4 MOVNTDQA. -/
  | nonTemporalLoadsReorder
  /-- A broadcast element is loaded once per lane. SDM 1 15.6.3, APM 2 7.4.3. -/
  | repeatedLoads
  /-- Vector arithmetic loads its operand again after checking it. APM 2 7.4.3. -/
  | floatOperandReloaded
  /-- A store wider than 8 bytes, or to a save area, that is made in pieces is made twice. APM 2
  7.4.3. -/
  | wideStoresRepeat
  /-- A 128-bit VEX masked store writes lane 0 and starts over. APM 2 7.4.3. -/
  | maskedStoreRestarts
  -- ## Late and repeated translations
  /-- Some stores of an instruction are made before it faults. SDM 3A 11.1.1. -/
  | partialStoreOnFault
  /-- A torn wide move stores some pieces before it translates others. SDM 3A 11.1.1. -/
  | tornMoveTranslatesLate
  /-- The pieces of a torn wide load use separate translations. SDM 3A 11.1.1, APM 2 5.5.3. -/
  | tornLoadTranslatesLate
  /-- The store of an unlocked read-modify-write is translated again. SDM 3A 5.10.2.2. -/
  | rmwTranslatesTwice
  /-- The second cache line of an access is translated on its own. Neither manual says. -/
  | linesTranslatedApart
  /-- An access across pages translates each of them a second time. -/
  | pagesTranslatedTwice
  -- ## What drains the buffer or serializes
  /-- Fetch, clock reads and APIC writes pass MFENCE. SDM 2 MFENCE and RDTSC, 3A 13.12.3. -/
  | mfenceOrdersDataOnly
  /-- CLFLUSH does not order stores to other lines. APM 3 CLFLUSH. -/
  | clflushOrdersNothing
  /-- MOV to CR8 does not serialize. SDM 3A 11.3. -/
  | cr8WriteKeepsBuffer
  /-- LMSW does not serialize. APM 2 7.6.4. -/
  | lmswKeepsBuffer
  /-- MOV to CR3 loads the top PAE entries before older stores land, against SDM 3A 11.3. A VMX
  exit that loads them does not wait for those stores. -/
  | pdptesPassStores
  /-- WRPKRU does not wait for older stores. SDM 2 WRPKRU. -/
  | wrpkruKeepsBuffer
  /-- A write to an APIC register does not wait for older stores. SDM 3A 13.12.3, APM 2 7.6.4. -/
  | apicWriteKeepsBuffer
  /-- WRMSR to a segment base does not serialize. APM 3 Appendix E. -/
  | segmentBaseWriteKeepsBuffer
  /-- Entering a handler, except for a page fault, does not wait for buffered stores, as SDM 2A says
  of INT n, against 3A 14.10. -/
  | deliveryKeepsBuffer
  /-- Entering the handler of a page fault does not wait for buffered stores, against
  SDM 3A 14.10. -/
  | pageFaultKeepsBuffer
  /-- Delivering an interrupt does not discard prefetched code or wait for the stores of its frame.
  SDM 3A 11.3 does not list it. -/
  | interruptKeepsPrefetch
  -- ## Addresses and segments
  /-- An offset must be canonical before the FS or GS base is added. APM 2 1.1.3 against 4.5.3. -/
  | offsetCheckedBeforeBase
  /-- The base of FS, GS or a system table must be canonical for a 64-bit address. -/
  | baseChecked64
  /-- The base of FS, GS or a system table must be canonical for a 32-bit address too.
  AMD erratum 1372. -/
  | baseChecked32
  /-- An access past the last address raises #GP if its FS or GS base and offset are negative. -/
  | basedWrapFaults
  /-- The address of the last byte is checked on its own. Intel erratum SRF41. -/
  | lastByteChecked
  /-- An operand whose end is out of range faults before its start is checked. SDM 3A 7.9. -/
  | endFaultsFirst
  /-- An access through a null SS raises #GP. APM 2 4.5.1. -/
  | nullSsRaisesGp
  /-- A tagged address in SS raises #GP. AMD erratum 1453. -/
  | taggedSsRaisesGp
  /-- With AMD's address tags on, every segment prefix counts in 64-bit code. APM 2 2.5.2. -/
  | taggedPrefixesCount
  /-- The address of a page fault has any value in place of AMD's tag. APM 2 5.10.3. -/
  | faultTagFree
  /-- An access may pass the end of a 4 GB segment. SDM 3A 6.3. -/
  | largestLimitWraps
  /-- A data access past 4 GB wraps in a segment whose base is not zero. -/
  | basedLimitWraps
  /-- Any tail of an operand past the end of the address range wraps or not, and lanes or halves get
  their own address or not. -/
  | wrapFree
  /-- The upper half of a 256-bit operand or a 512-bit load has its own address and checks. -/
  | upperHalfApart
  /-- The upper half of a 512-bit store has its own address and checks. AMD erratum 1469. -/
  | wideStoreHalvesApart
  /-- An XSAVE area or an aligned 512-bit store without a mask faults first if the upper half of
  its first 64 bytes wraps at 4 GB. -/
  | alignedWrapFaults
  /-- Some EVEX instructions misread RSP. AMD erratum 1513. -/
  | evexMisreadsRsp
  -- ## Alignment
  /-- An operand that must be aligned reports a segment fault first. -/
  | segmentBeforeAlignment
  /-- In 64-bit mode a bad end of a small operand faults before its alignment. -/
  | endBeforeAlignment
  /-- The segment of the first active lane is checked before alignment. -/
  | firstLaneBeforeAlignment
  /-- Alignment checking covers vectors. SDM 3A 7.15. -/
  | vectorAlignmentChecked
  /-- Alignment checking wants a vector aligned to more than 16 bytes. -/
  | wideAlignmentChecked
  /-- Alignment checking covers masked operands. APM 4 3.2.2. -/
  | maskedAlignmentChecked
  /-- Alignment checking wants a masked operand aligned to more than its lane. -/
  | maskedWholeAligned
  /-- Alignment checking covers MASKMOVQ and MASKMOVDQU. SDM 2 MASKMOVQ. -/
  | maskmovAlignmentChecked
  /-- An aligned move with no active lane checks alignment. SDM 2A 2.8.1, APM 4 MOVAPS. -/
  | idleMoveAligned
  /-- Alignment checking refuses FNSAVE and FRSTOR. SDM 3A 7.15. -/
  | x87AreaAlignmentChecked
  /-- A misaligned save area raises #AC if checking is on. SDM 2 FXSAVE. -/
  | areaAlignmentChecked
  /-- CMPccXADD needs alignment. APX 4.2.9 against SDM 2A 2.6.2. -/
  | cmpccxaddAligned
  /-- MOVDIR64B needs an aligned offset. SDM 2 MOVDIR64B. -/
  | movdir64bOffsetAligned
  /-- MOVDIR64B checks the alignment of its destination before it loads. -/
  | movdir64bAlignmentFirst
  /-- A misaligned lock inside a line counts as a bus lock. APM 2 7.3.3. -/
  | misalignedBusLock
  -- ## Invalid and overlong instructions
  /-- Invalid bytes are fetched up to any length that an instruction could have. APM 2 Table 8-9. -/
  | invalidLengthFree
  /-- Without AVX-512, bytes that start like EVEX are fetched to the length of BOUND. -/
  | evexReadAsBound
  /-- UD0 (SDM 2 UD) and UD1 (APM 3 UD0) may raise #UD before their operand is fetched. -/
  | udSkipsOperand
  /-- An instruction that is too long fetches more bytes before it faults. Intel erratum SPR60. -/
  | overlongFetchesOn
  /-- An instruction that is too long fetches its sixteenth byte before it faults. -/
  | overlongFetchesNext
  -- ## Reserved bits of an encoding
  /-- VEX.L set on a scalar instruction is unpredictable, here #UD. SDM 2 ADDSS. -/
  | scalarVexLength
  /-- F3 90 with REX.B, where vendors differ, raises #UD. SDM 2A 2.1.1, APM 3 1.2.6. -/
  | pauseWithRexInvalid
  /-- A reserved immediate bit of CMPPS raises #UD. SDM 2 CMPPS. -/
  | cmppsImmediate
  /-- A reserved immediate bit of ROUNDPS raises #UD. SDM 2 and APM 4 ROUNDPS. -/
  | roundImmediate
  /-- A reserved immediate bit of VPCMP raises #UD. SDM 2C and APM 4 VPCMPD. -/
  | vpcmpImmediate
  /-- A reserved immediate bit of VGETMANT raises #UD. SDM 2C VGETMANTPD. -/
  | vgetmantImmediate
  /-- A reserved immediate bit of VRANGE raises #UD. SDM 2C VRANGEPD. -/
  | rangeImmediate
  /-- A reserved immediate bit of VMINMAX raises #UD. AVX10.2 11.2. -/
  | minmaxImmediate
  /-- EVEX zeroing without a mask is ignored. AMD erratum 1339. -/
  | zeroingIgnored
  /-- The EVEX broadcast bit on a register is ignored. AMD erratum 1339. -/
  | broadcastIgnored
  /-- Instructions on masks, non-temporal stores and stores of one lane ignore EVEX zeroing.
  VPMOVM2D, VPMOVM2Q, VPMOVD2M and VPMOVQ2M ignore the broadcast bit. AMD erratum 1339 has
  all but the instructions on masks and non-temporal stores. -/
  | storeEvexBitIgnored
  /-- Outside 64-bit mode the fifth bit of a vector number is ignored. AMD erratum 1339. -/
  | highVectorIgnored
  /-- The fourth bit of a mask number is ignored. AMD erratum 1332. -/
  | highMaskIgnored
  /-- The fifth bit of a mask or tile number is ignored. APX 3.1.2.3.3. -/
  | apxMaskIgnored
  /-- Outside 64-bit mode VZEROUPPER ignores the top bit of `vvvv`. -/
  | vzeroupperField
  /-- A move from a tile row ignores X. -/
  | tileRowField
  /-- VCOMX ignores the length bits. AVX10.2 8.1. -/
  | comxLength
  /-- An MSR instruction with an immediate ignores EVEX.W. APX 6.49. -/
  | msrImmediateW
  /-- HRESET ignores its ModRM byte. SDM 2A HRESET. -/
  | hresetOperand
  -- ## Doubtful encodings that run
  /-- A stray 66, F2 or F3 prefix on `0F 01` is ignored unless another choice names the form. -/
  | systemPrefixIgnored
  /-- A stray prefix on CLAC, STAC or an SVM instruction other than STGI and SKINIT is ignored. -/
  | kernelPrefixIgnored
  /-- A stray prefix on MONITOR, MWAIT, MONITORX or MWAITX is ignored. -/
  | waitPrefixIgnored
  /-- A stray prefix on XGETBV or XSETBV is ignored. -/
  | xcrPrefixIgnored
  /-- A stray prefix on RDPKRU or WRPKRU is ignored. -/
  | pkruPrefixIgnored
  /-- A stray prefix on CLZERO is ignored. -/
  | clzeroPrefixIgnored
  /-- A stray prefix on RDPRU is ignored. -/
  | rdpruPrefixIgnored
  /-- MOVBE runs with both 66 and REX.W. SDM 2A 2.2.1.2. -/
  | movbeTwoSizes
  /-- VERW runs with LOCK. -/
  | lockedVerw
  /-- LOCK is ignored on RMPUPDATE outside 64-bit mode. -/
  | lockedRmpupdate
  /-- A move of CR8 runs with both LOCK and REX.R. APM 3 MOV CRn. -/
  | lockedCr8WithRex
  /-- CLWB runs under VEX or EVEX. -/
  | clwbUnderVex
  /-- VPERMQ and VPERMPD run with W clear. -/
  | vpermqWithoutW
  /-- Outside 64-bit mode VPEXTRD and VPINSRD run with W set. APM 4 VPEXTRD. -/
  | laneMoveWithW
  /-- A register above 15 names a tile row. APX 3.1.2.3.3 against ISE 3.6. -/
  | tileRowHighRegister
  /-- Truncation of BF16 accepts an embedded mode. AVX10.2 12.1 lists none. -/
  | bf16TruncationQuiet
  /-- SKINIT runs if only the SVM lock is listed. The fault list of APM 3 SKINIT against its
  pseudocode. -/
  | skinitWithSvmLock
  /-- TDCALL is decoded in a virtual machine. -/
  | tdcallInGuest
  -- ## Integer instructions
  /-- OF after SAR by more than one need not be clear. -/
  | sarFreesOverflow
  /-- A shift of memory by zero does not store. Neither manual says. -/
  | shiftByZeroSkipsStore
  /-- ZF is undefined after a bit test. APM 3 BT. -/
  | bitTestFreesZero
  /-- A bit test accesses only the byte that holds the bit. SDM 2 BT. -/
  | bitTestByteAccess
  /-- BSF and BSR of zero clear the upper half of their destination. SDM 2A BSF, note 1. -/
  | zeroScanClearsUpperHalf
  /-- BSF and BSR change only ZF. SDM 2A BSF, note 2. -/
  | scanKeepsFlags
  /-- AAS tests all of AL. APM 3 AAS. -/
  | aasTestsByte
  /-- AAA and AAS carry nothing from AL into AH. APM 3 AAA, AAS. -/
  | digitsApart
  /-- CMOV skips its load when the condition is false. APM 3 CMOVcc. -/
  | cmovSkipsLoad
  /-- A CMPXCHG that fails writes its register back. SDM 2 CMPXCHG. -/
  | failedCmpxchgWrites
  /-- An unlocked update that reads no flag sets its flags before its store faults. -/
  | flagsBeforeStore
  /-- PREFETCHW marks its page dirty. -/
  | prefetchwMarks
  -- ## Stack and near calls
  /-- POP to memory from a 16-bit stack addresses its operand with a stack pointer that carries past
  16 bits. SDM 3B 25.31.1. -/
  | narrowPopCarries
  /-- ENTER on a 16-bit stack carries into the upper bits of the frame pointer. -/
  | narrowStackCarries
  /-- POPA does not read the saved stack pointer. SDM 2 POPA. -/
  | popaSkipsSlot
  /-- ENTER, PUSHA and a far CALL check and store one slot after another. -/
  | wordsPushedInOrder
  /-- A CALL to a bad target checks its stack slot first. -/
  | badCallChecksStack
  /-- A near CALL to a bad target pushes before it faults. -/
  | badCallPushes
  /-- A taken conditional branch that ends its code segment raises #GP. AMD erratum 1499. -/
  | lastBranchFaults
  -- ## Strings and ports
  /-- REP MOVS that overwrites its source through another mapping stores any value. -/
  | aliasedCopyUndefined
  /-- A repeated string instruction goes on after it is overwritten. -/
  | repOutlivesCode
  /-- REP with 32-bit addresses first clears upper halves: RCX, and pointers of MOVS and STOS. -/
  | repClearsUpper
  /-- REP with 32-bit addresses clears the upper halves of pointers of LODS, CMPS and SCAS. -/
  | repLoadClearsUpper
  /-- REP with 32-bit addresses clears upper halves for INS and OUTS. -/
  | repPortClearsUpper
  /-- REP MOVS raises #GP in place of #SS. -/
  | repMovsRaisesGp
  /-- The target of REP MOVS faults before its source. -/
  | repTargetFaultsFirst
  /-- REP MOVS and STOS check the next target as for a load, or the last element again. -/
  | repProbesTarget
  /-- CMPS, other than REPE CMPSB, checks the operand at RDI first. -/
  | cmpsChecksRdiFirst
  /-- REPE CMPSB checks the operand at RDI first. -/
  | repeCmpsbChecksRdiFirst
  /-- An interrupted comparison of strings shows the flags it began with. SDM 2B REPE. -/
  | suspendShowsOldFlags
  /-- A comparison of strings stopped by a single step shows the flags it began with. -/
  | stepShowsOldFlags
  /-- The operand of INS or OUTS faults before permission is checked. APM 2 8.5. -/
  | portOperandFirst
  /-- With a count of zero, REP INS or OUTS does nothing. SDM 2 REP, APM 3 1.2.6. -/
  | emptyPortRepIdle
  /-- A port map that starts at E000H or above is refused. SDM 1 20.5.2. -/
  | highPortMapRefused
  -- ## Vector arithmetic
  /-- One half of a 256-bit dot product faults before the other adds. AMD erratum 1288. -/
  | vdppsHalvesApart
  /-- An SSE instruction of several steps sets its status flags, and then starts again. -/
  | legacyFormRestarts
  /-- VREDUCE flushes only a masked underflow. SDM 1 10.2.3.3. -/
  | reduceKeepsDenormal
  /-- VFIXUPIMM treats exceptions as masked. SDM 2C VFIXUPIMMPD. -/
  | fixupNeverFaults
  /-- With denormals read as zero, VSCALEF misses one range of underflows. -/
  | scaleLosesUnderflow
  /-- A fine estimate of a power of two need not be exact. APM 4 VRCP14PD. -/
  | estimateOnlyBounded
  /-- Half-precision estimates flush denormal operands and results. APM 4 VRCPPH. -/
  | halfEstimateFlushes
  /-- VCVTPS2PH checks its store before it records exceptions. SDM 3A 7.9. -/
  | halfStoreFaultsFirst
  /-- A 16-bit overflow or underflow that faults raises, or not, what it would if masked. SDM 2
  VCVTPS2PH. -/
  | halfFaultFlagsFree
  /-- VCVT2PS2PHX treats exceptions as masked. AVX10.2 9.2. -/
  | vcvt2ps2phxNeverFaults
  /-- VPCMPESTRI and VPCMPESTRM ignore VEX.W. APM 4 VPCMPESTRI. -/
  | pcmpstrLengthNarrow
  /-- A text comparison sets its flags, and then faults on the operand it has read. -/
  | pcmpstrFlagsBeforeFault
  -- ## Partial and masked operands
  /-- A 256-bit VMOVDDUP reads only the lanes it uses. -/
  | vmovddupReadsLess
  /-- An SSE instruction reads only the half of its operand that it uses. SDM 2 UNPCKLPS. -/
  | unpackReadsHalf
  /-- Outside 64-bit mode the unused half of an SSE operand must be in the segment. -/
  | halfReadChecksWhole
  /-- A masked shift of words reads its inactive lanes. SDM 2 PSLLW. -/
  | wordShiftReadsAll
  /-- VCVT2PS2PHX reads its inactive lanes. AVX10.2 9.2. -/
  | vcvt2ps2phxReadsAll
  /-- An unselected lane of a masked access is translated. SDM 2 VMASKMOV, APM 2 5.4.2. -/
  | unselectedLaneTranslated
  /-- An unselected lane of a VEX masked move faults. APM 4 VMASKMOVPS. -/
  | maskedLaneFault
  /-- A masked access is first tried without its mask. -/
  | maskedTriedWhole
  /-- A compress or VEX masked store is first tried without its mask too, and a masked operand has
  one address and matches breakpoints as a whole. -/
  | maskedMadeWhole
  /-- A masked access reports any of its bytes that faults. -/
  | maskedFaultAnywhere
  /-- A masked access checks both ends against the segment before any page. -/
  | maskedRangeFirst
  /-- A masked store first checks its first and last active byte. -/
  | maskedStoreProbesEnds
  /-- A compress with no mask stores as if under a full mask. -/
  | compressStoresLanes
  /-- MASKMOVQ and MASKMOVDQU check unselected bytes. SDM 2 MASKMOVQ. -/
  | maskmovChecksAll
  /-- MASKMOVQ and MASKMOVDQU check their operand as 8-byte accesses. -/
  | maskmovHalvesChecked
  /-- MASKMOVDQU checks its upper half first. -/
  | maskmovUpperFirst
  -- ## Gathers, scatters and tile moves
  /-- After some progress the fault of a gather, scatter or tile move waits for the next attempt. -/
  | gatherDefersFault
  /-- A gather, scatter or tile move tries lanes or rows above a fault. -/
  | laterLanesTried
  /-- A tile load or store stops between rows for an interrupt. -/
  | tileStopsForInterrupt
  /-- A gather or scatter that faults clears the mask below the fault. -/
  | gatherClearsLowerMask
  /-- A gather that faults rewrites every lane of the mask as all ones or zero. -/
  | gatherTidiesMask
  /-- A gather that faults rewrites the selected lanes of the mask and clears the rest. -/
  | gatherTidiesUsedMask
  /-- A gather or scatter that faults clears the unused bits of its mask register. -/
  | opmaskTidied
  /-- A gather that faults clears the unused part of its destination or mask. -/
  | gatherClearsUnused
  /-- A gather that faults clears its vector mask above the vector length. -/
  | gatherCutsMask
  /-- A VEX gather that faults after progress clears its destination above the vector length. -/
  | vexGatherCutsResult
  /-- An EVEX gather that faults after progress clears its destination above the vector length. -/
  | evexGatherCutsResult
  /-- A gather that faults at once clears its destination above the vector length. -/
  | idleGatherCutsResult
  -- ## Disabled state
  /-- Under `avxMayNeedSse`, VEX forms need SSE enabled. APM 4 VPERMD, VTESTPS. -/
  | vexNeedsSse
  /-- Under `avxMayNeedSse`, AVX-512 forms need SSE enabled. APM 4 3.2.1. -/
  | evexNeedsSse
  /-- Under `avxMayNeedSse`, VLDMXCSR and VSTMXCSR ignore CR0.EM. -/
  | vexMxcsrIgnoresEm
  /-- VLDMXCSR and VSTMXCSR are invalid while XCR0 disables AVX. APM 4 LDMXCSR. -/
  | vexMxcsrNeedsAvx
  /-- MASKMOVQ needs CR4.OSFXSR. APM 5 MASKMOVQ. -/
  | maskmovqNeedsSse
  /-- With CR4.OSFXSR clear, FXSAVE and FXRSTOR move the SSE registers, or leave out MXCSR. SDM 2A
  FXSAVE. -/
  | fxsaveWithoutSseFree
  /-- An instruction that names a register twice first faults for disabled state. -/
  | repeatCheckedLast
  -- ## x87
  /-- An x87 function gives any result outside its domain. -/
  | outsideDomainFree
  /-- FSCALE by zero and a remainder by infinity can underflow. SDM 2 FSCALE, FPREM, FPREM1. -/
  | identityUnderflows
  /-- A partial remainder need not clear the quotient bits. SDM 2 FPREM, FPREM1. -/
  | partialQuotientFree
  /-- Precision control 1 is reserved, so any is used. SDM 1 8.1.5.2, APM 1 6.2.3.2. -/
  | reservedPrecision
  /-- Condition codes that an x87 instruction does not set are undefined. SDM 2 and APM 5 FADD. -/
  | unsetCodesFree
  /-- FCOMI keeps OF, SF and AF. APM 1 6.5. -/
  | fcomiKeepsFlags
  /-- FCOMI clears C1. SDM 2 FCOMI, APM 5 FUCOMI. -/
  | fcomiClearsC1
  /-- A stopped x87 comparison reports no outcome. SDM 2 FCOM, APM 1 6.8.6.2. -/
  | stoppedCompareSilent
  /-- FLD does not push a denormal whose exception is unmasked. APM 1 6.8.6.2. -/
  | denormalLoadStops
  /-- An x87 store that an exception stops still checks its address. -/
  | stoppedStoreChecked
  /-- An x87 instruction on registers loses the data pointer. SDM 1 8.1.8, APM 2 11.5.10. -/
  | dataPointerLost
  /-- With CR0.NE clear, MMX raises #MF instead of waiting, and a single-step trap that a load of SS
  held back comes first. -/
  | errorSignalFree
  /-- An interrupt that STI or a load of SS delays is taken before #MF. -/
  | x87ErrorEndsDelay
  -- ## MMX
  /-- CVTPI2PS from memory uses the MMX unit. SDM 2 and APM 5 CVTPI2PS. -/
  | cvtpi2psEntersMmx
  /-- CVTPI2PD from memory uses the MMX unit. APM 5 CVTPI2PD. -/
  | cvtpi2pdEntersMmx
  /-- An MMX load resets the x87 stack top, and then faults on an operand it has found. -/
  | mmxResetsTopFirst
  /-- An MMX store that faults keeps the x87 stack top. SDM 3A 7.5. -/
  | mmxFaultKeepsTop
  /-- A MASKMOVQ that faults keeps the x87 state. SDM 3A 7.5, APM 2 8.1.2. -/
  | maskmovqFaultKeepsX87
  -- ## Save areas
  /-- A save area and its header are checked in any order, except by XSAVES and XRSTORS. -/
  | areaChecksFree
  /-- XSAVES and XRSTORS check their area in any order. -/
  | supervisorAreaChecksFree
  /-- An x87 or FXSAVE area faults at its two ends first. -/
  | areaEndsChecked
  /-- FXSAVE and FXRSTOR first check a 4-byte access at the start of the area. -/
  | legacyAreaStartChecked
  /-- The XSAVE family first checks a 4-byte access at the start of the area. -/
  | areaStartChecked
  /-- XRSTOR checks the last 40 bytes of a standard header. APM 4 XRSTOR. -/
  | headerTailChecked
  /-- FXRSTOR and XRSTOR check MXCSR first, or in field order. -/
  | mxcsrCheckFree
  /-- A save of x87 state skips its reserved bytes, or writes anything there.
  SDM 1 8.1.10 and 10.5.1, APM 2 11.4. -/
  | savePaddingFree
  /-- XRSTOR and XRSTORS fault for state that XFD disables before they check header and area. -/
  | xfdCheckedFirst
  /-- A field of a save area just past the end of the address range is accessed with the one before,
  so it does not wrap. -/
  | areaFieldsJoined
  /-- A restore without tile data that faults resets fields that it was to load. -/
  | faultResetsFields
  /-- Restoring 32-bit x87 pointers in 64-bit mode clears the selectors. APM 2 11.5.10. -/
  | restoreClearsSelectors
  /-- Restoring 64-bit x87 pointers keeps all their bits. APM 2 11.5.10. -/
  | restoreKeepsPointers
  /-- A restore keeps 57 bits of an x87 pointer without five-level paging. -/
  | pointersWide
  /-- A save stores zero for the upper half of the x87 data pointer, as may happen after an x87
  memory operand outside 64-bit mode. -/
  | dataPointerCut
  -- ## Descriptors and segment loads
  /-- A null selector keeps the old base. APM 2 4.5.1 and 4.5.3. -/
  | nullSelectorKeepsBase
  /-- A segment that a transfer makes null keeps the old base. -/
  | droppedSegmentKeepsBase
  /-- In protected user code a selector on the stack uses its whole slot.
  SDM 2 POP, PUSH, RET, IRET. -/
  | selectorFillsSlot
  /-- Outside protected user code a selector on the stack uses its whole slot. -/
  | kernelSelectorFillsSlot
  /-- Marking a segment as accessed checks, and may write, all eight bytes of its descriptor. -/
  | descriptorCheckedWhole
  /-- Marking a descriptor that crosses a cache line traps as a bus lock. SDM 3B 20.3.1.6. -/
  | markLocksBus
  /-- The local table is refused while its selector is null. APM 3 INT. -/
  | nullLdtrRefused
  /-- The second half of a descriptor at the last index is read from entry 0. -/
  | tableIndexWraps
  /-- A descriptor at a refused address faults where it would count as missing. -/
  | refusedProbeFaults
  /-- LAR leaves bits 19:16 undefined. SDM 2 LAR. -/
  | larFreesLimit
  /-- LAR does not check the second entry of a descriptor. SDM 2 LAR. -/
  | larSkipsSecondEntry
  /-- In compatibility mode LAR and LSL need the second entry inside the table. -/
  | larLslSecondEntryInLimit
  /-- LLDT and LTR read two entries throughout long mode. SDM 3A 3.5.2. -/
  | lldtLtrReadTwoEntries
  /-- ARPL refuses a read-only segment even if it writes nothing. SDM 2 and APM 3 ARPL. -/
  | arplNeedsWritable
  /-- Delivery, gates and system instructions read and check their tables and operands in any order,
  and a descriptor is used as it was when marked. -/
  | systemChecksReorder
  /-- A fault for a bad stack or a refused table entry names a selector or nothing, and one for a
  task slot is #TS or #GP. -/
  | errorCodeFree
  -- ## Changes of width
  /-- The upper halves of registers may be lost in code that cannot name them. -/
  | upperHalvesLost
  /-- The upper halves may be lost while long mode is off. -/
  | legacyUpperHalvesLost
  /-- After INIT the upper halves of RAX to RDI hold any value. SDM 3A Table 12-1 omits them. -/
  | initUpperHalvesFree
  /-- Turning long mode off loses the registers that only 64-bit code can name. SDM 1 3.4.1.1. -/
  | pagingOffLosesRegisters
  /-- A narrow stack or a change of code width keeps the upper half of RSP where chips clear it, or
  clears it where they keep it. -/
  | upperRspFree
  /-- Leaving narrower code for 64-bit code or a host clears the upper half of RSP. -/
  | upperRspDropped
  /-- A return to a 16-bit stack loads more than SP. SDM 2 RET, IRET. -/
  | returnLoadsWideStack
  /-- A gate to a 16-bit stack loads more than SP. SDM 2 and APM 3 CALL, INT. -/
  | gateLoadsWideStack
  /-- A far target is checked before it is cut. SDM 2 JMP, RET, IRET. -/
  | farTargetWhole
  /-- A target in narrower code of the same level, and the stack pointer of SYSEXIT, must be
  canonical. -/
  | narrowTargetCanonical
  /-- A target in narrower code of an outer level must be canonical. -/
  | outerTargetCanonical
  -- ## Far transfers
  /-- A far CALL pushes in the old mode, unless through a gate. SDM 2 CALL. -/
  | farCallPushesFirst
  /-- A call gate checks its target before it finds the new stack. -/
  | gateTargetCheckedFirst
  /-- A gate obeys or ignores AC when it pushes, and under `gateCopiesAsCallee` reads parameters
  with other rights. -/
  | gateRightsFree
  /-- A far RET reads the outer stack before the code descriptor. -/
  | outerStackReadFirst
  /-- IRET and a far RET read, check and release their frame in any order. -/
  | frameFaultsReorder
  /-- A far RET cuts the length that it releases to the width of the old stack. -/
  | releasedLengthCut
  /-- A return to an outer level makes null a segment that the 8086 modes left usable under a null
  selector. SDM 2A IRET, APM 3 RET (Far). -/
  | returnDropsNull
  /-- A return to an outer level makes such a segment unusable and keeps its selector. -/
  | returnDisablesNull
  -- ## Delivery
  /-- Delivery and call gates check and store one slot at a time from the top, then the target. -/
  | framePushedInOrder
  /-- Delivery need not pad a selector with zeros. -/
  | framePaddingFree
  /-- Delivery checks the stack pointer as well as the slots of the frame. -/
  | stackTopChecked
  /-- A fault for a non-canonical handler stack is not marked as external. APM 3 INT. -/
  | badStackInternal
  /-- A double fault saves another address than that of the faulting instruction. -/
  | doubleFaultFrameFree
  /-- A page fault's fetch bit is undefined unless EFER.NXE is set. APM 2 8.4.2. -/
  | fetchBitNeedsNxe
  /-- A load of SS just after STI delays interrupts. SDM 3A 7.8.3. -/
  | movSsShadowAfterSti
  /-- A load of SS just after another delays interrupts. SDM 3A 7.8.3. -/
  | movSsShadowAfterMovSs
  /-- STI delays nothing if an NMI is pending. SDM 2 STI, APM 3 STI. -/
  | nmiAfterSti
  /-- The FRED frame of an NMI omits the delay after STI. SDM 3A 8.3.2.1 against 8.3.5. -/
  | fredDropsStiDelay
  -- ## Tasks
  /-- Changing the busy bit of a task checks, and may write, all eight bytes of its descriptor. -/
  | taskCheckedWhole
  /-- A task switch departs from what chips do where the manuals are open: what it saves, the
  bits that a slot lacks, CR3, NT, VM, DR7.LE, the least limit and single steps. -/
  | taskEffectsFree
  /-- A stack selector in a task is read with its whole slot. APM 3 2.5.3. -/
  | taskSelectorFillsSlot
  /-- IRET to a task that is refused raises #GP. SDM 2 IRET. -/
  | taskIretRaisesGp
  /-- Long mode refuses a 16-bit task, or one that was never loaded. -/
  | narrowTaskRefused
  /-- In a 16-bit task INT n obeys a redirection map, ignores it or faults. SDM 3A 10.6. -/
  | narrowTaskMapFree
  -- ## Virtual-8086 mode and virtual interrupts
  /-- A pending virtual interrupt faults under the CR4 bit for the mode. SDM 3B 23.3.2, 23.4. -/
  | vipFaults
  /-- A pending virtual interrupt faults in virtual-8086 mode under CR4.PVI alone. -/
  | pviCoversV86
  /-- A pending virtual interrupt faults outside virtual-8086 mode under CR4.VME alone. -/
  | vmeCoversProtectedMode
  /-- POPF that loads VIF keeps TF, against APM 3 POPF. -/
  | vifPopfKeepsTf
  /-- IRET that loads VIF keeps TF. The SDM is silent. -/
  | vifIretKeepsTf
  /-- A POPF, IRET or handler refused to virtual-8086 code makes or skips its stack reads and its
  accessed mark before it faults. -/
  | v86RefusalsReorder
  /-- A redirected INT n reads its vector as an explicit access, at user or kernel level. -/
  | v86VectorReadFree
  /-- An interrupt from virtual-8086 mode need not keep segment bases. SDM 2 INT n. -/
  | leavingV86DropsBase
  /-- IRET to virtual-8086 mode refuses an offset above 16 bits. SDM 2A IRET. -/
  | wideV86TargetRefused
  /-- IRET to virtual-8086 mode reads data selectors as words or as whole slots. -/
  | v86SlotsFree
  /-- IRET inside virtual-8086 mode clears RF. -/
  | v86IretClearsRf
  -- ## Shadow stacks
  /-- A near CALL stores to its two stacks in any order. A near RET or INCSSP may report the fault
  of its second load first. -/
  | shadowOrderFree
  /-- A near RET checks its target as soon as it pops it. -/
  | returnTargetCheckedFirst
  /-- A 16-bit CALL saves all of EIP on the shadow stack, against SDM 2A CALL. -/
  | shadowSavesWholeIp
  /-- Delivery starts on the shadow stack before it pushes. APM 3 INT. -/
  | shadowFrameFirst
  /-- A frame on the shadow stack is checked and stored one slot at a time, downwards. -/
  | shadowFramePushedInOrder
  /-- The lowest slot of a shadow frame is checked before the token is taken. -/
  | shadowSlotCheckedFirst
  /-- A shadow stack that is already aligned to 8 is padded with four zero bytes. SDM 2A CALL. -/
  | shadowPaddedAlways
  /-- A shadow frame cuts the return address to the size of the pushes. -/
  | shadowReturnCut
  /-- Gates and far returns use all 64 bits of a shadow stack pointer, against SDM 2A CALL. -/
  | farShadowWhole
  /-- Only in long mode does a return refuse a shadow stack above 4 GB. APM 3 RET, IRET. -/
  | highShadowOnReturn
  /-- In long mode a far JMP need not refuse a shadow stack above 4 GB. APM 3 JMP. -/
  | highShadowOnJump
  /-- A token above a frame must end an aligned block of 32 bytes. SDM 1 18.2.3. -/
  | tokenBlockChecked
  /-- A token with no frame must end an aligned block of 32 bytes. Intel erratum ADL036. -/
  | bareTokenBlockChecked
  /-- The token of a task must end an aligned block of 32 bytes. -/
  | taskTokenBlockChecked
  /-- The alignment check of user code applies to its shadow stack. -/
  | shadowAlignmentChecked
  /-- WRSS checks alignment before the address of the first byte. -/
  | wrssAlignedFirst
  /-- RSTORSSP checks alignment before the address of the first byte. -/
  | rstorsspAlignedFirst
  /-- WRUSS checks alignment before the address of the first byte. -/
  | wrussAlignedFirst
  /-- CLRSSBSY checks alignment before the address of the first byte. -/
  | clrssbsyAlignedFirst
  /-- CLRSSBSY keeps the shadow stack if the token is invalid. APM 3 CLRSSBSY. -/
  | clrssbsyKeepsStack
  /-- SAVEPREVSSP checks the mode bit. APM 3 SAVEPREVSSP. -/
  | saveprevsspChecksMode
  /-- RDSSP runs in the 8086 modes. SDM 2B RDSSP. -/
  | rdsspIn8086Mode
  -- ## Branch tracking and transactions
  /-- A direct far transfer is not tracked. SDM 1 18.3 against 2A JMP. -/
  | directFarUntracked
  /-- A missing ENDBR faults before an instruction that is too long. -/
  | endbranchBeforeLength
  /-- The kernel's read of the legacy map ignores the AC flag. SDM 1 18.3.6. -/
  | legacyMapIgnoresAc
  /-- SYSENTER from virtual-8086 mode copies the user's tracker if the kernel's tracking is off,
  against SDM 1 Table 18-1. -/
  | sysenterCopiesTracker
  /-- With transactions disabled, XBEGIN resets the branch tracker. SDM 1 18.3.7.1. -/
  | xbeginResetsTracker
  /-- With transactions disabled, no single-step trap follows XBEGIN. SDM 1 17.3.7. -/
  | xbeginSkipsStep
  /-- XTEST finds itself inside a lock that XACQUIRE elided. -/
  | lockElided
  -- ## Breakpoints
  /-- Debug traps do not follow and report exactly the accesses to watched bytes, and the trap on a
  task switch saves RF as 1. -/
  | debugTrapsInexact
  /-- Debug traps are inexact even for an unrepeated instruction on data, and unselected lanes match
  or not. -/
  | plainTrapsInexact
  /-- Debug traps are inexact even for system instructions and delivery. -/
  | systemTrapsInexact
  /-- Outside long mode a breakpoint of length 8 matches as on either vendor. -/
  | longBreakpointFree
  /-- A code breakpoint with a length is undefined, so stuck. SDM 3B 20.2.4, APM 2 13.1.1. -/
  | longCodeBreakpoint
  /-- A port breakpoint without CR4.DE is undefined, so stuck. SDM 3B 20.2.4, APM 2 13.1.1. -/
  | disabledPortBreakpoint
  /-- DR6 names any breakpoints, though no access came near watched bytes. -/
  | trapReportFree
  /-- A debug exception also reports disabled breakpoints that match. SDM 3B 20.2.3. -/
  | disabledSlotsReported
  /-- A trap also reports a code breakpoint on the next instruction, unless RF is set. -/
  | nextBreakpointReported
  /-- A debug exception keeps the hits that an earlier one left in DR6. SDM 3B 20.2.3. -/
  | oldHitsKept
  /-- INT1 keeps the hits that an earlier debug exception left in DR6. -/
  | int1KeepsHits
  /-- INT1 leaves a debug control as it was. -/
  | int1KeepsControls
  /-- A debug exception without a bus lock sets bit 11 of DR6 to 1, against SDM 3B 20.2.3. -/
  | debugSetsBusLockBit
  /-- DR6 and DR7 keep or reset their bits for transactions and bus locks. -/
  | debugBitsFree
  -- ## Single steps, held traps and the resume flag
  /-- Stepping on branches, and recording them, counts those not taken. APM 2 13.1.6. -/
  | untakenBranchTraps
  /-- With a held trap, stepping on branches counts one that is not taken. -/
  | untakenBranchTrapsIfHeld
  /-- Stepping on branches traps on entering a handler, or miscounts a system call or its return.
  APM 2 13.1.6. -/
  | kernelBranchStepFree
  /-- HLT halts although TF is set. -/
  | steppedHaltStops
  /-- MWAIT waits although TF is set. -/
  | steppedWaitStops
  /-- MWAIT or MWAITX leaves RF set, loses its single step, and may put off a trap that is held. -/
  | waitSkipsDebug
  /-- A single-step trap held back by a load of SS follows INT or SYSCALL into the handler. -/
  | heldStepTraps
  /-- A trap held by STI is taken, and one held by a load of SS survives a fault or a second
  load. -/
  | heldTrapFree
  /-- A load of SS does not hold back a code breakpoint. -/
  | breakpointAfterMovSs
  /-- A debug exception need not save RF as it is. -/
  | trapResumeFlagFree
  /-- RF stays clear when an instruction stops part-way, against APM 2 3.1.6. -/
  | suspendKeepsRf
  /-- An INS or OUTS that stops part-way sets RF even under `suspendKeepsRf`. -/
  | portSuspendSetsRf
  /-- Some faults save RF as 0, such as a double fault, a #GP or one in a switch of tasks. -/
  | faultClearsRf
  /-- The fault for a guarded debug register saves RF as 0. -/
  | gdFaultClearsRf
  -- ## Control registers and paging modes
  /-- CR0 need not keep its unused low bits. APM 2 3.1.1, APM 3 MOV CRn. -/
  | cr0DropsUnused
  /-- CR3 need not keep its unused low bits. SDM 3A 5.5.2, APM 2 3.1.2. -/
  | cr3DropsUnused
  /-- Outside 64-bit mode SMSW defines only 16 bits. SDM 2 SMSW. -/
  | smswFreesUpperHalf
  /-- Bad top entries of PAE paging are refused where they need not be. -/
  | pdptesRefused
  /-- Changing CR0.WP or CR4.CET loads the top entries of PAE paging. APM 3 MOV CRn. -/
  | writeProtectLoadsPdptes
  /-- Cached translations outlast a change of CR4.PSE or EFER.NXE, and the setting of CR4.SMEP.
  SDM 3A 5.10.4.1 flushes only for the last, APM 2 5.5.3 only for the first. -/
  | controlsKeepTlb
  /-- Cached translations outlast the setting of CR4.PKE or CR0.PG. SDM 3A 5.10.4.1 against
  APM 2 5.5.3. -/
  | keysKeepTlb
  /-- Switching paging is stuck unless the code keeps its address. SDM 3A 12.8.5, APM 2 14.6. -/
  | pagingSwitchNeedsIdentity
  /-- CR4.LA57 can change in long mode, which is not modelled. APM 2 3.1.3. -/
  | la57Changes
  -- ## Other system instructions and registers
  /-- SYSCALL does not check its entry point. APM 3 SYSCALL. -/
  | syscallUnchecked
  /-- SYSENTER_CS keeps 16 bits. APM 2 6.1.2. -/
  | sysenterCsNarrow
  /-- A write to the reserved half of STAR faults, and of FMASK faults or is kept. SDM 3A 6.8.8. -/
  | syscallMsrHalfCounts
  /-- MONITOR and MWAIT run outside the kernel. APM 3 MONITOR. -/
  | userMonitor
  /-- MONITOR accepts an execute-only CS. The fault list of SDM 2 MONITOR against its text. -/
  | monitorWatchesCode
  /-- MWAIT and MWAITX ignore the upper half of RCX. APM 3 MWAIT, MWAITX. -/
  | mwaitIgnoresUpperRcx
  /-- RDPRU changes CF and clears the other flags. APM 3 RDPRU. -/
  | rdpruSetsFlags
  /-- A page fault of CLZERO names the addressed byte. APM 3 CLZERO. -/
  | clzeroFaultsInLine
  /-- ENQCMD and ENQCMDS check their destination before they read the command. -/
  | enqcmdTargetFirst
  /-- PVALIDATE checks its page outside an encrypted guest too. APM 3 PVALIDATE. -/
  | pvalidateChecksPage
  /-- RSM outside the kernel raises #GP, not #UD. -/
  | rsmChecksLevel
  /-- A write-only MSR may accept reserved bits, against SDM 2D WRMSR. -/
  | commandBitsUnchecked
  -- ## INIT and the APIC
  /-- After INIT, CR8 reads as before, and a write of that value is lost, against APM 2 14.1.3. -/
  | initKeepsCr8
  /-- INIT keeps XCR0 or the breakpoint masks. APM 2 14.1.3. -/
  | initKeepsControls
  /-- Outside guests, INIT goes before a single-step trap. SDM 3A 7.9, APM 2 8.5. -/
  | initBeforeStep
  /-- A command to lower INIT is sent as INIT. SDM 3A 13.6.1. -/
  | initLowered
  /-- A disabled APIC unmasks LINT0 and LINT1, against APM 2 16.3.1. -/
  | pinsLoseMask
  /-- A signalled vector goes before a later, higher one of its class, against APM 2 16.6.4. -/
  | earlierVectorFirst
  /-- A read of TPR or PPR passes a MOV to CR8. SDM 3A 13.8.6.1. -/
  | tprReadPassesCr8
  /-- The APIC may show a refused message or a bad address at any time. APM 2 16.4.6. -/
  | apicErrorsFree
  /-- The APIC departs from what AMD chips do with doubtful bits, commands about a level, a request
  to itself while disabled, and the low half of PPR. -/
  | apicCornersFree
  /-- The deadline timer interrupts as it is armed, or expires early. Intel erratum SPR124. -/
  | deadlineWriteInterrupts
  /-- A timer count of 1 reads as 2, 0 or negative, and a write to the divisor wraps it, against
  SDM 3A 13.5.4. -/
  | lastCountFree
  -- ## Virtual machines
  /-- Entering a guest does not wait for buffered stores. SDM 3A 11.3 and APM 2 7.6.4 do not list
  entries as serializing. -/
  | entryKeepsBuffer
  /-- A VMX exit under a VPID does not wait for buffered stores, nor does INIT in an SVM guest. -/
  | exitKeepsBuffer
  /-- Entering a guest, leaving one on Intel, or a switch of EPT by VMFUNC keeps prefetched code. -/
  | guestSwitchKeepsPrefetch
  /-- After a nested fault, the address still reaches its old page. SDM 3C 31.4.3.1 spares global
  pages of other contexts; the APM is silent. -/
  | nestedFaultKeepsPage
  /-- An exit from narrower code loses the upper halves of registers, and a VMX entry into such
  code loses that of RSP. SDM 1 3.4.1.1 and 3C 29.3.2.3, APM 1 3.1.2.4. -/
  | exitLosesUpperHalves
  /-- An entry or exit that ends long mode loses the registers that only 64-bit code can name.
  SDM 1 3.4.1.1; the APM is silent. -/
  | switchLosesRegisters
  -- ## SVM entries
  /-- Which doubtful states VMRUN refuses, and small effects of entering, running and leaving a
  guest, need not be the usual ones (docs/GUESTS.md). -/
  | svmEffectsFree
  /-- A VMCB with reserved bits or contradictory state is undefined, so stuck. APM 2 15.12.3 and
  Appendix B. -/
  | oddVmcb
  /-- 32-bit code in virtual-8086 mode is stuck. APM 2 Table 1-1, against 15.5.1. -/
  | wideV86Code
  /-- VMRUN and #VMEXIT check the top entries of PAE paging. APM 2 15.5.1 and 15.6. -/
  | vmrunChecksPdptes
  /-- VMRUN may use the fields of VMSAVE in the host save area. APM 2 15.5.1. -/
  | wholeSaveArea
  /-- An undefined clean bit covers the fields that have no bit. APM 2 15.15.3. -/
  | spareCleanBitsCount
  /-- The interrupt shadow that VMRUN loads acts as after MOV SS. APM 2 15.21.5. -/
  | guestInterruptShadowHoldsTraps
  /-- An event that VMRUN delivers does not run in the host's interrupt shadow. APM 2 15.21.5. -/
  | hostShadowEnds
  /-- A refused VMRUN writes state back like any exit. APM 2 15.5.1. -/
  | refusedVmrunSaves
  /-- A refused VMRUN may or may not have loaded the guest's CR2 and DR6, and entered or left long
  mode. -/
  | refusedVmrunLoadsFree
  /-- A refused VMRUN that saves nothing keeps the cached copy of the VMCB. APM 2 15.15. -/
  | refusedVmrunKeepsCopy
  -- ## SVM intercepts and exits
  /-- Memory faults of MONITOR precede its intercept, and the intercepts of INVLPGB precede #UD.
  APM 2 15.9. -/
  | interceptOrder
  /-- A move of DR4 or DR5 is intercepted as one of DR6 or DR7. -/
  | debugAliasResolved
  /-- The count of PAUSE instructions may restart, or end one early. APM 2 15.9 and 15.14.4. -/
  | pauseCountLoose
  /-- A virtual event that is held back stops the exit for an idle HLT. APM 2 15.9. -/
  | heldEventNotIdle
  /-- With virtual NMIs, IRET may or may not unblock physical ones. APM 2 15.21.10. -/
  | iretHostNmisFree
  /-- Small parts of VMRUN and of its exits are free (docs/GUESTS.md). -/
  | svmReportsFree
  /-- An exit for INVPCID need not report its operands. -/
  | invpcidReportFree
  /-- Every data fault records the bytes that the guest could run. APM 2 15.8.4. -/
  | exitFetchesCode
  /-- An exit for a shutdown may save any state. APM 2 15.14.3. -/
  | shutdownLosesGuest
  /-- A null segment may be saved in a VMCB other than as it was, without attributes, or cleared. -/
  | nullSegmentSavedFree
  /-- #VMEXIT reads the host's descriptors again. APM 2 15.6. -/
  | exitReadsDescriptors
  /-- An exit for #DB leaves the branch controls of DEBUGCTL set. APM 2 15.12. -/
  | debugExitKeepsControls
  /-- An exit after a fault saves RF as that fault would push it. -/
  | exitSetsRf
  /-- An exit for a task switch saves RF as delivery would push it. -/
  | taskExitSetsRf
  /-- An exit for INT1 saves RF as it was before the instruction. -/
  | int1ExitKeepsRf
  -- ## Nested paging and AVIC
  /-- INVLPGA misses a guest with nested paging. Linux 7.2, `svm_flush_tlb_gva`. -/
  | invlpgaSparesNested
  /-- A host that changes a guest's paging controls must flush, or is stuck. APM 2 15.16. -/
  | controlsNeedFlush
  /-- A host that changes a guest's CR0.WP must flush, or is stuck. APM 2 15.16. -/
  | writeProtectNeedsFlush
  /-- Any nested fault may be marked as a fetch if the host's tables cannot forbid code.
  APM 2 8.4.2 and 15.25.6. -/
  | nestedFetchMarked
  /-- A kernel access that nested paging refuses under GMET or SSS is reported as a user access.
  AMD errata 1218 and 1244. -/
  | trappedFetchLooksUser
  /-- An absent or reserved nested entry does not report its mark for SSS. -/
  | absentEntryUnmarked
  /-- A processor that has run another virtual processor of the guest needs a flush under xAVIC,
  or is stuck. APM 2 15.29.4.3. -/
  | apicPageIgnoresAsid
  /-- Where the APM leaves AVIC open, it need not act as docs/GUESTS.md lists. -/
  | avicFree
  /-- Reserved values in AVIC, and debug traps at its exits, are stuck. -/
  | oddAvic
  /-- With x2AVIC, an incomplete logical IPI reports the target's number, not its place in the
  cluster plus a quarter of the cluster's number, rounded down. -/
  | ipiIndexCountsCluster
  -- ## VMX entries
  /-- Wrong controls for the size of addresses count as wrong host state. SDM 3C 29.2.4. -/
  | sizesAreHostState
  /-- A VM entry does not check the upper half of the secondary exit controls, against
  SDM 3C 29.2.1.2. -/
  | exitControlsNarrow
  /-- A VM entry checks RIP against the widest addresses, not the guest's. SDM 3C 29.3.1.4. -/
  | guestRipWide
  /-- A VM entry extends the top bit of a bounds directory's address over the equal bits above.
  Intel erratum CML063. -/
  | boundsBaseUnchecked
  /-- A VM entry that fails has loaded valid state, or written VPPR. SDM 3C 29.3. -/
  | failedEntryLoads
  /-- A VM entry, even one that fails, clears the upper bytes of VTPR. SDM 3C 29.2.1.1. -/
  | entryTrimsTpr
  /-- A missing MSR in a list to load shuts the processor down. Intel erratum CML028. -/
  | missingListedMsrFatal
  /-- Lists refuse MSRs 900H to FFFH like those of the APIC. SDM 3A 13.12.4. -/
  | listsRefusePastApic
  /-- An injected NMI blocks the next one without virtual NMIs. SDM 3C 29.6.1. -/
  | injectedNmiBlocks
  /-- An injected exception 21 counts towards a double fault. SDM 3A Table 7-4. -/
  | injectedControlFaultCounts
  /-- A software interrupt injected after MOV SS takes a pending step into its handler.
  SDM 3C 29.7.3. -/
  | injectedIntSteps
  /-- A VMCS that is active at VMXOFF may be written at any later time, so stuck. SDM 3C 27.11.1. -/
  | unclearedVmcsLingers
  -- ## VMX exits
  /-- A VM exit goes before #NM. SDM 3C 28.1.1. -/
  | exitBeforeDeviceFault
  /-- Task-state segments fault before the exit for a task switch. SDM 3C 28.4.2. -/
  | taskFaultsBeforeExit
  /-- STI and MOV SS do not delay exits for interrupts, NMIs and INIT, and STI need not delay the
  exit for an NMI window. SDM 3C 28.4.1, and 3D Appendix C against 3C 28.2. -/
  | exitsIgnoreInterruptShadow
  /-- An INIT sent to a guest that waits for its start exits afterwards. SDM 3C 28.2. -/
  | parkedInitKept
  /-- WBINVD with the prefix F2 exits as WBNOINVD. -/
  | wbinvdHeedsRepne
  /-- The controls for INVPCID and VPID act although their field is not active, which is stuck.
  Intel errata HSD99 and BDM102. -/
  | inactiveControlsAct
  /-- Undefined bits in what a VMX exit reports are free. -/
  | vmxReportsFree
  /-- Undefined bits in exits for a full log or a time-out are free, and either VMCS
  notes the error of an access to a shadow VMCS. -/
  | vmxOptionsReportFree
  /-- Fields that a VMX exit does not use hold anything, not zero or their old value. -/
  | idleExitFieldsFree
  /-- INS and OUTS report no address for an unusable segment in 64-bit mode. SDM 3C 30.2.1. -/
  | unusableHidesAddress
  /-- Exits from compatibility mode report only 32 bits of an address. SDM 3C 30.2.1. -/
  | exitAddressNarrow
  /-- An exit after MOV SS need not save the delayed single step. SDM 3C 30.3.4. -/
  | exitDropsHeldStep
  -- ## Timers in guests
  /-- A VMX preemption timer of 1 never expires. Intel erratum SPR61. -/
  | timerOfOneStalls
  /-- The preemption timer may lose less than its conversion to ticks of the crystal clock drops. -/
  | timerLossFree
  /-- After a write to the time-stamp counter, the preemption timer counts when bit `timerRate` of
  the new value changes. SDM 3C 28.5.1. -/
  | timerFollowsCounter
  /-- Any slow instruction or delivery times out, not only exceptions and restarts. SDM 3C 28.2. -/
  | instructionTimesOut
  /-- An instruction timeout loses the state of the guest. SDM 3C 30.2.1. -/
  | timeoutLosesGuest
  /-- An instruction timeout does not report the event being delivered. SDM 3C 30.2.4. -/
  | timeoutLosesEvent
  /-- With RDTSC exiting, RDMSR does not scale the counter and may not offset it. SDM 3C 27.6.5. -/
  | tscMsrUnscaled
  /-- An SVM guest with a scaled counter reads anything from TSC_ADJUST. -/
  | scaledAdjustFree
  -- ## EPT and the virtual APIC
  /-- A violation on a guest's table gives #VE although the entry suppresses it. Intel erratum
  SKX84. -/
  | suppressIgnored
  /-- EPT lookups cached under another VPID miss the APIC-access page. SDM 3C 32.4.5. -/
  | apicPageMissed
  /-- PPR reaches the virtual-APIC page before the exit, and RDMSR also gives the four bytes above
  it. SDM 3C 32.1.3 and 32.5. -/
  | virtualPprInPage
  /-- After a virtual notification of user interrupts, the next request waits for a later
  evaluation. SDM 3C 32.2.3. -/
  | notificationHidesRequest
  /-- Stack and system instructions and deliveries exit on the APIC-access page where a move would
  not, or pass where they touch nothing. SDM 3C 32.4.4. -/
  | apicExitsOptional
  /-- A shadowed MOV to CR8 writes four bytes. SDM 3C 32.3. -/
  | virtualTprNarrow

end X86
