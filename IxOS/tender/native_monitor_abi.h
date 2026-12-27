#ifndef IXOS_NATIVE_MONITOR_ABI_H
#define IXOS_NATIVE_MONITOR_ABI_H

/*
 * Shared Bit-Exact C <-> IxCC Counted-Cells ABI for `IxOS.NativeMonitor`
 *
 * Every scalar crossing C <-> IxCC is a `Nat < 2^32` (guaranteed odd immediate
 * `((v << 1) | 1)` in IxCC counted-cells; zero BigNat boxing across the boundary).
 * Every 64-bit value is split into `Word64 { hi : Nat, lo : Nat }` (two `< 2^32`
 * immediates). Every byte sequence is `List UInt8` (`nil = 1ULL`, `cons` = boxed
 * cell with `scan=2, cls=3, tag=1`, head = `((byte << 1) | 1)`).
 *
 * Must stay 100% synchronized with `IxOS/IxOS/NativeMonitor.lean`!
 */

#include <stdint.h>

/* Exported IxCC symbols from `monitor_core.o` (`IxOS.NativeMonitor`). */
#define IXOS_MON_SYM_INIT  "cx_IxOS_NativeMonitor_nativeMonitorInit.placed"
#define IXOS_MON_SYM_STEP  "cx_IxOS_NativeMonitor_nativeMonitorStep.placed"
#define IXOS_MON_SYM_CXINIT "cx_init"

/* IxCC counted-cell immediate helpers. */
#define IXCC_IMM(v)        (((uint64_t)(v) << 1) | 1ULL)
#define IXCC_IS_IMM(w)     (((w) & 1ULL) != 0ULL)
#define IXCC_UNIMM(w)      ((w) >> 1)

/* `List α` encoding in IxCC counted-cells. */
#define IXCC_LIST_NIL      1ULL
#define IXCC_LIST_CONS_TAG 1u

/* `Word64` (`structure Word64 where hi : Nat; lo : Nat`): tag=0, scan=2, cls=3 */
#define MON_WORD64_TAG     0u
#define MON_WORD64_SCAN    2u

/* `NativeInitCfg` (structure): tag=0, scan=10, cls=11
 *   f0=numCores(imm), f1=numSlabs(imm), f2=sipQuota(imm), f3=devUnsigned(imm),
 *   f4=windowBase(Word64), f5=poolBase(Word64),
 *   f6=vkW0(Word64), f7=vkW1(Word64), f8=vkW2(Word64), f9=vkW3(Word64) */
#define MON_INIT_CFG_TAG   0u
#define MON_INIT_CFG_SCAN 10u

/* `NativeEvent` constructor tags & field counts (all >= 1 field -> all boxed). */
#define MON_EV_RPC          0u  /* scan=11: reqId,kind,coreId,sipId,a0..a5,payload */
#define MON_EV_RPC_SCAN    11u
#define MON_EV_FILE_RES     1u  /* scan=2:  ok(imm), bytes(List UInt8) */
#define MON_EV_FILE_SCAN    2u
#define MON_EV_BLAKE3_RES   2u  /* scan=4:  w0,w1,w2,w3 (4x Word64) */
#define MON_EV_BLAKE3_SCAN  4u
#define MON_EV_LOADBASE_RES 3u  /* scan=1:  loadBase(Word64) */
#define MON_EV_LOADBASE_SCAN 1u
#define MON_EV_MAP_RES      4u  /* scan=1:  ok(imm) */
#define MON_EV_MAP_SCAN     1u
#define MON_EV_PREPARE_RES       5u /* scan=1:  ok(imm) */
#define MON_EV_PREPARE_SCAN      1u
#define MON_EV_VERIFY_PROOF_RES  6u /* scan=1:  ok(imm) */
#define MON_EV_VERIFY_PROOF_SCAN 1u

/* `HwEffect` constructor tags & field counts (all >= 1 field -> all boxed). */
#define MON_EFF_SLAB_PROTECT   0u /* scan=3: slabIdx(imm), protMode(imm), scrub(imm) */
#define MON_EFF_SET_FS_HOLDER  1u /* scan=2: hasHolder(imm), sipId(imm) */
#define MON_EFF_DESTROY_SIP    2u /* scan=1: sipId(imm) */
#define MON_EFF_SET_NET_HOLDER 3u /* scan=2: hasHolder(imm), sipId(imm) */
#define MON_EFF_SET_GPU_HOLDER 4u /* scan=2: hasHolder(imm), sipId(imm) */

/* `NativeAction` constructor tags & field counts (all >= 1 field -> all boxed). */
#define MON_ACT_REPLY         0u /* scan=9:  reqId,errNeg,statusMag,r0,r1,r2,text,wake,stop */
#define MON_ACT_READ_FILE     1u /* scan=1:  path(List UInt8) */
#define MON_ACT_BLAKE3        2u /* scan=1:  bytes(List UInt8) */
#define MON_ACT_NEXT_LOADBASE 3u /* scan=1:  dummy(imm) */
#define MON_ACT_MAP_MODULE    4u /* scan=3:  loadBase(Word64), patchedText, rodata */
#define MON_ACT_PREPARE_SIP   5u /* scan=12: sipId,entryAddr,initAddr,regionBase,stackSize,a0..a4,kind,argBlob */
#define MON_ACT_VERIFY_PROOF  6u /* scan=11: proofTag(imm),chW0..3(Word64),vkW0..3(Word64),claim,proof */

/* `NativeStepRes` (`structure NativeStepRes`): tag=0, scan=3
 *   f0=state(DaemonState), f1=effects(List HwEffect), f2=action(NativeAction) */
#define MON_STEP_RES_TAG   0u
#define MON_STEP_RES_SCAN  3u

#endif /* IXOS_NATIVE_MONITOR_ABI_H */
