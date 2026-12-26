import IxOS.Fs
import IxOS.Abi
import IxOS.GpuIR

/-!
# `IxOS.Gpu` — Reusable Pure-Ix Capability GPU Client Library

Provides the canonical native-`IxCC` GPU compute wire protocol (`GpuReq` / `GpuResp`),
explicit zero-ambient-authority GPU capability handles (`GpuCap`), tail-recursive zero-`NatLib`
little-endian `UInt32` vector codecs (`encodeU32LeList` / `decodeU32LeList`), prebuilt
zero-`NatLib` `"IXGP"` v1 kernel bytecode builders (`vecAddBytecode`, `saxpyBytecode`,
`babyBearAddBytecode`, `badRoWriteBytecode`), and a reusable pure-Ix GPU actor driver
(`runGpuActor`) supporting both primary boot-wired channels `(0, 1)` and dynamically minted
sub-context channels via `sendChan` (tag 19) / `recvChan` (tag 20).

## Design Properties
- **Zero ambient authority:** Every GPU RPC targets an explicit `GpuCap` naming a `(reqChan,
  respChan)` channel pair. Root handles use actor slots `(0, 1)`; attenuated sub-contexts
  returned by `GpuResp.okSubCtx` communicate over their Monitor channel IDs via `sendChan` /
  `recvChan` with pinned `Hash256` type hashes.
- **Native `IxCC` ABI (zero nullary wire constructors):** `GpuReq` (`tags 0..10`) and
  `GpuResp` (`tags 0..5`) match `IxOS/tender/ixos_gpu_abi.h` bit-for-bit, with every message
  allocated as a uniform `IxCC` heap cell at slab offset `640`.
- **Pure-`Init`, zero-`NatLib` runtime surface:** All runtime codecs, bytecode builders, and
  driver functions rely exclusively on `UInt8`/`UInt64` bitwise arithmetic, branchless
  `IxOS.Fs.u64Eq`, and tail-recursive list accumulators so `ix` -> `ixcc --ixos` compiles GPU
  client SIPs with zero `NatLib` primitives and O(1) stack depth.
- **Machine-checked invariants (standard axioms only):**
  - `decodeU32LeList_encodeU32LeList`: lossless little-endian `UInt32` vector roundtrip;
  - `vecAddBytecode_eq`, `saxpyBytecode_eq`, `babyBearAddBytecode_eq`, `badRoWriteBytecode_eq`:
    exact bit-for-bit parity with `IxOS.GpuIR.encodeKernel`.
-/

set_option autoImplicit false

namespace IxOS.Gpu

open IxOS.Fs (u64Eq)
open IxOS.Abi (Hash256 DynSpawnArg)

/-! ## 1. Canonical Wire Protocol (`GpuReq` / `GpuResp`) & Protocol Constants -/

/-- Canonical IxOS GPU compute request ADT (`tags 0..10`; zero nullary constructors so every
request is a uniform `IxCC` heap cell at slab offset `640`, matching `IxOS/tender/ixos_gpu_abi.h`
1:1). -/
inductive GpuReq where
  | getInfo        (dummy : UInt64)
  | allocBuf       (sizeBytes : UInt64) (flags : UInt64)
  | freeBuf        (bufId : UInt64)
  | writeBuf       (bufId : UInt64) (offset : UInt64) (data : ByteArray)
  | readBuf        (bufId : UInt64) (offset : UInt64) (len : UInt64)
  | createProgram  (bytecode : ByteArray)
  | destroyProgram (progId : UInt64)
  | dispatch       (progId : UInt64) (gridX : UInt64)
                   (buf0 : UInt64) (buf1 : UInt64) (buf2 : UInt64) (buf3 : UInt64)
                   (push0 : UInt64) (push1 : UInt64)
  | waitFence      (fenceId : UInt64)
  | mintSubCtx     (quotaBytes : UInt64) (flags : UInt64)
  | quit           (code : UInt64)

/-- Canonical IxOS GPU compute response ADT (`tags 0..5`; zero nullary constructors so every
response is a uniform `PF_R` `IxCC` heap cell at slab offset `640`, matching
`IxOS/tender/ixos_gpu_abi.h` 1:1). -/
inductive GpuResp where
  | okInfo   (backendKind : UInt64) (maxMem : UInt64) (usedMem : UInt64)
             (caps : UInt64) (driverName : String)
  | okHandle (id : UInt64)
  | okBytes  (data : ByteArray)
  | okSubCtx (reqCid : UInt64) (respCid : UInt64)
  | okUnit   (val : UInt64)
  | err      (code : UInt64)

/-- Buffer access flags (`GpuReq.allocBuf`, matching `IXOS_GPU_BUF_*`). -/
def bufRW : UInt64 := 0
def bufRO : UInt64 := 1

/-- Sub-context capability attenuation bitmask (`GpuReq.mintSubCtx`, matching `IXOS_GPU_CTX_*`). -/
def ctxCompute : UInt64 := 1
def ctxAlloc   : UInt64 := 2
def ctxMint    : UInt64 := 4
def ctxAll     : UInt64 := 7

/-- Positive POSIX-compatible error codes returned in `GpuResp.err` (matching `IXOS_GPU_E*`). -/
def errPerm  : UInt64 := 1
def errNoEnt : UInt64 := 2
def errNoMem : UInt64 := 12
def errAcces : UInt64 := 13
def errInval : UInt64 := 22

/-- GPU backend kind identifiers returned in `GpuResp.okInfo` (matching `IXOS_GPU_BACKEND_*`). -/
def backendNone       : UInt64 := 0
def backendSw         : UInt64 := 1
def backendDrmGeneric : UInt64 := 2
def backendDrmAmdgpu  : UInt64 := 3
def backendDrmNouveau : UInt64 := 4
def backendDrmXe      : UInt64 := 5
def backendDrmVirtgpu : UInt64 := 6

/-- Device capability bitmask constants returned in `GpuResp.okInfo` (matching `IXOS_GPU_CAP_*`). -/
def capComputeSw   : UInt64 := 1
def capDrmDumb     : UInt64 := 2
def capDrmPrime    : UInt64 := 4
def capDrmSyncobj  : UInt64 := 8
def capDrmTimeline : UInt64 := 16

/-- Maximum single-slab `ByteArray` payload (4,093 bytes, matching `IXOS_GPU_MAX_DATA`). -/
def maxDataBytes : UInt64 := 4093

/-- Placeholder pinned α-invariant 256-bit Ixon v5 hash of `GpuReq` (`IxOS.Digest`), matching
`IXOS_GPU_REQ_TYPE` in `IxOS/tender/ixos_gpu_abi.h`.
TODO: update with the exact live `ix compile` hash once `IxOS.Gpu` is pinned. -/
def gpuReqTypeHash : Digest :=
  { w0 := 0x0000000000006901
    w1 := 0x0000000000000000
    w2 := 0x0000000000000000
    w3 := 0x0000000000000001 }

/-- Placeholder pinned α-invariant 256-bit Ixon v5 hash of `GpuResp` (`IxOS.Digest`), matching
`IXOS_GPU_RESP_TYPE` in `IxOS/tender/ixos_gpu_abi.h`.
TODO: update with the exact live `ix compile` hash once `IxOS.Gpu` is pinned. -/
def gpuRespTypeHash : Digest :=
  { w0 := 0x0000000000006902
    w1 := 0x0000000000000000
    w2 := 0x0000000000000000
    w3 := 0x0000000000000002 }

/-- Placeholder pinned immediate-safe `IxOS.Abi.Hash256` form of `gpuReqTypeHash` for `IxCC`
`sendChan` / `recvChan`.
TODO: update alongside `gpuReqTypeHash` with the exact live `ix compile` hash. -/
def gpuReqHash : Hash256 :=
  Hash256.mk8
    0x00000000 0x00006901 0x00000000 0x00000000
    0x00000000 0x00000000 0x00000000 0x00000001

/-- Placeholder pinned immediate-safe `IxOS.Abi.Hash256` form of `gpuRespTypeHash` for `IxCC`
`sendChan` / `recvChan`.
TODO: update alongside `gpuRespTypeHash` with the exact live `ix compile` hash. -/
def gpuRespHash : Hash256 :=
  Hash256.mk8
    0x00000000 0x00006902 0x00000000 0x00000000
    0x00000000 0x00000000 0x00000000 0x00000002

theorem gpuReqHash_toDigest : gpuReqHash.toDigest = gpuReqTypeHash := rfl

theorem gpuRespHash_toDigest : gpuRespHash.toDigest = gpuRespTypeHash := rfl

/-! ## 2. Explicit Capability Handle (`GpuCap`, Zero Ambient Authority) -/

/-- Explicit GPU capability handle naming a Monitor-bound `(reqChan, respChan)` channel pair.
Carries zero ambient authority: an Ix program can only submit requests to the GPU context
(root or attenuated sub-context) wired to these channels. -/
structure GpuCap where
  reqChan  : UInt64
  respChan : UInt64

namespace GpuCap

/-- Primary boot-wired `GpuCap` bound on actor channel slots `(0, 1)`. -/
def root : GpuCap := { reqChan := 0, respChan := 1 }

/-- Construct an attenuated `GpuCap` from Monitor channel IDs returned by `GpuResp.okSubCtx`. -/
def ofSubCtx (reqCid respCid : UInt64) : GpuCap :=
  { reqChan := reqCid, respChan := respCid }

/-- Returns `true` iff `cap` targets the actor's primary boot-wired `(0, 1)` channel pair. -/
def isRoot (cap : GpuCap) : Bool :=
  u64Eq cap.reqChan 0 && u64Eq cap.respChan 1

/-- Request device info & active memory accounting. -/
def getInfoReq : GpuReq := GpuReq.getInfo 0

/-- Request allocation of a GPU buffer of `sizeBytes` with access `flags` (`bufRW` or `bufRO`). -/
def allocBufReq (sizeBytes : UInt64) (flags : UInt64 := bufRW) : GpuReq :=
  GpuReq.allocBuf sizeBytes flags

/-- Request release of GPU buffer `bufId`. -/
def freeBufReq (bufId : UInt64) : GpuReq := GpuReq.freeBuf bufId

/-- Request upload of `data` into `bufId` starting at byte `offset`. -/
def writeBufReq (bufId offset : UInt64) (data : ByteArray) : GpuReq :=
  GpuReq.writeBuf bufId offset data

/-- Request readback of `len` bytes from `bufId` starting at byte `offset`. -/
def readBufReq (bufId offset len : UInt64) : GpuReq :=
  GpuReq.readBuf bufId offset len

/-- Request creation and static validation of an `"IXGP"` v1 compute program. -/
def createProgramReq (bytecode : ByteArray) : GpuReq := GpuReq.createProgram bytecode

/-- Request destruction of compute program `progId`. -/
def destroyProgramReq (progId : UInt64) : GpuReq := GpuReq.destroyProgram progId

/-- Request 1D SIMT grid dispatch of `progId` over `gridX` lanes with bindings `buf0..buf3`
and push constants `push0..push1`. -/
def dispatchReq (progId gridX buf0 buf1 buf2 buf3 push0 push1 : UInt64) : GpuReq :=
  GpuReq.dispatch progId gridX buf0 buf1 buf2 buf3 push0 push1

/-- Request synchronization on fence `fenceId`. -/
def waitFenceReq (fenceId : UInt64) : GpuReq := GpuReq.waitFence fenceId

/-- Request an attenuated child GPU sub-context capped at `quotaBytes` with permission `flags`. -/
def mintSubCtxReq (quotaBytes flags : UInt64) : GpuReq :=
  GpuReq.mintSubCtx quotaBytes flags

/-- Request clean GPU driver shutdown (honored only on the root context). -/
def quitReq (code : UInt64 := 0) : GpuReq := GpuReq.quit code

end GpuCap

/-! ## 3. Zero-`NatLib` Little-Endian `UInt32` Vector Codecs -/

private def reverseAcc {α : Type} (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseAcc (x :: acc) xs

private def encodeU32LeRev (acc : List UInt8) : List UInt64 → List UInt8
  | [] => acc
  | v :: rest =>
    let b0 : UInt8 := (v &&& (0xFF : UInt64)).toUInt8
    let b1 : UInt8 := ((v >>> (8 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    let b2 : UInt8 := ((v >>> (16 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    let b3 : UInt8 := ((v >>> (24 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    encodeU32LeRev (b3 :: b2 :: b1 :: b0 :: acc) rest

/-- Encode a list of `UInt32`-range `UInt64` values as packed 4-byte little-endian words
(tail-recursive, O(1) stack, zero `NatLib`). -/
def encodeU32LeList (vals : List UInt64) : ByteArray :=
  ByteArray.mk (reverseAcc [] (encodeU32LeRev [] vals)).toArray

private def decodeU32LeWord (b0 b1 b2 b3 : UInt8) : UInt64 :=
  b0.toUInt64 |||
  (b1.toUInt64 <<< (8 : UInt64)) |||
  (b2.toUInt64 <<< (16 : UInt64)) |||
  (b3.toUInt64 <<< (24 : UInt64))

private def decodeU32LeStep (phase cur : UInt64) (acc : List UInt64) :
    List UInt8 → List UInt64
  | [] => acc
  | b :: rest =>
    if u64Eq phase 0 then
      decodeU32LeStep 1 b.toUInt64 acc rest
    else if u64Eq phase 1 then
      decodeU32LeStep 2 (cur ||| (b.toUInt64 <<< (8 : UInt64))) acc rest
    else if u64Eq phase 2 then
      decodeU32LeStep 3 (cur ||| (b.toUInt64 <<< (16 : UInt64))) acc rest
    else
      decodeU32LeStep 0 0 ((cur ||| (b.toUInt64 <<< (24 : UInt64))) :: acc) rest

/-- Decode packed 4-byte little-endian words from `bs` into `UInt64` values (`< 2^32 < 2^63`,
strictly immediate; 1-byte-per-step tail-recursive, O(1) stack, zero `NatLib`). Trailing `< 4`
bytes are ignored. -/
def decodeU32LeList (bs : ByteArray) : List UInt64 :=
  reverseAcc [] (decodeU32LeStep 0 0 [] bs.data.toList)

/-- Tail-recursive branchless equality on `List UInt64` using `IxOS.Fs.u64Eq` (zero `NatLib`). -/
def u32ListEq : List UInt64 → List UInt64 → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs => if u64Eq a b then u32ListEq as bs else false

private def sumU32ListGo (acc : UInt64) : List UInt64 → UInt64
  | [] => acc
  | x :: xs => sumU32ListGo (acc + x) xs

/-- Tail-recursive sum of a `List UInt64` (zero `NatLib`). -/
def sumU32List (xs : List UInt64) : UInt64 :=
  sumU32ListGo 0 xs

/-! ### Little-Endian Codec Roundtrip Proof -/

private theorem reverseAcc_eq {α : Type} (acc xs : List α) :
    reverseAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [reverseAcc, ih, List.reverse_cons, List.append_assoc]

private def encodeU32LeBytes (v : UInt64) : List UInt8 :=
  [ (v &&& (0xFF : UInt64)).toUInt8
  , ((v >>> (8 : UInt64)) &&& (0xFF : UInt64)).toUInt8
  , ((v >>> (16 : UInt64)) &&& (0xFF : UInt64)).toUInt8
  , ((v >>> (24 : UInt64)) &&& (0xFF : UInt64)).toUInt8 ]

private theorem encodeU32LeRev_eq (acc : List UInt8) (vals : List UInt64) :
    encodeU32LeRev acc vals = (vals.flatMap encodeU32LeBytes).reverse ++ acc := by
  induction vals generalizing acc with
  | nil => simp [encodeU32LeRev]
  | cons v rest ih =>
    simp only [encodeU32LeRev, ih, List.flatMap_cons, encodeU32LeBytes,
      List.reverse_cons, List.nil_append, List.append_assoc, List.cons_append]

private theorem testBit_eq_false_of_lt {n k i : Nat} (hn : n < 2 ^ k) (hki : k ≤ i) :
    n.testBit i = false := by
  have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hki
  have hlt : n < 2 ^ i := Nat.lt_of_lt_of_le hn hpow
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  rfl

private theorem byteMask_toNat (x : UInt64) :
    ((x &&& (0xFF : UInt64)).toUInt8).toUInt64.toNat = x.toNat &&& (2 ^ 8 - 1) := by
  have hFF : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := by decide
  have hle : x.toNat &&& (2 ^ 8 - 1) ≤ 2 ^ 8 - 1 := Nat.and_le_right
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and, hFF]
  exact Nat.mod_eq_of_lt (by omega)

private theorem decodeU32LeWord_encode (v : UInt64) (hv : v.toNat < 2 ^ 32) :
    decodeU32LeWord
      ((v &&& (0xFF : UInt64)).toUInt8)
      (((v >>> (8 : UInt64)) &&& (0xFF : UInt64)).toUInt8)
      (((v >>> (16 : UInt64)) &&& (0xFF : UInt64)).toUInt8)
      (((v >>> (24 : UInt64)) &&& (0xFF : UInt64)).toUInt8) = v := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  unfold decodeU32LeWord
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, byteMask_toNat, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    UInt64.toNat_shiftRight, Nat.testBit_shiftRight,
    show (8 : UInt64).toNat % 64 = 8 by decide,
    show (16 : UInt64).toNat % 64 = 16 by decide,
    show (24 : UInt64).toNat % 64 = 24 by decide]
  by_cases h0 : i < 8
  · simp [h0, (by omega : i < 64),
      decide_eq_false (by omega : ¬ 8 ≤ i),
      decide_eq_false (by omega : ¬ 16 ≤ i),
      decide_eq_false (by omega : ¬ 24 ≤ i)]
  · by_cases h1 : i < 16
    · simp [(by omega : ¬ i < 8), (by omega : i < 64), (by omega : 8 ≤ i),
        (by omega : i - 8 < 8), (by omega : 8 + (i - 8) = i),
        decide_eq_false (by omega : ¬ 16 ≤ i),
        decide_eq_false (by omega : ¬ 24 ≤ i)]
    · by_cases h2 : i < 24
      · simp [(by omega : ¬ i < 8), (by omega : i < 64), (by omega : 8 ≤ i),
          decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : 16 ≤ i),
          (by omega : i - 16 < 8), (by omega : 16 + (i - 16) = i),
          decide_eq_false (by omega : ¬ 24 ≤ i)]
      · by_cases h3 : i < 32
        · simp [(by omega : ¬ i < 8), (by omega : i < 64), (by omega : 8 ≤ i),
            decide_eq_false (by omega : ¬ i - 8 < 8), (by omega : 16 ≤ i),
            decide_eq_false (by omega : ¬ i - 16 < 8), (by omega : 24 ≤ i),
            (by omega : i - 24 < 8), (by omega : 24 + (i - 24) = i)]
        · have hfalse : v.toNat.testBit i = false :=
            testBit_eq_false_of_lt hv (k := 32) (by omega)
          rw [hfalse]
          simp [decide_eq_false (by omega : ¬ i < 8),
            decide_eq_false (by omega : ¬ i - 8 < 8),
            decide_eq_false (by omega : ¬ i - 16 < 8),
            decide_eq_false (by omega : ¬ i - 24 < 8)]

private theorem decodeU32LeStep_four (acc : List UInt64) (b0 b1 b2 b3 : UInt8)
    (rest : List UInt8) :
    decodeU32LeStep 0 0 acc (b0 :: b1 :: b2 :: b3 :: rest) =
      decodeU32LeStep 0 0 (decodeU32LeWord b0 b1 b2 b3 :: acc) rest := by
  rfl

private theorem decodeU32LeStep_encode (acc : List UInt64) (vals : List UInt64)
    (hvals : ∀ v ∈ vals, v.toNat < 2 ^ 32) :
    decodeU32LeStep 0 0 acc (vals.flatMap encodeU32LeBytes) = vals.reverse ++ acc := by
  induction vals generalizing acc with
  | nil => simp [decodeU32LeStep]
  | cons v rest ih =>
    have hv : v.toNat < 2 ^ 32 := hvals v (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.toNat < 2 ^ 32 :=
      fun x hx => hvals x (List.mem_cons_of_mem v hx)
    simp only [List.flatMap_cons, encodeU32LeBytes, List.cons_append, List.nil_append,
      decodeU32LeStep_four, decodeU32LeWord_encode v hv]
    rw [ih (v :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

/-- **Little-endian `UInt32` vector roundtrip theorem:** `decodeU32LeList (encodeU32LeList vals) = vals`
for every list whose elements fit in `UInt32` (`< 2^32`). -/
theorem decodeU32LeList_encodeU32LeList (vals : List UInt64)
    (hvals : ∀ v ∈ vals, v.toNat < 2 ^ 32) :
    decodeU32LeList (encodeU32LeList vals) = vals := by
  unfold decodeU32LeList encodeU32LeList
  have hdata : (ByteArray.mk (reverseAcc [] (encodeU32LeRev [] vals)).toArray).data.toList =
      vals.flatMap encodeU32LeBytes := by
    simp [reverseAcc_eq, encodeU32LeRev_eq]
  rw [hdata, decodeU32LeStep_encode [] vals hvals, reverseAcc_eq]
  simp

/-! ## 4. Zero-`NatLib` `"IXGP"` v1 Bytecode Builders & Bit-Parity Proofs -/

/-- Canonical 16-byte `"IXGP"` v1 kernel header as a pure `List UInt8` literal (zero `NatLib`). -/
def ixgpHeader (numRegs numBindings numPush wgXLo wgXHi numInstrsLo numInstrsHi
    rwMask0 rwMask1 rwMask2 rwMask3 : UInt8) : List UInt8 :=
  [ 0x49, 0x58, 0x47, 0x50
  , 0x01
  , numRegs, numBindings, numPush
  , wgXLo, wgXHi
  , numInstrsLo, numInstrsHi
  , rwMask0, rwMask1, rwMask2, rwMask3 ]

/-- Canonical 8-byte `"IXGP"` v1 instruction as a pure `List UInt8` literal (zero `NatLib`). -/
def ixgpInstr (op dst a b imm0 imm1 imm2 imm3 : UInt8) : List UInt8 :=
  [op, dst, a, b, imm0, imm1, imm2, imm3]

/-- Materialize a `List UInt8` into an `"IXGP"` v1 `ByteArray` (zero `NatLib`). -/
def mkBytecode (bytes : List UInt8) : ByteArray :=
  ByteArray.mk bytes.toArray

private def pushListRev (acc : List UInt8) : List UInt8 → List UInt8
  | [] => acc
  | b :: bs => pushListRev (b :: acc) bs

private def concatByteListsRev (acc : List UInt8) : List (List UInt8) → List UInt8
  | [] => acc
  | xs :: rest => concatByteListsRev (pushListRev acc xs) rest

/-- Tail-recursive concatenation of byte chunks (O(1) stack, zero `NatLib`). -/
def concatByteLists (chunks : List (List UInt8)) : List UInt8 :=
  reverseAcc [] (concatByteListsRev [] chunks)

/-- Prebuilt zero-`NatLib` `"IXGP"` v1 bytecode for `IxOS.GpuIR.vecAddKernel`:
`out[i] = a[i] + b[i]` (bindings: 0=RO `a`, 1=RO `b`, 2=RW `out`; push0=`N`). -/
def vecAddBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 5 3 1 0x40 0x00 0x07 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02 0 0 0 0 0 0 0
    , ixgpInstr 0x06 1 0 0 0 0 0 0
    , ixgpInstr 0x30 0 0 1 0 0 0 0
    , ixgpInstr 0x20 2 0 0 0 0 0 0
    , ixgpInstr 0x20 3 1 0 0 0 0 0
    , ixgpInstr 0x10 4 2 3 0 0 0 0
    , ixgpInstr 0x21 2 0 4 0 0 0 0 ])

/-- Prebuilt zero-`NatLib` `"IXGP"` v1 bytecode for `IxOS.GpuIR.saxpyKernel`:
`out[i] = alpha * x[i] + y[i]` (bindings: 0=RO `x`, 1=RO `y`, 2=RW `out`; push0=`N`, push1=`alpha`). -/
def saxpyBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 7 3 2 0x40 0x00 0x09 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02 0 0 0 0 0 0 0
    , ixgpInstr 0x06 1 0 0 0 0 0 0
    , ixgpInstr 0x30 0 0 1 0 0 0 0
    , ixgpInstr 0x06 2 1 0 0 0 0 0
    , ixgpInstr 0x20 3 0 0 0 0 0 0
    , ixgpInstr 0x20 4 1 0 0 0 0 0
    , ixgpInstr 0x12 5 2 3 0 0 0 0
    , ixgpInstr 0x10 6 5 4 0 0 0 0
    , ixgpInstr 0x21 2 0 6 0 0 0 0 ])

/-- Prebuilt zero-`NatLib` `"IXGP"` v1 bytecode for `IxOS.GpuIR.babyBearAddKernel`:
`out[i] = (a[i] + b[i]) mod 0x78000001` (bindings: 0=RO `a`, 1=RO `b`, 2=RW `out`; push0=`N`). -/
def babyBearAddBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 9 3 1 0x40 0x00 0x0B 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02 0 0 0 0 0 0 0
    , ixgpInstr 0x06 1 0 0 0 0 0 0
    , ixgpInstr 0x30 0 0 1 0 0 0 0
    , ixgpInstr 0x20 2 0 0 0 0 0 0
    , ixgpInstr 0x20 3 1 0 0 0 0 0
    , ixgpInstr 0x10 4 2 3 0 0 0 0
    , ixgpInstr 0x01 5 0 0 0x01 0x00 0x00 0x78
    , ixgpInstr 0x11 6 4 5 0 0 0 0
    , ixgpInstr 0x19 7 4 5 0 0 0 0
    , ixgpInstr 0x1B 8 4 6 0x07 0x00 0x00 0x00
    , ixgpInstr 0x21 2 0 8 0 0 0 0 ])

/-- Prebuilt zero-`NatLib` adversarial `"IXGP"` v1 bytecode for `IxOS.GpuIR.badRoWriteKernel`:
attempts to store to read-only binding `0` (`bindingRwMask = 0x2`). -/
def badRoWriteBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 2 2 0 0x40 0x00 0x03 0x00 0x02 0x00 0x00 0x00
    , ixgpInstr 0x02 0 0 0 0 0 0 0
    , ixgpInstr 0x01 1 0 0 0xEF 0xBE 0xAD 0xDE
    , ixgpInstr 0x21 0 0 1 0 0 0 0 ])

theorem vecAddBytecode_eq :
    vecAddBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.vecAddKernel := by
  rfl

theorem saxpyBytecode_eq :
    saxpyBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.saxpyKernel := by
  rfl

theorem babyBearAddBytecode_eq :
    babyBearAddBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.babyBearAddKernel := by
  rfl

theorem badRoWriteBytecode_eq :
    badRoWriteBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.badRoWriteKernel := by
  rfl

/-! ## 5. Reusable Pure-Ix GPU Actor Driver (`runGpuActor`) -/

/-- Low-level actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..4`).
- `recv 0` delivers `okObj (req : GpuReq)` (`evTag 2`)
- `recv 1` and `recvChan cid gpuRespHash 4` deliver `okReply (resp : GpuResp)` (`evTag 4`) -/
inductive GpuActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (req : GpuReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (resp : GpuResp) (info : UInt64)

/-- Low-level actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` tags (`0..20` in
exact constructor order, mirroring `IxOS.Steward.CapActorStep` / `IxOS.Shell.ExtendedActorStep`
so `sendChan` (tag 19) and `recvChan` (tag 20) work seamlessly for minted GPU sub-contexts as
well as root channels `ch0`/`ch1`). -/
inductive GpuActorStep (S : Type) where
  | exit            (code : UInt64)
  | yield           (next : S)
  | log             (code v0 v1 : UInt64) (next : S)
  | sendFrozen      (chanIdx : UInt64) (val : GpuReq) (next : S)
  | sendOwned       (chanIdx : UInt64) (val : GpuReq) (next : S)
  | recv            (chanIdx : UInt64) (next : S)
  | callWord        (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen      (slotIdx : UInt64) (val : GpuResp) (retOwned : UInt64) (next : S)
  | callOwned       (slotIdx : UInt64) (val : GpuResp) (retOwned : UInt64) (next : S)
  | sendStream      (chanIdx : UInt64) (val : GpuReq) (next : S)
  | consoleReadLine (next : S)
  | consoleWrite    (text : String) (next : S)
  | lookupEntry     (target : Hash256) (next : S)
  | readStoreChunk  (name : String) (offset : UInt64) (next : S)
  | loadCodeChunks  (chunks : List ByteArray) (next : S)
  | openChan        (typeHash : Hash256) (cap : UInt64) (next : S)
  | killSip         (sid : UInt64) (next : S)
  | spawnTyped      (target : Hash256) (args : List DynSpawnArg) (next : S)
  | callPureFrozen  (target argType retType : Hash256) (val : GpuResp) (next : S)
  | sendChan        (cid : UInt64) (typeHash : Hash256) (val : GpuReq) (next : S)
  | recvChan        (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)

/-- High-level event delivered to user GPU actors driven by `runGpuActor` (hides low-level IPC
send-acknowledgment states and root vs sub-context channel dispatch). -/
inductive GpuClientEvent where
  | start
  | reply (resp : GpuResp) (info : UInt64)
  | err   (code : UInt64)

/-- High-level action returned by a user GPU actor step function. -/
inductive GpuAction (U : Type) where
  | rpc   (cap : GpuCap) (req : GpuReq) (next : U)
  | log   (tag v0 v1 : UInt64) (next : U)
  | yield (next : U)
  | exit  (code : UInt64)

/-- Driver state wrapping user state `U`. Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`),
matching `ixos_actor_entry`'s startup state word! -/
inductive GpuDriverState (U : Type) where
  | init
  | ready        (user : U)
  | waitSendRoot (respChan : UInt64) (user : U)
  | waitSendChan (respCid : UInt64) (user : U)
  | waitResp     (user : U)

/-- Dispatch one high-level `GpuAction U` into the low-level `GpuActorStep (GpuDriverState U)`.
Uses `sendFrozen 0` / `recv 1` for `GpuCap.root`, and `sendChan` (19) / `recvChan` (20) with
pinned `gpuReqHash` / `gpuRespHash` for dynamically minted sub-context handles. -/
def dispatchAction {U : Type} : GpuAction U → GpuActorStep (GpuDriverState U)
  | GpuAction.rpc cap req next =>
    if cap.isRoot then
      GpuActorStep.sendFrozen 0 req (GpuDriverState.waitSendRoot 1 next)
    else
      GpuActorStep.sendChan cap.reqChan gpuReqHash req
        (GpuDriverState.waitSendChan cap.respChan next)
  | GpuAction.log tag v0 v1 next =>
    GpuActorStep.log tag v0 v1 (GpuDriverState.ready next)
  | GpuAction.yield next =>
    GpuActorStep.yield (GpuDriverState.ready next)
  | GpuAction.exit code =>
    GpuActorStep.exit code

/-- Internal result of one first-order driver transition: either an immediate low-level
`GpuActorStep` (such as `recv` or `recvChan`) or a high-level `(user, GpuClientEvent)` ready
for the single `handler` + `dispatchAction` call site so `IxCC` never duplicates `handler`. -/
private inductive DriverRes (U : Type) where
  | step    (s : GpuActorStep (GpuDriverState U))
  | deliver (user : U) (cev : GpuClientEvent)

/-- First-order driver transition shared across all GPU actors without duplicating `handler`. -/
private def stepDriver {U : Type} (initUser : U)
    (st : GpuDriverState U) (ev : GpuActorEvent) : DriverRes U :=
  match st with
  | GpuDriverState.init =>
    DriverRes.deliver initUser GpuClientEvent.start
  | GpuDriverState.ready user =>
    DriverRes.deliver user GpuClientEvent.start
  | GpuDriverState.waitSendRoot respChan user =>
    match ev with
    | GpuActorEvent.init => DriverRes.step (GpuActorStep.exit 90)
    | GpuActorEvent.okWord _ =>
      DriverRes.step (GpuActorStep.recv respChan (GpuDriverState.waitResp user))
    | GpuActorEvent.okObj _ _ => DriverRes.step (GpuActorStep.exit 90)
    | GpuActorEvent.err code =>
      DriverRes.deliver user (GpuClientEvent.err code)
    | GpuActorEvent.okReply _ _ => DriverRes.step (GpuActorStep.exit 90)
  | GpuDriverState.waitSendChan respCid user =>
    match ev with
    | GpuActorEvent.init => DriverRes.step (GpuActorStep.exit 91)
    | GpuActorEvent.okWord _ =>
      DriverRes.step (GpuActorStep.recvChan respCid gpuRespHash 4 (GpuDriverState.waitResp user))
    | GpuActorEvent.okObj _ _ => DriverRes.step (GpuActorStep.exit 91)
    | GpuActorEvent.err code =>
      DriverRes.deliver user (GpuClientEvent.err code)
    | GpuActorEvent.okReply _ _ => DriverRes.step (GpuActorStep.exit 91)
  | GpuDriverState.waitResp user =>
    match ev with
    | GpuActorEvent.init => DriverRes.step (GpuActorStep.exit 92)
    | GpuActorEvent.okWord _ => DriverRes.step (GpuActorStep.exit 92)
    | GpuActorEvent.okObj _ _ => DriverRes.step (GpuActorStep.exit 92)
    | GpuActorEvent.err code =>
      DriverRes.deliver user (GpuClientEvent.err code)
    | GpuActorEvent.okReply resp info =>
      DriverRes.deliver user (GpuClientEvent.reply resp info)

/-- Reusable driver turning a clean high-level `(U → GpuClientEvent → GpuAction U)` program into
a native `EntryKind.actor` entrypoint runnable directly by `ixosd`. Handles single-RPC send/recv
plumbing transparently for both primary root channels `(0, 1)` and dynamically minted sub-context
handles via `sendChan` / `recvChan`, with a single `handler` call site to prevent `IxCC` code
duplication. -/
def runGpuActor {U : Type} (initUser : U) (handler : U → GpuClientEvent → GpuAction U)
    (st : GpuDriverState U) (ev : GpuActorEvent) : GpuActorStep (GpuDriverState U) :=
  match stepDriver initUser st ev with
  | DriverRes.step s => s
  | DriverRes.deliver user cev => dispatchAction (handler user cev)

end IxOS.Gpu
