import IxOS.Fs
import IxOS.Abi
import IxOS.GpuIR

/-!
# `IxOS.Gpu` — Reusable Pure-Ix Capability GPU Client Library

Provides the canonical native-`IxCC` GPU compute wire protocol (`GpuReq` / `GpuResp`),
explicit zero-ambient-authority GPU capability handles (`GpuCap`), tail-recursive zero-`NatLib`
little-endian `UInt32` vector codecs and multi-chunk slab helpers (`encodeU32LeList`,
`decodeU32LeList`, `splitU32Chunks`, `takeU32Chunk`, `dropU32Chunk`, `decodeU32Chunks`,
`GpuReadAccum`), zero-`NatLib` BabyBear prime-field constants, prebuilt zero-`NatLib` `"IXGP"`
v1/v2 kernel bytecode builders (`vecAddBytecode`, `saxpyBytecode`, `babyBearAddBytecode`,
`babyBearMontMulBytecode`, `babyBearNttButterflyBytecode`, `reduceSumBytecode`, `matMulBytecode`,
`badRoWriteBytecode`), and a reusable pure-Ix GPU actor driver (`runGpuActor`) supporting primary
boot-wired channels `(0, 1)`, dynamically minted sub-context channels via `sendChan` (tag 19) /
`recvChan` (tag 20), and multi-chunk uploads (`GpuAction.writeBufAll`).

## Design Properties
- **Zero ambient authority:** Every GPU RPC targets an explicit `GpuCap` naming a `(reqChan,
  respChan)` channel pair. Root handles use actor slots `(0, 1)`; attenuated sub-contexts
  returned by `GpuResp.okSubCtx` communicate over their Monitor channel IDs via `sendChan` /
  `recvChan` with pinned `Hash256` type hashes.
- **Native `IxCC` ABI (zero nullary wire constructors):** `GpuReq` (`tags 0..16`) and
  `GpuResp` (`tags 0..5`) match `IxOS/tender/ixos_gpu_abi.h` bit-for-bit, with every message
  allocated as a uniform `IxCC` heap cell at slab offset `640`.
- **Pure-`Init`, zero-`NatLib` runtime surface:** All runtime codecs, chunkers, bytecode
  builders, and driver functions rely exclusively on `UInt8`/`UInt64` bitwise arithmetic,
  branchless `IxOS.Fs.u64Eq`/`IxOS.Fs.u64Lt`, and tail-recursive list accumulators so
  `ix` -> `ixcc --ixos` compiles GPU client SIPs with zero `NatLib` primitives and O(1) stack.
- **Machine-checked invariants (standard axioms only):**
  - `decodeU32LeList_encodeU32LeList`, `decodeU32Chunks_splitU32Chunks`: lossless
    little-endian `UInt32` single-slab and multi-chunk roundtrips;
  - `vecAddBytecode_eq`, `saxpyBytecode_eq`, `babyBearAddBytecode_eq`,
    `babyBearMontMulBytecode_eq`, `babyBearNttButterflyBytecode_eq`, `reduceSumBytecode_eq`,
    `matMulBytecode_eq`, `badRoWriteBytecode_eq`:
    exact bit-for-bit parity with `IxOS.GpuIR.encodeKernel` (`by rfl`, zero axioms).
-/

set_option autoImplicit false

namespace IxOS.Gpu

open IxOS.Fs (u64Eq u64Lt byteArrayLenU64)
open IxOS.Abi (Hash256 DynSpawnArg)

/-! ## 1. Canonical Wire Protocol (`GpuReq` / `GpuResp`) & Protocol Constants -/

/-- Canonical IxOS GPU compute request ADT (`tags 0..16`; zero nullary constructors so every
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
  | copyBuf        (srcBuf : UInt64) (srcOff : UInt64)
                   (dstBuf : UInt64) (dstOff : UInt64) (len : UInt64)
  | fillBuf        (bufId : UInt64) (offset : UInt64) (len : UInt64) (word32 : UInt64)
  | dmaOpen        (dummy : UInt64)
  | dmaUpload      (bufId : UInt64) (dstOff : UInt64) (len : UInt64)
  | dmaDownload    (bufId : UInt64) (srcOff : UInt64) (len : UInt64)
  | setWorkers     (numWorkers : UInt64)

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
def capMultiCore   : UInt64 := 32
def capBulkDma     : UInt64 := 64

/-- Maximum single-slab `ByteArray` payload (4,093 bytes, matching `IXOS_GPU_MAX_DATA`). -/
def maxDataBytes : UInt64 := 4093

/-- Maximum aligned `UInt32` words fitting in a single `IxCC` slab (`1023 * 4 = 4092 <= 4093`). -/
def maxChunkU32Words : UInt64 := 1023

/-- Maximum aligned `UInt32` chunk size in bytes (`1023 * 4 = 4092`). -/
def maxChunkU32Bytes : UInt64 := 4092

/-- Zero-`NatLib` BabyBear prime-field & 16-point NTT constants (`UInt64`, all `< 2^32 < 2^63`). -/
def babyBearPrime      : UInt64 := 0x78000001
def babyBearMu         : UInt64 := 0x77FFFFFF
def babyBearR          : UInt64 := 0x0FFFFFFE
def babyBearR2         : UInt64 := 0x45DDDDE3
def babyBearOmega16    : UInt64 := 0x0BB4C4E4
def babyBearOmega16Inv : UInt64 := 0x21CEED5A
def babyBearInv16      : UInt64 := 0x70800001

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Gpu.GpuReq`:
`aa503c497d4d1927a3d82be959c21348f0fdd7a12c30f3430ed41b8e33ca25b0`,
matching `IXOS_GPU_REQ_TYPE` in `IxOS/tender/ixos_gpu_abi.h`. -/
def gpuReqTypeHash : Digest :=
  { w0 := 0xaa503c497d4d1927
    w1 := 0xa3d82be959c21348
    w2 := 0xf0fdd7a12c30f343
    w3 := 0x0ed41b8e33ca25b0 }

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Gpu.GpuResp`:
`da1ac33389461b0eb92e4019f1a9eccd80a98f357d4ec1aba193c9184b0c4185`,
matching `IXOS_GPU_RESP_TYPE` in `IxOS/tender/ixos_gpu_abi.h`. -/
def gpuRespTypeHash : Digest :=
  { w0 := 0xda1ac33389461b0e
    w1 := 0xb92e4019f1a9eccd
    w2 := 0x80a98f357d4ec1ab
    w3 := 0xa193c9184b0c4185 }

/-- Pinned immediate-safe `IxOS.Abi.Hash256` form of `gpuReqTypeHash` for `IxCC`
`sendChan` / `recvChan`. -/
def gpuReqHash : Hash256 :=
  Hash256.mk8
    0xaa503c49 0x7d4d1927 0xa3d82be9 0x59c21348
    0xf0fdd7a1 0x2c30f343 0x0ed41b8e 0x33ca25b0

/-- Pinned immediate-safe `IxOS.Abi.Hash256` form of `gpuRespTypeHash` for `IxCC`
`sendChan` / `recvChan`. -/
def gpuRespHash : Hash256 :=
  Hash256.mk8
    0xda1ac333 0x89461b0e 0xb92e4019 0xf1a9eccd
    0x80a98f35 0x7d4ec1ab 0xa193c918 0x4b0c4185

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

/-- Request creation and static validation of an `"IXGP"` v1/v2 compute program. -/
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

/-- Request device-side overlap-safe byte copy of `len` bytes from `(srcBuf, srcOff)`
to `(dstBuf, dstOff)`. -/
def copyBufReq (srcBuf srcOff dstBuf dstOff len : UInt64) : GpuReq :=
  GpuReq.copyBuf srcBuf srcOff dstBuf dstOff len

/-- Request device-side 32-bit little-endian fill of `[offset, offset + len)` in `bufId`
with `word32`. -/
def fillBufReq (bufId offset len word32 : UInt64) : GpuReq :=
  GpuReq.fillBuf bufId offset len word32

/-- Request opening a 64 KiB bulk DMA transfer channel pair for this context. -/
def dmaOpenReq : GpuReq := GpuReq.dmaOpen 0

/-- Request uploading `len` bytes from the context's bulk DMA channel into `bufId`
starting at byte `dstOff`. -/
def dmaUploadReq (bufId dstOff len : UInt64) : GpuReq :=
  GpuReq.dmaUpload bufId dstOff len

/-- Request downloading `len` bytes from `bufId` starting at byte `srcOff` into the
context's bulk DMA channel. -/
def dmaDownloadReq (bufId srcOff len : UInt64) : GpuReq :=
  GpuReq.dmaDownload bufId srcOff len

/-- Request configuring the GPU driver's multi-core SIMT worker pool to `numWorkers`
parallel workers (honored only on the root context). -/
def setWorkersReq (numWorkers : UInt64) : GpuReq :=
  GpuReq.setWorkers numWorkers

end GpuCap

/-! ## 3. Zero-`NatLib` Little-Endian `UInt32` Vector Codecs & Multi-Chunk Helpers -/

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

/-- Decode packed 4-byte little-endian words from `bs` and prepend them onto the reversed
word accumulator `accRev` (tail-recursive, O(1) stack, zero `NatLib`). Pair with
`finishU32Chunks` after streaming multi-slab `readBuf` replies. -/
def decodeU32LeAppend (accRev : List UInt64) (bs : ByteArray) : List UInt64 :=
  decodeU32LeStep 0 0 accRev bs.data.toList

/-- Reverse a streamed `decodeU32LeAppend` accumulator into final forward word order
(tail-recursive, O(1) stack, zero `NatLib`). -/
def finishU32Chunks (accRev : List UInt64) : List UInt64 :=
  reverseAcc [] accRev

private def decodeU32ChunksRev (accRev : List UInt64) : List ByteArray → List UInt64
  | [] => accRev
  | c :: cs => decodeU32ChunksRev (decodeU32LeAppend accRev c) cs

/-- Decode a list of packed 4-byte little-endian `ByteArray` chunks into one flat `List UInt64`
(tail-recursive, O(1) stack, zero `NatLib`). -/
def decodeU32Chunks (chunks : List ByteArray) : List UInt64 :=
  reverseAcc [] (decodeU32ChunksRev [] chunks)

private def splitU32ChunksGo (maxWords count : UInt64) (curRev : List UInt8)
    (acc : List ByteArray) : List UInt64 → List ByteArray
  | [] =>
    let acc' := match curRev with
      | [] => acc
      | _ => ByteArray.mk (reverseAcc [] curRev).toArray :: acc
    reverseAcc [] acc'
  | v :: rest =>
    let b0 : UInt8 := (v &&& (0xFF : UInt64)).toUInt8
    let b1 : UInt8 := ((v >>> (8 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    let b2 : UInt8 := ((v >>> (16 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    let b3 : UInt8 := ((v >>> (24 : UInt64)) &&& (0xFF : UInt64)).toUInt8
    let curRev' := b3 :: b2 :: b1 :: b0 :: curRev
    let count' := count + 1
    if u64Eq count' maxWords then
      let chunk := ByteArray.mk (reverseAcc [] curRev').toArray
      splitU32ChunksGo maxWords 0 [] (chunk :: acc) rest
    else
      splitU32ChunksGo maxWords count' curRev' acc rest

/-- Split a `List UInt64` of `UInt32`-range words into packed 4-byte little-endian `ByteArray`
chunks of at most `maxWords` words (default `maxChunkU32Words = 1023` words = `4092` bytes,
fitting inside one 4,093-byte `IxCC` slab). Single-pass tail-recursive, O(1) stack, zero
`NatLib`. -/
def splitU32Chunks (vals : List UInt64) (maxWords : UInt64 := maxChunkU32Words) :
    List ByteArray :=
  let cap := if u64Eq maxWords 0 then maxChunkU32Words else maxWords
  splitU32ChunksGo cap 0 [] [] vals

private def takeU32ChunkGo (rem : UInt64) (acc : List UInt64) : List UInt64 → List UInt64
  | [] => reverseAcc [] acc
  | x :: xs =>
    if u64Eq rem 0 then reverseAcc [] acc
    else takeU32ChunkGo (rem - 1) (x :: acc) xs

/-- Take at most `n` words from a `List UInt64` (tail-recursive, O(1) stack, zero `NatLib`). -/
def takeU32Chunk (n : UInt64) (vals : List UInt64) : List UInt64 :=
  takeU32ChunkGo n [] vals

/-- Drop at most `n` words from a `List UInt64` (tail-recursive, O(1) stack, zero `NatLib`). -/
def dropU32Chunk (n : UInt64) : List UInt64 → List UInt64
  | [] => []
  | x :: xs =>
    if u64Eq n 0 then x :: xs
    else dropU32Chunk (n - 1) xs

/-- First-order streaming accumulator for multi-chunk GPU `readBuf` transfers (`> 4093` bytes).
Collects decoded 32-bit little-endian words into a `List UInt64` across 4,092-byte slabs
without ever allocating a `ByteArray` larger than one `IxCC` slab (zero `NatLib`). -/
structure GpuReadAccum where
  offset    : UInt64
  remaining : UInt64
  accRev    : List UInt64

namespace GpuReadAccum

/-- Initialize a multi-chunk `readBuf` stream covering `lenBytes` starting at `startOffset`. -/
def init (startOffset lenBytes : UInt64) : GpuReadAccum :=
  { offset := startOffset, remaining := lenBytes, accRev := [] }

/-- Returns `true` when all requested bytes have been read. -/
def isDone (r : GpuReadAccum) : Bool :=
  u64Eq r.remaining 0

/-- Next chunk byte length (`min chunkCap remaining`, default `maxChunkU32Bytes = 4092`). -/
def nextLen (r : GpuReadAccum) (chunkCap : UInt64 := maxChunkU32Bytes) : UInt64 :=
  if u64Lt chunkCap r.remaining then chunkCap else r.remaining

/-- Build the next `GpuReq.readBuf` chunk request for `bufId`. -/
def nextReq (r : GpuReadAccum) (bufId : UInt64)
    (chunkCap : UInt64 := maxChunkU32Bytes) : GpuReq :=
  GpuReq.readBuf bufId r.offset (r.nextLen chunkCap)

/-- Advance the accumulator with a received `GpuResp.okBytes` slab. -/
def pushChunk (r : GpuReadAccum) (bs : ByteArray) : GpuReadAccum :=
  let got := byteArrayLenU64 bs
  let rem' :=
    if u64Eq got 0 then 0
    else if u64Lt got r.remaining then r.remaining - got
    else 0
  { offset    := r.offset + got
    remaining := rem'
    accRev    := decodeU32LeAppend r.accRev bs }

/-- Materialize all decoded `UInt32` words in forward order. -/
def finish (r : GpuReadAccum) : List UInt64 :=
  finishU32Chunks r.accRev

end GpuReadAccum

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

/-! ### Little-Endian Codec & Multi-Chunk Roundtrip Proofs -/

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

private theorem decodeU32ChunksRev_append (accRev : List UInt64) (cs₁ cs₂ : List ByteArray) :
    decodeU32ChunksRev accRev (cs₁ ++ cs₂) =
      decodeU32ChunksRev (decodeU32ChunksRev accRev cs₁) cs₂ := by
  induction cs₁ generalizing accRev with
  | nil => rfl
  | cons c cs ih => exact ih (decodeU32LeAppend accRev c)

private theorem decodeU32ChunksRev_splitU32ChunksGo (cap count : UInt64)
    (initAcc : List UInt64) (curVals : List UInt64) (acc : List ByteArray)
    (vals : List UInt64)
    (hcur : ∀ v ∈ curVals, v.toNat < 2 ^ 32)
    (hvals : ∀ v ∈ vals, v.toNat < 2 ^ 32) :
    decodeU32ChunksRev initAcc
      (splitU32ChunksGo cap count (curVals.flatMap encodeU32LeBytes).reverse acc vals) =
      vals.reverse ++ curVals.reverse ++ decodeU32ChunksRev initAcc acc.reverse := by
  induction vals generalizing count curVals acc with
  | nil =>
    unfold splitU32ChunksGo
    cases hcurEq : curVals with
    | nil =>
      simp [reverseAcc_eq]
    | cons x xs =>
      have hne : (curVals.flatMap encodeU32LeBytes).reverse ≠ [] := by
        rw [hcurEq]
        simp [encodeU32LeBytes]
      cases hrev : (curVals.flatMap encodeU32LeBytes).reverse with
      | nil => exact False.elim (hne hrev)
      | cons b bs =>
        have hrev' : (List.flatMap encodeU32LeBytes (x :: xs)).reverse = b :: bs := by
          rw [← hcurEq]; exact hrev
        rw [hrev']
        dsimp only
        rw [reverseAcc_eq, List.reverse_cons, List.append_nil, decodeU32ChunksRev_append]
        simp only [decodeU32ChunksRev, decodeU32LeAppend, reverseAcc_eq,
          List.append_nil, ← hrev, List.reverse_reverse]
        rw [decodeU32LeStep_encode _ curVals hcur]
        simp [hcurEq]
  | cons v rest ih =>
    have hv : v.toNat < 2 ^ 32 := hvals v (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.toNat < 2 ^ 32 :=
      fun x hx => hvals x (List.mem_cons_of_mem v hx)
    have hcur' : ∀ x ∈ curVals ++ [v], x.toNat < 2 ^ 32 := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hcur x h1
      · simp only [List.mem_singleton] at h2
        subst h2; exact hv
    have hbytesEq :
        (((v >>> (24 : UInt64)) &&& (0xFF : UInt64)).toUInt8 ::
         ((v >>> (16 : UInt64)) &&& (0xFF : UInt64)).toUInt8 ::
         ((v >>> (8 : UInt64)) &&& (0xFF : UInt64)).toUInt8 ::
         (v &&& (0xFF : UInt64)).toUInt8 ::
         (curVals.flatMap encodeU32LeBytes).reverse) =
        ((curVals ++ [v]).flatMap encodeU32LeBytes).reverse := by
      simp [encodeU32LeBytes, List.flatMap_append]
    unfold splitU32ChunksGo
    dsimp only
    rw [hbytesEq]
    by_cases heq : u64Eq (count + 1) cap = true
    · simp only [heq, ↓reduceIte]
      have hih := ih 0 [] (ByteArray.mk (reverseAcc [] ((curVals ++ [v]).flatMap encodeU32LeBytes).reverse).toArray :: acc)
        (by intro _ hx; cases hx) hrest
      simp only [List.flatMap_nil, List.reverse_nil] at hih
      rw [hih, List.reverse_cons, decodeU32ChunksRev_append]
      simp only [decodeU32ChunksRev, decodeU32LeAppend, reverseAcc_eq,
        List.append_nil, List.reverse_reverse]
      rw [decodeU32LeStep_encode _ (curVals ++ [v]) hcur']
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hih := ih (count + 1) (curVals ++ [v]) acc hcur' hrest
      rw [hih]
      simp [List.reverse_append, List.reverse_cons, List.append_assoc]

/-- **Multi-chunk `UInt32` roundtrip theorem:** splitting any `UInt32`-range word list with
`splitU32Chunks` at any chunk cap and decoding with `decodeU32Chunks` recovers the exact list. -/
theorem decodeU32Chunks_splitU32Chunks (vals : List UInt64) (maxWords : UInt64)
    (hvals : ∀ v ∈ vals, v.toNat < 2 ^ 32) :
    decodeU32Chunks (splitU32Chunks vals maxWords) = vals := by
  unfold decodeU32Chunks splitU32Chunks
  dsimp only
  have h := decodeU32ChunksRev_splitU32ChunksGo
    (if u64Eq maxWords 0 then maxChunkU32Words else maxWords) 0 [] [] [] vals
    (by intro _ hx; cases hx) hvals
  simp only [List.flatMap_nil, List.reverse_nil, List.append_nil, decodeU32ChunksRev] at h
  rw [h, reverseAcc_eq]
  simp

/-! ## 4. Zero-`NatLib` `"IXGP"` v1/v2 Bytecode Builders & Bit-Parity Proofs -/

/-- Canonical 16-byte `"IXGP"` v1 kernel header as a pure `List UInt8` literal (zero `NatLib`). -/
def ixgpHeader (numRegs numBindings numPush wgXLo wgXHi numInstrsLo numInstrsHi
    rwMask0 rwMask1 rwMask2 rwMask3 : UInt8) : List UInt8 :=
  [ 0x49, 0x58, 0x47, 0x50
  , 0x01
  , numRegs, numBindings, numPush
  , wgXLo, wgXHi
  , numInstrsLo, numInstrsHi
  , rwMask0, rwMask1, rwMask2, rwMask3 ]

/-- Canonical 20-byte `"IXGP"` v2 kernel header as a pure `List UInt8` literal
(version `2`, `ldsWords` LE at bytes 16..17, reserved `0, 0` at bytes 18..19; zero `NatLib`). -/
def ixgpHeaderV2 (numRegs numBindings numPush wgXLo wgXHi numInstrsLo numInstrsHi
    rwMask0 rwMask1 rwMask2 rwMask3 ldsLo ldsHi : UInt8) : List UInt8 :=
  [ 0x49, 0x58, 0x47, 0x50
  , 0x02
  , numRegs, numBindings, numPush
  , wgXLo, wgXHi
  , numInstrsLo, numInstrsHi
  , rwMask0, rwMask1, rwMask2, rwMask3
  , ldsLo, ldsHi
  , 0x00, 0x00 ]

/-- Canonical 8-byte `"IXGP"` v1/v2 instruction as a pure `List UInt8` literal (zero `NatLib`). -/
def ixgpInstr (op dst a b imm0 imm1 imm2 imm3 : UInt8) : List UInt8 :=
  [op, dst, a, b, imm0, imm1, imm2, imm3]

/-- Materialize a `List UInt8` into an `"IXGP"` v1/v2 `ByteArray` (zero `NatLib`). -/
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

/-- Prebuilt zero-`NatLib` `"IXGP"` v1 bytecode (184 bytes) for
`IxOS.GpuIR.babyBearMontMulKernel`: `out[i] = bbMontMul(a[i], b[i])`
(bindings: 0=RO `a`, 1=RO `b`, 2=RW `out`; push0=`N`; `wgSizeX = 64`). -/
def babyBearMontMulBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 19 3 1 0x40 0x00 0x15 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x06  1  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x30  0  0  1 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20  2  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20  3  1  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x12  4  2  3 0x00 0x00 0x00 0x00
    , ixgpInstr 0x13  5  2  3 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  6  0  0 0xFF 0xFF 0xFF 0x77
    , ixgpInstr 0x12  7  4  6 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  8  0  0 0x01 0x00 0x00 0x78
    , ixgpInstr 0x13  9  7  8 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01 10  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01 11  0  0 0x01 0x00 0x00 0x00
    , ixgpInstr 0x1A 12  4 10 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 13 10 11 0x0C 0x00 0x00 0x00
    , ixgpInstr 0x10 14  5  9 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 15 14 13 0x00 0x00 0x00 0x00
    , ixgpInstr 0x11 16 15  8 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19 17 15  8 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 18 15 16 0x11 0x00 0x00 0x00
    , ixgpInstr 0x21  2  0 18 0x00 0x00 0x00 0x00 ])

/-- Prebuilt zero-`NatLib` `"IXGP"` v1 bytecode (320 bytes) for
`IxOS.GpuIR.babyBearNttButterflyKernel`: radix-2 Cooley-Tukey DIT BabyBear NTT butterfly
(bindings: 0=RO `in[]`, 1=RO `twiddles[]`, 2=RW `out[]`; push0=`logHalf`, push1=`halfMask`;
`wgSizeX = 64`). -/
def babyBearNttButterflyBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 28 3 2 0x40 0x00 0x26 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x06  1  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x06  2  1  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  3  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  4  0  0 0x01 0x00 0x00 0x00
    , ixgpInstr 0x01  5  0  0 0x01 0x00 0x00 0x78
    , ixgpInstr 0x01  6  0  0 0xFF 0xFF 0xFF 0x77
    , ixgpInstr 0x14  7  0  2 0x00 0x00 0x00 0x00
    , ixgpInstr 0x18  8  0  1 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10  9  2  4 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 10  1  4 0x00 0x00 0x00 0x00
    , ixgpInstr 0x17 11  8 10 0x00 0x00 0x00 0x00
    , ixgpInstr 0x15 12 11  7 0x00 0x00 0x00 0x00
    , ixgpInstr 0x15 13 12  9 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20 14  0 12 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20 15  0 13 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20 16  1  7 0x00 0x00 0x00 0x00
    , ixgpInstr 0x12 17 15 16 0x00 0x00 0x00 0x00
    , ixgpInstr 0x13 18 15 16 0x00 0x00 0x00 0x00
    , ixgpInstr 0x12 19 17  6 0x00 0x00 0x00 0x00
    , ixgpInstr 0x13 20 19  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1A 21 17  3 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 22  3  4 0x15 0x00 0x00 0x00
    , ixgpInstr 0x10 23 18 20 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 24 23 22 0x00 0x00 0x00 0x00
    , ixgpInstr 0x11 25 24  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19 26 24  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 27 24 25 0x1A 0x00 0x00 0x00
    , ixgpInstr 0x10 17 14 27 0x00 0x00 0x00 0x00
    , ixgpInstr 0x11 18 17  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19 19 17  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 20 17 18 0x13 0x00 0x00 0x00
    , ixgpInstr 0x21  2 12 20 0x00 0x00 0x00 0x00
    , ixgpInstr 0x11 21 14 27 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 22 21  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19 23 14 27 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B 24 22 21 0x17 0x00 0x00 0x00
    , ixgpInstr 0x21  2 13 24 0x00 0x00 0x00 0x00 ])

/-- Prebuilt zero-`NatLib` `"IXGP"` v2 bytecode (236 bytes) for `IxOS.GpuIR.reduceSumKernel`:
parallel workgroup tree-reduction sum over 64-word LDS (`wgSizeX = 64`, `ldsWords = 64`;
bindings: 0=RO `in[]`, 1=RW `partialSums[]`; push0=`N`). -/
def reduceSumBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeaderV2 17 2 1 0x40 0x00 0x1B 0x00 0x02 0x00 0x00 0x00 0x40 0x00
    , ixgpInstr 0x02  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x03  1  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x04  2  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x06  3  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  4  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  5  0  0 0x01 0x00 0x00 0x00
    , ixgpInstr 0x01  6  0  0 0x20 0x00 0x00 0x00
    , ixgpInstr 0x20  7  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19  8  0  3 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B  9  7  4 0x08 0x00 0x00 0x00
    , ixgpInstr 0x23  0  1  9 0x00 0x00 0x00 0x00
    , ixgpInstr 0x31  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x32 10  0  0 0x06 0x00 0x00 0x00
    , ixgpInstr 0x18 11  6 10 0x00 0x00 0x00 0x00
    , ixgpInstr 0x19 12  1 11 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 13  1 11 0x00 0x00 0x00 0x00
    , ixgpInstr 0x22 14 13  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x22 15  1  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 16 15 14 0x00 0x00 0x00 0x00
    , ixgpInstr 0x1B  9 16 15 0x0C 0x00 0x00 0x00
    , ixgpInstr 0x31  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x23  0  1  9 0x00 0x00 0x00 0x00
    , ixgpInstr 0x31  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x33  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x30  0  1  5 0x00 0x00 0x00 0x00
    , ixgpInstr 0x22  9  4  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x21  1  2  9 0x00 0x00 0x00 0x00 ])

/-- Prebuilt zero-`NatLib` `"IXGP"` v1-header + loop bytecode (152 bytes) for
`IxOS.GpuIR.matMulKernel`: 4×4 `UInt32` matrix multiply `C = A * B` using `forBegin`/`forEnd`
(`wgSizeX = 16`, `ldsWords = 0`; bindings: 0=RO `A`, 1=RO `B`, 2=RW `C`). -/
def matMulBytecode : ByteArray :=
  mkBytecode (concatByteLists
    [ ixgpHeader 13 3 0 0x10 0x00 0x11 0x00 0x04 0x00 0x00 0x00
    , ixgpInstr 0x02  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  1  0  0 0x02 0x00 0x00 0x00
    , ixgpInstr 0x01  2  0  0 0x03 0x00 0x00 0x00
    , ixgpInstr 0x18  3  0  1 0x00 0x00 0x00 0x00
    , ixgpInstr 0x14  4  0  2 0x00 0x00 0x00 0x00
    , ixgpInstr 0x17  5  3  1 0x00 0x00 0x00 0x00
    , ixgpInstr 0x01  6  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x32  7  0  0 0x04 0x00 0x00 0x00
    , ixgpInstr 0x10  8  5  7 0x00 0x00 0x00 0x00
    , ixgpInstr 0x17  9  7  1 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10 10  9  4 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20 11  0  8 0x00 0x00 0x00 0x00
    , ixgpInstr 0x20 12  1 10 0x00 0x00 0x00 0x00
    , ixgpInstr 0x12 11 11 12 0x00 0x00 0x00 0x00
    , ixgpInstr 0x10  6  6 11 0x00 0x00 0x00 0x00
    , ixgpInstr 0x33  0  0  0 0x00 0x00 0x00 0x00
    , ixgpInstr 0x21  2  0  6 0x00 0x00 0x00 0x00 ])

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

set_option maxRecDepth 4096 in
theorem babyBearMontMulBytecode_eq :
    babyBearMontMulBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.babyBearMontMulKernel := by
  rfl

set_option maxRecDepth 4096 in
theorem babyBearNttButterflyBytecode_eq :
    babyBearNttButterflyBytecode =
      IxOS.GpuIR.encodeKernel IxOS.GpuIR.babyBearNttButterflyKernel := by
  rfl

set_option maxRecDepth 4096 in
theorem reduceSumBytecode_eq :
    reduceSumBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.reduceSumKernel := rfl

set_option maxRecDepth 4096 in
theorem matMulBytecode_eq :
    matMulBytecode = IxOS.GpuIR.encodeKernel IxOS.GpuIR.matMulKernel := rfl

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

/-- High-level action returned by a user GPU actor step function.
`writeBufAll` streams a list of `<= 4093`-byte slabs sequentially via `writeBuf` and delivers
`GpuClientEvent.reply (GpuResp.okUnit totalWritten) info` (or the first error reply), keeping
`GpuClientEvent` 100% backwards-compatible. -/
inductive GpuAction (U : Type) where
  | rpc         (cap : GpuCap) (req : GpuReq) (next : U)
  | log         (tag v0 v1 : UInt64) (next : U)
  | yield       (next : U)
  | exit        (code : UInt64)
  | writeBufAll (cap : GpuCap) (bufId offset : UInt64) (chunks : List ByteArray) (next : U)

/-- Driver state wrapping user state `U`. Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`),
matching `ixos_actor_entry`'s startup state word! -/
inductive GpuDriverState (U : Type) where
  | init
  | ready        (user : U)
  | waitSendRoot (respChan : UInt64) (user : U)
  | waitSendChan (respCid : UInt64) (user : U)
  | waitResp     (user : U)
  | writeBufSend (cap : GpuCap) (bufId offset written : UInt64)
                 (rest : List ByteArray) (user : U)
  | writeBufResp (cap : GpuCap) (bufId offset written : UInt64)
                 (rest : List ByteArray) (user : U)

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
  | GpuAction.writeBufAll cap bufId offset chunks next =>
    let (first, rest) := match chunks with
      | [] => (ByteArray.empty, [])
      | c :: cs => (c, cs)
    let st' := GpuDriverState.writeBufSend cap bufId offset 0 rest next
    if cap.isRoot then
      GpuActorStep.sendFrozen 0 (GpuCap.writeBufReq bufId offset first) st'
    else
      GpuActorStep.sendChan cap.reqChan gpuReqHash (GpuCap.writeBufReq bufId offset first) st'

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
  | GpuDriverState.writeBufSend cap bufId off written rest user =>
    match ev with
    | GpuActorEvent.init => DriverRes.step (GpuActorStep.exit 93)
    | GpuActorEvent.okWord _ =>
      let st' := GpuDriverState.writeBufResp cap bufId off written rest user
      if cap.isRoot then
        DriverRes.step (GpuActorStep.recv 1 st')
      else
        DriverRes.step (GpuActorStep.recvChan cap.respChan gpuRespHash 4 st')
    | GpuActorEvent.okObj _ _ => DriverRes.step (GpuActorStep.exit 93)
    | GpuActorEvent.err code =>
      DriverRes.deliver user (GpuClientEvent.err code)
    | GpuActorEvent.okReply _ _ => DriverRes.step (GpuActorStep.exit 93)
  | GpuDriverState.writeBufResp cap bufId off written rest user =>
    match ev with
    | GpuActorEvent.init => DriverRes.step (GpuActorStep.exit 94)
    | GpuActorEvent.okWord _ => DriverRes.step (GpuActorStep.exit 94)
    | GpuActorEvent.okObj _ _ => DriverRes.step (GpuActorStep.exit 94)
    | GpuActorEvent.err code =>
      DriverRes.deliver user (GpuClientEvent.err code)
    | GpuActorEvent.okReply resp info =>
      match resp with
      | GpuResp.okUnit n =>
        let written' := written + n
        let off'     := off + n
        match rest with
        | [] =>
          DriverRes.deliver user (GpuClientEvent.reply (GpuResp.okUnit written') info)
        | nextChunk :: more =>
          let st' := GpuDriverState.writeBufSend cap bufId off' written' more user
          if cap.isRoot then
            DriverRes.step
              (GpuActorStep.sendFrozen 0 (GpuCap.writeBufReq bufId off' nextChunk) st')
          else
            DriverRes.step
              (GpuActorStep.sendChan cap.reqChan gpuReqHash
                (GpuCap.writeBufReq bufId off' nextChunk) st')
      | _ =>
        DriverRes.deliver user (GpuClientEvent.reply resp info)

/-- Reusable driver turning a clean high-level `(U → GpuClientEvent → GpuAction U)` program into
a native `EntryKind.actor` entrypoint runnable directly by `ixosd`. Handles single-RPC send/recv
and multi-chunk `writeBufAll` plumbing transparently for both primary root channels `(0, 1)` and
dynamically minted sub-context handles via `sendChan` / `recvChan`, with a single `handler` call
site to prevent `IxCC` code duplication. -/
def runGpuActor {U : Type} (initUser : U) (handler : U → GpuClientEvent → GpuAction U)
    (st : GpuDriverState U) (ev : GpuActorEvent) : GpuActorStep (GpuDriverState U) :=
  match stepDriver initUser st ev with
  | DriverRes.step s => s
  | DriverRes.deliver user cev => dispatchAction (handler user cev)

end IxOS.Gpu
