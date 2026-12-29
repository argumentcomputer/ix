import IxOS.Fs

/-!
# `IxOS.Abi` — Shared Cross-SIP Wire Types & Immediate 256-Bit Hash Helpers

Shared, pure-`Init` wire definitions imported by `IxOS.Stream`, `IxOS.Shell`, pure-Ix apps,
and mirrored by `IxOS/tender/tender.c` & `IxOS/tender/ixos_fs_abi.h`:

- `Hash256`: 256-bit content hash split into 8 × 32-bit `UInt64` lanes (`< 2^32 < 2^63`),
  so every lane lowers to an unboxed immediate tagged word `(h << 1) | 1` in `IxCC` with
  zero big-Nat allocations and zero `NatLib` requirements.
- `StreamConfig`: runtime parameter passed zero-copy as a `PF_R` `SpawnArg.frozen` to
  parameterized stream actors (`ix-cat`, `ix-save-to`, `ix-grep`).
- `DynSpawnArg`: typed spawn argument passed by the pure-Ix Shell to `spawnTyped` (`tag 17`).
- `CatalogEntry`, `CatalogReq`, `CatalogResp`: native `IxCC` wire protocol between the
  100% pure-Ix Shell SIP and 100% pure-Ix Catalog/Store SIP (zero nullary constructors).
- `capBit*` / `capMask*`, `StewardReq`, `StewardResp`: zero-ambient-authority capability
  masks and native `IxCC` wire protocol for the 100% pure-Ix Steward SIP (zero nullary
  constructors).
-/

namespace IxOS.Abi

open IxOS.Fs

/-! ## 1. Immediate-Safe 256-Bit Content Hash (`Hash256`) -/

/-- 256-bit hash represented as 8 × 32-bit `UInt64` lanes (big-endian word order:
`w0 = (h0 << 32) | h1`, ..., `w3 = (h6 << 32) | h7`). Every lane is `< 2^32 < 2^63`,
guaranteeing immediate tagged representation in `IxCC` without big-Nat boxing. -/
structure Hash256 where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64

namespace Hash256

/-- Convert a `Hash256` to a Monitor `Digest`. -/
def toDigest (h : Hash256) : Digest :=
  { w0 := (h.h0 <<< 32) ||| (h.h1 &&& 0xFFFFFFFF)
    w1 := (h.h2 <<< 32) ||| (h.h3 &&& 0xFFFFFFFF)
    w2 := (h.h4 <<< 32) ||| (h.h5 &&& 0xFFFFFFFF)
    w3 := (h.h6 <<< 32) ||| (h.h7 &&& 0xFFFFFFFF) }

/-- Convert a Monitor `Digest` to an immediate-safe `Hash256`. -/
def ofDigest (d : Digest) : Hash256 :=
  { h0 := d.w0 >>> 32, h1 := d.w0 &&& 0xFFFFFFFF
    h2 := d.w1 >>> 32, h3 := d.w1 &&& 0xFFFFFFFF
    h4 := d.w2 >>> 32, h5 := d.w2 &&& 0xFFFFFFFF
    h6 := d.w3 >>> 32, h7 := d.w3 &&& 0xFFFFFFFF }

/-- Branchless equality on `Hash256` (zero `NatLib`). -/
def eq (a b : Hash256) : Bool :=
  u64Eq a.h0 b.h0 && u64Eq a.h1 b.h1 && u64Eq a.h2 b.h2 && u64Eq a.h3 b.h3 &&
  u64Eq a.h4 b.h4 && u64Eq a.h5 b.h5 && u64Eq a.h6 b.h6 && u64Eq a.h7 b.h7

/-- Construct a `Hash256` from eight 32-bit hex/decimal `UInt64` lanes. -/
def mk8 (h0 h1 h2 h3 h4 h5 h6 h7 : UInt64) : Hash256 :=
  { h0, h1, h2, h3, h4, h5, h6, h7 }

end Hash256

/-! ## 2. Parameterized Stream Configuration (`StreamConfig`) -/

/-- Runtime configuration passed zero-copy (`PF_R` `SpawnArg.frozen`) to parameterized
stream pipeline actors (`ix-cat`, `ix-grep`, `ix-save-to`). Zero nullary constructors so
every config is a uniform `IxCC` heap cell at slab offset `640`. -/
inductive StreamConfig where
  | file    (path : String)
  | pattern (needle : String)
  | pair    (arg0 arg1 : String)

/-! ## 3. Dynamic Typed Spawn Arguments (`DynSpawnArg`) -/

/-- Typed spawn argument passed by a pure-Ix Shell actor to `spawnTyped` (`tag 17`).
Tags `0..3` match `IxOS/tender/tender.c` `ixos_actor_entry`:
- `0`: `word`     (inline unboxed scalar word)
- `1`: `frozen`   (evacuates & freezes `StreamConfig` into a `PF_R` arena for the child)
- `2`: `chanSend` (transfers send capability of `cid`)
- `3`: `chanRecv` (transfers receive capability of `cid`) -/
inductive DynSpawnArg where
  | word     (val : UInt64) (typeHash : Hash256)
  | frozen   (cfg : StreamConfig) (typeHash : Hash256)
  | chanSend (cid : UInt64) (typeHash : Hash256)
  | chanRecv (cid : UInt64) (typeHash : Hash256)

/-! ## 4. Pure-Ix Catalog / Store Wire Protocol (`CatalogReq` / `CatalogResp`) -/

/-- Capability profile tags for Catalog entries (unboxed immediate `UInt64`s). -/
def capCompute       : UInt64 := 0
def capFsActor       : UInt64 := 1
def capFsPure        : UInt64 := 2
def capStreamSrc     : UInt64 := 3
def capStreamXform   : UInt64 := 4
def capStreamWc      : UInt64 := 5
def capStreamFsSink  : UInt64 := 6
def capStreamSrcDyn  : UInt64 := 7
def capStreamXformDyn : UInt64 := 8
def capStreamSinkDyn  : UInt64 := 9
def capStreamTee      : UInt64 := 10
def capStreamXformPair : UInt64 := 11
def capStreamSrcPair   : UInt64 := 12
def capStreamSrcLit    : UInt64 := 13
def capFsActorDyn      : UInt64 := 14
def capFsActorPair     : UInt64 := 15
def capStreamNetSrc    : UInt64 := 16
def capStreamNetSink   : UInt64 := 17

/-- Sentinel `codeId` indicating an entry is not yet loaded in the Monitor Function Registry. -/
def codeNotLoaded : UInt64 := 0xFFFFFFFF

/-- One entry in the pure-Ix Catalog SIP's registry. -/
structure CatalogEntry where
  name      : String
  tags      : String
  summary   : String
  storeFile : String
  target    : Hash256
  capKind   : UInt64
  codeId    : UInt64

/-- Typed request sent from the Pure-Ix Shell SIP -> Pure-Ix Catalog SIP.
Zero nullary constructors (`tags 0..5`). -/
inductive CatalogReq where
  | list        (dummy : UInt64)
  | search      (keyword : String)
  | resolve     (name : String)
  | addAlias    (newName existingName : String)
  | fetchStream (storeFile : String)
  | quit        (code : UInt64)

/-- Typed response sent from the Pure-Ix Catalog SIP -> Pure-Ix Shell SIP.
Zero nullary constructors (`tags 0..1`). -/
inductive CatalogResp where
  | entries    (status : UInt64) (note : String) (items : List CatalogEntry)
  | storeChunk (seq isLast status : UInt64) (data : ByteArray)

/-! ## 4b. Zero-Ambient-Authority Capability Masks & Steward Wire Protocol -/

/-- Capability bitmask constants matching `SipCap.ofMask` / `REQ_DROP_CAPS` / `spawnTypedCaps`. -/
def capBitLookup      : UInt64 := 1
def capBitLoad        : UInt64 := 2
def capBitSpawn       : UInt64 := 4
def capBitKill        : UInt64 := 8
def capBitMonitorView : UInt64 := 16
def capMaskNone       : UInt64 := 0
def capMaskRoot       : UInt64 := 31

/-- Typed request sent by an unprivileged client/Shell SIP to the pure-Ix Steward SIP.
Zero nullary constructors (`tags 0..4`). -/
inductive StewardReq where
  /-- Request live read-only Monitor telemetry (`MonitorViewCap` held by Steward, NOT client!). -/
  | memstat   (dummy : UInt64)
  /-- Ask Steward to run a vetted app (`target`) on the caller's behalf with `capMask`
      (Steward enforces policy: refuses amplification & runs leaf workers confined with `capMask=0`). -/
  | runScoped (target : Hash256) (requestedMask : UInt64) (argWord : UInt64)
  /-- Ask Steward to permanently drop `mask` from Steward's own active capability set! -/
  | shedCaps  (mask : UInt64)
  /-- Ask Steward to verify whether a target entrypoint is loaded (`LookupCap`). -/
  | checkApp  (target : Hash256)
  /-- Cleanly shut down the Steward service. -/
  | quit      (code : UInt64)

/-- Typed response from the pure-Ix Steward SIP (`tags 0..2`). -/
inductive StewardResp where
  | stats   (status freeSlabs liveSips modules : UInt64)
  | outcome (status value : UInt64) (note : String)
  | bye     (code : UInt64)

/-! ## 4c. §2.7 BLAKE3 Content-Addressed `StoreCap` & Typed-Object Wire Protocol -/

/-- Positive error numbers specific to content-addressed `StoreCap` verification. -/
def errCorrupt      : UInt64 := 74 -- EBADMSG: BLAKE3 digest mismatch (disk bit-flip / tampering)
def errTypeMismatch : UInt64 := 71 -- EPROTO:  envelope `typeAddr` ≠ caller's `expectedType`

/-- Typed request sent by an unprivileged client SIP to the pure-Ix `StoreCap` / Typed-Object
Persistence SIP (`tags 0..4`; zero nullary constructors so every message is a uniform `IxCC`
heap cell at slab offset `640`). -/
inductive StoreReq where
  /-- Wrap `(typeAddr, payload)` in a pointer-free canonical `IXOB` envelope, hash via pure-Ix
      BLAKE3-256, persist atomically (CoW) via `DirCap`, and warm-cache a `PF_R` `FrozenArena`. -/
  | putBlob    (typeAddr : Hash256) (payload : ByteArray)
  /-- Fetch a content-addressed typed blob by `(blobHash, expectedType)`. Serves warm `PF_R`
      cache hits zero-copy; on cold read from `DirCap`, verifies BLAKE3 digest (`errCorrupt`)
      and schema `typeAddr` (`errTypeMismatch`) before materializing & freezing into `PF_R`. -/
  | getBlob    (blobHash expectedType : Hash256)
  /-- Query whether `blobHash` is currently warm-cached in RAM (`cached = 1`) or cold (`0`). -/
  | statBlob   (blobHash : Hash256)
  /-- Drop all warm `PF_R` cached arenas (reclaiming slabs; forces cold disk read + re-hash). -/
  | evictCache (dummy : UInt64)
  /-- Cleanly shut down the ObjectStore SIP. -/
  | quit       (code : UInt64)

/-- Typed response from the pure-Ix `StoreCap` / Typed-Object Persistence SIP (`tags 0..4`;
zero nullary constructors so every response is a uniform `PF_R` `IxCC` cell at offset `640`). -/
inductive StoreResp where
  | okPut  (blobHash : Hash256) (size : UInt64)
  | okBlob (blobHash typeAddr : Hash256) (payload : ByteArray)
  | okStat (cached size : UInt64)
  | okUnit (code : UInt64)
  | err    (errno : UInt64)

/-! ## 5. Pinned Protocol & Well-Known Address Hashes (`Hash256`) -/

def fsReqHash : Hash256 :=
  Hash256.mk8 0x1cfa2f78 0x1a7bf192 0x05370d83 0x03a0c079 0x4306d629 0x4b9cc4ee 0x8e58e2b4 0x87d65935

def fsRespHash : Hash256 :=
  Hash256.mk8 0x46155eca 0x05af60ed 0x123f23dd 0xddcd2762 0xabcf0dec 0xfb826702 0xb028a62d 0xbfc42cf4

def streamMsgHash : Hash256 :=
  Hash256.mk8 0xc65c0471 0x46d953c8 0x43359237 0xa630fad3 0xe3d8f21b 0x65641f64 0xefb4ee26 0xfd04b024

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StreamConfig`:
`6deaf21b6a778d7dfc76b0002d2241b9431dba8fad511b727e90712a1be81285`. -/
def streamConfigHash : Hash256 :=
  Hash256.mk8 0x6deaf21b 0x6a778d7d 0xfc76b000 0x2d2241b9 0x431dba8f 0xad511b72 0x7e90712a 0x1be81285

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.CatalogReq`:
`17dea7a719efe59f0c0d43de131b88eb2d2432b4918639984ecfd88aa3245a0b`. -/
def catalogReqHash : Hash256 :=
  Hash256.mk8 0x17dea7a7 0x19efe59f 0x0c0d43de 0x131b88eb 0x2d2432b4 0x91863998 0x4ecfd88a 0xa3245a0b

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.CatalogResp`:
`a3bd6ee09ce5ae1b045bbe03e3c1a0babcdc7fbb1d3da231a128a563d19510f6`. -/
def catalogRespHash : Hash256 :=
  Hash256.mk8 0xa3bd6ee0 0x9ce5ae1b 0x045bbe03 0xe3c1a0ba 0xbcdc7fbb 0x1d3da231 0xa128a563 0xd19510f6

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StewardReq`:
`104719ff0e45ae8f97318de4570316d6871068c1489c98b14e0239471778008e`. -/
def stewardReqHash : Hash256 :=
  Hash256.mk8 0x104719ff 0x0e45ae8f 0x97318de4 0x570316d6 0x871068c1 0x489c98b1 0x4e023947 0x1778008e

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StewardResp`:
`142d9957dbcedc7078b2ef84ed962c3267f23ad97e6f03fff271f7c25ff1fb6d`. -/
def stewardRespHash : Hash256 :=
  Hash256.mk8 0x142d9957 0xdbcedc70 0x78b2ef84 0xed962c32 0x67f23ad9 0x7e6f03ff 0xf271f7c2 0x5ff1fb6d

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Net.NetReq`
(matches `IXOS_NET_REQ_TYPE` in `IxOS/tender/ixos_net_abi.h` and `IxOS.Net.netReqTypeHash`). -/
def netReqHash : Hash256 :=
  Hash256.mk8 0xdc9234b9 0xa1ab177a 0x8c5a941a 0x6f14646a 0xc76fcb88 0xdd9931b3 0x4fe2ad72 0xa202285f

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Net.NetResp`
(matches `IXOS_NET_RESP_TYPE` in `IxOS/tender/ixos_net_abi.h` and `IxOS.Net.netRespTypeHash`). -/
def netRespHash : Hash256 :=
  Hash256.mk8 0x224b5dd6 0xa983ff28 0xd37a814f 0x41d728f7 0xe93d0bf4 0x82a581d9 0xc5c4b630 0x175c6b60

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.NetResolver.DnsResolveReq`
(matches `IXOS_DNS_RESOLVE_REQ_TYPE` in `IxOS/tender/ixos_net_abi.h` and
`IxOS.NetResolver.dnsResolveReqTypeHash`). -/
def dnsResolveReqHash : Hash256 :=
  Hash256.mk8 0x38ba00a1 0x91973e73 0x890f4ba4 0x62669089 0xdb9b1b05 0x48763d18 0x152d2a13 0x8f9719b5

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.NetResolver.DnsResolveResp`
(matches `IXOS_DNS_RESOLVE_RESP_TYPE` in `IxOS/tender/ixos_net_abi.h` and
`IxOS.NetResolver.dnsResolveRespTypeHash`). -/
def dnsResolveRespHash : Hash256 :=
  Hash256.mk8 0x4aff945a 0x2e910fd9 0xe34f2af3 0x390a4499 0x8c3dbb2e 0xb0bcfb00 0xd57846e4 0x0ef61e94

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.NetCrypto.TlsProxyReq`
(matches `IXOS_TLS_PROXY_REQ_TYPE` in `IxOS/tender/ixos_net_abi.h` and
`IxOS.NetCrypto.tlsProxyReqTypeHash`). -/
def tlsProxyReqHash : Hash256 :=
  Hash256.mk8 0xef3cd0cc 0x5f727f4d 0x9d2c8d6d 0x8d34211e 0x8bd3a0eb 0xa58cdcf1 0x65ea94e0 0x2d042943

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.NetCrypto.TlsProxyResp`
(matches `IXOS_TLS_PROXY_RESP_TYPE` in `IxOS/tender/ixos_net_abi.h` and
`IxOS.NetCrypto.tlsProxyRespTypeHash`). -/
def tlsProxyRespHash : Hash256 :=
  Hash256.mk8 0x9b49f946 0xaeecea59 0x7f3a2383 0x5698d642 0xede6d846 0x1fc144b5 0xbfe4d689 0x3f2e1072

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Gpu.GpuReq`
(matches `IXOS_GPU_REQ_TYPE` in `IxOS/tender/ixos_gpu_abi.h` and `IxOS.Gpu.gpuReqTypeHash`). -/
def gpuReqHash : Hash256 :=
  Hash256.mk8 0xaa503c49 0x7d4d1927 0xa3d82be9 0x59c21348 0xf0fdd7a1 0x2c30f343 0x0ed41b8e 0x33ca25b0

/-- 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Gpu.GpuResp`
(matches `IXOS_GPU_RESP_TYPE` in `IxOS/tender/ixos_gpu_abi.h` and `IxOS.Gpu.gpuRespTypeHash`). -/
def gpuRespHash : Hash256 :=
  Hash256.mk8 0xda1ac333 0x89461b0e 0xb92e4019 0xf1a9eccd 0x80a98f35 0x7d4ec1ab 0xa193c918 0x4b0c4185

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.AgentProto.LlmReq`:
`863e562dc4e091a44c0b6076bf14840fd20d2f0b39add8b3bb09145584e373bc`. -/
def llmReqHash : Hash256 :=
  Hash256.mk8 0x863e562d 0xc4e091a4 0x4c0b6076 0xbf14840f 0xd20d2f0b 0x39add8b3 0xbb091455 0x84e373bc

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.AgentProto.LlmResp`:
`c592ecccd0b20d0b813293fc4566ba702074a145e699dc9812359e2a62133de2`. -/
def llmRespHash : Hash256 :=
  Hash256.mk8 0xc592eccc 0xd0b20d0b 0x813293fc 0x4566ba70 0x2074a145 0xe699dc98 0x12359e2a 0x62133de2

def natWordHash : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f503 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

/-! ### Well-Known Service & App Entrypoint Hashes (`Hash256`) -/

def ixShellAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440001

def ixCatalogAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440002

/-- Well-known entrypoint address for the 100% pure-Ix Capability-Confined AI Coding Agent SIP
(`IxOS.Agent`). -/
def ixAgentAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440020

def mockFsAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixAnalyzeAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a501 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixReadAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a501 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixWriteAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a501 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixBigFileAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a501 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000005

def ixSrcHelloAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixSrcBigAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixUpperAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixPassAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000004

def ixWcAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000005

def ixSaveAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000006

def ixCatAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000007

def ixGrepAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000008

def ixSaveToAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000009

def ixTeeAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a601 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000a

def ixPrintAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixNlAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixHeadAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixTailAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000004

def ixLinesAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000005

def ixGrepnAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000006

def ixGrepvAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000007

def ixLowerAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000008

def ixReplaceAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000009

def ixCutAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000a

def ixUniqAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000b

def ixCksumAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000c

def ixTreeAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a701 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000d

/-! ### `ix-coreutils` Wave 2 & Wave 3 Entrypoint Hashes (`0x0000a702 .. 0x0001..0x0012`) -/

def ixConcatAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixAppendAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixEchoAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixTouchAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000004

def ixCpAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000005

def ixMkdirpAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000006

def ixRmrAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000007

def ixHexdumpAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000008

def ixCountAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000009

def ixDuAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000a

def ixRgAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000b

def ixFindAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000c

def ixCmpAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000d

def ixDiffAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000e

def ixDellinesAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000f

def ixBytesAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000010

def ixTrAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000011

def ixSortAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a702 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000012

def ixFibAddr : Hash256 :=
  Hash256.mk8 0x55555555 0x55555555 0x55555555 0x55555555 0x55555555 0x55555555 0x55555555 0x55550001

def fibAddr : Hash256 :=
  Hash256.mk8 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33330001

def primesAddr : Hash256 :=
  Hash256.mk8 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33330002

def sleeperAddr : Hash256 :=
  Hash256.mk8 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33333333 0x33330004

def ixStewardAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440010

def ixStewardClientAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440011

def ixRogueCapAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440012

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StoreReq`:
`dc39e0be1c95e421346fad0773c5f65330a23184f2e3c8dc5d1868f697d0bc97`. -/
def storeReqHash : Hash256 :=
  Hash256.mk8 0xdc39e0be 0x1c95e421 0x346fad07 0x73c5f653 0x30a23184 0xf2e3c8dc 0x5d1868f6 0x97d0bc97

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.Abi.StoreResp`:
`17d4e4d54f073d68f446eec2685c1f753af9d887fe0c1cb9893c526ab884b66e`. -/
def storeRespHash : Hash256 :=
  Hash256.mk8 0x17d4e4d5 0x4f073d68 0xf446eec2 0x685c1f75 0x3af9d887 0xfe0c1cb9 0x893c526a 0xb884b66e

/-- Well-known entrypoint address for the 100% pure-Ix Host-Mount Linux FS Driver SIP. -/
def linuxFsAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

/-- Well-known entrypoint address for the 100% pure-Ix Writable In-Memory VFS SIP (zero IoCap). -/
def memFsAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000008

/-- Well-known entrypoint address for the 100% pure-Ix §2.7 BLAKE3 `StoreCap` & Typed-Object SIP. -/
def objectStoreAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000009

/-- Well-known entrypoint address for the pure-Ix `StoreCap` E2E test client actor. -/
def storeDemoClientAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000a

/-- Well-known entrypoint address for the pure-Ix `MemFs` E2E test client actor. -/
def memFsDemoClientAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000b

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.IxStoreCore.IxStoreReq`:
`ffd05bbf29d658008b62b2facb14fc02c5f777ea9017d70187ce06079ed21c4f`. -/
def ixStoreReqHash : Hash256 :=
  Hash256.mk8 0xffd05bbf 0x29d65800 0x8b62b2fa 0xcb14fc02 0xc5f777ea 0x9017d701 0x87ce0607 0x9ed21c4f

/-- Real α-invariant 256-bit prefix of Ix 0.6 B2M16 hash of `IxOS.IxStoreCore.IxStoreResp`:
`81f12e55d26539de4d9238f01b52916df40d95efa2a60ea2b95433e25daad0d6`. -/
def ixStoreRespHash : Hash256 :=
  Hash256.mk8 0x81f12e55 0xd26539de 0x4d9238f0 0x1b52916d 0xf40d95ef 0xa2a60ea2 0xb95433e2 0x5daad0d6

/-- Well-known entrypoint address for the 100% pure-Ix JJ-like `PreIxon` `IxStore` SIP. -/
def ixStoreAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000c

/-- Well-known entrypoint address for the pure-Ix `IxStore` E2E test client actor. -/
def ixStoreDemoClientAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f500 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x0000000d

/-! ### Networking Service & App Entrypoint Hashes (`0x0000a801` / `0x0000a802`) -/

def ixNetHttpClientAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixNetHttpServerAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixNetStreamSrcAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

def ixNetStreamSinkAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000004

def ixNetDnsClientAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000005

def ixNetCryptoAppAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a801 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000006

def ixDnsResolverAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a802 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000001

def ixCryptoProxyAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a802 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000002

def ixVirtNetAddr : Hash256 :=
  Hash256.mk8 0x00000000 0x0000a802 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

end IxOS.Abi
