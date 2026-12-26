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
def capStreamSinkDyn : UInt64 := 9
def capStreamTee     : UInt64 := 10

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
  Hash256.mk8 0x0f22d482 0x42134e75 0x6cd13da9 0x50e3dd12 0x1464c03b 0xff1d9573 0xbf884d99 0x0321a644

def fsRespHash : Hash256 :=
  Hash256.mk8 0xcf4df866 0xa540dd59 0x515d77fa 0x53174b50 0x5d133c0d 0xd60d5a05 0x2e2e609b 0x9e5bcd45

def streamMsgHash : Hash256 :=
  Hash256.mk8 0xeab94a63 0x694bc85d 0x240ece19 0xee722e06 0x05ab8620 0xa55a0536 0xeaa18a70 0xc5ae3c70

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.StreamConfig`:
`c07b29da2364d64b5ecd7cf91edff62f6d6e68ea5d6ba0b7301ba7d88f5b8879`. -/
def streamConfigHash : Hash256 :=
  Hash256.mk8 0xc07b29da 0x2364d64b 0x5ecd7cf9 0x1edff62f 0x6d6e68ea 0x5d6ba0b7 0x301ba7d8 0x8f5b8879

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.CatalogReq`:
`5657dd6fde7f875d5259f17ceedb842db3ad60a7f16f6351bc55038b6aa5c7bd`. -/
def catalogReqHash : Hash256 :=
  Hash256.mk8 0x5657dd6f 0xde7f875d 0x5259f17c 0xeedb842d 0xb3ad60a7 0xf16f6351 0xbc55038b 0x6aa5c7bd

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.CatalogResp`:
`480cc6ce109e29bad8badf628cea734700283816636ae686896b0fc64a9cc5c6`. -/
def catalogRespHash : Hash256 :=
  Hash256.mk8 0x480cc6ce 0x109e29ba 0xd8badf62 0x8cea7347 0x00283816 0x636ae686 0x896b0fc6 0x4a9cc5c6

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.StewardReq`:
`b121bf25754d342457d88f41a1c16b21eed597dd38cf072495e3dae48a6cc72c`. -/
def stewardReqHash : Hash256 :=
  Hash256.mk8 0xb121bf25 0x754d3424 0x57d88f41 0xa1c16b21 0xeed597dd 0x38cf0724 0x95e3dae4 0x8a6cc72c

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.StewardResp`:
`2577b3773421771016fb625538bbf867c6742270dadb11fc7a659e5ec5654af8`. -/
def stewardRespHash : Hash256 :=
  Hash256.mk8 0x2577b377 0x34217710 0x16fb6255 0x38bbf867 0xc6742270 0xdadb11fc 0x7a659e5e 0xc5654af8

def natWordHash : Hash256 :=
  Hash256.mk8 0x00000000 0x0000f503 0x00000000 0x00000000 0x00000000 0x00000000 0x00000000 0x00000003

/-! ### Well-Known Service & App Entrypoint Hashes (`Hash256`) -/

def ixShellAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440001

def ixCatalogAddr : Hash256 :=
  Hash256.mk8 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44444444 0x44440002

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

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.StoreReq`:
`90b1453fc9306841a8dff6d2b809df62a55c335518526abca6e51a3b5bf43792`. -/
def storeReqHash : Hash256 :=
  Hash256.mk8 0x90b1453f 0xc9306841 0xa8dff6d2 0xb809df62 0xa55c3355 0x18526abc 0xa6e51a3b 0x5bf43792

/-- Real α-invariant 256-bit Ixon v5 hash of `IxOS.Abi.StoreResp`:
`63410b790ba4630106285dbb63f637d19d7d504d62d92ad4ab88466cb08a85b8`. -/
def storeRespHash : Hash256 :=
  Hash256.mk8 0x63410b79 0x0ba46301 0x06285dbb 0x63f637d1 0x9d7d504d 0x62d92ad4 0xab88466c 0xb08a85b8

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

end IxOS.Abi
