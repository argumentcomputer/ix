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

end IxOS.Abi
