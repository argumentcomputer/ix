import IxOS.Fs
import IxOS.Abi
import IxOS.Net
import IxOS.NetCrypto
import IxOS.NetBlake3

/-!
# `IxOS.NetCryptoActor` — 100% Pure-Ix Isolated AEAD + BLAKE3 Crypto Proxy SIP (`IxCC`-Compilable)

Replaces the C `noise_proxy_sip.c` with a 100% pure-Ix (`Init`-only, universe-0, zero-`NatLib`)
persistent capability-confined transport-security & authenticated remote `.ixsip` admission actor
compiled directly via `ix-compile` -> `ixcc compile --ixos --replay-only` -> `ixos-compile pack`
into a native x86-64 `.ixsip`.

## Architecture, Wire Compatibility & Capability Confinement
- **100% Drop-In Replacement for `demos/noise_proxy_sip.c`**:
  - Speaks the exact native `IxCC` heap ABI (`TlsProxyReq` tags `0..6` / `TlsProxyResp` tags `0..6`,
    matching `IxOS.NetCrypto` and `IxOS/tender/ixos_net_abi.h`):
    - `ch0 = chanRecv TlsProxyReq` (`ef3cd0cc...`) -> `recv 0` delivers `okObj` (`evTag = 2`)
    - `ch1 = chanSend TlsProxyResp` (`9b49f946...`) -> `sendClient 1` (`tag = 3`)
    - `ch2 = chanSend NetReq` (`dc9234b9...`) -> `sendUpstream 2` (`tag = 9`)
    - `ch3 = chanRecv NetResp` (`224b5dd6...`) -> `recv 3` delivers `okReply` (`evTag = 4`)
    - `stageCodeChunk` (`tag = 24`) incrementally stages verified `.ixsip` chunks into Monitor
      admission (`ixos_load_code`) **strictly after** pure-Ix BLAKE3-256 verification succeeds.
  - Matches `noise_proxy_sip.c` & `stage2_net_demo_sips.c` byte-for-byte on:
    - directional keys `sessionKeyC2S` / `sessionKeyS2C` (isolated strictly inside the proxy SIP);
    - wire frame format `[seq: 8B LE][len: 4B LE][ct: len][tag: 16B]` with AAD = 12-byte header
      and 96-bit nonce `[0,0,0,0] || LE64(seq)`;
    - mutual AEAD handshake (`PROXY_HS_C2S_SEQ = 0xFFFFFFFFFFFFFFFE`, `"IXOS-NOISE-HELLO:"`,
      `PROXY_HS_S2C_SEQ = 0xFFFFFFFFFFFFFFFF`, `"IXOS-NOISE-ACK"`);
    - strict monotonic 64-bit sequence defense (`err 1` = `EPERM` on replay/out-of-sequence),
      constant-time-style Poly1305 tag verification (`err 13` = `EACCES` on tamper), and
      pre-admission BLAKE3-256 verification (`err 13` = `EACCES` on digest mismatch before any
      `stageCodeChunk` call);
    - clean `quit` draining any remaining open upstream sockets, logging
      `actor-log tag=780 v0=framesSealed v1=admittedModules`, and exiting `0`.
- **Zero `NatLib` in All Runtime Paths**:
  - Implements pure-Ix zero-`NatLib` RFC 8439 ChaCha20 (`chacha20BlockFast`, `chacha20XorFast`),
    pure-Ix 64-bit 5×26-bit limb Poly1305 (`poly1305MacFast` with every intermediate `< 2^60 < 2^63`
    and zero unsigned underflow), and streaming `aeadSealFast` / `aeadOpenFast`.
  - Represents 64-bit wire sequence numbers as `Seq64 { lo hi : UInt32 }` so even the reserved
    handshake counters `0xFFFFFFFFFFFFFFFE` / `0xFFFFFFFFFFFFFFFF` remain strictly `< 2^32 < 2^63`
    (immediate tagged words in `IxCC`, zero `BigNat` / `NatLib`).
  - Streams BLAKE3-256 verification chunk-by-chunk via `IxOS.NetBlake3.blake3HashChunks` (1,024-byte
    incremental buffer, never flattening 512 KiB into a `List UInt8`), and buffers unread
    plaintext remainders per session (`CryptoSession.rxPending`, bounded by `maxNetChunkBytes`)
    so `TlsProxyReq.recv` with `maxLen < pt.size` never silently truncates plaintext.
- **Demo Static PSK Note**:
  - The Noise transport in this actor currently uses deterministic demo static pre-shared keys
    (`sessionKeyC2S` / `sessionKeyS2C`) matching `demos/noise_proxy_sip.c` and
    `demos/stage2_net_demo_sips.c` until wired to `IxOS.NetHandshake`
    (`Noise_XX_25519_ChaChaPoly_BLAKE3` is implemented and formally verified in
    `IxOS/IxOS/NetHandshake.lean`).
- **Standard Axioms Only**:
  Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`; all theorems depend
  exclusively on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetCryptoActor

open IxOS.Fs (u8Eq u64Eq u64Lt)
open IxOS.Net
open IxOS.NetCrypto
open IxOS.NetBlake3 (blake3HashList blake3HashChunks blake3HashChunks_eq_blake3HashList
  blake3BytesEq blake3BytesEq_iff)

/-! ## 1. Actor ABI Matching `IxOS/tender/tender.c` (`evTag 0..7` / `stepTag 0..24`) -/

/-- Service actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..4`):
- `recv 0` delivers `okObj (obj : TlsProxyReq)` (`evTag = 2`)
- `recv 3` delivers `okReply (rep : NetResp)` (`evTag = 4`)
- `sendClient`, `sendUpstream`, and `stageCodeChunk` deliver `okWord` (`evTag = 1`) or `err` (`evTag = 3`) -/
inductive CryptoProxyEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : TlsProxyReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : NetResp) (info : UInt64)

/-- Service actor step matching `IxOS/tender/tender.c` `ixos_actor_entry` (`tag 0..24` in exact
constructor order):
- `sendClient` (`tag 3`): sends `TlsProxyResp` on client channel `ch1`
- `sendUpstream` (`tag 9`): sends `NetReq` on upstream attenuated `NetCap` channel `ch2`
- `stageCodeChunk` (`tag 24`): stages verified `.ixsip` bytes (`flags = 0` append, `1` append +
  `ixos_load_code`, `2` abort/reset) -/
inductive CryptoServiceStep (S : Type) where
  | exit           (code : UInt64)                                      -- 0
  | yield          (next : S)                                           -- 1
  | log            (code v0 v1 : UInt64) (next : S)                     -- 2
  | sendClient     (chanIdx : UInt64) (val : TlsProxyResp) (next : S)   -- 3
  | sendOwned      (chanIdx : UInt64) (val : TlsProxyResp) (next : S)   -- 4
  | recv           (chanIdx : UInt64) (next : S)                        -- 5
  | callWord       (slotIdx arg retOwned : UInt64) (next : S)           -- 6
  | callFrozen     (slotIdx : UInt64) (val : NetReq) (retOwned : UInt64) (next : S) -- 7
  | callOwned      (slotIdx : UInt64) (val : NetReq) (retOwned : UInt64) (next : S) -- 8
  | sendUpstream   (chanIdx : UInt64) (val : NetReq) (next : S)         -- 9
  | reserved10     (next : S)                                           -- 10
  | reserved11     (next : S)                                           -- 11
  | reserved12     (next : S)                                           -- 12
  | reserved13     (next : S)                                           -- 13
  | reserved14     (next : S)                                           -- 14
  | reserved15     (next : S)                                           -- 15
  | reserved16     (next : S)                                           -- 16
  | reserved17     (next : S)                                           -- 17
  | reserved18     (next : S)                                           -- 18
  | reserved19     (next : S)                                           -- 19
  | reserved20     (next : S)                                           -- 20
  | reserved21     (next : S)                                           -- 21
  | reserved22     (next : S)                                           -- 22
  | reserved23     (next : S)                                           -- 23
  | stageCodeChunk (chunk : ByteArray) (flags : UInt64) (next : S)      -- 24

/-! ## 2. Proxy Constants, Keys & Zero-`NatLib` Word / List Primitives -/

/-- Protocol limits, error codes, and log tag matching `demos/noise_proxy_sip.c`. -/
def proxyMaxConns     : UInt64 := 8
def proxyMaxModBytes  : UInt64 := 524288
def proxyMaxPollIters : UInt64 := 40000
def proxyHdrLen       : UInt64 := 12
def proxyTagLen       : UInt64 := 16
def proxyErrPerm      : UInt64 := 1
def proxyErrNoEnt     : UInt64 := 2
def proxyErrIo        : UInt64 := 5
def proxyErrBadf      : UInt64 := 9
def proxyErrAcces     : UInt64 := 13
def proxyErrInval     : UInt64 := 22
def proxyErrMfile     : UInt64 := 24
def proxyErrConnReset : UInt64 := 104
def proxyErrTimedOut  : UInt64 := 110
def proxyLogTag       : UInt64 := 780

/-- Directional client-to-server session key (`IXOS_SESSION_KEY_C2S` in `noise_proxy_sip.c`). -/
def sessionKeyC2S : List UInt8 :=
  [ 0x49, 0x78, 0x4f, 0x53, 0x2d, 0x43, 0x32, 0x53
  , 0x10, 0x21, 0x32, 0x43, 0x54, 0x65, 0x76, 0x87
  , 0x98, 0xa9, 0xba, 0xcb, 0xdc, 0xed, 0xfe, 0x0f
  , 0x1f, 0x2e, 0x3d, 0x4c, 0x5b, 0x6a, 0x79, 0x88 ]

/-- Directional server-to-client session key (`IXOS_SESSION_KEY_S2C` in `noise_proxy_sip.c`). -/
def sessionKeyS2C : List UInt8 :=
  [ 0x49, 0x78, 0x4f, 0x53, 0x2d, 0x53, 0x32, 0x43
  , 0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88
  , 0x79, 0x6a, 0x5b, 0x4c, 0x3d, 0x2e, 0x1f, 0x00
  , 0xa1, 0xb2, 0xc3, 0xd4, 0xe5, 0xf6, 0x07, 0x18 ]

/-- ASCII wire protocol constants matching `noise_proxy_sip.c` and `stage2_net_demo_sips.c`. -/
def hsHelloPrefixBytes : List UInt8 :=
  -- "IXOS-NOISE-HELLO:"
  [ 0x49, 0x58, 0x4f, 0x53, 0x2d, 0x4e, 0x4f, 0x49, 0x53, 0x45, 0x2d
  , 0x48, 0x45, 0x4c, 0x4c, 0x4f, 0x3a ]

def hsAckBytes : List UInt8 :=
  -- "IXOS-NOISE-ACK"
  [ 0x49, 0x58, 0x4f, 0x53, 0x2d, 0x4e, 0x4f, 0x49, 0x53, 0x45, 0x2d
  , 0x41, 0x43, 0x4b ]

def getModulePrefixBytes : List UInt8 :=
  -- "GET_MODULE:"
  [ 0x47, 0x45, 0x54, 0x5f, 0x4d, 0x4f, 0x44, 0x55, 0x4c, 0x45, 0x3a ]

def moduleServerPeerBytes : List UInt8 :=
  -- "module-server"
  [ 0x6d, 0x6f, 0x64, 0x75, 0x6c, 0x65, 0x2d, 0x73, 0x65, 0x72, 0x76, 0x65, 0x72 ]

/-- Non-`Nat`-shaped structural fuel inductive (dummy `UInt64` field prevents `IxCC` from
classifying it as `Nat`-shaped, and `CryptoFuel.stop` serves as an out-of-line barrier against
`SmallInline` narrow-word join bloat). -/
private inductive CryptoFuel where
  | stop
  | more (tag : UInt64) (next : CryptoFuel)

/-- 10 iterations for ChaCha20's 10 double-rounds (20 quarter-round sweeps). -/
private def fuel10 : CryptoFuel :=
  CryptoFuel.more 0 (CryptoFuel.more 0 (CryptoFuel.more 0 (CryptoFuel.more 0 (CryptoFuel.more 0
    (CryptoFuel.more 0 (CryptoFuel.more 0 (CryptoFuel.more 0 (CryptoFuel.more 0
      (CryptoFuel.more 0 CryptoFuel.stop)))))))))

/-- Branchless `UInt32` equality (zero `NatLib`). -/
def u32Eq (a b : UInt32) : Bool :=
  match (a ^^^ b).toNat with
  | 0 => true
  | _ + 1 => false

/-- Branchless `UInt64` `≤` for `< 2^63` words (zero `NatLib`). -/
def u64Le (a b : UInt64) : Bool :=
  u64Lt a b || u64Eq a b

private def revAcc {α : Type} (acc : List α) : List α → List α
  | []      => acc
  | x :: xs => revAcc (x :: acc) xs

private def appRev {α : Type} : List α → List α → List α
  | [], ys      => ys
  | x :: xs, ys => appRev xs (x :: ys)

private def listApp {α : Type} (xs ys : List α) : List α :=
  appRev (revAcc [] xs) ys

private def listLenU64Go {α : Type} (acc : UInt64) : List α → UInt64
  | []      => acc
  | _ :: xs => listLenU64Go (acc + 1) xs

/-- Tail-recursive list length as `UInt64` (zero `NatLib`). -/
def listLenU64 {α : Type} (xs : List α) : UInt64 :=
  listLenU64Go 0 xs

private def splitAtU64Rev {α : Type} (n : UInt64) (acc : List α) : List α → List α × List α
  | []      => (acc, [])
  | x :: xs =>
    if u64Eq n 0 then (acc, x :: xs)
    else splitAtU64Rev (n - 1) (x :: acc) xs

/-- Split `xs` into `(prefix of at most n elements, remaining suffix)` in one tail-recursive pass. -/
def splitAtU64 {α : Type} (n : UInt64) (xs : List α) : List α × List α :=
  let (prefRev, rest) := splitAtU64Rev n [] xs
  (revAcc [] prefRev, rest)

/-- Tail-recursive `take` bounded by `n : UInt64` (zero `NatLib`). -/
def listTakeU64 {α : Type} (n : UInt64) (xs : List α) : List α :=
  (splitAtU64 n xs).1

private def pushBytesRev (acc : List UInt8) : List UInt8 → List UInt8
  | []      => acc
  | b :: bs => pushBytesRev (b :: acc) bs

private def concatByteArraysRev (acc : List UInt8) : List ByteArray → List UInt8
  | []      => acc
  | c :: cs => concatByteArraysRev (pushBytesRev acc c.data.toList) cs

/-- Flatten a list of `ByteArray` chunks into a single `List UInt8` in order (zero `NatLib`). -/
def concatByteArraysToList (chunks : List ByteArray) : List UInt8 :=
  revAcc [] (concatByteArraysRev [] chunks)

/-- Prepend the 4 little-endian bytes of a `UInt32` onto `rest` (zero `NatLib`, zero `++`,
out-of-line barrier via `CryptoFuel`). -/
private def u32LeConsGo (f : CryptoFuel) (v : UInt32) (rest : List UInt8) : List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    v.toUInt8 :: (v >>> 8).toUInt8 :: (v >>> 16).toUInt8 :: (v >>> 24).toUInt8 :: rest
  | CryptoFuel.more _ next =>
    u32LeConsGo next v rest

private def u32LeCons (v : UInt32) (rest : List UInt8) : List UInt8 :=
  u32LeConsGo CryptoFuel.stop v rest

/-- Consume up to 4 bytes from `bs` into a little-endian `UInt32`, returning
`(word, bytesConsumedU64, remainingBytes)` (out-of-line barrier via `CryptoFuel`). -/
private def takeU32LeGo (f : CryptoFuel) (bs : List UInt8) : UInt32 × UInt64 × List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    match bs with
    | [] => (0, 0, [])
    | [b0] => (b0.toUInt32, 1, [])
    | [b0, b1] => (b0.toUInt32 ||| (b1.toUInt32 <<< 8), 2, [])
    | [b0, b1, b2] =>
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16), 3, [])
    | b0 :: b1 :: b2 :: b3 :: rest =>
      (b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24),
       4, rest)
  | CryptoFuel.more _ next =>
    let (w, c, r) := takeU32LeGo next bs
    (w, c, r)

private def takeU32Le (bs : List UInt8) : UInt32 × UInt64 × List UInt8 :=
  takeU32LeGo CryptoFuel.stop bs

/-! ## 3. Full 64-Bit Sequence Counter (`Seq64`, Immediate-Safe 2 × `UInt32`) -/

/-- Full 64-bit little-endian wire sequence number represented as two 32-bit lanes (`< 2^32 < 2^63`),
guaranteeing unboxed immediate representation in `IxCC` even for the reserved handshake sequence
counters `0xFFFFFFFFFFFFFFFE` (`hsC2sSeq`) and `0xFFFFFFFFFFFFFFFF` (`hsS2cSeq`). -/
structure Seq64 where
  lo : UInt32
  hi : UInt32
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

/-- Initial data-plane sequence number `0`. -/
def seq64Zero : Seq64 := { lo := 0, hi := 0 }

/-- Reserved client-to-server handshake sequence number `0xFFFFFFFFFFFFFFFE` (`PROXY_HS_C2S_SEQ`). -/
def hsC2sSeq : Seq64 := { lo := 0xFFFFFFFE, hi := 0xFFFFFFFF }

/-- Reserved server-to-client handshake sequence number `0xFFFFFFFFFFFFFFFF` (`PROXY_HS_S2C_SEQ`). -/
def hsS2cSeq : Seq64 := { lo := 0xFFFFFFFF, hi := 0xFFFFFFFF }

/-- Branchless `Seq64` equality (zero `NatLib`). -/
def seq64Eq (a b : Seq64) : Bool :=
  u32Eq a.lo b.lo && u32Eq a.hi b.hi

/-- Increment a `Seq64` by `1` (exact 64-bit unsigned addition with carry from `lo` to `hi`). -/
def seq64Inc (s : Seq64) : Seq64 :=
  if u32Eq s.lo 0xFFFFFFFF then { lo := 0, hi := s.hi + 1 }
  else { lo := s.lo + 1, hi := s.hi }

/-- True once `s` reaches `0xFFFFFFFFFFFFFFFD` or higher, preventing data frames from ever
colliding with the reserved handshake sequence space (`0xFFFFFFFFFFFFFFFE` / `0xFFFFFFFFFFFFFFFF`)
or wrapping around to `0`. -/
def seq64IsExhausted (s : Seq64) : Bool :=
  u32Eq s.hi 0xFFFFFFFF &&
    (u32Eq s.lo 0xFFFFFFFD || u32Eq s.lo 0xFFFFFFFE || u32Eq s.lo 0xFFFFFFFF)

/-- Encode `Seq64` into the 12-byte RFC 8439 / Noise nonce `[0,0,0,0] || LE64(seq)`
(matches `encode_nonce96` in `noise_proxy_sip.c` and `IxOS.NetCrypto.encodeNonce96`). -/
def encodeNonce96Fast (seq : Seq64) : List UInt8 :=
  0 :: 0 :: 0 :: 0 :: u32LeCons seq.lo (u32LeCons seq.hi [])

/-- Encode the 12-byte AEAD wire header `[seq: 8B LE][ctLen: 4B LE]` (used verbatim as AEAD AAD). -/
def encodeFrameHdr12 (seq : Seq64) (ctLen : UInt32) : List UInt8 :=
  u32LeCons seq.lo (u32LeCons seq.hi (u32LeCons ctLen []))

/-- Parse a 12-byte AEAD wire header `[seq: 8B LE][ctLen: 4B LE]`. -/
def decodeFrameHdr12 (hdr : List UInt8) : Seq64 × UInt64 :=
  let (lo, _, r0) := takeU32Le hdr
  let (hi, _, r1) := takeU32Le r0
  let (cl, _, _)  := takeU32Le r1
  ({ lo := lo, hi := hi }, cl.toUInt64)

/-! ## 4. Pure-Ix Zero-`NatLib` RFC 8439 ChaCha20 (`chacha20BlockFast`, `chacha20XorFast`) -/

/-- 32-bit cyclic left rotation `x <<<ᵣ n` (RFC 8439 §2.1). -/
def rotl32Fast (x n : UInt32) : UInt32 :=
  (x <<< n) ||| (x >>> (32 - n))

private def quarterRoundFastGo (f : CryptoFuel) (a b c d : UInt32) :
    UInt32 × UInt32 × UInt32 × UInt32 :=
  match f with
  | CryptoFuel.stop =>
    let a := a + b
    let d := rotl32Fast (d ^^^ a) 16
    let c := c + d
    let b := rotl32Fast (b ^^^ c) 12
    let a := a + b
    let d := rotl32Fast (d ^^^ a) 8
    let c := c + d
    let b := rotl32Fast (b ^^^ c) 7
    (a, b, c, d)
  | CryptoFuel.more _ next =>
    let (a', b', c', d') := quarterRoundFastGo next a b c d
    (a', b', c', d')

/-- RFC 8439 §2.1 ChaCha20 quarter round (rotations 16, 12, 8, 7). -/
def quarterRoundFast (a b c d : UInt32) : UInt32 × UInt32 × UInt32 × UInt32 :=
  quarterRoundFastGo CryptoFuel.stop a b c d

/-- RFC 8439 §2.3 ChaCha20 double round (4 column quarter rounds + 4 diagonal quarter rounds). -/
def innerBlockFast (st : ChaChaState) : ChaChaState :=
  let (s0, s4, s8,  s12) := quarterRoundFast st.s0 st.s4 st.s8  st.s12
  let (s1, s5, s9,  s13) := quarterRoundFast st.s1 st.s5 st.s9  st.s13
  let (s2, s6, s10, s14) := quarterRoundFast st.s2 st.s6 st.s10 st.s14
  let (s3, s7, s11, s15) := quarterRoundFast st.s3 st.s7 st.s11 st.s15
  let (s0, s5, s10, s15) := quarterRoundFast s0 s5 s10 s15
  let (s1, s6, s11, s12) := quarterRoundFast s1 s6 s11 s12
  let (s2, s7, s8,  s13) := quarterRoundFast s2 s7 s8  s13
  let (s3, s4, s9,  s14) := quarterRoundFast s3 s4 s9  s14
  { s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15 }

private def chachaRounds : CryptoFuel → ChaChaState → ChaChaState
  | CryptoFuel.stop, st => st
  | CryptoFuel.more _ next, st => chachaRounds next (innerBlockFast st)

private def chachaStateToBytesFast (st : ChaChaState) : List UInt8 :=
  u32LeCons st.s0 (u32LeCons st.s1 (u32LeCons st.s2 (u32LeCons st.s3
    (u32LeCons st.s4 (u32LeCons st.s5 (u32LeCons st.s6 (u32LeCons st.s7
      (u32LeCons st.s8 (u32LeCons st.s9 (u32LeCons st.s10 (u32LeCons st.s11
        (u32LeCons st.s12 (u32LeCons st.s13 (u32LeCons st.s14 (u32LeCons st.s15 [])))))))))))))))

private def chacha20BlockFastGo (f : CryptoFuel) (key : List UInt8) (counter : UInt32)
    (nonce : List UInt8) : List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    let (k0, _, kr0) := takeU32Le key
    let (k1, _, kr1) := takeU32Le kr0
    let (k2, _, kr2) := takeU32Le kr1
    let (k3, _, kr3) := takeU32Le kr2
    let (k4, _, kr4) := takeU32Le kr3
    let (k5, _, kr5) := takeU32Le kr4
    let (k6, _, kr6) := takeU32Le kr5
    let (k7, _, _)   := takeU32Le kr6
    let (n0, _, nr0) := takeU32Le nonce
    let (n1, _, nr1) := takeU32Le nr0
    let (n2, _, _)   := takeU32Le nr1
    let init : ChaChaState :=
      { s0  := 0x61707865
        s1  := 0x3320646e
        s2  := 0x79622d32
        s3  := 0x6b206574
        s4  := k0, s5 := k1, s6 := k2, s7 := k3
        s8  := k4, s9 := k5, s10 := k6, s11 := k7
        s12 := counter
        s13 := n0, s14 := n1, s15 := n2 }
    let w := chachaRounds fuel10 init
    let out : ChaChaState :=
      { s0  := w.s0  + init.s0,  s1  := w.s1  + init.s1,  s2  := w.s2  + init.s2,  s3  := w.s3  + init.s3
        s4  := w.s4  + init.s4,  s5  := w.s5  + init.s5,  s6  := w.s6  + init.s6,  s7  := w.s7  + init.s7
        s8  := w.s8  + init.s8,  s9  := w.s9  + init.s9,  s10 := w.s10 + init.s10, s11 := w.s11 + init.s11
        s12 := w.s12 + init.s12, s13 := w.s13 + init.s13, s14 := w.s14 + init.s14, s15 := w.s15 + init.s15 }
    chachaStateToBytesFast out
  | CryptoFuel.more _ next =>
    chacha20BlockFastGo next key counter nonce

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.3 ChaCha20 64-byte block function. -/
def chacha20BlockFast (key : List UInt8) (counter : UInt32) (nonce : List UInt8) : List UInt8 :=
  chacha20BlockFastGo CryptoFuel.stop key counter nonce

private def xorWithKsRev (acc : List UInt8) :
    List UInt8 → List UInt8 → List UInt8 × List UInt8
  | [], _ => (acc, [])
  | bs, [] => (acc, bs)
  | b :: bs, k :: ks => xorWithKsRev ((b ^^^ k) :: acc) bs ks

private def chacha20XorFastGo (key nonce : List UInt8) (ctr : UInt32)
    (acc : List UInt8) (input : List UInt8) : List UInt8 → List UInt8
  | [] => revAcc [] acc
  | _ :: fuelRest =>
    match input with
    | [] => revAcc [] acc
    | b :: bs =>
      let ks := chacha20BlockFast key ctr nonce
      let (acc', rest) := xorWithKsRev acc (b :: bs) ks
      chacha20XorFastGo key nonce (ctr + 1) acc' rest fuelRest

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.4 ChaCha20 stream XOR encryption / decryption. -/
def chacha20XorFast (key : List UInt8) (counter : UInt32) (nonce input : List UInt8) : List UInt8 :=
  chacha20XorFastGo key nonce counter [] input input

/-! ## 5. Pure-Ix Zero-`NatLib` 5×26-Bit Limb Poly1305 & RFC 8439 AEAD -/

/-- 5×26-bit limb Poly1305 accumulator matching `struct poly1305_ctx` in `noise_proxy_sip.c`.
Every field and every intermediate multiply-accumulate term (`< 5 * 2^57 < 2^60 < 2^63`) fits
strictly inside immediate 63-bit `IxCC` words with zero `NatLib` and zero underflow. -/
structure Poly1305State where
  r0   : UInt64
  r1   : UInt64
  r2   : UInt64
  r3   : UInt64
  r4   : UInt64
  s1   : UInt64
  s2   : UInt64
  s3   : UInt64
  s4   : UInt64
  h0   : UInt64
  h1   : UInt64
  h2   : UInt64
  h3   : UInt64
  h4   : UInt64
  pad0 : UInt64
  pad1 : UInt64
  pad2 : UInt64
  pad3 : UInt64
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr, Inhabited

private def poly1305InitGo (f : CryptoFuel) (otk : List UInt8) : Poly1305State :=
  match f with
  | CryptoFuel.stop =>
    let (w0u, _, r0) := takeU32Le otk
    let (w1u, _, r1) := takeU32Le r0
    let (w2u, _, r2) := takeU32Le r1
    let (w3u, _, r3) := takeU32Le r2
    let (p0u, _, r4) := takeU32Le r3
    let (p1u, _, r5) := takeU32Le r4
    let (p2u, _, r6) := takeU32Le r5
    let (p3u, _, _)  := takeU32Le r6
    let w0 := w0u.toUInt64
    let w1 := w1u.toUInt64
    let w2 := w2u.toUInt64
    let w3 := w3u.toUInt64
    let rv0 := w0 &&& 0x3FFFFFF
    let rv1 := ((w0 >>> 26) ||| (w1 <<< 6)) &&& 0x3FFFF03
    let rv2 := ((w1 >>> 20) ||| (w2 <<< 12)) &&& 0x3FFC0FF
    let rv3 := ((w2 >>> 14) ||| (w3 <<< 18)) &&& 0x3F03FFF
    let rv4 := (w3 >>> 8) &&& 0x00FFFFF
    { r0 := rv0, r1 := rv1, r2 := rv2, r3 := rv3, r4 := rv4
      s1 := rv1 * 5, s2 := rv2 * 5, s3 := rv3 * 5, s4 := rv4 * 5
      h0 := 0, h1 := 0, h2 := 0, h3 := 0, h4 := 0
      pad0 := p0u.toUInt64, pad1 := p1u.toUInt64
      pad2 := p2u.toUInt64, pad3 := p3u.toUInt64 }
  | CryptoFuel.more _ next =>
    poly1305InitGo next otk

/-- Initialize clamped 5×26-bit limbs `(r0..r4, s1..s4 = 5*r1..r4)` and 128-bit pad `(pad0..pad3)`
from the first 32 bytes of `otk` (matching `poly1305_init` in `noise_proxy_sip.c`). -/
def poly1305Init (otk : List UInt8) : Poly1305State :=
  poly1305InitGo CryptoFuel.stop otk

private def poly1305BlockWordsGo (f : CryptoFuel) (st : Poly1305State)
    (w0 w1 w2 w3 hibit : UInt64) : Poly1305State :=
  match f with
  | CryptoFuel.stop =>
    let h0 := st.h0 + (w0 &&& 0x3FFFFFF)
    let h1 := st.h1 + (((w0 >>> 26) ||| (w1 <<< 6)) &&& 0x3FFFFFF)
    let h2 := st.h2 + (((w1 >>> 20) ||| (w2 <<< 12)) &&& 0x3FFFFFF)
    let h3 := st.h3 + (((w2 >>> 14) ||| (w3 <<< 18)) &&& 0x3FFFFFF)
    let h4 := st.h4 + ((w3 >>> 8) ||| hibit)

    let d0 := h0 * st.r0 + h1 * st.s4 + h2 * st.s3 + h3 * st.s2 + h4 * st.s1
    let d1 := h0 * st.r1 + h1 * st.r0 + h2 * st.s4 + h3 * st.s3 + h4 * st.s2
    let d2 := h0 * st.r2 + h1 * st.r1 + h2 * st.r0 + h3 * st.s4 + h4 * st.s3
    let d3 := h0 * st.r3 + h1 * st.r2 + h2 * st.r1 + h3 * st.r0 + h4 * st.s4
    let d4 := h0 * st.r4 + h1 * st.r3 + h2 * st.r2 + h3 * st.r1 + h4 * st.r0

    let c0 := d0 >>> 26; let h0' := d0 &&& 0x3FFFFFF
    let d1 := d1 + c0;   let c1 := d1 >>> 26; let h1' := d1 &&& 0x3FFFFFF
    let d2 := d2 + c1;   let c2 := d2 >>> 26; let h2' := d2 &&& 0x3FFFFFF
    let d3 := d3 + c2;   let c3 := d3 >>> 26; let h3' := d3 &&& 0x3FFFFFF
    let d4 := d4 + c3;   let c4 := d4 >>> 26; let h4' := d4 &&& 0x3FFFFFF
    let h0'' := h0' + c4 * 5
    let c5 := h0'' >>> 26; let h0''' := h0'' &&& 0x3FFFFFF
    let h1'' := h1' + c5
    { st with h0 := h0''', h1 := h1'', h2 := h2', h3 := h3', h4 := h4' }
  | CryptoFuel.more _ next =>
    poly1305BlockWordsGo next st w0 w1 w2 w3 hibit

/-- Process one 16-byte block given as 4 little-endian 32-bit words `(w0..w3)` (each `< 2^32`)
and high-bit flag `hibit` (`1 <<< 24` for a full 16-byte block, `0` when the `0x01` sentinel
was already placed inside a partial final block). -/
def poly1305BlockWords (st : Poly1305State) (w0 w1 w2 w3 hibit : UInt64) : Poly1305State :=
  poly1305BlockWordsGo CryptoFuel.stop st w0 w1 w2 w3 hibit

/-- Consume up to 4 bytes into a little-endian `UInt64`, inserting the Poly1305 `0x01` sentinel
byte immediately after the final message byte when `bs` has `< 4` bytes (if not already placed). -/
private def takeU32LePad1Go (f : CryptoFuel) (placed : UInt64) (bs : List UInt8) :
    UInt64 × UInt64 × List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    if !u64Eq placed 0 then
      (0, 1, [])
    else
      match bs with
      | [] => (1, 1, [])
      | [b0] => (b0.toUInt64 ||| ((1 : UInt64) <<< 8), 1, [])
      | [b0, b1] => (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| ((1 : UInt64) <<< 16), 1, [])
      | [b0, b1, b2] =>
        (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| ((1 : UInt64) <<< 24),
         1, [])
      | b0 :: b1 :: b2 :: b3 :: rest =>
        (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24),
         0, rest)
  | CryptoFuel.more _ next =>
    let (w, p, r) := takeU32LePad1Go next placed bs
    (w, p, r)

private def takeU32LePad1 (placed : UInt64) (bs : List UInt8) : UInt64 × UInt64 × List UInt8 :=
  takeU32LePad1Go CryptoFuel.stop placed bs

private def poly1305FeedRawGo (st : Poly1305State) (msg : List UInt8) :
    List UInt8 → Poly1305State
  | [] => st
  | _ :: fuelRest =>
    match msg with
    | [] => st
    | b :: bs =>
      let (w0, p0, r0) := takeU32LePad1 0 (b :: bs)
      let (w1, p1, r1) := takeU32LePad1 p0 r0
      let (w2, p2, r2) := takeU32LePad1 p1 r1
      let (w3, p3, r3) := takeU32LePad1 p2 r2
      let hibit : UInt64 := if u64Eq p3 0 then (1 : UInt64) <<< 24 else 0
      let st' := poly1305BlockWords st w0 w1 w2 w3 hibit
      poly1305FeedRawGo st' r3 fuelRest

/-- Feed arbitrary-length byte stream zero-padded to a 16-byte boundary (RFC 8439 §2.8 AEAD
framing for `aad || pad16(aad)` and `ct || pad16(ct)` without intermediate concatenation). -/
private def poly1305FeedPaddedGo (st : Poly1305State) (msg : List UInt8) :
    List UInt8 → Poly1305State
  | [] => st
  | _ :: fuelRest =>
    match msg with
    | [] => st
    | b :: bs =>
      let (w0u, _, r0) := takeU32Le (b :: bs)
      let (w1u, _, r1) := takeU32Le r0
      let (w2u, _, r2) := takeU32Le r1
      let (w3u, _, r3) := takeU32Le r2
      let st' := poly1305BlockWords st w0u.toUInt64 w1u.toUInt64 w2u.toUInt64 w3u.toUInt64
        ((1 : UInt64) <<< 24)
      poly1305FeedPaddedGo st' r3 fuelRest

private def poly1305FinishGo (f : CryptoFuel) (st : Poly1305State) : List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    let c1 := st.h1 >>> 26; let h1 := st.h1 &&& 0x3FFFFFF
    let h2 := st.h2 + c1;   let c2 := h2 >>> 26; let h2 := h2 &&& 0x3FFFFFF
    let h3 := st.h3 + c2;   let c3 := h3 >>> 26; let h3 := h3 &&& 0x3FFFFFF
    let h4 := st.h4 + c3;   let c4 := h4 >>> 26; let h4 := h4 &&& 0x3FFFFFF
    let h0 := st.h0 + c4 * 5; let c0 := h0 >>> 26; let h0 := h0 &&& 0x3FFFFFF
    let h1 := h1 + c0

    -- Conditional subtraction of (2^130 - 5) via (h + 5) >= 2^130 without UInt64 underflow
    let g0 := h0 + 5;   let gc0 := g0 >>> 26; let g0 := g0 &&& 0x3FFFFFF
    let g1 := h1 + gc0; let gc1 := g1 >>> 26; let g1 := g1 &&& 0x3FFFFFF
    let g2 := h2 + gc1; let gc2 := g2 >>> 26; let g2 := g2 &&& 0x3FFFFFF
    let g3 := h3 + gc2; let gc3 := g3 >>> 26; let g3 := g3 &&& 0x3FFFFFF
    let g4Raw := h4 + gc3
    let useG := !u64Eq (g4Raw >>> 26) 0
    let g4 := g4Raw &&& 0x3FFFFFF

    let fH0 := if useG then g0 else h0
    let fH1 := if useG then g1 else h1
    let fH2 := if useG then g2 else h2
    let fH3 := if useG then g3 else h3
    let fH4 := if useG then g4 else h4

    let f0 := (fH0 ||| (fH1 <<< 26)) &&& 0xFFFFFFFF
    let f1 := ((fH1 >>> 6)  ||| (fH2 <<< 20)) &&& 0xFFFFFFFF
    let f2 := ((fH2 >>> 12) ||| (fH3 <<< 14)) &&& 0xFFFFFFFF
    let f3 := ((fH3 >>> 18) ||| (fH4 <<< 8))  &&& 0xFFFFFFFF

    let s0 := f0 + st.pad0
    let s1 := f1 + st.pad1 + (s0 >>> 32)
    let s2 := f2 + st.pad2 + (s1 >>> 32)
    let s3 := f3 + st.pad3 + (s2 >>> 32)

    u32LeCons s0.toUInt32 (u32LeCons s1.toUInt32 (u32LeCons s2.toUInt32 (u32LeCons s3.toUInt32 [])))
  | CryptoFuel.more _ next =>
    poly1305FinishGo next st

/-- Finalize the 5×26-bit Poly1305 accumulator modulo `2^130 - 5`, add the 128-bit pad modulo
`2^128`, and serialize the exact 16-byte authentication tag (zero unsigned underflow: never
produces values `≥ 2^63`). -/
def poly1305Finish (st : Poly1305State) : List UInt8 :=
  poly1305FinishGo CryptoFuel.stop st

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.5 Poly1305 one-time MAC (exact 16-byte tag). -/
def poly1305MacFast (otk msg : List UInt8) : List UInt8 :=
  poly1305Finish (poly1305FeedRawGo (poly1305Init otk) msg msg)

private def aeadComputeTagFastGo (f : CryptoFuel) (key nonce aad ct : List UInt8) : List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    let otk := chacha20BlockFast key 0 nonce
    let st0 := poly1305Init otk
    let st1 := poly1305FeedPaddedGo st0 aad aad
    let st2 := poly1305FeedPaddedGo st1 ct ct
    let aadLen := listLenU64 aad
    let ctLen  := listLenU64 ct
    let st3 := poly1305BlockWords st2
      (aadLen &&& 0xFFFFFFFF) (aadLen >>> 32)
      (ctLen  &&& 0xFFFFFFFF) (ctLen  >>> 32)
      ((1 : UInt64) <<< 24)
    poly1305Finish st3
  | CryptoFuel.more _ next =>
    aeadComputeTagFastGo next key nonce aad ct

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.8 AEAD Poly1305 tag computation directly over `(aad, ct)`
without materializing a concatenated MAC buffer. -/
def aeadComputeTagFast (key nonce aad ct : List UInt8) : List UInt8 :=
  aeadComputeTagFastGo CryptoFuel.stop key nonce aad ct

private def aeadSealFastGo (f : CryptoFuel) (key nonce aad plaintext : List UInt8) : List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    let ct  := chacha20XorFast key 1 nonce plaintext
    let tag := aeadComputeTagFast key nonce aad ct
    listApp ct tag
  | CryptoFuel.more _ next =>
    aeadSealFastGo next key nonce aad plaintext

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` seal (`ciphertext ++ 16B tag`). -/
def aeadSealFast (key nonce aad plaintext : List UInt8) : List UInt8 :=
  aeadSealFastGo CryptoFuel.stop key nonce aad plaintext

/-- Split the trailing 16-byte Poly1305 tag off `sealed`, returning `none` if shorter than 16 bytes
(pure structural list reversal, zero `NatLib`, works for any byte-list length). -/
private def splitLast16Go (f : CryptoFuel) (sealed : List UInt8) : Option (List UInt8 × List UInt8) :=
  match f with
  | CryptoFuel.stop =>
    match revAcc [] sealed with
    | t15 :: t14 :: t13 :: t12 :: t11 :: t10 :: t9 :: t8 ::
      t7  :: t6  :: t5  :: t4  :: t3  :: t2  :: t1 :: t0 :: ctRev =>
      some (revAcc [] ctRev,
            [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15])
    | _ => none
  | CryptoFuel.more _ next =>
    splitLast16Go next sealed

private def splitLast16 (sealed : List UInt8) : Option (List UInt8 × List UInt8) :=
  splitLast16Go CryptoFuel.stop sealed

private def aeadOpenFastGo (f : CryptoFuel) (key nonce aad sealed : List UInt8) : Option (List UInt8) :=
  match f with
  | CryptoFuel.stop =>
    match splitLast16 sealed with
    | none => none
    | some (ct, tag) =>
      let expectedTag := aeadComputeTagFast key nonce aad ct
      if blake3BytesEq tag expectedTag then
        some (chacha20XorFast key 1 nonce ct)
      else
        none
  | CryptoFuel.more _ next =>
    aeadOpenFastGo next key nonce aad sealed

/-- Pure-Ix zero-`NatLib` RFC 8439 §2.8 `AEAD_CHACHA20_POLY1305` fail-closed open:
verifies the 16-byte Poly1305 tag with constant-time-style `IxOS.NetBlake3.blake3BytesEq`
strictly BEFORE decrypting plaintext; returns `none` on short frames or any tag/AAD/ct tamper. -/
def aeadOpenFast (key nonce aad sealed : List UInt8) : Option (List UInt8) :=
  aeadOpenFastGo CryptoFuel.stop key nonce aad sealed

private def sealWireFrameGo (f : CryptoFuel) (key : List UInt8) (seq : Seq64) (pt : List UInt8) :
    List UInt8 :=
  match f with
  | CryptoFuel.stop =>
    let ptLen := listLenU64 pt
    let hdr12 := encodeFrameHdr12 seq ptLen.toUInt32
    let nonce := encodeNonce96Fast seq
    listApp hdr12 (aeadSealFast key nonce hdr12 pt)
  | CryptoFuel.more _ next =>
    sealWireFrameGo next key seq pt

/-- Seal one framed wire packet `[seq: 8B LE][len: 4B LE][ct: len][tag: 16B]` using the 12-byte
header as AEAD AAD (matching `prx_send_aead_frame` in `noise_proxy_sip.c`). -/
def sealWireFrame (key : List UInt8) (seq : Seq64) (pt : List UInt8) : List UInt8 :=
  sealWireFrameGo CryptoFuel.stop key seq pt

/-- Verify that the assembled remote `.ixsip` chunks match `expectedHash` by streaming
BLAKE3-256 incrementally chunk-by-chunk via `IxOS.NetBlake3.blake3HashChunks` (1,024-byte
O(1) stream buffer — never flattens up to 512 KiB into a giant `List UInt8`) and comparing
with constant-time-style `blake3BytesEq`. -/
def verifyRemoteModuleHash (chunks : List ByteArray) (expectedHash : List UInt8) : Bool :=
  blake3BytesEq (blake3HashChunks chunks) expectedHash

/-! ## 6. Session Table & Persistent Pure-Ix Crypto Proxy Actor (`runPureCryptoProxyActor`) -/

/-- One active encrypted tunnel session isolated inside the pure-Ix crypto proxy SIP.
`rxPending` buffers any unread plaintext remainder (bounded by `maxNetChunkBytes` since a
new wire frame is only read when `rxPending = []`) when a caller passes `maxLen < pt.size`. -/
structure CryptoSession where
  connId    : UInt64
  netSockId : UInt64
  txSeq     : Seq64
  rxSeq     : Seq64
  txKey     : List UInt8
  rxKey     : List UInt8
  rxPending : List UInt8 := []
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Persistent crypto proxy context maintained across client RPCs. -/
structure CryptoProxyCtx where
  nextConnId      : UInt64
  sessionsActive  : UInt64
  framesSealed    : UInt64
  framesOpened    : UInt64
  tamperRejected  : UInt64
  replayRejected  : UInt64
  admittedModules : UInt64
  conns           : List CryptoSession
  deriving Repr

/-- Initial clean proxy context (`nextConnId = 1`, zero sessions and counters). -/
def mkInitCtx : CryptoProxyCtx :=
  { nextConnId      := 1
    sessionsActive  := 0
    framesSealed    := 0
    framesOpened    := 0
    tamperRejected  := 0
    replayRejected  := 0
    admittedModules := 0
    conns           := [] }

/-- Look up an active session by `connId` (`connId = 0` always misses). -/
def findSession (conns : List CryptoSession) (connId : UInt64) : Option CryptoSession :=
  if u64Eq connId 0 then none
  else
    let rec go : List CryptoSession → Option CryptoSession
      | [] => none
      | c :: rest => if u64Eq c.connId connId then some c else go rest
    go conns

/-- Monotonically advance `txSeq` by `1` on session `connId` after sealing and sending a frame. -/
def advanceSessionTx (conns : List CryptoSession) (connId : UInt64) : List CryptoSession :=
  match conns with
  | [] => []
  | c :: rest =>
    if u64Eq c.connId connId then { c with txSeq := seq64Inc c.txSeq } :: rest
    else c :: advanceSessionTx rest connId

/-- Monotonically advance `rxSeq` by `1` on session `connId` after authenticating a frame
and store any unread plaintext remainder `pending` (bounded by `maxNetChunkBytes`). -/
def advanceSessionRxWith (conns : List CryptoSession) (connId : UInt64)
    (pending : List UInt8) : List CryptoSession :=
  match conns with
  | [] => []
  | c :: rest =>
    if u64Eq c.connId connId then { c with rxSeq := seq64Inc c.rxSeq, rxPending := pending } :: rest
    else c :: advanceSessionRxWith rest connId pending

/-- Monotonically advance `rxSeq` by `1` on session `connId` after authenticating a frame. -/
def advanceSessionRx (conns : List CryptoSession) (connId : UInt64) : List CryptoSession :=
  advanceSessionRxWith conns connId []

/-- Update buffered unread plaintext `rxPending` on session `connId` without advancing `rxSeq`. -/
def setSessionRxPending (conns : List CryptoSession) (connId : UInt64)
    (pending : List UInt8) : List CryptoSession :=
  match conns with
  | [] => []
  | c :: rest =>
    if u64Eq c.connId connId then { c with rxPending := pending } :: rest
    else c :: setSessionRxPending rest connId pending

/-- Remove session `connId` from the active connection list. -/
def removeSession (conns : List CryptoSession) (connId : UInt64) : List CryptoSession :=
  match conns with
  | [] => []
  | c :: rest =>
    if u64Eq c.connId connId then rest
    else c :: removeSession rest connId

private def collectSockIds : List CryptoSession → List UInt64
  | [] => []
  | c :: rest => c.netSockId :: collectSockIds rest

/-- Continuation after `tcpConnect` succeeds. -/
inductive ConnectCont where
  | forSession (peerBytes : List UInt8)
  | forFetch   (pathBytes expectedHash : List UInt8)

/-- Continuation after the mutual AEAD handshake (`IXOS-NOISE-HELLO` / `IXOS-NOISE-ACK`) succeeds. -/
inductive HsCont where
  | forConnect
  | forFetch (pathBytes expectedHash : List UInt8)

/-- Continuation after `sendAll` finishes writing a wire frame over TCP. -/
inductive SendCont where
  | afterHsHello  (sockId : UInt64) (afterHs : HsCont)
  | afterAppSend  (connId plainLen : UInt64)
  | afterFetchReq (sockId : UInt64) (expectedHash : List UInt8)

/-- Continuation after a complete AEAD wire frame (or clean EOF) is received from TCP. -/
inductive FrameCont where
  | hsAck      (sockId : UInt64) (afterHs : HsCont)
  | appRecv    (connId maxLen : UInt64)
  | fetchMeta  (sockId : UInt64) (expectedHash : List UInt8)
  | fetchChunk (sockId : UInt64) (expectedHash : List UInt8) (rxSeq : Seq64)
               (totalSize received : UInt64) (chunksRev : List ByteArray)

/-- Continuation after `recvExact` finishes reading exact byte count from TCP. -/
inductive RecvCont where
  | frameHdr  (sockId : UInt64) (afterFrame : FrameCont)
  | frameBody (sockId : UInt64) (hdr12 : List UInt8) (seq : Seq64) (ctLen : UInt64)
              (afterFrame : FrameCont)

/-- Continuation after closing an upstream TCP socket via `NetCap.closeReq`. -/
inductive CloseCont where
  | reply           (resp : TlsProxyResp)
  | afterFetchClose (totalSize : UInt64) (expectedHash : List UInt8) (chunks : List ByteArray)
  | drainQuit       (restSocks : List UInt64)

/-- Persistent actor state machine for `runPureCryptoProxyActor`.
Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`), matching `ixos_actor_entry`. -/
inductive CryptoProxyState where
  | init
  | waitClientReq   (ctx : CryptoProxyCtx)
  | waitConnectSend (ctx : CryptoProxyCtx) (cont : ConnectCont)
  | waitConnectResp (ctx : CryptoProxyCtx) (cont : ConnectCont)
  | waitSendReq     (ctx : CryptoProxyCtx) (sockId retries : UInt64) (remBytes : List UInt8)
                    (cont : SendCont)
  | waitSendResp    (ctx : CryptoProxyCtx) (sockId retries : UInt64) (remBytes : List UInt8)
                    (cont : SendCont)
  | sendYield       (ctx : CryptoProxyCtx) (sockId retries : UInt64) (remBytes : List UInt8)
                    (cont : SendCont)
  | waitRecvReq     (ctx : CryptoProxyCtx) (sockId need retries : UInt64) (allowEof : Bool)
                    (accRev : List UInt8) (cont : RecvCont)
  | waitRecvResp    (ctx : CryptoProxyCtx) (sockId need retries : UInt64) (allowEof : Bool)
                    (accRev : List UInt8) (cont : RecvCont)
  | recvYield       (ctx : CryptoProxyCtx) (sockId need retries : UInt64) (allowEof : Bool)
                    (accRev : List UInt8) (cont : RecvCont)
  | waitCloseSend   (ctx : CryptoProxyCtx) (cont : CloseCont)
  | waitCloseResp   (ctx : CryptoProxyCtx) (cont : CloseCont)
  | waitStageChunk  (ctx : CryptoProxyCtx) (totalSize : UInt64) (restChunks : List ByteArray)
  | waitStageFinal  (ctx : CryptoProxyCtx) (totalSize : UInt64)
  | waitStageAbort  (ctx : CryptoProxyCtx)
  | waitClientSend  (ctx : CryptoProxyCtx) (quitAfter : Bool)
  | afterQuitLog

private def closeSockWithGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (sockId : UInt64)
    (cont : CloseCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => closeSockWithGo next ctx sockId cont
  | CryptoFuel.stop =>
    CryptoServiceStep.sendUpstream 2 (NetCap.closeReq sockId)
      (CryptoProxyState.waitCloseSend ctx cont)

private def closeSockWith (ctx : CryptoProxyCtx) (sockId : UInt64) (cont : CloseCont) :
    CryptoServiceStep CryptoProxyState :=
  closeSockWithGo CryptoFuel.stop ctx sockId cont

private def drainAndLogGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (socks : List UInt64) :
    CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => drainAndLogGo next ctx socks
  | CryptoFuel.stop =>
    match socks with
    | [] =>
      CryptoServiceStep.log proxyLogTag ctx.framesSealed ctx.admittedModules
        CryptoProxyState.afterQuitLog
    | s :: rest =>
      closeSockWith ctx s (CloseCont.drainQuit rest)

private def drainAndLog (ctx : CryptoProxyCtx) (socks : List UInt64) :
    CryptoServiceStep CryptoProxyState :=
  drainAndLogGo CryptoFuel.stop ctx socks

private def sendNextTcpChunkGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (sockId retries : UInt64)
    (remBytes : List UInt8) (cont : SendCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => sendNextTcpChunkGo next ctx sockId retries remBytes cont
  | CryptoFuel.stop =>
    let (chunk, _) := splitAtU64 maxNetChunkBytes remBytes
    CryptoServiceStep.sendUpstream 2 (NetCap.sendReq sockId (ByteArray.mk chunk.toArray))
      (CryptoProxyState.waitSendReq ctx sockId retries remBytes cont)

private def sendNextTcpChunk (ctx : CryptoProxyCtx) (sockId retries : UInt64)
    (remBytes : List UInt8) (cont : SendCont) : CryptoServiceStep CryptoProxyState :=
  sendNextTcpChunkGo CryptoFuel.stop ctx sockId retries remBytes cont

private def recvNextTcpChunkGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (sockId need retries : UInt64)
    (allowEof : Bool) (accRev : List UInt8) (cont : RecvCont) :
    CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => recvNextTcpChunkGo next ctx sockId need retries allowEof accRev cont
  | CryptoFuel.stop =>
    let ask := if u64Lt maxNetChunkBytes need then maxNetChunkBytes else need
    CryptoServiceStep.sendUpstream 2 (NetCap.recvReq sockId ask)
      (CryptoProxyState.waitRecvReq ctx sockId need retries allowEof accRev cont)

private def recvNextTcpChunk (ctx : CryptoProxyCtx) (sockId need retries : UInt64)
    (allowEof : Bool) (accRev : List UInt8) (cont : RecvCont) :
    CryptoServiceStep CryptoProxyState :=
  recvNextTcpChunkGo CryptoFuel.stop ctx sockId need retries allowEof accRev cont

private def startRecvFrame (ctx : CryptoProxyCtx) (sockId : UInt64) (allowEof : Bool)
    (afterFrame : FrameCont) : CryptoServiceStep CryptoProxyState :=
  recvNextTcpChunk ctx sockId proxyHdrLen 0 allowEof []
    (RecvCont.frameHdr sockId afterFrame)

private def startHandshakeGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (sockId : UInt64)
    (peerBytes : List UInt8) (afterHs : HsCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => startHandshakeGo next ctx sockId peerBytes afterHs
  | CryptoFuel.stop =>
    let helloPt := listApp hsHelloPrefixBytes peerBytes
    let frame   := sealWireFrame sessionKeyC2S hsC2sSeq helloPt
    sendNextTcpChunk ctx sockId 0 frame (SendCont.afterHsHello sockId afterHs)

private def startHandshake (ctx : CryptoProxyCtx) (sockId : UInt64) (peerBytes : List UInt8)
    (afterHs : HsCont) : CryptoServiceStep CryptoProxyState :=
  startHandshakeGo CryptoFuel.stop ctx sockId peerBytes afterHs

private def stageChunksStep (ctx : CryptoProxyCtx) (totalSize : UInt64) :
    List ByteArray → CryptoServiceStep CryptoProxyState
  | [] =>
    CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrIo)
      (CryptoProxyState.waitClientSend ctx false)
  | [last] =>
    CryptoServiceStep.stageCodeChunk last 1
      (CryptoProxyState.waitStageFinal ctx totalSize)
  | c :: rest =>
    CryptoServiceStep.stageCodeChunk c 0
      (CryptoProxyState.waitStageChunk ctx totalSize rest)

private def handleSendDoneGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (cont : SendCont) :
    CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleSendDoneGo next ctx cont
  | CryptoFuel.stop =>
    match cont with
    | SendCont.afterHsHello sockId afterHs =>
      startRecvFrame ctx sockId false (FrameCont.hsAck sockId afterHs)
    | SendCont.afterAppSend connId plainLen =>
      let ctx' :=
        { ctx with
          conns := advanceSessionTx ctx.conns connId
          framesSealed := ctx.framesSealed + 1 }
      CryptoServiceStep.sendClient 1 (TlsProxyResp.okSent plainLen)
        (CryptoProxyState.waitClientSend ctx' false)
    | SendCont.afterFetchReq sockId expectedHash =>
      let ctx' := { ctx with framesSealed := ctx.framesSealed + 1 }
      startRecvFrame ctx' sockId false (FrameCont.fetchMeta sockId expectedHash)

private def handleSendDone (ctx : CryptoProxyCtx) (cont : SendCont) :
    CryptoServiceStep CryptoProxyState :=
  handleSendDoneGo CryptoFuel.stop ctx cont

private def handleSendErrGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (errCode : UInt64)
    (cont : SendCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleSendErrGo next ctx errCode cont
  | CryptoFuel.stop =>
    match cont with
    | SendCont.afterHsHello sockId _ =>
      closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err errCode))
    | SendCont.afterAppSend _ _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err errCode)
        (CryptoProxyState.waitClientSend ctx false)
    | SendCont.afterFetchReq sockId _ =>
      closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err errCode))

private def handleSendErr (ctx : CryptoProxyCtx) (errCode : UInt64) (cont : SendCont) :
    CryptoServiceStep CryptoProxyState :=
  handleSendErrGo CryptoFuel.stop ctx errCode cont

private def handleFrameErrGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (errCode : UInt64)
    (cont : FrameCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleFrameErrGo next ctx errCode cont
  | CryptoFuel.stop =>
    match cont with
    | FrameCont.hsAck sockId _ =>
      closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err errCode))
    | FrameCont.appRecv _ _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err errCode)
        (CryptoProxyState.waitClientSend ctx false)
    | FrameCont.fetchMeta sockId _ =>
      closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err errCode))
    | FrameCont.fetchChunk sockId _ _ _ _ _ =>
      closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err errCode))

private def handleFrameErr (ctx : CryptoProxyCtx) (errCode : UInt64) (cont : FrameCont) :
    CryptoServiceStep CryptoProxyState :=
  handleFrameErrGo CryptoFuel.stop ctx errCode cont

private def handleFrameEof (ctx : CryptoProxyCtx) :
    FrameCont → CryptoServiceStep CryptoProxyState
  | FrameCont.appRecv _ _ =>
    CryptoServiceStep.sendClient 1 (TlsProxyResp.okBytes 1 ByteArray.empty)
      (CryptoProxyState.waitClientSend ctx false)
  | other =>
    handleFrameErr ctx proxyErrIo other

private def handleFrameDataGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (hdr12 : List UInt8)
    (seq : Seq64) (sealed : List UInt8) (cont : FrameCont) : CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleFrameDataGo next ctx hdr12 seq sealed cont
  | CryptoFuel.stop =>
    match cont with
    | FrameCont.hsAck sockId afterHs =>
      if !seq64Eq seq hsS2cSeq then
        closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err proxyErrPerm))
      else
        match aeadOpenFast sessionKeyS2C (encodeNonce96Fast seq) hdr12 sealed with
        | none =>
          closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err proxyErrAcces))
        | some ackPt =>
          if !blake3BytesEq ackPt hsAckBytes then
            closeSockWith ctx sockId (CloseCont.reply (TlsProxyResp.err proxyErrAcces))
          else
            match afterHs with
            | HsCont.forConnect =>
              let cid := ctx.nextConnId
              let sess : CryptoSession :=
                { connId := cid, netSockId := sockId
                  txSeq := seq64Zero, rxSeq := seq64Zero
                  txKey := sessionKeyC2S, rxKey := sessionKeyS2C }
              let ctx' :=
                { ctx with
                  nextConnId := cid + 1
                  sessionsActive := ctx.sessionsActive + 1
                  conns := sess :: ctx.conns }
              CryptoServiceStep.sendClient 1 (TlsProxyResp.okConn cid)
                (CryptoProxyState.waitClientSend ctx' false)
            | HsCont.forFetch pathBytes expectedHash =>
              let reqPt := listApp getModulePrefixBytes pathBytes
              let frame := sealWireFrame sessionKeyC2S seq64Zero reqPt
              sendNextTcpChunk ctx sockId 0 frame (SendCont.afterFetchReq sockId expectedHash)
    | FrameCont.appRecv connId maxLen =>
      match findSession ctx.conns connId with
      | none =>
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrBadf)
          (CryptoProxyState.waitClientSend ctx false)
      | some conn =>
        if !seq64Eq seq conn.rxSeq then
          let ctx' := { ctx with replayRejected := ctx.replayRejected + 1 }
          CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrPerm)
            (CryptoProxyState.waitClientSend ctx' false)
        else
          match aeadOpenFast conn.rxKey (encodeNonce96Fast seq) hdr12 sealed with
          | none =>
            let ctx' := { ctx with tamperRejected := ctx.tamperRejected + 1 }
            CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrAcces)
              (CryptoProxyState.waitClientSend ctx' false)
          | some pt =>
            let (outPt, remPt) := splitAtU64 maxLen pt
            let ctx' :=
              { ctx with
                conns := advanceSessionRxWith ctx.conns connId remPt
                framesOpened := ctx.framesOpened + 1 }
            CryptoServiceStep.sendClient 1 (TlsProxyResp.okBytes 0 (ByteArray.mk outPt.toArray))
              (CryptoProxyState.waitClientSend ctx' false)
    | FrameCont.fetchMeta sockId expectedHash =>
      if !seq64Eq seq seq64Zero then
        let ctx' := { ctx with replayRejected := ctx.replayRejected + 1 }
        closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrPerm))
      else
        match aeadOpenFast sessionKeyS2C (encodeNonce96Fast seq) hdr12 sealed with
        | none =>
          let ctx' := { ctx with tamperRejected := ctx.tamperRejected + 1 }
          closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrAcces))
        | some metaPt =>
          let ctx' := { ctx with framesOpened := ctx.framesOpened + 1 }
          if !u64Eq (listLenU64 metaPt) 8 then
            closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrIo))
          else
            let (szLo, _, r0) := takeU32Le metaPt
            let (szHi, _, _)  := takeU32Le r0
            let totalSize := szLo.toUInt64
            if !u32Eq szHi 0 then
              closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrInval))
            else if u64Eq totalSize 0 then
              closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrNoEnt))
            else if u64Lt proxyMaxModBytes totalSize then
              closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrInval))
            else
              startRecvFrame ctx' sockId false
                (FrameCont.fetchChunk sockId expectedHash (seq64Inc seq64Zero) totalSize 0 [])
    | FrameCont.fetchChunk sockId expectedHash rxSeq totalSize received chunksRev =>
      if !seq64Eq seq rxSeq then
        let ctx' := { ctx with replayRejected := ctx.replayRejected + 1 }
        closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrPerm))
      else
        match aeadOpenFast sessionKeyS2C (encodeNonce96Fast seq) hdr12 sealed with
        | none =>
          let ctx' := { ctx with tamperRejected := ctx.tamperRejected + 1 }
          closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrAcces))
        | some chunkPt =>
          let ctx' := { ctx with framesOpened := ctx.framesOpened + 1 }
          let clen := listLenU64 chunkPt
          if u64Eq clen 0 || u64Lt totalSize (received + clen) then
            closeSockWith ctx' sockId (CloseCont.reply (TlsProxyResp.err proxyErrIo))
          else
            let received' := received + clen
            let chunksRev' := ByteArray.mk chunkPt.toArray :: chunksRev
            if u64Lt received' totalSize then
              startRecvFrame ctx' sockId false
                (FrameCont.fetchChunk sockId expectedHash (seq64Inc rxSeq) totalSize received' chunksRev')
            else
              closeSockWith ctx' sockId
                (CloseCont.afterFetchClose totalSize expectedHash (revAcc [] chunksRev'))

private def handleFrameData (ctx : CryptoProxyCtx) (hdr12 : List UInt8) (seq : Seq64)
    (sealed : List UInt8) (cont : FrameCont) : CryptoServiceStep CryptoProxyState :=
  handleFrameDataGo CryptoFuel.stop ctx hdr12 seq sealed cont

private def handleRecvDone (ctx : CryptoProxyCtx) (data : List UInt8) :
    RecvCont → CryptoServiceStep CryptoProxyState
  | RecvCont.frameHdr sockId afterFrame =>
    let (seq, ctLen) := decodeFrameHdr12 data
    if u64Lt maxNetChunkBytes ctLen then
      handleFrameErr ctx proxyErrInval afterFrame
    else
      recvNextTcpChunk ctx sockId (ctLen + proxyTagLen) 0 false []
        (RecvCont.frameBody sockId data seq ctLen afterFrame)
  | RecvCont.frameBody _ hdr12 seq _ afterFrame =>
    handleFrameData ctx hdr12 seq data afterFrame

private def handleRecvErr (ctx : CryptoProxyCtx) (errCode : UInt64) :
    RecvCont → CryptoServiceStep CryptoProxyState
  | RecvCont.frameHdr _ afterFrame      => handleFrameErr ctx errCode afterFrame
  | RecvCont.frameBody _ _ _ _ afterFrame => handleFrameErr ctx errCode afterFrame

private def handleRecvEof (ctx : CryptoProxyCtx) :
    RecvCont → CryptoServiceStep CryptoProxyState
  | RecvCont.frameHdr _ afterFrame      => handleFrameEof ctx afterFrame
  | RecvCont.frameBody _ _ _ _ afterFrame => handleFrameErr ctx proxyErrConnReset afterFrame

private def handleCloseDoneGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (cont : CloseCont) :
    CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleCloseDoneGo next ctx cont
  | CryptoFuel.stop =>
    match cont with
    | CloseCont.reply resp =>
      CryptoServiceStep.sendClient 1 resp (CryptoProxyState.waitClientSend ctx false)
    | CloseCont.afterFetchClose totalSize expectedHash chunks =>
      if !verifyRemoteModuleHash chunks expectedHash then
        -- Fail closed strictly BEFORE any `stageCodeChunk` call!
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrAcces)
          (CryptoProxyState.waitClientSend ctx false)
      else
        stageChunksStep ctx totalSize chunks
    | CloseCont.drainQuit restSocks =>
      drainAndLog ctx restSocks

private def handleCloseDone (ctx : CryptoProxyCtx) (cont : CloseCont) :
    CryptoServiceStep CryptoProxyState :=
  handleCloseDoneGo CryptoFuel.stop ctx cont

private def handleClientReqGo (f : CryptoFuel) (ctx : CryptoProxyCtx) (req : TlsProxyReq) :
    CryptoServiceStep CryptoProxyState :=
  match f with
  | CryptoFuel.more _ next => handleClientReqGo next ctx req
  | CryptoFuel.stop =>
    match req with
    | TlsProxyReq.connect ip4 port peerName =>
      if !u64Lt (listLenU64 ctx.conns) proxyMaxConns then
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrMfile)
          (CryptoProxyState.waitClientSend ctx false)
      else
        let peerBytes := peerName.toByteArray.data.toList
        if u64Lt 256 (17 + listLenU64 peerBytes) then
          CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrInval)
            (CryptoProxyState.waitClientSend ctx false)
        else
          CryptoServiceStep.sendUpstream 2 (NetCap.tcpConnectReq ip4 port)
            (CryptoProxyState.waitConnectSend ctx (ConnectCont.forSession peerBytes))
    | TlsProxyReq.send connId data =>
      match findSession ctx.conns connId with
      | none =>
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrBadf)
          (CryptoProxyState.waitClientSend ctx false)
      | some conn =>
        if seq64IsExhausted conn.txSeq then
          CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrPerm)
            (CryptoProxyState.waitClientSend ctx false)
        else
          let rawPt := data.data.toList
          let pt    := listTakeU64 maxNetChunkBytes rawPt
          let ptLen := listLenU64 pt
          let frame := sealWireFrame conn.txKey conn.txSeq pt
          sendNextTcpChunk ctx conn.netSockId 0 frame (SendCont.afterAppSend connId ptLen)
    | TlsProxyReq.recv connId maxLen =>
      match findSession ctx.conns connId with
      | none =>
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrBadf)
          (CryptoProxyState.waitClientSend ctx false)
      | some conn =>
        match conn.rxPending with
        | b :: bs =>
          let (outPt, remPt) := splitAtU64 maxLen (b :: bs)
          let ctx' := { ctx with conns := setSessionRxPending ctx.conns connId remPt }
          CryptoServiceStep.sendClient 1 (TlsProxyResp.okBytes 0 (ByteArray.mk outPt.toArray))
            (CryptoProxyState.waitClientSend ctx' false)
        | [] =>
          if seq64IsExhausted conn.rxSeq then
            CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrPerm)
              (CryptoProxyState.waitClientSend ctx false)
          else
            startRecvFrame ctx conn.netSockId true (FrameCont.appRecv connId maxLen)
    | TlsProxyReq.fetchModule ip4 port path expectedHash =>
      let hashBytes := expectedHash.data.toList
      let pathBytes := path.toByteArray.data.toList
      let pathLen   := listLenU64 pathBytes
      if !u64Eq (listLenU64 hashBytes) 32 || u64Eq pathLen 0 || u64Lt 256 (11 + pathLen) then
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrInval)
          (CryptoProxyState.waitClientSend ctx false)
      else
        CryptoServiceStep.sendUpstream 2 (NetCap.tcpConnectReq ip4 port)
          (CryptoProxyState.waitConnectSend ctx (ConnectCont.forFetch pathBytes hashBytes))
    | TlsProxyReq.close connId =>
      match findSession ctx.conns connId with
      | none =>
        CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrBadf)
          (CryptoProxyState.waitClientSend ctx false)
      | some conn =>
        let active' := if u64Lt 0 ctx.sessionsActive then ctx.sessionsActive - 1 else 0
        let ctx' :=
          { ctx with
            sessionsActive := active'
            conns := removeSession ctx.conns connId }
        closeSockWith ctx' conn.netSockId (CloseCont.reply (TlsProxyResp.okUnit 0))
    | TlsProxyReq.stats _ =>
      CryptoServiceStep.sendClient 1
        (TlsProxyResp.okStats ctx.sessionsActive ctx.framesSealed ctx.framesOpened
          ctx.tamperRejected ctx.replayRejected)
        (CryptoProxyState.waitClientSend ctx false)
    | TlsProxyReq.quit code =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.okUnit code)
        (CryptoProxyState.waitClientSend ctx true)

private def handleClientReq (ctx : CryptoProxyCtx) (req : TlsProxyReq) :
    CryptoServiceStep CryptoProxyState :=
  handleClientReqGo CryptoFuel.stop ctx req

/-- **100% Pure-Ix Isolated AEAD + BLAKE3 Crypto Proxy SIP Actor (`runPureCryptoProxyActor`)**:
- `ch0`: `chanRecv TlsProxyReq` (`connect`, `send`, `recv`, `fetchModule`, `close`, `stats`, `quit`)
- `ch1`: `chanSend TlsProxyResp`
- `ch2`: `chanSend NetReq` (attenuated TCP-connect-only `NetCap`)
- `ch3`: `chanRecv NetResp`
- `stageCodeChunk` (`tag 24`): stages BLAKE3-verified remote `.ixsip` chunks into Monitor admission.
Logs `actor-log tag=780 v0=framesSealed v1=admittedModules` on clean `quit` (or client EOF) after
closing any remaining upstream sockets, and exits `0`. -/
def runPureCryptoProxyActor (st : CryptoProxyState) (ev : CryptoProxyEvent) :
    CryptoServiceStep CryptoProxyState :=
  match st with
  | CryptoProxyState.init =>
    CryptoServiceStep.recv 0 (CryptoProxyState.waitClientReq mkInitCtx)
  | CryptoProxyState.waitClientReq ctx =>
    match ev with
    | CryptoProxyEvent.okObj req _ =>
      handleClientReq ctx req
    | _ =>
      let socks := collectSockIds ctx.conns
      let ctx' := { ctx with sessionsActive := 0, conns := [] }
      drainAndLog ctx' socks
  | CryptoProxyState.waitConnectSend ctx cont =>
    match ev with
    | CryptoProxyEvent.okWord _ =>
      CryptoServiceStep.recv 3 (CryptoProxyState.waitConnectResp ctx cont)
    | _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrIo)
        (CryptoProxyState.waitClientSend ctx false)
  | CryptoProxyState.waitConnectResp ctx cont =>
    match ev with
    | CryptoProxyEvent.okReply (NetResp.okSocket sockId _ _) _ =>
      match cont with
      | ConnectCont.forSession peerBytes =>
        startHandshake ctx sockId peerBytes HsCont.forConnect
      | ConnectCont.forFetch pathBytes expectedHash =>
        startHandshake ctx sockId moduleServerPeerBytes (HsCont.forFetch pathBytes expectedHash)
    | CryptoProxyEvent.okReply (NetResp.err e) _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err e)
        (CryptoProxyState.waitClientSend ctx false)
    | _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrIo)
        (CryptoProxyState.waitClientSend ctx false)
  | CryptoProxyState.waitSendReq ctx sockId retries remBytes cont =>
    match ev with
    | CryptoProxyEvent.okWord _ =>
      CryptoServiceStep.recv 3 (CryptoProxyState.waitSendResp ctx sockId retries remBytes cont)
    | _ =>
      handleSendErr ctx proxyErrIo cont
  | CryptoProxyState.waitSendResp ctx sockId retries remBytes cont =>
    match ev with
    | CryptoProxyEvent.okReply (NetResp.okSent written) _ =>
      if u64Eq written 0 then
        handleSendErr ctx proxyErrIo cont
      else
        let (_, tail) := splitAtU64 written remBytes
        match tail with
        | [] => handleSendDone ctx cont
        | b :: bs =>
          if u64Lt retries proxyMaxPollIters then
            sendNextTcpChunk ctx sockId (retries + 1) (b :: bs) cont
          else
            handleSendErr ctx proxyErrTimedOut cont
    | CryptoProxyEvent.okReply (NetResp.err e) _ =>
      if u64Eq e IxOS.Net.errAgain && u64Lt retries proxyMaxPollIters then
        CryptoServiceStep.yield (CryptoProxyState.sendYield ctx sockId (retries + 1) remBytes cont)
      else
        let ec := if u64Eq e IxOS.Net.errAgain then proxyErrTimedOut else e
        handleSendErr ctx ec cont
    | _ =>
      handleSendErr ctx proxyErrIo cont
  | CryptoProxyState.sendYield ctx sockId retries remBytes cont =>
    sendNextTcpChunk ctx sockId retries remBytes cont
  | CryptoProxyState.waitRecvReq ctx sockId need retries allowEof accRev cont =>
    match ev with
    | CryptoProxyEvent.okWord _ =>
      CryptoServiceStep.recv 3
        (CryptoProxyState.waitRecvResp ctx sockId need retries allowEof accRev cont)
    | _ =>
      handleRecvErr ctx proxyErrIo cont
  | CryptoProxyState.waitRecvResp ctx sockId need retries allowEof accRev cont =>
    match ev with
    | CryptoProxyEvent.okReply (NetResp.okBytes eof data) _ =>
      let gotList := listTakeU64 need data.data.toList
      let gotLen  := listLenU64 gotList
      let accRev' := pushBytesRev accRev gotList
      let need'   := need - gotLen
      if u64Eq need' 0 then
        handleRecvDone ctx (revAcc [] accRev') cont
      else if !u64Eq eof 0 then
        match accRev' with
        | [] =>
          if allowEof then handleRecvEof ctx cont
          else handleRecvErr ctx proxyErrConnReset cont
        | _ :: _ =>
          handleRecvErr ctx proxyErrConnReset cont
      else if u64Lt retries proxyMaxPollIters then
        if u64Eq gotLen 0 then
          CryptoServiceStep.yield
            (CryptoProxyState.recvYield ctx sockId need' (retries + 1) allowEof accRev' cont)
        else
          recvNextTcpChunk ctx sockId need' (retries + 1) allowEof accRev' cont
      else
        handleRecvErr ctx proxyErrTimedOut cont
    | CryptoProxyEvent.okReply (NetResp.err e) _ =>
      if u64Eq e IxOS.Net.errAgain && u64Lt retries proxyMaxPollIters then
        CryptoServiceStep.yield
          (CryptoProxyState.recvYield ctx sockId need (retries + 1) allowEof accRev cont)
      else
        let ec := if u64Eq e IxOS.Net.errAgain then proxyErrTimedOut else e
        handleRecvErr ctx ec cont
    | _ =>
      handleRecvErr ctx proxyErrIo cont
  | CryptoProxyState.recvYield ctx sockId need retries allowEof accRev cont =>
    recvNextTcpChunk ctx sockId need retries allowEof accRev cont
  | CryptoProxyState.waitCloseSend ctx cont =>
    match ev with
    | CryptoProxyEvent.okWord _ =>
      CryptoServiceStep.recv 3 (CryptoProxyState.waitCloseResp ctx cont)
    | _ =>
      handleCloseDone ctx cont
  | CryptoProxyState.waitCloseResp ctx cont =>
    handleCloseDone ctx cont
  | CryptoProxyState.waitStageChunk ctx totalSize restChunks =>
    match ev with
    | CryptoProxyEvent.okWord _ =>
      stageChunksStep ctx totalSize restChunks
    | _ =>
      CryptoServiceStep.stageCodeChunk ByteArray.empty 2 (CryptoProxyState.waitStageAbort ctx)
  | CryptoProxyState.waitStageFinal ctx totalSize =>
    match ev with
    | CryptoProxyEvent.okWord codeId =>
      let ctx' := { ctx with admittedModules := ctx.admittedModules + 1 }
      CryptoServiceStep.sendClient 1 (TlsProxyResp.okModule codeId totalSize)
        (CryptoProxyState.waitClientSend ctx' false)
    | _ =>
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrIo)
        (CryptoProxyState.waitClientSend ctx false)
  | CryptoProxyState.waitStageAbort ctx =>
    CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrIo)
      (CryptoProxyState.waitClientSend ctx false)
  | CryptoProxyState.waitClientSend ctx quitAfter =>
    if quitAfter then
      let socks := collectSockIds ctx.conns
      let ctx' := { ctx with sessionsActive := 0, conns := [] }
      drainAndLog ctx' socks
    else
      match ev with
      | CryptoProxyEvent.okWord _ =>
        CryptoServiceStep.recv 0 (CryptoProxyState.waitClientReq ctx)
      | _ =>
        let socks := collectSockIds ctx.conns
        let ctx' := { ctx with sessionsActive := 0, conns := [] }
        drainAndLog ctx' socks
  | CryptoProxyState.afterQuitLog =>
    CryptoServiceStep.exit 0

/-! ## 7. Machine-Checked Soundness, RFC 8439 Vector & Security Theorems -/

/-! ### 7.1 Basic List / Word Helper Lemmas -/

private theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAcc]
  | cons x rest ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

private theorem appRev_eq {α : Type} (xs ys : List α) :
    appRev xs ys = xs.reverse ++ ys := by
  induction xs generalizing ys with
  | nil => simp [appRev]
  | cons x rest ih => simp [appRev, ih, List.reverse_cons, List.append_assoc]

private theorem listApp_eq_append {α : Type} (xs ys : List α) :
    listApp xs ys = xs ++ ys := by
  simp [listApp, appRev_eq, revAcc_eq]

private theorem u32Eq_true_iff (a b : UInt32) : u32Eq a b = true ↔ a = b := by
  unfold u32Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have hz : a ^^^ b = 0 := UInt32.toNat_inj.mp hx
      have hbv : a.toBitVec ^^^ b.toBitVec = 0#32 := by
        simpa [UInt32.toBitVec_xor] using congrArg UInt32.toBitVec hz
      apply UInt32.toBitVec_inj.mp
      calc a.toBitVec
          = (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec := by
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        _ = 0#32 ^^^ b.toBitVec := by rw [hbv]
        _ = b.toBitVec := BitVec.zero_xor
    | succ _ =>
      rw [hx] at h
      cases h
  · rintro rfl
    have hz : (a ^^^ a).toNat = 0 := by
      have h0 : a ^^^ a = 0 := UInt32.toBitVec_inj.mp (by simp)
      rw [h0]; rfl
    rw [hz]

private theorem seq64Eq_true_iff (a b : Seq64) : seq64Eq a b = true ↔ a = b := by
  cases a; cases b
  simp only [seq64Eq, Bool.and_eq_true, u32Eq_true_iff, Seq64.mk.injEq]

private theorem u64Eq_true_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have hz : a ^^^ b = 0 := UInt64.toNat_inj.mp hx
      have hbv : a.toBitVec ^^^ b.toBitVec = 0#64 := by
        simpa [UInt64.toBitVec_xor] using congrArg UInt64.toBitVec hz
      apply UInt64.toBitVec_inj.mp
      calc a.toBitVec
          = (a.toBitVec ^^^ b.toBitVec) ^^^ b.toBitVec := by
              rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        _ = 0#64 ^^^ b.toBitVec := by rw [hbv]
        _ = b.toBitVec := BitVec.zero_xor
    | succ _ =>
      rw [hx] at h
      cases h
  · rintro rfl
    have hz : (a ^^^ a).toNat = 0 := by
      have h0 : a ^^^ a = 0 := UInt64.toBitVec_inj.mp (by simp)
      rw [h0]; rfl
    rw [hz]

/-! ### 7.2 Output Length, ChaCha20 Involutivity & Universal AEAD Roundtrip -/

/-- Exact 64-byte output length of `chacha20BlockFast`. -/
theorem chacha20BlockFast_length (key : List UInt8) (counter : UInt32) (nonce : List UInt8) :
    (chacha20BlockFast key counter nonce).length = 64 := rfl

/-- Exact 16-byte output length of `poly1305Finish`. -/
theorem poly1305Finish_length (st : Poly1305State) : (poly1305Finish st).length = 16 := rfl

/-- Exact 16-byte output length of `poly1305MacFast`. -/
theorem poly1305MacFast_length (otk msg : List UInt8) : (poly1305MacFast otk msg).length = 16 := rfl

/-- Exact 16-byte output length of `aeadComputeTagFast`. -/
theorem aeadComputeTagFast_length (key nonce aad ct : List UInt8) :
    (aeadComputeTagFast key nonce aad ct).length = 16 := rfl

private theorem xorWithKsRev_eq (acc bs ks : List UInt8) :
    xorWithKsRev acc bs ks =
      ((IxOS.NetCrypto.xorBytes bs ks).reverse ++ acc, bs.drop ks.length) := by
  induction bs generalizing acc ks with
  | nil =>
    cases ks <;> simp [xorWithKsRev, IxOS.NetCrypto.xorBytes]
  | cons b bs ih =>
    cases ks with
    | nil => simp [xorWithKsRev, IxOS.NetCrypto.xorBytes]
    | cons k ks =>
      simp only [xorWithKsRev, IxOS.NetCrypto.xorBytes, List.length_cons, List.drop_succ_cons,
        List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih ((b ^^^ k) :: acc) ks

private theorem uint8_xor_cancel_fast (x k : UInt8) : (x ^^^ k) ^^^ k = x := by
  apply UInt8.toBitVec_inj.mp
  simp [UInt8.toBitVec_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem xorBytes_len_le (xs ks : List UInt8) (h : xs.length ≤ ks.length) :
    (IxOS.NetCrypto.xorBytes xs ks).length = xs.length := by
  induction xs generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      simp only [IxOS.NetCrypto.xorBytes, List.length_cons] at h ⊢
      rw [ih ks (by omega)]

private theorem xorBytes_take_eq (xs ks : List UInt8) :
    IxOS.NetCrypto.xorBytes (xs.take ks.length) ks = IxOS.NetCrypto.xorBytes xs ks := by
  induction xs generalizing ks with
  | nil => cases ks <;> rfl
  | cons x xs ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [List.length_cons, List.take_succ_cons, IxOS.NetCrypto.xorBytes]
      rw [ih ks]

private theorem xorBytes_cancel_le (xs ks : List UInt8) (h : xs.length ≤ ks.length) :
    IxOS.NetCrypto.xorBytes (IxOS.NetCrypto.xorBytes xs ks) ks = xs := by
  induction xs generalizing ks with
  | nil => rfl
  | cons x xs ih =>
    cases ks with
    | nil => simp at h
    | cons k ks =>
      simp only [IxOS.NetCrypto.xorBytes, uint8_xor_cancel_fast]
      simp only [List.length_cons] at h
      rw [ih ks (by omega)]

private theorem chacha20XorFastGo_eq (key nonce : List UInt8) (ctr : UInt32)
    (acc input fuel : List UInt8) (hfuel : input.length ≤ fuel.length) :
    chacha20XorFastGo key nonce ctr acc input fuel =
      acc.reverse ++ chacha20XorFastGo key nonce ctr [] input fuel := by
  induction fuel generalizing ctr acc input with
  | nil =>
    simp [chacha20XorFastGo, revAcc_eq]
  | cons _ frest ih =>
    cases input with
    | nil => simp [chacha20XorFastGo, revAcc_eq]
    | cons b bs =>
      have hdrop : (bs.drop 63).length ≤ frest.length := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      have h1 := ih (ctr + 1) ((IxOS.NetCrypto.xorBytes (b :: bs) (chacha20BlockFast key ctr nonce)).reverse ++ acc) (bs.drop 63) hdrop
      have h2 := ih (ctr + 1) (IxOS.NetCrypto.xorBytes (b :: bs) (chacha20BlockFast key ctr nonce)).reverse (bs.drop 63) hdrop
      simp only [chacha20XorFastGo, xorWithKsRev_eq, chacha20BlockFast_length, List.append_nil,
        List.drop_succ_cons]
      rw [h1, h2]
      simp [List.reverse_append, List.append_assoc]

private theorem chacha20XorFastGo_length (key nonce : List UInt8) (ctr : UInt32)
    (input fuel : List UInt8) (hfuel : input.length ≤ fuel.length) :
    (chacha20XorFastGo key nonce ctr [] input fuel).length = input.length := by
  induction fuel generalizing ctr input with
  | nil =>
    cases input with
    | nil => rfl
    | cons _ _ => simp at hfuel
  | cons _ frest ih =>
    cases input with
    | nil => rfl
    | cons b bs =>
      have hdrop : ((b :: bs).drop 64).length ≤ frest.length := by
        simp only [List.length_drop, List.length_cons] at hfuel ⊢
        omega
      simp only [chacha20XorFastGo, xorWithKsRev_eq, chacha20BlockFast_length, List.append_nil]
      rw [chacha20XorFastGo_eq key nonce (ctr + 1) _ ((b :: bs).drop 64) frest hdrop]
      simp only [List.length_append, List.length_reverse, ih (ctr + 1) ((b :: bs).drop 64) hdrop]
      have hks : (chacha20BlockFast key ctr nonce).length = 64 := chacha20BlockFast_length _ _ _
      have htakeLe : ((b :: bs).take 64).length ≤ (chacha20BlockFast key ctr nonce).length := by
        rw [hks, List.length_take]; omega
      have hxEq : IxOS.NetCrypto.xorBytes (b :: bs) (chacha20BlockFast key ctr nonce) =
          IxOS.NetCrypto.xorBytes ((b :: bs).take 64) (chacha20BlockFast key ctr nonce) := by
        rw [← hks, xorBytes_take_eq]
      rw [hxEq, xorBytes_len_le _ _ htakeLe, List.length_take, List.length_drop]
      omega

/-- `chacha20XorFast` preserves exact byte length for all keys, counters, nonces, and inputs. -/
theorem chacha20XorFast_length (key : List UInt8) (counter : UInt32) (nonce pt : List UInt8) :
    (chacha20XorFast key counter nonce pt).length = pt.length :=
  chacha20XorFastGo_length key nonce counter pt pt (Nat.le_refl _)

private theorem chacha20XorFastGo_involutive (key nonce : List UInt8) (ctr : UInt32)
    (input fuel1 fuel2 : List UInt8)
    (h1 : input.length ≤ fuel1.length) (h2 : input.length ≤ fuel2.length) :
    chacha20XorFastGo key nonce ctr []
      (chacha20XorFastGo key nonce ctr [] input fuel1) fuel2 = input := by
  induction fuel1 generalizing ctr input fuel2 with
  | nil =>
    cases input with
    | nil => cases fuel2 <;> rfl
    | cons _ _ => simp at h1
  | cons u1 f1 ih =>
    cases input with
    | nil => cases fuel2 <;> rfl
    | cons b bs =>
      cases fuel2 with
      | nil => simp at h2
      | cons u2 f2 =>
        have hdrop1 : ((b :: bs).drop 64).length ≤ f1.length := by
          simp only [List.length_drop, List.length_cons] at h1 ⊢; omega
        have hdrop2 : ((b :: bs).drop 64).length ≤ f2.length := by
          simp only [List.length_drop, List.length_cons] at h2 ⊢; omega
        let ks := chacha20BlockFast key ctr nonce
        have hks : ks.length = 64 := chacha20BlockFast_length _ _ _
        let chunk := (b :: bs).take 64
        let rest  := (b :: bs).drop 64
        let encChunk := IxOS.NetCrypto.xorBytes chunk ks
        let encRest  := chacha20XorFastGo key nonce (ctr + 1) [] rest f1
        have hchunkLe : chunk.length ≤ ks.length := by
          change ((b :: bs).take 64).length ≤ ks.length
          rw [hks, List.length_take]; omega
        have hencChunkLen : encChunk.length = chunk.length := xorBytes_len_le chunk ks hchunkLe
        have hxEq : IxOS.NetCrypto.xorBytes (b :: bs) ks = encChunk := by
          change IxOS.NetCrypto.xorBytes (b :: bs) ks =
            IxOS.NetCrypto.xorBytes ((b :: bs).take 64) ks
          rw [← hks, xorBytes_take_eq]
        have hstep1 :
            chacha20XorFastGo key nonce ctr [] (b :: bs) (u1 :: f1) = encChunk ++ encRest := by
          simp only [chacha20XorFastGo, xorWithKsRev_eq, chacha20BlockFast_length, List.append_nil]
          rw [chacha20XorFastGo_eq key nonce (ctr + 1) _ rest f1 hdrop1, List.reverse_reverse]
          exact congrArg (· ++ encRest) hxEq
        rw [hstep1]
        have hchunkPos : 0 < chunk.length := by
          change 0 < ((b :: bs).take 64).length
          rw [List.length_take, List.length_cons]; omega
        obtain ⟨c, cs, hccs⟩ : ∃ c cs, encChunk ++ encRest = c :: cs := by
          cases hsp : encChunk ++ encRest with
          | nil =>
            have h0 : (encChunk ++ encRest).length = 0 := by rw [hsp]; rfl
            rw [List.length_append] at h0; omega
          | cons c cs => exact ⟨c, cs, rfl⟩
        rw [hccs]
        simp only [chacha20XorFastGo, xorWithKsRev_eq, chacha20BlockFast_length, List.append_nil]
        rw [← hccs]
        have hencDropLen : ((encChunk ++ encRest).drop 64).length ≤ f2.length := by
          have hencRestLen : encRest.length = rest.length :=
            chacha20XorFastGo_length key nonce (ctr + 1) rest f1 hdrop1
          have htot : (encChunk ++ encRest).length = (b :: bs).length := by
            rw [List.length_append, hencChunkLen, hencRestLen]
            change ((b :: bs).take 64).length + ((b :: bs).drop 64).length = (b :: bs).length
            rw [List.length_take, List.length_drop]; omega
          rw [List.length_drop, htot]
          simp only [List.length_cons] at h2 ⊢; omega
        rw [chacha20XorFastGo_eq key nonce (ctr + 1) _ ((encChunk ++ encRest).drop 64) f2
              hencDropLen, List.reverse_reverse]
        have hxEq2 :
            IxOS.NetCrypto.xorBytes (encChunk ++ encRest) ks =
              IxOS.NetCrypto.xorBytes ((encChunk ++ encRest).take 64) ks := by
          rw [← hks, xorBytes_take_eq]
        rw [hxEq2]
        by_cases hle64 : (b :: bs).length ≤ 64
        · have hrestNil : rest = [] := List.drop_eq_nil_of_le hle64
          have hencRestNil : encRest = [] := by
            change chacha20XorFastGo key nonce (ctr + 1) [] rest f1 = []
            rw [hrestNil]; cases f1 <;> rfl
          have hchunkEq : chunk = b :: bs := List.take_of_length_le hle64
          have hencLe : encChunk.length ≤ 64 := by rw [hencChunkLen, hchunkEq]; exact hle64
          rw [hencRestNil, List.append_nil, List.take_of_length_le hencLe,
              List.drop_eq_nil_of_le hencLe]
          have hnil2 : chacha20XorFastGo key nonce (ctr + 1) [] [] f2 = [] := by cases f2 <;> rfl
          rw [hnil2, List.append_nil, xorBytes_cancel_le chunk ks hchunkLe, hchunkEq]
        · have hchunk64 : chunk.length = 64 := by
            change ((b :: bs).take 64).length = 64
            rw [List.length_take]; omega
          have henc64 : encChunk.length = 64 := by omega
          have htake : (encChunk ++ encRest).take 64 = encChunk := by
            rw [← henc64, List.take_left]
          have hdrop : (encChunk ++ encRest).drop 64 = encRest := by
            rw [← henc64, List.drop_left]
          rw [htake, hdrop, xorBytes_cancel_le chunk ks hchunkLe,
              ih (ctr + 1) rest f2 hdrop1 hdrop2]
          exact List.take_append_drop 64 (b :: bs)

/-- **Universal ChaCha20 Fast Involutivity (`chacha20XorFast_involutive`)**:
applying `chacha20XorFast` twice with the same `(key, counter, nonce)` recovers the exact
plaintext for all keys, counters, nonces, and arbitrary-length plaintexts. -/
theorem chacha20XorFast_involutive (key : List UInt8) (counter : UInt32) (nonce pt : List UInt8) :
    chacha20XorFast key counter nonce (chacha20XorFast key counter nonce pt) = pt := by
  unfold chacha20XorFast
  have hlen : (chacha20XorFastGo key nonce counter [] pt pt).length = pt.length :=
    chacha20XorFastGo_length key nonce counter pt pt (Nat.le_refl _)
  exact chacha20XorFastGo_involutive key nonce counter pt pt
    (chacha20XorFastGo key nonce counter [] pt pt) (Nat.le_refl _) (by omega)

private theorem splitLast16_append (ct tag : List UInt8) (htag : tag.length = 16) :
    splitLast16 (ct ++ tag) = some (ct, tag) := by
  match tag, htag with
  | [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15], _ =>
    unfold splitLast16 splitLast16Go
    rw [revAcc_eq, List.reverse_append]
    simp [revAcc_eq]

/-- **Universal Zero-`NatLib` AEAD Seal/Open Roundtrip (`aeadOpenFast_aeadSealFast`)**:
for ALL keys, nonces, AADs, and arbitrary-length plaintexts, `aeadOpenFast` recovers the exact
plaintext sealed by `aeadSealFast`. -/
theorem aeadOpenFast_aeadSealFast (key nonce aad pt : List UInt8) :
    aeadOpenFast key nonce aad (aeadSealFast key nonce aad pt) = some pt := by
  unfold aeadOpenFast aeadOpenFastGo aeadSealFast aeadSealFastGo
  rw [listApp_eq_append, splitLast16_append _ _ (aeadComputeTagFast_length _ _ _ _)]
  simp only [(blake3BytesEq_iff _ _).mpr rfl, ↓reduceIte]
  exact congrArg some (chacha20XorFast_involutive key 1 nonce pt)

/-! ### 7.3 RFC 8439 Official Test Vectors (Agreeing Bit-for-Bit with `IxOS.NetCrypto`) -/

/-- **RFC 8439 §2.3.2 ChaCha20 Block Test Vector (`chacha20BlockFast_rfc8439_vector`)**:
verifies that zero-`NatLib` `chacha20BlockFast` reproduces the exact 64-byte RFC 8439 §2.3.2
block output AND agrees bit-for-bit with `IxOS.NetCrypto.chacha20Block`. -/
theorem chacha20BlockFast_rfc8439_vector :
    chacha20BlockFast rfc8439BlockTestKey 1 rfc8439BlockTestNonce = rfc8439BlockTestExpected ∧
    chacha20BlockFast rfc8439BlockTestKey 1 rfc8439BlockTestNonce =
      IxOS.NetCrypto.chacha20Block rfc8439BlockTestKey 1 rfc8439BlockTestNonce := by
  have h1 : chacha20BlockFast rfc8439BlockTestKey 1 rfc8439BlockTestNonce =
      rfc8439BlockTestExpected := by decide +kernel
  exact ⟨h1, h1.trans chacha20Block_rfc8439_vector.symm⟩

/-- **RFC 8439 §2.5.2 Poly1305 Test Vector (`poly1305MacFast_rfc8439_vector`)**:
verifies that zero-`NatLib` 5×26-bit limb `poly1305MacFast` reproduces the exact 16-byte
RFC 8439 §2.5.2 Poly1305 tag AND agrees bit-for-bit with `IxOS.NetCrypto.poly1305Mac`. -/
theorem poly1305MacFast_rfc8439_vector :
    poly1305MacFast rfc8439PolyTestOtk rfc8439PolyTestMsg = rfc8439PolyTestExpected ∧
    poly1305MacFast rfc8439PolyTestOtk rfc8439PolyTestMsg =
      IxOS.NetCrypto.poly1305Mac rfc8439PolyTestOtk rfc8439PolyTestMsg := by
  have h1 : poly1305MacFast rfc8439PolyTestOtk rfc8439PolyTestMsg =
      rfc8439PolyTestExpected := by decide +kernel
  exact ⟨h1, h1.trans poly1305Mac_rfc8439_vector.symm⟩

/-- **RFC 8439 §2.8.2 "Sunscreen" AEAD Test Vector (`aeadFast_rfc8439_sunscreen_vector`)**:
verifies BOTH seal and open on the official 114-byte RFC 8439 §2.8.2 vector AND proves exact
bit-for-bit agreement with `IxOS.NetCrypto.aeadSeal` and `IxOS.NetCrypto.aeadOpen`. -/
theorem aeadFast_rfc8439_sunscreen_vector :
    aeadSealFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      rfc8439SunscreenPlaintext =
      rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag ∧
    aeadOpenFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      (rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag) =
      some rfc8439SunscreenPlaintext ∧
    aeadSealFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      rfc8439SunscreenPlaintext =
      IxOS.NetCrypto.aeadSeal rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
        rfc8439SunscreenPlaintext ∧
    aeadOpenFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
      (rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag) =
      IxOS.NetCrypto.aeadOpen rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
        (rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag) := by
  have hseal :
      aeadSealFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
        rfc8439SunscreenPlaintext =
        rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag := by
    decide +kernel
  have hopen :
      aeadOpenFast rfc8439SunscreenKey rfc8439SunscreenNonce rfc8439SunscreenAad
        (rfc8439SunscreenCiphertext ++ rfc8439SunscreenTag) =
        some rfc8439SunscreenPlaintext := by
    rw [← hseal]
    exact aeadOpenFast_aeadSealFast _ _ _ _
  have href := aead_rfc8439_sunscreen_vector
  exact ⟨hseal, hopen, hseal.trans href.1.symm, hopen.trans href.2.symm⟩

/-! ### 7.4 Tamper Rejection, Replay Rejection, Monotonic Nonce & Pre-Admission Hash Pinning -/

/-- **Universal Fail-Closed Tag-Tamper Rejection (`aeadFast_rejects_tampered_tag`)**:
flipping any bit (`mask ≠ 0`, e.g., `mask = 1`) at any byte `idx < 16` of a valid 16-byte
Poly1305 tag causes `aeadOpenFast` to fail closed (`none`) without releasing plaintext, for ALL
keys, nonces, AADs, and arbitrary-length plaintexts. -/
theorem aeadFast_rejects_tampered_tag (key nonce aad pt : List UInt8)
    (idx : Nat) (mask : UInt8) (hidx : idx < 16) (hmask : mask ≠ 0) :
    let ct  := chacha20XorFast key 1 nonce pt
    let tag := aeadComputeTagFast key nonce aad ct
    let badTag := tag.set idx ((getByteD tag idx) ^^^ mask)
    aeadOpenFast key nonce aad (ct ++ badTag) = none := by
  intro ct tag badTag
  have htagLen : tag.length = 16 := aeadComputeTagFast_length key nonce aad ct
  have hbadLen : badTag.length = 16 := by
    change (tag.set idx ((getByteD tag idx) ^^^ mask)).length = 16
    rw [List.length_set, htagLen]
  unfold aeadOpenFast aeadOpenFastGo
  rw [splitLast16_append ct badTag hbadLen]
  have hne : badTag ≠ tag := by
    intro heq
    have hgetIdx : ∀ (xs : List UInt8) (i : Nat), i < xs.length →
        xs[i]? = some (getByteD xs i) := by
      intro xs
      induction xs with
      | nil => intro i hi; simp at hi
      | cons x xs ih =>
        intro i hi
        cases i with
        | zero => rfl
        | succ k =>
          simp only [List.length_cons] at hi
          exact ih k (by omega)
    have hbadAt : badTag[idx]? = some ((getByteD tag idx) ^^^ mask) := by
      change (tag.set idx ((getByteD tag idx) ^^^ mask))[idx]? = some ((getByteD tag idx) ^^^ mask)
      rw [List.getElem?_set_self (by omega)]
    have htagAt : tag[idx]? = some (getByteD tag idx) := hgetIdx tag idx (by omega)
    rw [heq, htagAt] at hbadAt
    injection hbadAt with hbyte
    have hzero : mask = 0 := by
      have hx : (getByteD tag idx) ^^^ ((getByteD tag idx) ^^^ mask) =
          (getByteD tag idx) ^^^ (getByteD tag idx) := congrArg (getByteD tag idx ^^^ ·) hbyte.symm
      apply UInt8.toBitVec_inj.mp
      have hbv := congrArg UInt8.toBitVec hx
      simp only [UInt8.toBitVec_xor, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hbv
      exact hbv
    exact hmask hzero
  have hfalse : blake3BytesEq badTag tag = false := by
    cases h : blake3BytesEq badTag tag with
    | false => rfl
    | true => exact absurd ((blake3BytesEq_iff badTag tag).mp h) hne
  change (if blake3BytesEq badTag tag then some (chacha20XorFast key 1 nonce ct) else none) = none
  simp [hfalse]

private theorem pushBytesRev_eq (acc xs : List UInt8) :
    pushBytesRev acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [pushBytesRev]
  | cons x rest ih => simp [pushBytesRev, ih, List.reverse_cons, List.append_assoc]

private theorem listLenU64Go_toNat_of_lt {α : Type} (acc : UInt64) (xs : List α)
    (h : acc.toNat + xs.length < 2 ^ 64) :
    (listLenU64Go acc xs).toNat = acc.toNat + xs.length := by
  induction xs generalizing acc with
  | nil => simp [listLenU64Go]
  | cons _ rest ih =>
    simp only [List.length_cons] at h ⊢
    have h1 : (acc + 1).toNat = acc.toNat + 1 := by
      rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
    simp only [listLenU64Go]
    rw [ih (acc + 1) (by omega), h1]
    omega

private theorem listLenU64_toNat_of_lt {α : Type} (xs : List α) (h : xs.length < 2 ^ 64) :
    (listLenU64 xs).toNat = xs.length := by
  unfold listLenU64
  rw [listLenU64Go_toNat_of_lt 0 xs (by simpa using h)]
  simp

private theorem splitAtU64Rev_eq {α : Type} (n : UInt64) (acc xs : List α) :
    splitAtU64Rev n acc xs = ((xs.take n.toNat).reverse ++ acc, xs.drop n.toNat) := by
  induction xs generalizing n acc with
  | nil => simp [splitAtU64Rev]
  | cons x rest ih =>
    unfold splitAtU64Rev
    by_cases hn : n = 0
    · subst hn
      simp [(u64Eq_true_iff 0 0).mpr rfl]
    · have hfalse : u64Eq n 0 = false := by
        cases h : u64Eq n 0 with
        | false => rfl
        | true => exact absurd ((u64Eq_true_iff n 0).mp h) hn
      have hpos : 0 < n.toNat := by
        have hne : n.toNat ≠ 0 := fun hz => hn (UInt64.toNat_inj.mp hz)
        omega
      have hsub : (n - 1).toNat = n.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr hpos)]
        simp
      obtain ⟨m, hm⟩ : ∃ m, n.toNat = m + 1 := ⟨n.toNat - 1, by omega⟩
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, ih, hsub, hm, Nat.add_sub_cancel,
        List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]

private theorem splitAtU64_eq {α : Type} (n : UInt64) (xs : List α) :
    splitAtU64 n xs = (xs.take n.toNat, xs.drop n.toNat) := by
  simp [splitAtU64, splitAtU64Rev_eq, revAcc_eq]

private theorem listTakeU64_eq_take {α : Type} (n : UInt64) (xs : List α) :
    listTakeU64 n xs = xs.take n.toNat := by
  simp [listTakeU64, splitAtU64_eq]

private theorem findSession_advanceSessionTx_eq (conns : List CryptoSession) (conn : CryptoSession)
    (hfind : findSession conns conn.connId = some conn) :
    findSession (advanceSessionTx conns conn.connId) conn.connId =
      some { conn with txSeq := seq64Inc conn.txSeq } := by
  unfold findSession at hfind ⊢
  cases hz : u64Eq conn.connId 0 with
  | true => simp [hz] at hfind
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
    induction conns with
    | nil => simp [findSession.go] at hfind
    | cons c rest ih =>
      simp only [findSession.go] at hfind
      cases heq : u64Eq c.connId conn.connId with
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        simp [advanceSessionTx, heq, findSession.go]
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfind
        simp only [advanceSessionTx, heq, Bool.false_eq_true, ↓reduceIte, findSession.go]
        exact ih hfind

private theorem findSession_advanceSessionRxWith_eq (conns : List CryptoSession)
    (conn : CryptoSession) (pending : List UInt8)
    (hfind : findSession conns conn.connId = some conn) :
    findSession (advanceSessionRxWith conns conn.connId pending) conn.connId =
      some { conn with rxSeq := seq64Inc conn.rxSeq, rxPending := pending } := by
  unfold findSession at hfind ⊢
  cases hz : u64Eq conn.connId 0 with
  | true => simp [hz] at hfind
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
    induction conns with
    | nil => simp [findSession.go] at hfind
    | cons c rest ih =>
      simp only [findSession.go] at hfind
      cases heq : u64Eq c.connId conn.connId with
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        simp [advanceSessionRxWith, heq, findSession.go]
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfind
        simp only [advanceSessionRxWith, heq, Bool.false_eq_true, ↓reduceIte, findSession.go]
        exact ih hfind

private theorem findSession_setSessionRxPending_eq (conns : List CryptoSession)
    (conn : CryptoSession) (pending : List UInt8)
    (hfind : findSession conns conn.connId = some conn) :
    findSession (setSessionRxPending conns conn.connId pending) conn.connId =
      some { conn with rxPending := pending } := by
  unfold findSession at hfind ⊢
  cases hz : u64Eq conn.connId 0 with
  | true => simp [hz] at hfind
  | false =>
    simp only [hz, Bool.false_eq_true, ↓reduceIte] at hfind ⊢
    induction conns with
    | nil => simp [findSession.go] at hfind
    | cons c rest ih =>
      simp only [findSession.go] at hfind
      cases heq : u64Eq c.connId conn.connId with
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at hfind
        subst hfind
        simp [setSessionRxPending, heq, findSession.go]
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at hfind
        simp only [setSessionRxPending, heq, Bool.false_eq_true, ↓reduceIte, findSession.go]
        exact ih hfind

private theorem concatByteArraysRev_eq (acc : List UInt8) (chunks : List ByteArray) :
    concatByteArraysRev acc chunks =
      (chunks.flatMap fun c => c.data.toList).reverse ++ acc := by
  induction chunks generalizing acc with
  | nil => simp [concatByteArraysRev]
  | cons c rest ih =>
    simp only [concatByteArraysRev, pushBytesRev_eq, ih, List.flatMap_cons,
      List.reverse_append, List.append_assoc]

private theorem concatByteArraysToList_eq_flatMap (chunks : List ByteArray) :
    concatByteArraysToList chunks = chunks.flatMap (fun c => c.data.toList) := by
  simp [concatByteArraysToList, revAcc_eq, concatByteArraysRev_eq]

/-- **Wrong-Nonce / Replayed-Sequence Rejection (`aeadFast_rejects_wrong_nonce_replay`)**:
1. Cryptographic level: sealing a frame under `(sessionKeyS2C, seq = 0)` opens cleanly at `seq = 0`,
   but replaying that exact sealed payload under the incremented sequence `seq = 1` returns `none`;
2. Actor level: for ANY session whose expected `conn.rxSeq ≠ seq`, delivering a frame with wire
   sequence `seq` immediately rejects with `TlsProxyResp.err proxyErrPerm` (`1`), increments
   `replayRejected`, and leaves `ctx.conns` (and `conn.rxSeq`) completely unmodified. -/
theorem aeadFast_rejects_wrong_nonce_replay :
    (let hdr0 := encodeFrameHdr12 seq64Zero 4
     let sealed0 := aeadSealFast sessionKeyS2C (encodeNonce96Fast seq64Zero) hdr0 replayTestPt
     aeadOpenFast sessionKeyS2C (encodeNonce96Fast seq64Zero) hdr0 sealed0 = some replayTestPt ∧
     aeadOpenFast sessionKeyS2C (encodeNonce96Fast (seq64Inc seq64Zero)) hdr0 sealed0 = none) ∧
    (∀ (ctx : CryptoProxyCtx) (conn : CryptoSession) (sockId maxLen ctLen : UInt64)
       (hdr12 sealed : List UInt8) (seq : Seq64),
      sealed.length < 2 ^ 64 →
      findSession ctx.conns conn.connId = some conn →
      seq ≠ conn.rxSeq →
      runPureCryptoProxyActor
        (CryptoProxyState.waitRecvResp ctx sockId (listLenU64 sealed) 0 false []
          (RecvCont.frameBody sockId hdr12 seq ctLen (FrameCont.appRecv conn.connId maxLen)))
        (CryptoProxyEvent.okReply (NetResp.okBytes 0 (ByteArray.mk sealed.toArray)) 0) =
      CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrPerm)
        (CryptoProxyState.waitClientSend
          { ctx with replayRejected := ctx.replayRejected + 1 } false)) := by
  constructor
  · refine ⟨aeadOpenFast_aeadSealFast _ _ _ _, ?_⟩
    decide +kernel
  · intro ctx conn sockId maxLen ctLen hdr12 sealed seq hbound hfind hne
    have htake : listTakeU64 (listLenU64 sealed) sealed = sealed := by
      rw [listTakeU64_eq_take, listLenU64_toNat_of_lt sealed hbound, List.take_length]
    have hsub0 : listLenU64 sealed - listLenU64 sealed = 0 := UInt64.sub_self _
    have hseqFalse : seq64Eq seq conn.rxSeq = false := by
      cases h : seq64Eq seq conn.rxSeq with
      | false => rfl
      | true => exact absurd ((seq64Eq_true_iff seq conn.rxSeq).mp h) hne
    unfold runPureCryptoProxyActor
    dsimp only
    simp only [htake, hsub0, (u64Eq_true_iff 0 0).mpr rfl, ↓reduceIte,
      handleRecvDone, handleFrameData, handleFrameDataGo, hfind, hseqFalse, Bool.not_false]

/-! ### 7.5 Monotonic Nonce Progression & Fail-Closed Remote Hash Pinning -/

/-- **Monotonic Nonce Step (`cryptoSession_monotonic_nonce_step`)**:
Directly on the executed `runPureCryptoProxyActor`:
1. Completing an outbound `send` advances the session's `txSeq` to `seq64Inc conn.txSeq` and
   increments `framesSealed` by `1`;
2. Authenticating an inbound `recv` frame with `seq = conn.rxSeq` advances the session's `rxSeq`
   to `seq64Inc conn.rxSeq` and increments `framesOpened` by `1`. -/
theorem cryptoSession_monotonic_nonce_step
    (ctx : CryptoProxyCtx) (conn : CryptoSession) (sockId plainLen maxLen ctLen : UInt64)
    (hdr12 pt : List UInt8)
    (hfind : findSession ctx.conns conn.connId = some conn)
    (hptBound : pt.length + 16 < 2 ^ 64) :
    (∀ (rem : List UInt8),
      0 < rem.length →
      rem.length < 2 ^ 64 →
      ∃ ctx',
        runPureCryptoProxyActor
          (CryptoProxyState.waitSendResp ctx sockId 0 rem
            (SendCont.afterAppSend conn.connId plainLen))
          (CryptoProxyEvent.okReply (NetResp.okSent (listLenU64 rem)) 0) =
        CryptoServiceStep.sendClient 1 (TlsProxyResp.okSent plainLen)
          (CryptoProxyState.waitClientSend ctx' false) ∧
        findSession ctx'.conns conn.connId = some { conn with txSeq := seq64Inc conn.txSeq } ∧
        ctx'.framesSealed = ctx.framesSealed + 1) ∧
    (let sealed := aeadSealFast conn.rxKey (encodeNonce96Fast conn.rxSeq) hdr12 pt
     ∃ ctx',
       runPureCryptoProxyActor
         (CryptoProxyState.waitRecvResp ctx sockId (listLenU64 sealed) 0 false []
           (RecvCont.frameBody sockId hdr12 conn.rxSeq ctLen (FrameCont.appRecv conn.connId maxLen)))
         (CryptoProxyEvent.okReply (NetResp.okBytes 0 (ByteArray.mk sealed.toArray)) 0) =
       CryptoServiceStep.sendClient 1
         (TlsProxyResp.okBytes 0 (ByteArray.mk (listTakeU64 maxLen pt).toArray))
         (CryptoProxyState.waitClientSend ctx' false) ∧
       findSession ctx'.conns conn.connId =
         some { conn with rxSeq := seq64Inc conn.rxSeq, rxPending := pt.drop maxLen.toNat } ∧
       ctx'.framesOpened = ctx.framesOpened + 1) := by
  constructor
  · intro rem hpos hlt
    refine ⟨{ ctx with
                conns := advanceSessionTx ctx.conns conn.connId
                framesSealed := ctx.framesSealed + 1 }, ?_,
            findSession_advanceSessionTx_eq ctx.conns conn hfind, rfl⟩
    have hne0 : listLenU64 rem ≠ 0 := by
      intro hz
      have h0 : (listLenU64 rem).toNat = 0 := by rw [hz]; rfl
      rw [listLenU64_toNat_of_lt rem hlt] at h0
      omega
    have hu64False : u64Eq (listLenU64 rem) 0 = false := by
      cases h : u64Eq (listLenU64 rem) 0 with
      | false => rfl
      | true => exact absurd ((u64Eq_true_iff _ _).mp h) hne0
    have hdropNil : rem.drop (listLenU64 rem).toNat = [] := by
      rw [listLenU64_toNat_of_lt rem hlt, List.drop_length]
    unfold runPureCryptoProxyActor
    dsimp only
    rw [hu64False]
    simp only [Bool.false_eq_true, ↓reduceIte, splitAtU64_eq, hdropNil, handleSendDone,
      handleSendDoneGo]
  · intro sealed
    have hsealedLen : sealed.length = pt.length + 16 := by
      change (aeadSealFast conn.rxKey (encodeNonce96Fast conn.rxSeq) hdr12 pt).length = pt.length + 16
      unfold aeadSealFast aeadSealFastGo
      rw [listApp_eq_append, List.length_append, chacha20XorFast_length, aeadComputeTagFast_length]
    have hsealedLt : sealed.length < 2 ^ 64 := by omega
    have htake : listTakeU64 (listLenU64 sealed) sealed = sealed := by
      rw [listTakeU64_eq_take, listLenU64_toNat_of_lt sealed hsealedLt, List.take_length]
    have hsub0 : listLenU64 sealed - listLenU64 sealed = 0 := UInt64.sub_self _
    refine ⟨{ ctx with
                conns := advanceSessionRxWith ctx.conns conn.connId (pt.drop maxLen.toNat)
                framesOpened := ctx.framesOpened + 1 }, ?_,
            findSession_advanceSessionRxWith_eq ctx.conns conn (pt.drop maxLen.toNat) hfind, rfl⟩
    unfold runPureCryptoProxyActor
    dsimp only
    simp only [htake, hsub0, (u64Eq_true_iff 0 0).mpr rfl, ↓reduceIte,
      pushBytesRev_eq, revAcc_eq, List.append_nil, List.reverse_reverse,
      handleRecvDone, handleFrameData, handleFrameDataGo, hfind, (seq64Eq_true_iff _ _).mpr rfl,
      Bool.not_true, Bool.false_eq_true]
    change (match aeadOpenFast conn.rxKey (encodeNonce96Fast conn.rxSeq) hdr12
        (aeadSealFast conn.rxKey (encodeNonce96Fast conn.rxSeq) hdr12 pt) with
      | none => _
      | some dec => _) = _
    rw [aeadOpenFast_aeadSealFast]
    simp [splitAtU64_eq, listTakeU64_eq_take]

/-- **Zero-Truncation Buffered `appRecv` Remainder Theorem (`cryptoSession_appRecv_buffers_remainder`):**
when an authenticated frame delivers `pt` larger than `maxLen`, the first `appRecv` returns
`pt.take maxLen.toNat` and buffers the exact tail `pt.drop maxLen.toNat` in `rxPending`, and
a subsequent `TlsProxyReq.recv` with `maxLen2 ≥ (pt.drop maxLen.toNat).length` returns the
buffered remainder verbatim with zero dropped bytes and clears `rxPending`. -/
theorem cryptoSession_appRecv_buffers_remainder
    (ctx : CryptoProxyCtx) (conn : CryptoSession) (maxLen2 : UInt64)
    (rem : List UInt8) (b : UInt8) (bs : List UInt8)
    (hrem : rem = b :: bs)
    (hfind : findSession ctx.conns conn.connId = some { conn with rxPending := rem })
    (hfit : rem.length ≤ maxLen2.toNat) :
    ∃ ctx',
      runPureCryptoProxyActor (CryptoProxyState.waitClientReq ctx)
        (CryptoProxyEvent.okObj (TlsProxyReq.recv conn.connId maxLen2) 0) =
      CryptoServiceStep.sendClient 1 (TlsProxyResp.okBytes 0 (ByteArray.mk rem.toArray))
        (CryptoProxyState.waitClientSend ctx' false) ∧
      findSession ctx'.conns conn.connId = some { conn with rxPending := [] } := by
  refine ⟨{ ctx with conns := setSessionRxPending ctx.conns conn.connId [] }, ?_, ?_⟩
  · subst hrem
    unfold runPureCryptoProxyActor handleClientReq handleClientReqGo
    simp only [hfind, splitAtU64_eq, List.take_of_length_le hfit, List.drop_eq_nil_of_le hfit]
  · exact findSession_setSessionRxPending_eq ctx.conns { conn with rxPending := rem } [] hfind

/-- **Pre-Admission Fail-Closed Remote Hash Pin Enforcement (`cryptoFetch_rejects_hash_mismatch`)**:
Directly on the executed `runPureCryptoProxyActor`: whenever the remote `.ixsip` chunks assemble
to bytes whose pure-Ix `IxOS.NetBlake3.blake3HashList` differs from `expectedHash`, the actor
immediately replies `TlsProxyResp.err proxyErrAcces` (`13`) on `ch1` and NEVER invokes
`CryptoServiceStep.stageCodeChunk`. -/
theorem cryptoFetch_rejects_hash_mismatch
    (ctx : CryptoProxyCtx) (totalSize : UInt64)
    (expectedHash : List UInt8) (chunks : List ByteArray) (ev : CryptoProxyEvent)
    (hmismatch : blake3HashList (concatByteArraysToList chunks) ≠ expectedHash) :
    runPureCryptoProxyActor
      (CryptoProxyState.waitCloseResp ctx
        (CloseCont.afterFetchClose totalSize expectedHash chunks))
      ev =
    CryptoServiceStep.sendClient 1 (TlsProxyResp.err proxyErrAcces)
      (CryptoProxyState.waitClientSend ctx false) := by
  have hfalse : verifyRemoteModuleHash chunks expectedHash = false := by
    unfold verifyRemoteModuleHash
    rw [blake3HashChunks_eq_blake3HashList, ← concatByteArraysToList_eq_flatMap]
    cases h : blake3BytesEq (blake3HashList (concatByteArraysToList chunks)) expectedHash with
    | false => rfl
    | true => exact absurd ((blake3BytesEq_iff _ _).mp h) hmismatch
  simp [runPureCryptoProxyActor, handleCloseDone, handleCloseDoneGo, hfalse]

/-- **Clean Quit Protocol (`runPureCryptoProxyActor_quit_logs_and_exits`)**:
receiving `TlsProxyReq.quit code` replies `okUnit code` on `ch1`, drains open sockets (when
none remain, logs `actor-log tag=780 v0=framesSealed v1=admittedModules`), and exits `0`. -/
theorem runPureCryptoProxyActor_quit_logs_and_exits
    (ctx : CryptoProxyCtx) (code info : UInt64) (hempty : ctx.conns = []) :
    runPureCryptoProxyActor (CryptoProxyState.waitClientReq ctx)
      (CryptoProxyEvent.okObj (TlsProxyReq.quit code) info) =
    CryptoServiceStep.sendClient 1 (TlsProxyResp.okUnit code)
      (CryptoProxyState.waitClientSend ctx true) ∧
    runPureCryptoProxyActor (CryptoProxyState.waitClientSend ctx true)
      (CryptoProxyEvent.okWord 0) =
    CryptoServiceStep.log proxyLogTag ctx.framesSealed ctx.admittedModules
      CryptoProxyState.afterQuitLog ∧
    runPureCryptoProxyActor CryptoProxyState.afterQuitLog CryptoProxyEvent.init =
    CryptoServiceStep.exit 0 := by
  refine ⟨rfl, ?_, rfl⟩
  simp [runPureCryptoProxyActor, hempty, collectSockIds, drainAndLog, drainAndLogGo]

end IxOS.NetCryptoActor
