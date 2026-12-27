import IxOS.Fs
import IxOS.Abi
import IxOS.Net
import IxOS.NetDns
import IxOS.NetResolver

/-!
# `IxOS.NetDnsActor` — 100% Pure-Ix Isolated RFC 1035 DNS Resolver SIP (`IxCC`-Compilable)

Replaces the C `dns_resolver_sip.c` with a 100% pure-Ix (`Init`-only, universe-0, zero-`NatLib`)
persistent actor compiled directly via `ix-compile` -> `ixcc compile --ixos --replay-only` ->
`ixos-compile pack` into a native x86-64 `.ixsip`.

## Architecture & Capability Confinement
- **Dual-Protocol Service Actor ABI (`DualServiceEvent` / `DualServiceStep`)**:
  Matches `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..7` / `stepTag 0..9`):
  - `ch0 = chanRecv DnsResolveReq` (`38ba00a1...`) -> `recv 0` delivers `okObj` (`evTag = 2`)
  - `ch1 = chanSend DnsResolveResp` (`4aff945a...`) -> `sendClient 1` (`tag = 3`)
  - `ch2 = chanSend NetReq` (`dc9234b9...`) -> `sendUpstream 2` (`tag = 9`)
  - `ch3 = chanRecv NetResp` (`224b5dd6...`) -> `recv 3` delivers `okReply` (`evTag = 4`)
  - Optional startup `StreamConfig.file "<upstreamPort>"` (`evTag = 5`) configures the
    loopback upstream DNS port; otherwise defaults to `127.0.0.1:15353`.
- **Zero-`NatLib` RFC 1035 Wire Codec (`encodeDnsQueryWire`, `decodeDnsRespWire`)**:
  Encodes standard recursive (`RD = 1`, `QDCOUNT = 1`, `QCLASS = IN`) `A` (`1`) and `AAAA` (`28`)
  queries validating RFC 1035 label lengths (`1..63`) and wire length (`≤ 255`), and decodes
  untrusted wire responses with strict backward-pointer-monotonic compression-loop defense
  (`ptr < cur ∧ ptr < minJumpBound ∧ ptr < pktLen`), rejecting self-loops, mutual pointer loops,
  forward/out-of-bounds pointers, reserved `0x40`/`0x80` label tags, overlong names (`> 255`),
  and invalid `A`/`AAAA` RDLENGTHs (`≠ 4` / `≠ 16`) with `DnsWireParseResult.badPacket`.
- **Verified Bounded TTL Cache (`IxDnsCache`)**:
  Bounded to `16` entries keyed by ASCII-case-insensitive `(name, isV6)` with monotonic logical
  tick counter (`tick`), `lookupFresh`, `insertCap`, and `flush`. Cache hits reply immediately
  with `fromCache := 1` and zero upstream UDP traffic.
- **Per-Query Ephemeral UDP Lifecycle**:
  Every cache miss opens a fresh loopback UDP socket (`udpBind 127.0.0.1:0`), sends the RFC 1035
  query, polls `udpRecvFrom` (yielding cooperatively on `errAgain = 11` up to `dnsMaxRecvRetries`),
  closes the socket unconditionally on success or failure (zero socket leaks), caches valid
  answers with `ttl > 0`, and replies on `ch1`. Clean `quit` logs `actor-log tag=760 v0=hits
  v1=misses` and exits `0`.

Zero `sorry`, zero `partial`, zero `unsafe`, zero `native_decide`; all theorems depend
exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace IxOS.NetDnsActor

open IxOS.Fs
open IxOS.Abi
open IxOS.Net
open IxOS.NetResolver

/-! ## 1. Dual-Protocol Service Actor ABI (`DualServiceEvent` / `DualServiceStep`) -/

/-- Dual-protocol service actor event matching `IxOS/tender/tender.c` `ixos_actor_entry`
(`evTag 0..7`, matching `IxOS.Steward.CapActorEvent` tag-for-tag):
- `recv 0` delivers `okObj (obj : Req)` (`evTag = 2`)
- `recv 3` (or `recv 1`) delivers `okReply (rep : UResp)` (`evTag = 4`)
- startup `cfg=` frozen `StreamConfig` delivers `okCfg (cfg : StreamConfig)` (`evTag = 5`) -/
inductive DualServiceEvent (Req UResp : Type) where
  | init
  | okWord    (val : UInt64)
  | okObj     (obj : Req) (info : UInt64)
  | err       (code : UInt64)
  | okReply   (rep : UResp) (info : UInt64)
  | okCfg     (cfg : StreamConfig) (info : UInt64)
  | okBytes   (bs : ByteArray) (info : UInt64)
  | okCatResp (resp : CatalogResp) (info : UInt64)

/-- Dual-protocol service actor step matching `IxOS/tender/tender.c` `ixos_actor_entry`
(`tag 0..9`, matching `IxOS.Steward.CapActorStep` tag-for-tag):
- `sendClient` (`tag 3`): sends `Resp` on client response channel (`ch1`)
- `sendUpstream` (`tag 9`): sends `UReq` on upstream capability channel (`ch2`) -/
inductive DualServiceStep (S Resp UReq : Type) where
  | exit         (code : UInt64)
  | yield        (next : S)
  | log          (code v0 v1 : UInt64) (next : S)
  | sendClient   (chanIdx : UInt64) (val : Resp) (next : S)
  | sendOwned    (chanIdx : UInt64) (val : Resp) (next : S)
  | recv         (chanIdx : UInt64) (next : S)
  | callWord     (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen   (slotIdx : UInt64) (val : UReq) (retOwned : UInt64) (next : S)
  | callOwned    (slotIdx : UInt64) (val : UReq) (retOwned : UInt64) (next : S)
  | sendUpstream (chanIdx : UInt64) (val : UReq) (next : S)

/-- Specialized event type for the pure-Ix isolated DNS resolver SIP. -/
abbrev DnsResolverEvent := DualServiceEvent DnsResolveReq NetResp

/-- Specialized step type for the pure-Ix isolated DNS resolver SIP. -/
abbrev DnsResolverStep (S : Type) := DualServiceStep S DnsResolveResp NetReq

/-! ## 2. Zero-`NatLib` `UInt64`/`UInt8`/`List` Primitives & Non-Nat-Shaped Structural Fuel -/

/-- RFC 1035 DNS QTYPE / QCLASS and resolver protocol constants. -/
def dnsQtypeA              : UInt64 := 1
def dnsQtypeAAAA           : UInt64 := 28
def dnsClassIn             : UInt64 := 1
def dnsCacheMaxEntries     : UInt64 := 16
def defaultUpstreamDnsIp   : UInt64 := ipv4Loopback
def defaultUpstreamDnsPort : UInt64 := 15353
def dnsMaxRecvRetries      : UInt64 := 40000
def dnsErrNoEnt            : UInt64 := 2
def dnsErrIo               : UInt64 := 5
def dnsErrTimedOut         : UInt64 := 110
def dnsLogTag              : UInt64 := 760

/-- Non-Nat-shaped 2-constructor structural fuel (the dummy `UInt64` field prevents `IxCC`
from recognizing `DnsFuel` as `Nat` and lowering `match` to `natPred`). -/
private inductive DnsFuel where
  | stop
  | step (dummy : UInt64) (next : DnsFuel)

private def dnsFuel4 (tail : DnsFuel) : DnsFuel :=
  .step 0 (.step 0 (.step 0 (.step 0 tail)))

private def dnsFuel16 (tail : DnsFuel) : DnsFuel :=
  dnsFuel4 (dnsFuel4 (dnsFuel4 (dnsFuel4 tail)))

private def dnsFuel64 (tail : DnsFuel) : DnsFuel :=
  dnsFuel16 (dnsFuel16 (dnsFuel16 (dnsFuel16 tail)))

private def dnsFuel256 : DnsFuel :=
  dnsFuel64 (dnsFuel64 (dnsFuel64 (dnsFuel64 .stop)))

/-- Branchless `UInt64` `≤` for `< 2^63` words (zero `NatLib`). -/
def u64Le (a b : UInt64) : Bool :=
  u64Lt a b || u64Eq a b

/-- Branchless `Bool` equality (zero `NatLib`, zero typeclass lowering). -/
private def boolEq : Bool → Bool → Bool
  | true, true   => true
  | false, false => true
  | _, _         => false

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

private def listDropU64 {α : Type} (n : UInt64) : List α → List α
  | []      => []
  | x :: xs => if u64Eq n 0 then x :: xs else listDropU64 (n - 1) xs

private def listTakeRevU64 {α : Type} (n : UInt64) (acc : List α) : List α → List α
  | []      => acc
  | x :: xs => if u64Eq n 0 then acc else listTakeRevU64 (n - 1) (x :: acc) xs

/-- Tail-recursive `take` bounded by `n : UInt64` (zero `NatLib`). -/
def listTakeU64 {α : Type} (n : UInt64) (xs : List α) : List α :=
  revAcc [] (listTakeRevU64 n [] xs)

/-- Convert uppercase ASCII `'A'..'Z'` (`65..90`) to lowercase `'a'..'z'` (`97..122`)
using branchless `IxOS.Fs.u64Lt` (zero `NatLib`). -/
def asciiLowerByte (b : UInt8) : UInt8 :=
  let n := b.toUInt64
  if u64Lt 64 n && u64Lt n 91 then b + 32 else b

private def bytesEqLower : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    if u8Eq (asciiLowerByte a) (asciiLowerByte b) then bytesEqLower as bs else false
  | _, _ => false

/-- Case-insensitive RFC 1035 ASCII domain-name equality over UTF-8 bytes (zero `NatLib`). -/
def dnsNameEq (a b : String) : Bool :=
  bytesEqLower a.toByteArray.data.toList b.toByteArray.data.toList

private def parsePortGo (acc : UInt64) : List UInt8 → Option UInt64
  | [] => some acc
  | b :: rest =>
    let n := b.toUInt64
    if u64Lt 47 n && u64Lt n 58 then
      let next := acc * 10 + (n - 48)
      if u64Lt next 65536 then parsePortGo next rest else none
    else
      none

/-- Parse a non-empty decimal UDP port string (`1..65535`) using pure `UInt64` arithmetic. -/
def parsePortU64 (s : String) : Option UInt64 :=
  match s.toByteArray.data.toList with
  | [] => none
  | bs =>
    match parsePortGo 0 bs with
    | some p => if u64Eq p 0 then none else some p
    | none   => none

/-! ## 3. Pure-Ix Zero-`NatLib` RFC 1035 DNS Wire Codec -/

/-- Result of decoding an untrusted RFC 1035 DNS wire response packet. -/
inductive DnsWireParseResult where
  | okA       (ip4 ttl : UInt64)
  | okAAAA    (ip6a ip6b ip6c ip6d ttl : UInt64)
  | nxdomain
  | badPacket
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq, Repr

/-- Encode dotted ASCII domain name bytes into reversed uncompressed RFC 1035 label bytes
(terminating `0x00` at the head of the returned reversed list). Validates every label has
length `1..63`, rejects empty/NUL/leading-dot/double-dot inputs, and enforces uncompressed
wire length `≤ 255`. -/
private def encodeDnsLabelsRev (curLabelRev : List UInt8) (curLen wireLen : UInt64)
    (outRev : List UInt8) : List UInt8 → Option (List UInt8)
  | [] =>
    if u64Eq curLen 0 then
      -- Only valid if we already emitted at least one label (e.g. trailing FQDN dot)
      if u64Lt 0 wireLen && u64Le (wireLen + 1) 255 then
        some ((0 : UInt8) :: outRev)
      else
        none
    else if u64Lt curLen 64 && u64Le (wireLen + 1 + curLen + 1) 255 then
      let outRev' := listApp curLabelRev (curLen.toUInt8 :: outRev)
      some ((0 : UInt8) :: outRev')
    else
      none
  | b :: rest =>
    if u8Eq b 46 then -- '.'
      if u64Lt 0 curLen && u64Lt curLen 64 && u64Lt (wireLen + 1 + curLen) 255 then
        let outRev' := listApp curLabelRev (curLen.toUInt8 :: outRev)
        encodeDnsLabelsRev [] 0 (wireLen + 1 + curLen) outRev' rest
      else
        none
    else if u8Eq b 0 then
      none
    else if u64Lt curLen 63 then
      encodeDnsLabelsRev (b :: curLabelRev) (curLen + 1) wireLen outRev rest
    else
      none

/-- Pure-Ix zero-`NatLib` RFC 1035 standard recursive DNS query encoder (`RD = 1`, `QDCOUNT = 1`,
`QCLASS = 1 (IN)`). Accepts `qtype = 1 (A)` or `qtype = 28 (AAAA)`, validates every dotted label
is `1..63` octets and total uncompressed wire QNAME length is `≤ 255`, and fails closed (`none`)
on malformed names or unsupported `qtype`. -/
def encodeDnsQueryWire (txId : UInt64) (qname : String) (qtype : UInt64) : Option ByteArray :=
  if !(u64Eq qtype dnsQtypeA || u64Eq qtype dnsQtypeAAAA) then
    none
  else
    let hdrRev : List UInt8 :=
      [ (0 : UInt8), (0 : UInt8)                 -- ARCOUNT = 0
      , (0 : UInt8), (0 : UInt8)                 -- NSCOUNT = 0
      , (0 : UInt8), (0 : UInt8)                 -- ANCOUNT = 0
      , (1 : UInt8), (0 : UInt8)                 -- QDCOUNT = 1
      , (0 : UInt8), (1 : UInt8)                 -- FLAGS   = 0x0100 (RD = 1)
      , (txId &&& 0xFF).toUInt8
      , ((txId >>> 8) &&& 0xFF).toUInt8 ]
    match encodeDnsLabelsRev [] 0 0 hdrRev qname.toByteArray.data.toList with
    | none => none
    | some nameRev =>
      let fullRev : List UInt8 :=
        (1 : UInt8) :: (0 : UInt8) ::            -- QCLASS = 1 (IN)
        (qtype &&& 0xFF).toUInt8 ::
        ((qtype >>> 8) &&& 0xFF).toUInt8 ::
        nameRev
      some (ByteArray.mk (revAcc [] fullRev).toArray)

private def readBe16Step : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: rest =>
    some (((b0.toUInt64 <<< 8) ||| b1.toUInt64), rest)
  | _ => none

private def readBe32Step : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    some (((b0.toUInt64 <<< 24) ||| (b1.toUInt64 <<< 16) |||
           (b2.toUInt64 <<< 8)  |||  b3.toUInt64), rest)
  | _ => none

private structure DnsHdr where
  txId    : UInt64
  flags   : UInt64
  qdCount : UInt64
  anCount : UInt64

private def readDnsHdrFromList (bs : List UInt8) : Option DnsHdr :=
  match readBe16Step bs with
  | none => none
  | some (txId, bs1) =>
    match readBe16Step bs1 with
    | none => none
    | some (flags, bs2) =>
      match readBe16Step bs2 with
      | none => none
      | some (qdCount, bs3) =>
        match readBe16Step bs3 with
        | none => none
        | some (anCount, bs4) =>
          match readBe16Step bs4 with
          | none => none
          | some (_, bs5) =>
            match readBe16Step bs5 with
            | none => none
            | some (_, _) => some { txId, flags, qdCount, anCount }

private structure RrHdr where
  rtype  : UInt64
  rclass : UInt64
  ttl    : UInt64
  rdlen  : UInt64
  rdata  : List UInt8

private def readRrHdrAt (pkt : List UInt8) (off : UInt64) : Option RrHdr :=
  match readBe16Step (listDropU64 off pkt) with
  | none => none
  | some (rtype, bs1) =>
    match readBe16Step bs1 with
    | none => none
    | some (rclass, bs2) =>
      match readBe32Step bs2 with
      | none => none
      | some (ttl, bs3) =>
        match readBe16Step bs3 with
        | none => none
        | some (rdlen, rdata) => some { rtype, rclass, ttl, rdlen, rdata }

private structure Ipv6Lanes where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

private def readIpv6FromList (bs : List UInt8) : Option Ipv6Lanes :=
  match readBe32Step bs with
  | none => none
  | some (a, bs1) =>
    match readBe32Step bs1 with
    | none => none
    | some (b, bs2) =>
      match readBe32Step bs2 with
      | none => none
      | some (c, bs3) =>
        match readBe32Step bs3 with
        | none => none
        | some (d, _) => some { a, b, c, d }

private inductive NameSkipStep where
  | err
  | done (nextOff : UInt64)
  | cont (cur wireLen minJumpBound : UInt64) (savedNext : Option UInt64)

/-- Single step of strict backward-pointer-monotonic RFC 1035 §4.1.4 name skipping:
- On compression pointer `0xC0`, requires `ptr < pktLen ∧ ptr < cur ∧ ptr < minJumpBound`
  and tightens `minJumpBound := ptr` so self-loops, mutual 2-node loops, label-then-backpointer
  cycles, forward pointers, and OOB pointers all fail closed;
- Rejects reserved label tags `0x40` and `0x80`;
- Enforces the RFC 1035 255-octet uncompressed wire-length bound. -/
private def skipDnsNameOne (pkt : List UInt8) (pktLen cur wireLen minJumpBound : UInt64)
    (savedNext : Option UInt64) : NameSkipStep :=
  if !u64Lt cur pktLen then
    NameSkipStep.err
  else
    match listDropU64 cur pkt with
    | [] => NameSkipStep.err
    | b0 :: rest =>
      let b0u := b0.toUInt64
      let tag := b0u &&& 0xC0
      if u64Eq tag 0xC0 then
        match rest with
        | [] => NameSkipStep.err
        | b1 :: _ =>
          let ptr := ((b0u &&& 0x3F) <<< 8) ||| b1.toUInt64
          if u64Lt ptr pktLen && u64Lt ptr cur && u64Lt ptr minJumpBound then
            let savedNext' :=
              match savedNext with
              | some off => some off
              | none     => some (cur + 2)
            NameSkipStep.cont ptr wireLen ptr savedNext'
          else
            NameSkipStep.err
      else if !u64Eq tag 0 then
        NameSkipStep.err
      else if u64Eq b0u 0 then
        if u64Le (wireLen + 1) 255 then
          match savedNext with
          | some off => NameSkipStep.done off
          | none     => NameSkipStep.done (cur + 1)
        else
          NameSkipStep.err
      else
        let step := 1 + b0u
        if u64Le step (pktLen - cur) && u64Lt (wireLen + step) 255 then
          NameSkipStep.cont (cur + step) (wireLen + step) minJumpBound savedNext
        else
          NameSkipStep.err

private def skipDnsNameLoop (pkt : List UInt8) (pktLen : UInt64) :
    DnsFuel → UInt64 → UInt64 → UInt64 → Option UInt64 → Option UInt64
  | .stop, _, _, _, _ => none
  | .step _ rest, cur, wireLen, minJumpBound, savedNext =>
    match skipDnsNameOne pkt pktLen cur wireLen minJumpBound savedNext with
    | NameSkipStep.err => none
    | NameSkipStep.done nextOff => some nextOff
    | NameSkipStep.cont c w m s => skipDnsNameLoop pkt pktLen rest c w m s

/-- Skip a (possibly pointer-compressed) RFC 1035 domain name at `offset` in `pkt` (up to
`256` steps, pure structural recursion, zero `NatLib`), returning the byte offset immediately
following the name in the wire stream or `none` on any malformed encoding, reserved tag,
wire-length overflow, or compression pointer cycle. -/
def skipDnsNameSafe (pkt : List UInt8) (pktLen offset : UInt64) : Option UInt64 :=
  skipDnsNameLoop pkt pktLen dnsFuel256 offset 0 offset none

private def skipQuestionsLoop (pkt : List UInt8) (pktLen : UInt64) :
    DnsFuel → UInt64 → UInt64 → Option UInt64
  | .stop, pos, rem => if u64Eq rem 0 then some pos else none
  | .step _ rest, pos, rem =>
    if u64Eq rem 0 then
      some pos
    else
      match skipDnsNameSafe pkt pktLen pos with
      | none => none
      | some nextOff =>
        if u64Le nextOff pktLen && u64Le 4 (pktLen - nextOff) then
          skipQuestionsLoop pkt pktLen rest (nextOff + 4) (rem - 1)
        else
          none

private def skipQuestions (pkt : List UInt8) (pktLen pos qdCount : UInt64) : Option UInt64 :=
  skipQuestionsLoop pkt pktLen dnsFuel256 pos qdCount

private inductive FoundAnswer where
  | none
  | foundA    (ip4 ttl : UInt64)
  | foundAAAA (ip6a ip6b ip6c ip6d ttl : UInt64)

private inductive AnsScanStep where
  | err
  | done (found : FoundAnswer)
  | cont (pos rem : UInt64) (found : FoundAnswer)

private def scanAnswerOne (pkt : List UInt8) (pktLen expectedQtype pos rem : UInt64)
    (found : FoundAnswer) : AnsScanStep :=
  match skipDnsNameSafe pkt pktLen pos with
  | none => AnsScanStep.err
  | some nextOff =>
    if !u64Le nextOff pktLen || !u64Le 10 (pktLen - nextOff) then
      AnsScanStep.err
    else
      match readRrHdrAt pkt nextOff with
      | none => AnsScanStep.err
      | some rr =>
        let rdataOff := nextOff + 10
        if !u64Le rr.rdlen (pktLen - rdataOff) then
          AnsScanStep.err
        else
          let nextPos := rdataOff + rr.rdlen
          let rem' := rem - 1
          if u64Eq rr.rclass dnsClassIn && u64Eq rr.rtype dnsQtypeA then
            if !u64Eq rr.rdlen 4 then
              AnsScanStep.err
            else
              match found with
              | FoundAnswer.none =>
                if u64Eq expectedQtype dnsQtypeA then
                  match readBe32Step rr.rdata with
                  | some (ip4, _) => AnsScanStep.cont nextPos rem' (FoundAnswer.foundA ip4 rr.ttl)
                  | none          => AnsScanStep.err
                else
                  AnsScanStep.cont nextPos rem' FoundAnswer.none
              | other =>
                AnsScanStep.cont nextPos rem' other
          else if u64Eq rr.rclass dnsClassIn && u64Eq rr.rtype dnsQtypeAAAA then
            if !u64Eq rr.rdlen 16 then
              AnsScanStep.err
            else
              match found with
              | FoundAnswer.none =>
                if u64Eq expectedQtype dnsQtypeAAAA then
                  match readIpv6FromList rr.rdata with
                  | some v6 =>
                    AnsScanStep.cont nextPos rem'
                      (FoundAnswer.foundAAAA v6.a v6.b v6.c v6.d rr.ttl)
                  | none => AnsScanStep.err
                else
                  AnsScanStep.cont nextPos rem' FoundAnswer.none
              | other =>
                AnsScanStep.cont nextPos rem' other
          else
            AnsScanStep.cont nextPos rem' found

private def scanAnswersLoop (pkt : List UInt8) (pktLen expectedQtype : UInt64) :
    DnsFuel → UInt64 → UInt64 → FoundAnswer → Option FoundAnswer
  | .stop, _, rem, found => if u64Eq rem 0 then some found else none
  | .step _ rest, pos, rem, found =>
    if u64Eq rem 0 then
      some found
    else
      match scanAnswerOne pkt pktLen expectedQtype pos rem found with
      | AnsScanStep.err => none
      | AnsScanStep.done found' => some found'
      | AnsScanStep.cont pos' rem' found' =>
        scanAnswersLoop pkt pktLen expectedQtype rest pos' rem' found'

private def scanAnswers (pkt : List UInt8) (pktLen expectedQtype pos anCount : UInt64) :
    Option FoundAnswer :=
  scanAnswersLoop pkt pktLen expectedQtype dnsFuel256 pos anCount FoundAnswer.none

/-- Pure-Ix zero-`NatLib` RFC 1035 DNS wire response decoder.
Strictly validates:
1. Header length `≥ 12` bytes, `QR = 1` (response), `TXID == expectedTxId & 0xFFFF`;
2. `RCODE = 3` returns `DnsWireParseResult.nxdomain`, other non-zero `RCODE` fails closed with
   `DnsWireParseResult.badPacket`;
3. All `QDCOUNT` questions and `ANCOUNT` answers pass strict compression-loop-safe name
   skipping (`skipDnsNameSafe`) and bounds checks;
4. Strict `RDLENGTH` validation (`4` for `IN A`, `16` for `IN AAAA`);
5. Extracts the first matching `A` (`ip4`, `ttl`) or `AAAA` (`a, b, c, d`, `ttl`) answer. -/
def decodeDnsRespWire (pkt : ByteArray) (expectedTxId expectedQtype : UInt64) :
    DnsWireParseResult :=
  let bs := pkt.data.toList
  let pktLen := listLenU64 bs
  if u64Lt pktLen 12 then
    DnsWireParseResult.badPacket
  else
    match readDnsHdrFromList bs with
    | none => DnsWireParseResult.badPacket
    | some hdr =>
      let qr := (hdr.flags >>> 15) &&& 1
      let rcode := hdr.flags &&& 0x0F
      let wantTx := expectedTxId &&& 0xFFFF
      if !u64Eq qr 1 then
        DnsWireParseResult.badPacket
      else if !u64Eq hdr.txId wantTx then
        DnsWireParseResult.badPacket
      else if u64Eq rcode 3 then
        DnsWireParseResult.nxdomain
      else if !u64Eq rcode 0 then
        DnsWireParseResult.badPacket
      else
        match skipQuestions bs pktLen 12 hdr.qdCount with
        | none => DnsWireParseResult.badPacket
        | some ansStart =>
          match scanAnswers bs pktLen expectedQtype ansStart hdr.anCount with
          | none => DnsWireParseResult.badPacket
          | some FoundAnswer.none => DnsWireParseResult.nxdomain
          | some (FoundAnswer.foundA ip4 ttl) => DnsWireParseResult.okA ip4 ttl
          | some (FoundAnswer.foundAAAA a b c d ttl) => DnsWireParseResult.okAAAA a b c d ttl

/-! ## 4. Pure-Ix Bounded TTL Cache (`IxDnsCacheEntry`, `IxDnsCache`) -/

/-- Single cached IPv4 (`A`) or IPv6 (`AAAA`) DNS answer record in `IxDnsCache`. -/
structure IxDnsCacheEntry where
  name        : String
  isV6        : Bool
  ip4         : UInt64
  ip6a        : UInt64
  ip6b        : UInt64
  ip6c        : UInt64
  ip6d        : UInt64
  ttl         : UInt64
  expiresTick : UInt64
  deriving Repr

/-- Whether `entry` is strictly fresh at logical tick `nowTick` (`nowTick < expiresTick`). -/
def IxDnsCacheEntry.isFresh (e : IxDnsCacheEntry) (nowTick : UInt64) : Bool :=
  u64Lt nowTick e.expiresTick

/-- Whether `entry` matches the lookup key `(name, isV6)` (ASCII case-insensitive on `name`). -/
def IxDnsCacheEntry.matchesKey (e : IxDnsCacheEntry) (name : String) (isV6 : Bool) : Bool :=
  boolEq e.isV6 isV6 && dnsNameEq e.name name

/-- Bounded pure-Ix DNS TTL cache (default capacity `16` entries, zero `NatLib`). -/
structure IxDnsCache where
  maxEntries : UInt64
  entries    : List IxDnsCacheEntry
  deriving Repr

namespace IxDnsCache

/-- Empty bounded TTL cache with capacity `maxEntries` (defaults to `16`). -/
def empty (maxEntries : UInt64 := dnsCacheMaxEntries) : IxDnsCache :=
  { maxEntries := maxEntries, entries := [] }

/-- Clear all entries from the cache, preserving its capacity bound. -/
def flush (c : IxDnsCache) : IxDnsCache :=
  { c with entries := [] }

private def lookupFreshGo (nowTick : UInt64) (name : String) (isV6 : Bool) :
    List IxDnsCacheEntry → Option IxDnsCacheEntry
  | [] => none
  | e :: rest =>
    if e.matchesKey name isV6 && e.isFresh nowTick then some e
    else lookupFreshGo nowTick name isV6 rest

/-- Look up the first fresh entry matching `(name, isV6)` at logical tick `nowTick`. -/
def lookupFresh (c : IxDnsCache) (nowTick : UInt64) (name : String) (isV6 : Bool) :
    Option IxDnsCacheEntry :=
  lookupFreshGo nowTick name isV6 c.entries

private def keepFreshOtherRev (nowTick : UInt64) (name : String) (isV6 : Bool)
    (acc : List IxDnsCacheEntry) : List IxDnsCacheEntry → List IxDnsCacheEntry
  | [] => acc
  | e :: rest =>
    if e.isFresh nowTick && !e.matchesKey name isV6 then
      keepFreshOtherRev nowTick name isV6 (e :: acc) rest
    else
      keepFreshOtherRev nowTick name isV6 acc rest

private def keepFreshOther (nowTick : UInt64) (name : String) (isV6 : Bool)
    (xs : List IxDnsCacheEntry) : List IxDnsCacheEntry :=
  revAcc [] (keepFreshOtherRev nowTick name isV6 [] xs)

/-- Insert `entry` into `c` at logical tick `nowTick`:
1. Evicts expired entries and any previous entry matching `(entry.name, entry.isV6)`;
2. Returns an empty cache if `c.maxEntries == 0`;
3. Prepends `entry` iff `entry.isFresh nowTick = true` and bounds length to `c.maxEntries`. -/
def insertCap (c : IxDnsCache) (nowTick : UInt64) (entry : IxDnsCacheEntry) : IxDnsCache :=
  if u64Eq c.maxEntries 0 then
    { c with entries := [] }
  else
    let kept := keepFreshOther nowTick entry.name entry.isV6 c.entries
    let updated := if entry.isFresh nowTick then entry :: kept else kept
    { c with entries := listTakeU64 c.maxEntries updated }

private def countFreshGo (nowTick acc : UInt64) : List IxDnsCacheEntry → UInt64
  | [] => acc
  | e :: rest =>
    if e.isFresh nowTick then countFreshGo nowTick (acc + 1) rest
    else countFreshGo nowTick acc rest

/-- Count currently fresh entries at logical tick `nowTick` (zero `NatLib`). -/
def countFresh (c : IxDnsCache) (nowTick : UInt64) : UInt64 :=
  countFreshGo nowTick 0 c.entries

private def buildStatsRespGo (nowTick hits misses rejected acc : UInt64) :
    List IxDnsCacheEntry → DnsResolveResp
  | [] => DnsResolveResp.okStats hits misses acc rejected
  | e :: rest =>
    if e.isFresh nowTick then buildStatsRespGo nowTick hits misses rejected (acc + 1) rest
    else buildStatsRespGo nowTick hits misses rejected acc rest

end IxDnsCache

/-! ## 5. Pure-Ix Persistent Isolated DNS Resolver Actor (`runPureDnsResolverActor`) -/

/-- Persistent resolver context maintained across client requests. -/
structure DnsResolverCtx where
  upstreamIp    : UInt64
  upstreamPort  : UInt64
  nextTxId      : UInt64
  tick          : UInt64
  hits          : UInt64
  misses        : UInt64
  rejectedLoops : UInt64
  cache         : IxDnsCache

/-- Active upstream UDP DNS query in flight after a cache miss. -/
structure PendingDnsQuery where
  name  : String
  isV6  : Bool
  qtype : UInt64
  txId  : UInt64
  query : ByteArray

/-- Persistent actor state machine for `runPureDnsResolverActor`.
Constructor 0 (`init`) is nullary (`ctor0Word 0 = 1`), matching `ixos_actor_entry`. -/
inductive DnsResolverState where
  | init
  | waitClientReq  (ctx : DnsResolverCtx)
  | waitBindSend   (ctx : DnsResolverCtx) (q : PendingDnsQuery)
  | waitBindResp   (ctx : DnsResolverCtx) (q : PendingDnsQuery)
  | waitSendToSend (ctx : DnsResolverCtx) (q : PendingDnsQuery) (sockId : UInt64)
  | waitSendToResp (ctx : DnsResolverCtx) (q : PendingDnsQuery) (sockId : UInt64)
  | waitRecvSend   (ctx : DnsResolverCtx) (q : PendingDnsQuery) (sockId retries : UInt64)
  | waitRecvResp   (ctx : DnsResolverCtx) (q : PendingDnsQuery) (sockId retries : UInt64)
  | recvYield      (ctx : DnsResolverCtx) (q : PendingDnsQuery) (sockId retries : UInt64)
  | waitCloseSend  (ctx : DnsResolverCtx) (reply : DnsResolveResp)
  | waitCloseResp  (ctx : DnsResolverCtx) (reply : DnsResolveResp)
  | waitClientSend (ctx : DnsResolverCtx) (quitAfter : Bool)
  | afterQuitLog

private def mkInitCtx (upstreamPort : UInt64) : DnsResolverCtx :=
  { upstreamIp    := defaultUpstreamDnsIp
    upstreamPort  := upstreamPort
    nextTxId      := 0x1001
    tick          := 1
    hits          := 0
    misses        := 0
    rejectedLoops := 0
    cache         := IxDnsCache.empty dnsCacheMaxEntries }

private def computeExpiresTick (tick ttl : UInt64) : UInt64 :=
  if u64Lt 86400 ttl then tick + 86400 else tick + ttl

private def handleResolveReq (ctx : DnsResolverCtx) (name : String) (isV6 : Bool)
    (qtype : UInt64) : DnsResolverStep DnsResolverState :=
  let now := ctx.tick
  let ctxT := { ctx with tick := now + 1 }
  match ctxT.cache.lookupFresh now name isV6 with
  | some entry =>
    let ctx' := { ctxT with hits := ctxT.hits + 1 }
    let resp :=
      if isV6 then
        DnsResolveResp.okAaaa entry.ip6a entry.ip6b entry.ip6c entry.ip6d entry.ttl 1
      else
        DnsResolveResp.okA entry.ip4 entry.ttl 1
    DualServiceStep.sendClient 1 resp (DnsResolverState.waitClientSend ctx' false)
  | none =>
    let txId := ctxT.nextTxId
    let nextTxRaw := (txId + 1) &&& 0xFFFF
    let nextTx := if u64Eq nextTxRaw 0 then 1 else nextTxRaw
    let ctx' := { ctxT with misses := ctxT.misses + 1, nextTxId := nextTx }
    match encodeDnsQueryWire txId name qtype with
    | none =>
      DualServiceStep.sendClient 1 (DnsResolveResp.err IxOS.Net.errInval)
        (DnsResolverState.waitClientSend ctx' false)
    | some queryBytes =>
      let q : PendingDnsQuery := { name, isV6, qtype, txId, query := queryBytes }
      DualServiceStep.sendUpstream 2 (NetCap.udpBindReq defaultUpstreamDnsIp 0)
        (DnsResolverState.waitBindSend ctx' q)

private def closeAndReply (ctx : DnsResolverCtx) (sockId : UInt64) (reply : DnsResolveResp) :
    DnsResolverStep DnsResolverState :=
  DualServiceStep.sendUpstream 2 (NetCap.closeReq sockId)
    (DnsResolverState.waitCloseSend ctx reply)

/-- 100% pure-Ix isolated RFC 1035 DNS Resolver SIP actor:
- `ch0`: `chanRecv DnsResolveReq` (`resolveA`, `resolveAaaa`, `stats`, `flush`, `quit`)
- `ch1`: `chanSend DnsResolveResp`
- `ch2`: `chanSend NetReq` (attenuated UDP-only loopback `NetCap`)
- `ch3`: `chanRecv NetResp`
- optional startup `okCfg (StreamConfig.file "<port>")` selects upstream UDP port (default `15353`).
Logs `actor-log tag=760 v0=hits v1=misses` on clean `quit` (or client EOF) and exits `0`. -/
def runPureDnsResolverActor (st : DnsResolverState) (ev : DnsResolverEvent) :
    DnsResolverStep DnsResolverState :=
  match st with
  | DnsResolverState.init =>
    let port : UInt64 :=
      match ev with
      | DualServiceEvent.okCfg (StreamConfig.file portStr) _ =>
        match parsePortU64 portStr with
        | some p => p
        | none   => defaultUpstreamDnsPort
      | _ => defaultUpstreamDnsPort
    DualServiceStep.recv 0 (DnsResolverState.waitClientReq (mkInitCtx port))
  | DnsResolverState.waitClientReq ctx =>
    match ev with
    | DualServiceEvent.okObj req _ =>
      match req with
      | DnsResolveReq.resolveA name =>
        handleResolveReq ctx name false dnsQtypeA
      | DnsResolveReq.resolveAaaa name =>
        handleResolveReq ctx name true dnsQtypeAAAA
      | DnsResolveReq.stats _ =>
        let resp := IxDnsCache.buildStatsRespGo ctx.tick ctx.hits ctx.misses ctx.rejectedLoops 0
          ctx.cache.entries
        DualServiceStep.sendClient 1 resp (DnsResolverState.waitClientSend ctx false)
      | DnsResolveReq.flush _ =>
        let ctx' := { ctx with cache := ctx.cache.flush }
        DualServiceStep.sendClient 1 (DnsResolveResp.okUnit 0)
          (DnsResolverState.waitClientSend ctx' false)
      | DnsResolveReq.quit code =>
        DualServiceStep.sendClient 1 (DnsResolveResp.okUnit code)
          (DnsResolverState.waitClientSend ctx true)
    | _ =>
      DualServiceStep.log dnsLogTag ctx.hits ctx.misses DnsResolverState.afterQuitLog
  | DnsResolverState.waitBindSend ctx q =>
    match ev with
    | DualServiceEvent.okWord _ =>
      DualServiceStep.recv 3 (DnsResolverState.waitBindResp ctx q)
    | _ =>
      DualServiceStep.sendClient 1 (DnsResolveResp.err dnsErrIo)
        (DnsResolverState.waitClientSend ctx false)
  | DnsResolverState.waitBindResp ctx q =>
    match ev with
    | DualServiceEvent.okReply (NetResp.okSocket sockId _ _) _ =>
      DualServiceStep.sendUpstream 2
        (NetCap.udpSendToReq sockId ctx.upstreamIp ctx.upstreamPort q.query)
        (DnsResolverState.waitSendToSend ctx q sockId)
    | DualServiceEvent.okReply (NetResp.err e) _ =>
      DualServiceStep.sendClient 1 (DnsResolveResp.err e)
        (DnsResolverState.waitClientSend ctx false)
    | _ =>
      DualServiceStep.sendClient 1 (DnsResolveResp.err dnsErrIo)
        (DnsResolverState.waitClientSend ctx false)
  | DnsResolverState.waitSendToSend ctx q sockId =>
    match ev with
    | DualServiceEvent.okWord _ =>
      DualServiceStep.recv 3 (DnsResolverState.waitSendToResp ctx q sockId)
    | _ =>
      closeAndReply ctx sockId (DnsResolveResp.err dnsErrIo)
  | DnsResolverState.waitSendToResp ctx q sockId =>
    match ev with
    | DualServiceEvent.okReply (NetResp.okSent _) _ =>
      DualServiceStep.sendUpstream 2 (NetCap.udpRecvFromReq sockId maxNetChunkBytes)
        (DnsResolverState.waitRecvSend ctx q sockId 0)
    | DualServiceEvent.okReply (NetResp.err e) _ =>
      closeAndReply ctx sockId (DnsResolveResp.err e)
    | _ =>
      closeAndReply ctx sockId (DnsResolveResp.err dnsErrIo)
  | DnsResolverState.waitRecvSend ctx q sockId retries =>
    match ev with
    | DualServiceEvent.okWord _ =>
      DualServiceStep.recv 3 (DnsResolverState.waitRecvResp ctx q sockId retries)
    | _ =>
      closeAndReply ctx sockId (DnsResolveResp.err dnsErrIo)
  | DnsResolverState.waitRecvResp ctx q sockId retries =>
    match ev with
    | DualServiceEvent.okReply (NetResp.okDatagram srcIp srcPort pkt) _ =>
      if !(u64Eq srcIp ctx.upstreamIp && u64Eq srcPort ctx.upstreamPort) then
        if u64Lt retries dnsMaxRecvRetries then
          DualServiceStep.yield (DnsResolverState.recvYield ctx q sockId (retries + 1))
        else
          closeAndReply ctx sockId (DnsResolveResp.err dnsErrTimedOut)
      else
        match decodeDnsRespWire pkt q.txId q.qtype with
        | DnsWireParseResult.okA ip4 ttl =>
          if q.isV6 then
            closeAndReply ctx sockId (DnsResolveResp.err IxOS.Net.errInval)
          else
            let expTick := computeExpiresTick ctx.tick ttl
            let entry : IxDnsCacheEntry :=
              { name := q.name, isV6 := false, ip4 := ip4
                ip6a := 0, ip6b := 0, ip6c := 0, ip6d := 0
                ttl := ttl, expiresTick := expTick }
            let cache' := if u64Lt 0 ttl then ctx.cache.insertCap ctx.tick entry else ctx.cache
            let ctx' := { ctx with cache := cache' }
            closeAndReply ctx' sockId (DnsResolveResp.okA ip4 ttl 0)
        | DnsWireParseResult.okAAAA a b c d ttl =>
          if !q.isV6 then
            closeAndReply ctx sockId (DnsResolveResp.err IxOS.Net.errInval)
          else
            let expTick := computeExpiresTick ctx.tick ttl
            let entry : IxDnsCacheEntry :=
              { name := q.name, isV6 := true, ip4 := 0
                ip6a := a, ip6b := b, ip6c := c, ip6d := d
                ttl := ttl, expiresTick := expTick }
            let cache' := if u64Lt 0 ttl then ctx.cache.insertCap ctx.tick entry else ctx.cache
            let ctx' := { ctx with cache := cache' }
            closeAndReply ctx' sockId (DnsResolveResp.okAaaa a b c d ttl 0)
        | DnsWireParseResult.nxdomain =>
          closeAndReply ctx sockId (DnsResolveResp.err dnsErrNoEnt)
        | DnsWireParseResult.badPacket =>
          let ctx' := { ctx with rejectedLoops := ctx.rejectedLoops + 1 }
          closeAndReply ctx' sockId (DnsResolveResp.err IxOS.Net.errInval)
    | DualServiceEvent.okReply (NetResp.err e) _ =>
      if u64Eq e IxOS.Net.errAgain && u64Lt retries dnsMaxRecvRetries then
        DualServiceStep.yield (DnsResolverState.recvYield ctx q sockId (retries + 1))
      else
        let errCode := if u64Eq e IxOS.Net.errAgain then dnsErrTimedOut else e
        closeAndReply ctx sockId (DnsResolveResp.err errCode)
    | _ =>
      closeAndReply ctx sockId (DnsResolveResp.err dnsErrIo)
  | DnsResolverState.recvYield ctx q sockId retries =>
    DualServiceStep.sendUpstream 2 (NetCap.udpRecvFromReq sockId maxNetChunkBytes)
      (DnsResolverState.waitRecvSend ctx q sockId retries)
  | DnsResolverState.waitCloseSend ctx reply =>
    match ev with
    | DualServiceEvent.okWord _ =>
      DualServiceStep.recv 3 (DnsResolverState.waitCloseResp ctx reply)
    | _ =>
      DualServiceStep.sendClient 1 reply (DnsResolverState.waitClientSend ctx false)
  | DnsResolverState.waitCloseResp ctx reply =>
    DualServiceStep.sendClient 1 reply (DnsResolverState.waitClientSend ctx false)
  | DnsResolverState.waitClientSend ctx quitAfter =>
    if quitAfter then
      DualServiceStep.log dnsLogTag ctx.hits ctx.misses DnsResolverState.afterQuitLog
    else
      match ev with
      | DualServiceEvent.okWord _ =>
        DualServiceStep.recv 0 (DnsResolverState.waitClientReq ctx)
      | _ =>
        DualServiceStep.log dnsLogTag ctx.hits ctx.misses DnsResolverState.afterQuitLog
  | DnsResolverState.afterQuitLog =>
    DualServiceStep.exit 0

/-! ## 6. Verified Soundness Theorems (Standard Axioms Only, Zero `sorry`) -/

private theorem u64Eq_eq_decide (a b : UInt64) : u64Eq a b = decide (a = b) := by
  unfold u64Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt64.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem u8Eq_eq_decide (a b : UInt8) : u8Eq a b = decide (a = b) := by
  unfold u8Eq
  by_cases h : a = b
  · subst h
    simp
  · have hne : (a ^^^ b).toNat ≠ 0 := by
      intro hz
      apply h
      apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      have htb : (a ^^^ b).toNat.testBit i = false := by simp [hz]
      rw [UInt8.toNat_xor, Nat.testBit_xor] at htb
      cases ha : a.toNat.testBit i <;> cases hb : b.toNat.testBit i <;> simp_all
    cases hx : (a ^^^ b).toNat with
    | zero => exact absurd hx hne
    | succ _ => simp [h]

private theorem u64Lt_eq_decide {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    u64Lt a b = decide (a.toNat < b.toNat) := by
  unfold u64Lt
  rw [u64Eq_eq_decide, u64Eq_eq_decide]
  have hshift : ∀ x : UInt64, (x >>> (63 : UInt64)).toNat = x.toNat / 2 ^ 63 := by
    intro x
    rw [UInt64.toNat_shiftRight]
    have h63 : (63 : UInt64).toNat % 64 = 63 := by decide
    rw [h63, Nat.shiftRight_eq_div_pow]
  by_cases heq : a = b
  · subst heq; simp
  · have hneNat : a.toNat ≠ b.toNat := fun h => heq (UInt64.toNat_inj.mp h)
    by_cases hlt : a.toNat < b.toNat
    · have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat = 0 := by
        rw [hshift, hsub]; exact Nat.div_eq_of_lt (by omega)
      have hzero : (b - a) >>> (63 : UInt64) = 0 := UInt64.toNat_inj.mp hdiv
      simp [heq, hlt, hzero]
    · have hgt : b.toNat < a.toNat := by omega
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hdiv : ((b - a) >>> (63 : UInt64)).toNat ≠ 0 := by
        rw [hshift, hsub]
        have hpos : 1 ≤ (2 ^ 64 - a.toNat + b.toNat) / 2 ^ 63 :=
          Nat.le_div_iff_mul_le (by decide : 0 < 2 ^ 63) |>.mpr (by omega)
        omega
      have hnz : (b - a) >>> (63 : UInt64) ≠ 0 := fun hz => hdiv (by rw [hz]; rfl)
      simp [heq, hlt, hnz]

private theorem revAcc_eq {α : Type} (acc xs : List α) :
    revAcc acc xs = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [revAcc]
  | cons x rest ih => simp [revAcc, ih, List.reverse_cons, List.append_assoc]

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

private theorem listTakeRevU64_eq {α : Type} (n : UInt64) (acc xs : List α) :
    listTakeRevU64 n acc xs = (xs.take n.toNat).reverse ++ acc := by
  induction xs generalizing n acc with
  | nil => simp [listTakeRevU64]
  | cons x rest ih =>
    unfold listTakeRevU64
    rw [u64Eq_eq_decide]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hpos : 0 < n.toNat := by
        have hne : n.toNat ≠ 0 := fun hz => hn (UInt64.toNat_inj.mp hz)
        omega
      have hsub : (n - 1).toNat = n.toNat - 1 := by
        rw [UInt64.toNat_sub_of_le n 1 (UInt64.le_iff_toNat_le.mpr hpos)]
        simp
      have htake : (x :: rest).take n.toNat = x :: rest.take (n.toNat - 1) := by
        cases hk : n.toNat with
        | zero => omega
        | succ m => simp
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte, ih, hsub, htake,
        List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem listTakeU64_eq_take {α : Type} (n : UInt64) (xs : List α) :
    listTakeU64 n xs = xs.take n.toNat := by
  simp [listTakeU64, revAcc_eq, listTakeRevU64_eq]

private theorem bytesEqLower_iff (xs ys : List UInt8) :
    bytesEqLower xs ys = true ↔ xs.map asciiLowerByte = ys.map asciiLowerByte := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [bytesEqLower]
  | cons a as ih =>
    cases ys with
    | nil => simp [bytesEqLower]
    | cons b bs =>
      simp only [bytesEqLower, u8Eq_eq_decide, List.map_cons, List.cons.injEq]
      by_cases h : asciiLowerByte a = asciiLowerByte b
      · simp [h, ih]
      · simp [h]

private theorem dnsNameEq_refl (s : String) : dnsNameEq s s = true :=
  (bytesEqLower_iff _ _).mpr rfl

private theorem boolEq_eq_decide (a b : Bool) : boolEq a b = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem matchesKey_refl (e : IxDnsCacheEntry) : e.matchesKey e.name e.isV6 = true := by
  simp [IxDnsCacheEntry.matchesKey, boolEq_eq_decide, dnsNameEq_refl]

private theorem keepFreshOtherRev_eq (nowTick : UInt64) (name : String) (isV6 : Bool)
    (acc xs : List IxDnsCacheEntry) :
    IxDnsCache.keepFreshOtherRev nowTick name isV6 acc xs =
      (xs.filter fun e => e.isFresh nowTick && !e.matchesKey name isV6).reverse ++ acc := by
  induction xs generalizing acc with
  | nil => simp [IxDnsCache.keepFreshOtherRev]
  | cons e rest ih =>
    unfold IxDnsCache.keepFreshOtherRev
    simp only [List.filter_cons]
    cases hc : (e.isFresh nowTick && !e.matchesKey name isV6) with
    | true =>
      simp only [↓reduceIte, ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem keepFreshOther_eq_filter (nowTick : UInt64) (name : String) (isV6 : Bool)
    (xs : List IxDnsCacheEntry) :
    IxDnsCache.keepFreshOther nowTick name isV6 xs =
      xs.filter fun e => e.isFresh nowTick && !e.matchesKey name isV6 := by
  simp [IxDnsCache.keepFreshOther, revAcc_eq, keepFreshOtherRev_eq]

private theorem lookupFreshGo_eq_find? (nowTick : UInt64) (name : String) (isV6 : Bool)
    (xs : List IxDnsCacheEntry) :
    IxDnsCache.lookupFreshGo nowTick name isV6 xs =
      xs.find? fun e => e.matchesKey name isV6 && e.isFresh nowTick := by
  induction xs with
  | nil => rfl
  | cons e rest ih =>
    simp only [IxDnsCache.lookupFreshGo, List.find?]
    cases hc : (e.matchesKey name isV6 && e.isFresh nowTick) with
    | true => simp
    | false => simp [ih]

private theorem list_find?_eq_none_of_all_false {α : Type} {p : α → Bool} {xs : List α}
    (hall : ∀ x ∈ xs, p x = false) : xs.find? p = none := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.find?, hall x (List.Mem.head _)]
    exact ih fun y hy => hall y (List.Mem.tail _ hy)

private theorem list_mem_of_mem_take {α : Type} {n : Nat} {xs : List α} {x : α}
    (h : x ∈ xs.take n) : x ∈ xs := by
  induction n generalizing xs with
  | zero => cases h
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons y ys =>
      simp only [List.take] at h
      cases h with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

private theorem list_mem_filter {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.filter p) : x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [List.filter] at h
    cases hy : p y with
    | false =>
      rw [hy] at h
      obtain ⟨hmem, hp⟩ := ih h
      exact ⟨List.Mem.tail _ hmem, hp⟩
    | true =>
      rw [hy] at h
      cases h with
      | head => exact ⟨List.Mem.head _, hy⟩
      | tail _ hmem =>
        obtain ⟨hm, hp⟩ := ih hmem
        exact ⟨List.Mem.tail _ hm, hp⟩

/-! ### Wire Codec Soundness Theorems -/

/-- **Short-Packet Rejection:** every packet shorter than the 12-byte RFC 1035 header is
rejected with `DnsWireParseResult.badPacket`. -/
theorem decodeDnsRespWire_rejects_short
    (pkt : ByteArray) (expectedTxId expectedQtype : UInt64)
    (hshort : pkt.size < 12) :
    decodeDnsRespWire pkt expectedTxId expectedQtype = DnsWireParseResult.badPacket := by
  have hsz : pkt.data.toList.length = pkt.size := Array.length_toList
  have hlenNat : (listLenU64 pkt.data.toList).toNat = pkt.size := by
    unfold listLenU64
    rw [listLenU64Go_toNat_of_lt 0 pkt.data.toList (by rw [hsz]; simp; omega)]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hlt : u64Lt (listLenU64 pkt.data.toList) 12 = true := by
    rw [u64Lt_eq_decide (by omega) (by decide)]
    exact decide_eq_true (by rw [hlenNat]; exact hshort)
  unfold decodeDnsRespWire
  simp [hlt]

/-- Adversarial RFC 1035 packet containing a self-pointing compression loop (`0xC0 0x0C` at
offset `12`, pointing directly back to offset `12`). -/
def selfPointerLoopPacket : ByteArray :=
  ByteArray.mk #[
    0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
    0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01
  ]

/-- **Self-Pointer Loop Rejection:** a response packet with compression pointer `0xC0 0x0C` at
offset `12` pointing to itself is rejected with `DnsWireParseResult.badPacket`. -/
theorem decodeDnsRespWire_rejects_self_pointer_loop :
    decodeDnsRespWire selfPointerLoopPacket 0x1234 1 = DnsWireParseResult.badPacket := rfl

/-- Adversarial RFC 1035 packet containing a genuine 2-node mutual compression loop:
- Question at offset 12 is valid `"a"` (`[1, 'a', 0]`), followed by QTYPE bytes `0xC0 0x13`
  at offsets `15..16` (pointing forward to offset `19`) and QCLASS `0x00 0x01` at `17..18`.
- Answer at offset 19 begins with backward pointer `0xC0 0x0F` (jumping `19 -> 15`, which
  passes the first backward check), then reads `0xC0 0x13` (`15 -> 19`), forming a 2-node cycle
  caught by `ptr < cur ∧ ptr < minJumpBound`. -/
def mutualPointerLoopPacket : ByteArray :=
  ByteArray.mk #[
    0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
    0x01, 0x61, 0x00, 0xC0, 0x13, 0x00, 0x01,
    0xC0, 0x0F, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
    0x7F, 0x00, 0x00, 0x01
  ]

/-- **Mutual 2-Node Pointer Loop Rejection:** a 2-hop compression cycle (`19 -> 15 -> 19`)
is rejected with `DnsWireParseResult.badPacket`. -/
theorem decodeDnsRespWire_rejects_mutual_pointer_loop :
    decodeDnsRespWire mutualPointerLoopPacket 0x1234 1 = DnsWireParseResult.badPacket := rfl

/-- Adversarial RFC 1035 packet carrying reserved label tag `0x40` (`0x41`) at offset 12. -/
def reservedTagPacket : ByteArray :=
  ByteArray.mk #[
    0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x41, 0x61, 0x00, 0x00, 0x01, 0x00, 0x01
  ]

/-- Reserved label tag bits (`0x40`/`0x80`) are rejected with `DnsWireParseResult.badPacket`. -/
theorem decodeDnsRespWire_rejects_reserved_tag :
    decodeDnsRespWire reservedTagPacket 0x1234 1 = DnsWireParseResult.badPacket := rfl

/-- Concrete valid RFC 1035 `A` response for `"ixos.local"` (`txId = 0x1234`, compressed answer
pointer `0xC0 0x0C` -> offset 12, `IN A`, `TTL = 60`, `RDATA = 127.0.0.42`). -/
def validARespPacket : ByteArray :=
  ByteArray.mk #[
    0x12, 0x34, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
    0x04, 0x69, 0x78, 0x6F, 0x73, 0x05, 0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x00,
    0x00, 0x01, 0x00, 0x01,
    0xC0, 0x0C, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x3C, 0x00, 0x04,
    0x7F, 0x00, 0x00, 0x2A
  ]

/-- **Valid `A` Response Roundtrip:** decodes `"ixos.local"` `A` response with valid backward
compression pointer `0xC0 0x0C` to exact IPv4 `127.0.0.42` (`0x7F00002A`) and `TTL = 60`. -/
theorem decodeDnsRespWire_roundtrip_a :
    decodeDnsRespWire validARespPacket 0x1234 1 =
      DnsWireParseResult.okA (mkIpv4 127 0 0 42) 60 := rfl

/-- Concrete valid RFC 3596 `AAAA` response for `"v6.ixos.local"` (`txId = 0x2345`, compressed
answer pointer `0xC0 0x0C` -> offset 12, `IN AAAA`, `TTL = 300`,
`RDATA = 2001:0db8:85a3:0000:0000:8a2e:0370:7334`). -/
def validAaaaRespPacket : ByteArray :=
  ByteArray.mk #[
    0x23, 0x45, 0x81, 0x80, 0x00, 0x01, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00,
    0x02, 0x76, 0x36, 0x04, 0x69, 0x78, 0x6F, 0x73, 0x05, 0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x00,
    0x00, 0x1C, 0x00, 0x01,
    0xC0, 0x0C, 0x00, 0x1C, 0x00, 0x01, 0x00, 0x00, 0x01, 0x2C, 0x00, 0x10,
    0x20, 0x01, 0x0D, 0xB8, 0x85, 0xA3, 0x00, 0x00,
    0x00, 0x00, 0x8A, 0x2E, 0x03, 0x70, 0x73, 0x34
  ]

/-- **Valid `AAAA` Response Roundtrip:** decodes `"v6.ixos.local"` `AAAA` response with valid
backward compression pointer `0xC0 0x0C` to exact 4 × 32-bit IPv6 lanes and `TTL = 300`. -/
theorem decodeDnsRespWire_roundtrip_aaaa :
    decodeDnsRespWire validAaaaRespPacket 0x2345 28 =
      DnsWireParseResult.okAAAA 0x20010DB8 0x85A30000 0x00008A2E 0x03707334 300 := by
  have hlen : listLenU64 validAaaaRespPacket.data.toList = 59 := by
    apply UInt64.toNat_inj.mp
    unfold listLenU64
    rw [listLenU64Go_toNat_of_lt 0 _ (by decide)]
    rfl
  unfold decodeDnsRespWire
  dsimp only
  rw [hlen]
  rfl

/-- Concrete `RCODE = 3` (`NXDOMAIN`) response decodes cleanly to `DnsWireParseResult.nxdomain`. -/
theorem decodeDnsRespWire_nxdomain :
    decodeDnsRespWire
      (ByteArray.mk #[0x12, 0x34, 0x81, 0x83, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
      0x1234 1 = DnsWireParseResult.nxdomain := rfl

/-- Query encoder produces exact RFC 1035 wire bytes for `"ixos.local"` (`A`, `txId = 0x1234`)
and rejects empty / double-dot domain names fail-closed. -/
theorem encodeDnsQueryWire_sound_examples :
    encodeDnsQueryWire 0x1234 "ixos.local" 1 =
      some (ByteArray.mk #[
        0x12, 0x34, 0x01, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
        0x04, 0x69, 0x78, 0x6F, 0x73, 0x05, 0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x00,
        0x00, 0x01, 0x00, 0x01
      ]) ∧
    encodeDnsQueryWire 0x1234 "" 1 = none ∧
    encodeDnsQueryWire 0x1234 "ixos..local" 1 = none :=
  ⟨rfl, rfl, rfl⟩

/-! ### Bounded TTL Cache Soundness Theorems -/

/-- **Fresh Insert Hits Immediately:** inserting an entry with positive remaining TTL
(`now < entry.expiresTick`, both `< 2^63`) into a non-zero-capacity cache causes an immediate
`lookupFresh` at `now` to return `some entry`. -/
theorem ixDnsCache_lookup_after_insert_fresh
    (c : IxDnsCache) (now : UInt64) (entry : IxDnsCacheEntry)
    (hcap : 0 < c.maxEntries.toNat)
    (hnow : now.toNat < 2 ^ 63)
    (hexp : entry.expiresTick.toNat < 2 ^ 63)
    (hfresh : now.toNat < entry.expiresTick.toNat) :
    (c.insertCap now entry).lookupFresh now entry.name entry.isV6 = some entry := by
  have hmaxNe0 : c.maxEntries ≠ 0 := fun hz => by
    have : c.maxEntries.toNat = 0 := by rw [hz]; rfl
    omega
  obtain ⟨m, hm⟩ : ∃ m, c.maxEntries.toNat = m + 1 := ⟨c.maxEntries.toNat - 1, by omega⟩
  have hfreshB : entry.isFresh now = true := by
    unfold IxDnsCacheEntry.isFresh
    rw [u64Lt_eq_decide hnow hexp]
    exact decide_eq_true hfresh
  unfold IxDnsCache.insertCap IxDnsCache.lookupFresh
  rw [u64Eq_eq_decide, lookupFreshGo_eq_find?]
  simp only [hmaxNe0, decide_false, Bool.false_eq_true, ↓reduceIte, hfreshB]
  rw [listTakeU64_eq_take, hm]
  simp only [List.take, List.find?, matchesKey_refl, hfreshB, Bool.and_self]

/-- **Expired Entry Always Misses:** for any logical tick `laterNow ≥ entry.expiresTick`
(both `< 2^63`), looking up `(entry.name, entry.isV6)` after `c.insertCap insertNow entry`
returns `none` (prior stale or duplicate entries for the same key were evicted on insert). -/
theorem ixDnsCache_lookup_after_expiry_misses
    (c : IxDnsCache) (insertNow laterNow : UInt64) (entry : IxDnsCacheEntry)
    (hlater : laterNow.toNat < 2 ^ 63)
    (hexpBound : entry.expiresTick.toNat < 2 ^ 63)
    (hexpired : entry.expiresTick.toNat ≤ laterNow.toNat) :
    (c.insertCap insertNow entry).lookupFresh laterNow entry.name entry.isV6 = none := by
  have hnotFresh : entry.isFresh laterNow = false := by
    unfold IxDnsCacheEntry.isFresh
    rw [u64Lt_eq_decide hlater hexpBound]
    exact decide_eq_false (by omega)
  unfold IxDnsCache.insertCap IxDnsCache.lookupFresh
  rw [lookupFreshGo_eq_find?]
  split
  · rfl
  · dsimp only
    rw [listTakeU64_eq_take, keepFreshOther_eq_filter]
    apply list_find?_eq_none_of_all_false
    intro e hmem
    have hmemUpd := list_mem_of_mem_take hmem
    split at hmemUpd
    · cases hmemUpd with
      | head =>
        simp [hnotFresh]
      | tail _ hkept =>
        have hp := (list_mem_filter hkept).2
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
        simp [hp.2]
    · have hp := (list_mem_filter hmemUpd).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      simp [hp.2]

/-- **Flush Empties Cache:** after `c.flush`, every `lookupFresh` returns `none`. -/
theorem ixDnsCache_flush_empties
    (c : IxDnsCache) (now : UInt64) (name : String) (isV6 : Bool) :
    c.flush.lookupFresh now name isV6 = none := rfl

/-- **Strict Capacity Bound:** `insertCap` never produces more than `c.maxEntries` entries. -/
theorem ixDnsCache_size_bounded
    (c : IxDnsCache) (now : UInt64) (entry : IxDnsCacheEntry) :
    (c.insertCap now entry).entries.length ≤ c.maxEntries.toNat := by
  unfold IxDnsCache.insertCap
  split
  · simp
  · dsimp only
    rw [listTakeU64_eq_take, List.length_take]
    exact Nat.min_le_left _ _

/-! ### Actor Protocol Soundness Theorems -/

/-- **Cache Hit Sends Zero Upstream UDP Traffic:** when `ctx.cache.lookupFresh` hits on an `A`
record, `runPureDnsResolverActor` replies directly on `ch1` with `fromCache := 1` and increments
`hits` without issuing any upstream `NetReq`. -/
theorem runPureDnsResolverActor_cache_hit_no_udp
    (ctx : DnsResolverCtx) (name : String) (entry : IxDnsCacheEntry) (info : UInt64)
    (hhit : ctx.cache.lookupFresh ctx.tick name false = some entry) :
    runPureDnsResolverActor (DnsResolverState.waitClientReq ctx)
      (DualServiceEvent.okObj (DnsResolveReq.resolveA name) info) =
    DualServiceStep.sendClient 1 (DnsResolveResp.okA entry.ip4 entry.ttl 1)
      (DnsResolverState.waitClientSend
        { ctx with tick := ctx.tick + 1, hits := ctx.hits + 1 } false) := by
  unfold runPureDnsResolverActor handleResolveReq
  simp [hhit]

/-- **Clean Quit Protocol:** receiving `DnsResolveReq.quit code` sends `okUnit code` on `ch1`,
logs `actor-log tag=760 v0=hits v1=misses`, and exits `0`. -/
theorem runPureDnsResolverActor_quit_logs_and_exits
    (ctx : DnsResolverCtx) (code info : UInt64) :
    runPureDnsResolverActor (DnsResolverState.waitClientReq ctx)
      (DualServiceEvent.okObj (DnsResolveReq.quit code) info) =
    DualServiceStep.sendClient 1 (DnsResolveResp.okUnit code)
      (DnsResolverState.waitClientSend ctx true) ∧
    runPureDnsResolverActor (DnsResolverState.waitClientSend ctx true)
      (DualServiceEvent.okWord 0) =
    DualServiceStep.log dnsLogTag ctx.hits ctx.misses DnsResolverState.afterQuitLog ∧
    runPureDnsResolverActor DnsResolverState.afterQuitLog DualServiceEvent.init =
    DualServiceStep.exit 0 :=
  ⟨rfl, rfl, rfl⟩

end IxOS.NetDnsActor
