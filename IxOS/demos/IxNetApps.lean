import IxOS.Net
import IxOS.Stream
import IxOS.Abi
import IxOS.NetResolver
import IxOS.NetCrypto
import IxOS.Steward

/-!
# 100% Pure-Ix Network Application SIPs (`IxNetApps.lean`)

Compiled **100% from Ix to native x86-64 `.ixsip`** via `ix-compile` ->
`ixcc compile --ixos --replay-only` -> `ixos-compile pack` (**ZERO C and ZERO `NatLib` in
any application SIP!**).

Imports `IxOS.Net`, `IxOS.Stream`, `IxOS.Abi`, `IxOS.NetResolver`, `IxOS.NetCrypto`, and
`IxOS.Steward` to define 7 pure-Ix network actors speaking the real α-invariant 256-bit
Ixon v5 pinned wire protocols:

1. `IxNetMod.ixNetHttpServerStep` (`EntryKind.actor`, `ch0 = chanSend NetReq`,
   `ch1 = chanRecv NetResp`):
   Binds loopback `127.0.0.1:18088`, mints a strictly attenuated single-port connect-only
   `NetCap` (`capTcpConnect`, `[18088..18088]`, `maxSocks=2`), spawns confined
   `IxNetMod.ixNetHttpClientStep` via `spawnTyped`, accepts the connection (cooperatively
   yielding on `-EAGAIN`), verifies `"GET "` prefix, sends
   `buildHttpOkBytes "PURE-IX-HTTP-200-OK!\n"`, closes sockets, waits for client exit `0`,
   sends root `NetCap.quitReq`, logs `actor-log tag=710 v0=18088 v1=1`, and exits `0`.
2. `IxNetMod.ixNetHttpClientStep` (`EntryKind.actor`, `ch0 = chanSend NetReq`,
   `ch1 = chanRecv NetResp`, optional `done` channel):
   Built on `IxOS.Net.runNetActor`. Connects to `127.0.0.1:18088` (retrying on
   `ECONNREFUSED = 111` / `EAGAIN = 11` via cooperative `yield`), sends
   `buildHttpGetBytes "/status" "localhost"`, checks `isHttp200OkBytes`, drains the response
   via `NetAction.recvAll`, verifies exact byte length & byte sum against
   `TextStats.ofBytes (buildHttpOkBytes "PURE-IX-HTTP-200-OK!\n")`, closes its socket,
   sends `NetCap.quitReq` (accepting `okUnit` as root or fail-closed `errPerm` as an
   attenuated sub-cap), logs `actor-log tag=720 v0=bytes v1=bsum`, and exits `0`.
3. `IxNetMod.ixNetUdpEchoStep` (`EntryKind.actor`, `ch0 = chanSend NetReq`,
   `ch1 = chanRecv NetResp`):
   Built on `IxOS.Net.runNetActor`. Binds two loopback UDP sockets on `127.0.0.1:0`, sends
   `"Pure-Ix UDP OK!"` (15 bytes) from socket A to socket B's bound port, receives the
   datagram on socket B (yielding on `-EAGAIN`), verifies source port, byte count (`15`),
   and exact payload equality, closes both sockets, sends `NetCap.quitReq`, logs
   `actor-log tag=730 v0=15 v1=1`, and exits `0`.
4. `IxNetMod.ixNetStreamSrcStep` & `IxNetMod.ixNetStreamSinkStep`:
   100% pure-Ix zero-copy `PF_R` TCP ↔ `Chan StreamMsg` streaming bridges for Shell `pipe`:
   `ix-tcp-src <port>` listens/accepts on `127.0.0.1:<port>` (via startup `StreamConfig.file`)
   and streams the accepted TCP payload into `StreamOut` (`ch2`); `ix-tcp-sink <port>`
   connects to `127.0.0.1:<port>` (retrying cooperatively on `ECONNREFUSED`/`EAGAIN`) and
   writes all `StreamIn` (`ch2`) chunks over TCP.
5. `IxNetMod.ixNetDnsClientStep` (`EntryKind.actor`, `ch0 = chanSend DnsResolveReq`,
   `ch1 = chanRecv DnsResolveResp`):
   Sends `resolveA "ixos.local"` twice: verifies cold miss (`fromCache = 0`) followed by
   zero-copy `PF_R` cache hit (`fromCache = 1`) with identical IPv4, sends `quit 0`, logs
   `actor-log tag=740 v0=ip4 v1=1`, and exits `0`.
6. `IxNetMod.ixNetCryptoClientStep` (`EntryKind.actor`, `ch0 = chanSend TlsProxyReq`,
   `ch1 = chanRecv TlsProxyResp`, optional startup `StreamConfig.file <port>`):
   Connects via the isolated ChaCha20-Poly1305 proxy (default `127.0.0.1:18443`), sends
   `"pure-ix-secret"`, receives and verifies `"ENC-ECHO:pure-ix-secret"` (`23` bytes),
   closes the session, sends `quit 0`, logs `actor-log tag=750 v0=23 v1=1`, and exits `0`.
-/

set_option autoImplicit false

namespace IxNetMod

open IxOS.Fs
open IxOS.Abi
open IxOS.Net
open IxOS.Stream
open IxOS.NetResolver
open IxOS.NetCrypto
open IxOS.Steward

/-! ### Shared Pure-Ix Constants & Zero-`NatLib` Helpers -/

def httpDemoPort : UInt64 := 18088
def cryptoDemoPort : UInt64 := 18443
private def maxPollRetries : UInt64 := 50000

private def httpServerBody : String := "PURE-IX-HTTP-200-OK!\n"
def httpExpectedBytes : UInt64 := 79
def httpExpectedSum : UInt64 := 5526
private def udpPayloadStr : String := "Pure-Ix UDP OK!"
private def cryptoPlainStr : String := "pure-ix-secret"
private def cryptoExpectedEchoStr : String := "ENC-ECHO:pure-ix-secret"

theorem httpExpectedResponse_sound :
    buildHttpOkBytes httpServerBody =
      "HTTP/1.1 200 OK\r\nContent-Length: 21\r\nConnection: close\r\n\r\nPURE-IX-HTTP-200-OK!\n".toByteArray := by
  decide

theorem httpExpectedStats_sound :
    let ts := TextStats.ofBytes (buildHttpOkBytes httpServerBody)
    ts.bytes = httpExpectedBytes ∧ ts.bsum = httpExpectedSum := by
  have hbytes :
      (buildHttpOkBytes httpServerBody).data.toList =
        "HTTP/1.1 200 OK\r\nContent-Length: 21\r\n".toByteArray.data.toList ++
        "Connection: close\r\n\r\nPURE-IX-HTTP-200-OK!\n".toByteArray.data.toList := by
    rw [httpExpectedResponse_sound]; decide
  have hts1 :
      TextStats.updateList TextStats.empty
        "HTTP/1.1 200 OK\r\nContent-Length: 21\r\n".toByteArray.data.toList =
      { bytes := 37, words := 5, lines := 2, bsum := 2496, inW := false } := rfl
  dsimp only [TextStats.ofBytes, TextStats.updateBytes]
  rw [hbytes, ← TextStats.updateList_append, hts1]
  exact ⟨rfl, rfl⟩

private def bytesEqList : List UInt8 → List UInt8 → Bool
  | [], [] => true
  | a :: as, b :: bs => if u8Eq a b then bytesEqList as bs else false
  | _, _ => false

private def parsePortGo (acc : UInt64) : List UInt8 → Option UInt64
  | [] => some acc
  | b :: rest =>
    let n := b.toUInt64
    if u64Lt 47 n && u64Lt n 58 then
      let next := acc * 10 + (n - 48)
      if u64Lt next 65536 then parsePortGo next rest else none
    else none

private def parsePortU64 (s : String) : Option UInt64 :=
  match s.toByteArray.data.toList with
  | [] => none
  | bs => parsePortGo 0 bs

private def dropBytesU64 (n : UInt64) : List UInt8 → List UInt8
  | [] => []
  | b :: rest =>
    if u64Eq n 0 then b :: rest else dropBytesU64 (n - 1) rest

/-! ## 1. 100% Pure-Ix HTTP/1.1 Server + Attenuated Client Orchestrator (`ixNetHttpServerStep`) -/

abbrev NetServerEvent         := CapActorEvent NetReq NetResp
abbrev NetServerStep (S : Type) := CapActorStep S NetReq NetResp

inductive HttpServerSt where
  | init
  | waitListenSend
  | waitListenResp
  | waitMintSend        (listenId boundPort : UInt64)
  | waitMintResp        (listenId boundPort : UInt64)
  | waitOpenDone        (listenId boundPort subReqCid subRespCid : UInt64)
  | waitSpawn           (listenId boundPort doneCid : UInt64)
  | waitAcceptSend      (listenId boundPort doneCid retries : UInt64)
  | waitAcceptResp      (listenId boundPort doneCid retries : UInt64)
  | acceptYield         (listenId boundPort doneCid retries : UInt64)
  | waitReqSend         (listenId boundPort doneCid connId retries : UInt64)
  | waitReqResp         (listenId boundPort doneCid connId retries : UInt64)
  | reqYield            (listenId boundPort doneCid connId retries : UInt64)
  | waitReplySend       (listenId boundPort doneCid connId reqOk retries : UInt64)
                        (replyData : ByteArray)
  | waitReplyResp       (listenId boundPort doneCid connId reqOk retries : UInt64)
                        (replyData : ByteArray)
  | replyYield          (listenId boundPort doneCid connId reqOk retries : UInt64)
                        (replyData : ByteArray)
  | waitCloseConnSend   (listenId boundPort doneCid reqOk : UInt64)
  | waitCloseConnResp   (listenId boundPort doneCid reqOk : UInt64)
  | waitCloseListenSend (boundPort doneCid reqOk : UInt64)
  | waitCloseListenResp (boundPort doneCid reqOk : UInt64)
  | waitClientDone      (boundPort reqOk : UInt64)
  | waitQuitSend        (boundPort okFlag : UInt64)
  | waitQuitResp        (boundPort okFlag : UInt64)
  | done                (code : UInt64)

private def serverFail (stage detail : UInt64) : NetServerStep HttpServerSt :=
  CapActorStep.log 719 stage detail (HttpServerSt.done (if u64Eq detail 0 then stage else detail))

/-- 100% pure-Ix HTTP/1.1 Server actor (`ch0 = chanSend NetReq`, `ch1 = chanRecv NetResp`).
Binds `127.0.0.1:18088`, mints a strictly attenuated single-port connect-only `NetCap`,
spawns pure-Ix `ixNetHttpClientStep`, serves 1 HTTP/1.1 `200 OK` response, waits for client
exit `0`, cleanly stops the net driver via root `NetCap.quitReq`, and logs `tag=710`. -/
def ixNetHttpServerStep (st : HttpServerSt) (ev : NetServerEvent) : NetServerStep HttpServerSt :=
  match st with
  | HttpServerSt.init =>
    CapActorStep.sendFrozen 0 (NetCap.tcpListenReq ipv4Loopback httpDemoPort 16)
      HttpServerSt.waitListenSend
  | HttpServerSt.waitListenSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 HttpServerSt.waitListenResp
    | _ => serverFail 1 0
  | HttpServerSt.waitListenResp =>
    match ev with
    | CapActorEvent.okReply (NetResp.okSocket listenId _ boundPort) _ =>
      CapActorStep.sendFrozen 0 (NetCap.mintCapReq capTcpConnect boundPort boundPort 2)
        (HttpServerSt.waitMintSend listenId boundPort)
    | CapActorEvent.okReply (NetResp.err e) _ => serverFail 2 e
    | _ => serverFail 2 99
  | HttpServerSt.waitMintSend listenId boundPort =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitMintResp listenId boundPort)
    | _ => serverFail 3 0
  | HttpServerSt.waitMintResp listenId boundPort =>
    match ev with
    | CapActorEvent.okReply (NetResp.okSubCap subReqCid subRespCid) _ =>
      CapActorStep.openChan natWordHash 1
        (HttpServerSt.waitOpenDone listenId boundPort subReqCid subRespCid)
    | CapActorEvent.okReply (NetResp.err e) _ => serverFail 4 e
    | _ => serverFail 4 99
  | HttpServerSt.waitOpenDone listenId boundPort subReqCid subRespCid =>
    match ev with
    | CapActorEvent.okWord doneCid =>
      let args : List DynSpawnArg :=
        [ DynSpawnArg.chanSend subReqCid netReqHash
        , DynSpawnArg.chanRecv subRespCid netRespHash
        , DynSpawnArg.chanSend doneCid natWordHash ]
      CapActorStep.spawnTyped ixNetHttpClientAddr args
        (HttpServerSt.waitSpawn listenId boundPort doneCid)
    | _ => serverFail 5 0
  | HttpServerSt.waitSpawn listenId boundPort doneCid =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.sendFrozen 0 (NetCap.tcpAcceptReq listenId)
        (HttpServerSt.waitAcceptSend listenId boundPort doneCid 0)
    | _ => serverFail 6 0
  | HttpServerSt.waitAcceptSend listenId boundPort doneCid retries =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitAcceptResp listenId boundPort doneCid retries)
    | _ => serverFail 7 0
  | HttpServerSt.waitAcceptResp listenId boundPort doneCid retries =>
    match ev with
    | CapActorEvent.okReply (NetResp.okAccept connId _ _) _ =>
      CapActorStep.sendFrozen 0 (NetCap.recvReq connId maxNetChunkBytes)
        (HttpServerSt.waitReqSend listenId boundPort doneCid connId 0)
    | CapActorEvent.okReply (NetResp.err e) _ =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        CapActorStep.yield (HttpServerSt.acceptYield listenId boundPort doneCid (retries + 1))
      else
        serverFail 8 e
    | _ => serverFail 8 99
  | HttpServerSt.acceptYield listenId boundPort doneCid retries =>
    CapActorStep.sendFrozen 0 (NetCap.tcpAcceptReq listenId)
      (HttpServerSt.waitAcceptSend listenId boundPort doneCid retries)
  | HttpServerSt.waitReqSend listenId boundPort doneCid connId retries =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitReqResp listenId boundPort doneCid connId retries)
    | _ => serverFail 9 0
  | HttpServerSt.waitReqResp listenId boundPort doneCid connId retries =>
    match ev with
    | CapActorEvent.okReply (NetResp.okBytes eof data) _ =>
      let got := byteArrayLenU64 data
      if u64Eq got 0 && u64Eq eof 0 && u64Lt retries maxPollRetries then
        CapActorStep.yield
          (HttpServerSt.reqYield listenId boundPort doneCid connId (retries + 1))
      else
        let reqOk : UInt64 :=
          if netBytesHasPrefix httpGetPrefixBytes data.data.toList then 1 else 0
        let replyData := buildHttpOkBytes httpServerBody
        CapActorStep.sendFrozen 0 (NetCap.sendReq connId replyData)
          (HttpServerSt.waitReplySend listenId boundPort doneCid connId reqOk 0 replyData)
    | CapActorEvent.okReply (NetResp.err e) _ =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        CapActorStep.yield
          (HttpServerSt.reqYield listenId boundPort doneCid connId (retries + 1))
      else
        serverFail 10 e
    | _ => serverFail 10 99
  | HttpServerSt.reqYield listenId boundPort doneCid connId retries =>
    CapActorStep.sendFrozen 0 (NetCap.recvReq connId maxNetChunkBytes)
      (HttpServerSt.waitReqSend listenId boundPort doneCid connId retries)
  | HttpServerSt.waitReplySend listenId boundPort doneCid connId reqOk retries replyData =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1
        (HttpServerSt.waitReplyResp listenId boundPort doneCid connId reqOk retries replyData)
    | _ => serverFail 11 0
  | HttpServerSt.waitReplyResp listenId boundPort doneCid connId reqOk retries replyData =>
    match ev with
    | CapActorEvent.okReply (NetResp.okSent _) _ =>
      CapActorStep.sendFrozen 0 (NetCap.closeReq connId)
        (HttpServerSt.waitCloseConnSend listenId boundPort doneCid reqOk)
    | CapActorEvent.okReply (NetResp.err e) _ =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        CapActorStep.yield
          (HttpServerSt.replyYield listenId boundPort doneCid connId reqOk (retries + 1) replyData)
      else
        serverFail 12 e
    | _ => serverFail 12 99
  | HttpServerSt.replyYield listenId boundPort doneCid connId reqOk retries replyData =>
    CapActorStep.sendFrozen 0 (NetCap.sendReq connId replyData)
      (HttpServerSt.waitReplySend listenId boundPort doneCid connId reqOk retries replyData)
  | HttpServerSt.waitCloseConnSend listenId boundPort doneCid reqOk =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitCloseConnResp listenId boundPort doneCid reqOk)
    | _ => serverFail 13 0
  | HttpServerSt.waitCloseConnResp listenId boundPort doneCid reqOk =>
    CapActorStep.sendFrozen 0 (NetCap.closeReq listenId)
      (HttpServerSt.waitCloseListenSend boundPort doneCid reqOk)
  | HttpServerSt.waitCloseListenSend boundPort doneCid reqOk =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitCloseListenResp boundPort doneCid reqOk)
    | _ => serverFail 14 0
  | HttpServerSt.waitCloseListenResp boundPort doneCid reqOk =>
    CapActorStep.recvChan doneCid natWordHash 2 (HttpServerSt.waitClientDone boundPort reqOk)
  | HttpServerSt.waitClientDone boundPort reqOk =>
    match ev with
    | CapActorEvent.okWord clientExit =>
      let okFlag : UInt64 := if u64Eq reqOk 1 && u64Eq clientExit 0 then 1 else 0
      CapActorStep.sendFrozen 0 NetCap.quitReq (HttpServerSt.waitQuitSend boundPort okFlag)
    | _ => serverFail 15 0
  | HttpServerSt.waitQuitSend boundPort okFlag =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recv 1 (HttpServerSt.waitQuitResp boundPort okFlag)
    | _ => serverFail 16 0
  | HttpServerSt.waitQuitResp boundPort okFlag =>
    let exitCode : UInt64 := if u64Eq okFlag 1 then 0 else 1
    CapActorStep.log 710 boundPort okFlag (HttpServerSt.done exitCode)
  | HttpServerSt.done code =>
    CapActorStep.exit code

/-! ## 2. 100% Pure-Ix HTTP/1.1 Client Actor (`ixNetHttpClientStep`) -/

inductive HttpClientSt where
  | connect      (retries : UInt64)
  | afterConnect (retries : UInt64)
  | afterSend    (sockId : UInt64)
  | recvFirst    (sockId retries : UInt64)
  | afterFirst   (sockId retries : UInt64)
  | afterDrain   (sockId firstBytes firstSum : UInt64)
  | afterClose   (totalBytes totalSum : UInt64)
  | afterQuit    (totalBytes totalSum : UInt64)
  | done         (code : UInt64)

private def httpClientFail (stage detail : UInt64) : NetAction HttpClientSt :=
  NetAction.log 729 stage detail (HttpClientSt.done (if u64Eq detail 0 then stage else detail))

private def httpClientVerifyAndClose (sockId totalBytes totalSum : UInt64) :
    NetAction HttpClientSt :=
  if u64Eq totalBytes httpExpectedBytes && u64Eq totalSum httpExpectedSum then
    NetAction.rpc NetCap.root (NetCap.closeReq sockId)
      (HttpClientSt.afterClose totalBytes totalSum)
  else
    httpClientFail 7 totalBytes

private def httpClientHandler (st : HttpClientSt) (ev : NetClientEvent) :
    NetAction HttpClientSt :=
  match st with
  | HttpClientSt.connect retries =>
    NetAction.rpc NetCap.root (NetCap.tcpConnectReq ipv4Loopback httpDemoPort)
      (HttpClientSt.afterConnect retries)
  | HttpClientSt.afterConnect retries =>
    match ev with
    | NetClientEvent.resp (NetResp.okSocket sockId _ _) =>
      NetAction.sendAll NetCap.root sockId [buildHttpGetBytes "/status" "localhost"]
        (HttpClientSt.afterSend sockId)
    | NetClientEvent.resp (NetResp.err e) =>
      if (u64Eq e errConnRefused || u64Eq e errAgain) && u64Lt retries maxPollRetries then
        NetAction.yield (HttpClientSt.connect (retries + 1))
      else
        httpClientFail 1 e
    | _ => httpClientFail 1 99
  | HttpClientSt.afterSend sockId =>
    match ev with
    | NetClientEvent.sendDone _ =>
      NetAction.rpc NetCap.root (NetCap.recvReq sockId maxNetChunkBytes)
        (HttpClientSt.afterFirst sockId 0)
    | NetClientEvent.netErr e => httpClientFail 2 e
    | _ => httpClientFail 2 99
  | HttpClientSt.recvFirst sockId retries =>
    NetAction.rpc NetCap.root (NetCap.recvReq sockId maxNetChunkBytes)
      (HttpClientSt.afterFirst sockId retries)
  | HttpClientSt.afterFirst sockId retries =>
    match ev with
    | NetClientEvent.resp (NetResp.okBytes eof data) =>
      let got := byteArrayLenU64 data
      if u64Eq got 0 && u64Eq eof 0 && u64Lt retries maxPollRetries then
        NetAction.yield (HttpClientSt.recvFirst sockId (retries + 1))
      else if !isHttp200OkBytes data then
        httpClientFail 3 got
      else
        let ts0 := TextStats.ofBytes data
        if u64Eq eof 1 then
          httpClientVerifyAndClose sockId ts0.bytes ts0.bsum
        else
          NetAction.recvAll NetCap.root sockId 16
            (HttpClientSt.afterDrain sockId ts0.bytes ts0.bsum)
    | NetClientEvent.resp (NetResp.err e) =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        NetAction.yield (HttpClientSt.recvFirst sockId (retries + 1))
      else
        httpClientFail 4 e
    | _ => httpClientFail 4 99
  | HttpClientSt.afterDrain sockId firstBytes firstSum =>
    match ev with
    | NetClientEvent.recvAllDone remBytes _ remSum _ =>
      httpClientVerifyAndClose sockId (firstBytes + remBytes) (firstSum + remSum)
    | NetClientEvent.netErr e => httpClientFail 5 e
    | _ => httpClientFail 5 99
  | HttpClientSt.afterClose totalBytes totalSum =>
    NetAction.rpc NetCap.root NetCap.quitReq (HttpClientSt.afterQuit totalBytes totalSum)
  | HttpClientSt.afterQuit totalBytes totalSum =>
    match ev with
    | NetClientEvent.resp (NetResp.okUnit _) =>
      NetAction.log 720 totalBytes totalSum (HttpClientSt.done 0)
    | NetClientEvent.resp (NetResp.err e) =>
      if u64Eq e IxOS.Net.errPerm then
        -- Expected when running under an attenuated non-root `NetCap`!
        NetAction.log 720 totalBytes totalSum (HttpClientSt.done 0)
      else
        httpClientFail 6 e
    | _ => httpClientFail 6 99
  | HttpClientSt.done code =>
    NetAction.exit code

/-- 100% pure-Ix HTTP/1.1 Client actor built on `IxOS.Net.runNetActor`. -/
def ixNetHttpClientStep (st : NetDriverState HttpClientSt) (ev : NetActorEvent) :
    NetActorStep (NetDriverState HttpClientSt) :=
  runNetActor (HttpClientSt.connect 0) httpClientHandler st ev

/-! ## 3. 100% Pure-Ix Loopback UDP Echo Actor (`ixNetUdpEchoStep`) -/

inductive UdpEchoSt where
  | start
  | afterBindA
  | afterBindB     (sockA portA : UInt64)
  | afterSend      (sockA portA sockB : UInt64)
  | recvDgram      (sockA portA sockB retries : UInt64)
  | afterRecv      (sockA portA sockB retries : UInt64)
  | afterCloseB    (sockA gotLen : UInt64)
  | afterCloseA    (gotLen : UInt64)
  | afterQuit      (gotLen : UInt64)
  | done           (code : UInt64)

private def udpFail (stage detail : UInt64) : NetAction UdpEchoSt :=
  NetAction.log 739 stage detail (UdpEchoSt.done (if u64Eq detail 0 then stage else detail))

private def udpEchoHandler (st : UdpEchoSt) (ev : NetClientEvent) : NetAction UdpEchoSt :=
  match st with
  | UdpEchoSt.start =>
    NetAction.rpc NetCap.root (NetCap.udpBindReq ipv4Loopback 0) UdpEchoSt.afterBindA
  | UdpEchoSt.afterBindA =>
    match ev with
    | NetClientEvent.resp (NetResp.okSocket sockA _ portA) =>
      NetAction.rpc NetCap.root (NetCap.udpBindReq ipv4Loopback 0)
        (UdpEchoSt.afterBindB sockA portA)
    | NetClientEvent.resp (NetResp.err e) => udpFail 1 e
    | _ => udpFail 1 99
  | UdpEchoSt.afterBindB sockA portA =>
    match ev with
    | NetClientEvent.resp (NetResp.okSocket sockB _ portB) =>
      NetAction.rpc NetCap.root
        (NetCap.udpSendToReq sockA ipv4Loopback portB udpPayloadStr.toByteArray)
        (UdpEchoSt.afterSend sockA portA sockB)
    | NetClientEvent.resp (NetResp.err e) => udpFail 2 e
    | _ => udpFail 2 99
  | UdpEchoSt.afterSend sockA portA sockB =>
    match ev with
    | NetClientEvent.resp (NetResp.okSent _) =>
      NetAction.rpc NetCap.root (NetCap.udpRecvFromReq sockB maxNetChunkBytes)
        (UdpEchoSt.afterRecv sockA portA sockB 0)
    | NetClientEvent.resp (NetResp.err e) => udpFail 3 e
    | _ => udpFail 3 99
  | UdpEchoSt.recvDgram sockA portA sockB retries =>
    NetAction.rpc NetCap.root (NetCap.udpRecvFromReq sockB maxNetChunkBytes)
      (UdpEchoSt.afterRecv sockA portA sockB retries)
  | UdpEchoSt.afterRecv sockA portA sockB retries =>
    match ev with
    | NetClientEvent.resp (NetResp.okDatagram _ srcPort data) =>
      let gotLen := byteArrayLenU64 data
      let payloadOk := bytesEqList data.data.toList udpPayloadStr.toByteArray.data.toList
      if u64Eq srcPort portA && u64Eq gotLen 15 && payloadOk then
        NetAction.rpc NetCap.root (NetCap.closeReq sockB) (UdpEchoSt.afterCloseB sockA gotLen)
      else
        udpFail 4 gotLen
    | NetClientEvent.resp (NetResp.err e) =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        NetAction.yield (UdpEchoSt.recvDgram sockA portA sockB (retries + 1))
      else
        udpFail 5 e
    | _ => udpFail 5 99
  | UdpEchoSt.afterCloseB sockA gotLen =>
    NetAction.rpc NetCap.root (NetCap.closeReq sockA) (UdpEchoSt.afterCloseA gotLen)
  | UdpEchoSt.afterCloseA gotLen =>
    NetAction.rpc NetCap.root NetCap.quitReq (UdpEchoSt.afterQuit gotLen)
  | UdpEchoSt.afterQuit gotLen =>
    NetAction.log 730 gotLen 1 (UdpEchoSt.done 0)
  | UdpEchoSt.done code =>
    NetAction.exit code

/-- 100% pure-Ix loopback UDP echo actor built on `IxOS.Net.runNetActor`. -/
def ixNetUdpEchoStep (st : NetDriverState UdpEchoSt) (ev : NetActorEvent) :
    NetActorStep (NetDriverState UdpEchoSt) :=
  runNetActor UdpEchoSt.start udpEchoHandler st ev

/-! ## 4. 100% Pure-Ix `NetCap` TCP ↔ `Chan StreamMsg` Zero-Copy `PF_R` Bridges -/

/-- State machine for `ixNetStreamSrcStep` (`ix-tcp-src <port>`, constructor 0 `init` nullary). -/
inductive TcpStreamSrcSt where
  | init
  | waitListenSend
  | waitListenResp
  | waitAcceptSend      (listenId retries : UInt64)
  | waitAcceptResp      (listenId retries : UInt64)
  | acceptYield         (listenId retries : UInt64)
  | waitRecvSend        (listenId connId totalBytes totalChunks retries : UInt64)
  | waitRecvResp        (listenId connId totalBytes totalChunks retries : UInt64)
  | recvYield           (listenId connId totalBytes totalChunks retries : UInt64)
  | waitChunkSend       (listenId connId totalBytes totalChunks : UInt64) (isEof : Bool)
  | waitCloseConnSend   (listenId totalBytes totalChunks : UInt64)
  | waitCloseConnResp   (listenId totalBytes totalChunks : UInt64)
  | waitCloseListenSend (totalBytes totalChunks : UInt64)
  | waitCloseListenResp (totalBytes totalChunks : UInt64)
  | waitEofSend         (totalBytes totalChunks : UInt64)
  | waitErrCloseConnSnd (listenId errno : UInt64) (sendStreamErr : Bool)
  | waitErrCloseConnRsp (listenId errno : UInt64) (sendStreamErr : Bool)
  | waitErrCloseLstnSnd (errno : UInt64) (sendStreamErr : Bool)
  | waitErrCloseLstnRsp (errno : UInt64) (sendStreamErr : Bool)
  | waitErrSend         (errno : UInt64)
  | done                (code : UInt64)

/-- Pure-Ix `NetCap` TCP-Listen/Accept → `StreamOut` (`Chan StreamMsg`) zero-copy `PF_R` source
bridge (`ix-tcp-src <port>`):
- `ch0` = `chanSend NetReq` (attenuated loopback `capTcpListen` on `[port..port]`),
  `ch1` = `chanRecv NetResp`, `ch2` = `chanSend StreamMsg`.
- Reads loopback listen port from startup `okCfg (StreamConfig.file portStr)`, binds
  `127.0.0.1:<port>`, accepts one TCP peer (yielding cooperatively on `EAGAIN`), streams all
  received chunks onto `StreamOut` (`ch2`), closes both connection and listener sockets cleanly
  on peer FIN (or downstream `EPIPE`), emits `StreamMsg.eof`, and logs `tag=650`. -/
def ixNetStreamSrcStep (st : TcpStreamSrcSt) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep TcpStreamSrcSt :=
  match st with
  | TcpStreamSrcSt.init =>
    match ev with
    | NetBridgeActorEvent.okCfg (StreamConfig.file portStr) _ =>
      match parsePortU64 portStr with
      | some p =>
        if u64Eq p 0 then
          NetBridgeActorStep.exit IxOS.Net.errInval
        else
          NetBridgeActorStep.sendNet 0 (NetCap.tcpListenReq ipv4Loopback p 16)
            TcpStreamSrcSt.waitListenSend
      | none => NetBridgeActorStep.exit IxOS.Net.errInval
    | _ => NetBridgeActorStep.exit IxOS.Net.errInval
  | TcpStreamSrcSt.waitListenSend =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 TcpStreamSrcSt.waitListenResp
    | _ => NetBridgeActorStep.exit 81
  | TcpStreamSrcSt.waitListenResp =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | NetResp.okSocket listenId _ _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.tcpAcceptReq listenId)
          (TcpStreamSrcSt.waitAcceptSend listenId 0)
      | NetResp.err e =>
        NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (TcpStreamSrcSt.waitErrSend e)
      | _ => NetBridgeActorStep.exit 82
    | _ => NetBridgeActorStep.exit 83
  | TcpStreamSrcSt.waitAcceptSend listenId retries =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSrcSt.waitAcceptResp listenId retries)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
        (TcpStreamSrcSt.waitErrCloseLstnSnd 84 true)
  | TcpStreamSrcSt.waitAcceptResp listenId retries =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | NetResp.okAccept connId _ _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.recvReq connId maxNetChunkBytes)
          (TcpStreamSrcSt.waitRecvSend listenId connId 0 0 0)
      | NetResp.err e =>
        if u64Eq e errAgain && u64Lt retries maxPollRetries then
          NetBridgeActorStep.yield (TcpStreamSrcSt.acceptYield listenId (retries + 1))
        else
          NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
            (TcpStreamSrcSt.waitErrCloseLstnSnd e true)
      | _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
          (TcpStreamSrcSt.waitErrCloseLstnSnd 85 true)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
        (TcpStreamSrcSt.waitErrCloseLstnSnd 86 true)
  | TcpStreamSrcSt.acceptYield listenId retries =>
    NetBridgeActorStep.sendNet 0 (NetCap.tcpAcceptReq listenId)
      (TcpStreamSrcSt.waitAcceptSend listenId retries)
  | TcpStreamSrcSt.waitRecvSend listenId connId totalBytes totalChunks retries =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1
        (TcpStreamSrcSt.waitRecvResp listenId connId totalBytes totalChunks retries)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
        (TcpStreamSrcSt.waitErrCloseConnSnd listenId 84 true)
  | TcpStreamSrcSt.waitRecvResp listenId connId totalBytes totalChunks retries =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | NetResp.okBytes eof data =>
        let got := byteArrayLenU64 data
        if u64Eq got 0 then
          if u64Eq eof 1 then
            NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
              (TcpStreamSrcSt.waitCloseConnSend listenId totalBytes totalChunks)
          else if u64Lt retries maxPollRetries then
            NetBridgeActorStep.yield
              (TcpStreamSrcSt.recvYield listenId connId totalBytes totalChunks (retries + 1))
          else
            NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
              (TcpStreamSrcSt.waitErrCloseConnSnd listenId 110 true)
        else
          let totalBytes' := totalBytes + got
          let totalChunks' := totalChunks + 1
          let isEof := u64Eq eof 1
          NetBridgeActorStep.sendStream 2 (StreamMsg.chunk totalChunks data)
            (TcpStreamSrcSt.waitChunkSend listenId connId totalBytes' totalChunks' isEof)
      | NetResp.err e =>
        if u64Eq e errAgain && u64Lt retries maxPollRetries then
          NetBridgeActorStep.yield
            (TcpStreamSrcSt.recvYield listenId connId totalBytes totalChunks (retries + 1))
        else
          NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
            (TcpStreamSrcSt.waitErrCloseConnSnd listenId e true)
      | _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
          (TcpStreamSrcSt.waitErrCloseConnSnd listenId 85 true)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
        (TcpStreamSrcSt.waitErrCloseConnSnd listenId 86 true)
  | TcpStreamSrcSt.recvYield listenId connId totalBytes totalChunks retries =>
    NetBridgeActorStep.sendNet 0 (NetCap.recvReq connId maxNetChunkBytes)
      (TcpStreamSrcSt.waitRecvSend listenId connId totalBytes totalChunks retries)
  | TcpStreamSrcSt.waitChunkSend listenId connId totalBytes totalChunks isEof =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      if isEof then
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
          (TcpStreamSrcSt.waitCloseConnSend listenId totalBytes totalChunks)
      else
        NetBridgeActorStep.sendNet 0 (NetCap.recvReq connId maxNetChunkBytes)
          (TcpStreamSrcSt.waitRecvSend listenId connId totalBytes totalChunks 0)
    | _ =>
      -- Downstream closed early (EPIPE): close both sockets cleanly before exiting 32.
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq connId)
        (TcpStreamSrcSt.waitErrCloseConnSnd listenId 32 false)
  | TcpStreamSrcSt.waitCloseConnSend listenId totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1
        (TcpStreamSrcSt.waitCloseConnResp listenId totalBytes totalChunks)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
        (TcpStreamSrcSt.waitCloseListenSend totalBytes totalChunks)
  | TcpStreamSrcSt.waitCloseConnResp listenId totalBytes totalChunks =>
    NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
      (TcpStreamSrcSt.waitCloseListenSend totalBytes totalChunks)
  | TcpStreamSrcSt.waitCloseListenSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSrcSt.waitCloseListenResp totalBytes totalChunks)
    | _ =>
      NetBridgeActorStep.sendStream 2 (StreamMsg.eof totalBytes totalChunks)
        (TcpStreamSrcSt.waitEofSend totalBytes totalChunks)
  | TcpStreamSrcSt.waitCloseListenResp totalBytes totalChunks =>
    NetBridgeActorStep.sendStream 2 (StreamMsg.eof totalBytes totalChunks)
      (TcpStreamSrcSt.waitEofSend totalBytes totalChunks)
  | TcpStreamSrcSt.waitEofSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.log 650 totalBytes totalChunks (TcpStreamSrcSt.done 0)
    | _ => NetBridgeActorStep.exit 32
  | TcpStreamSrcSt.waitErrCloseConnSnd listenId e sendStreamErr =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSrcSt.waitErrCloseConnRsp listenId e sendStreamErr)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
        (TcpStreamSrcSt.waitErrCloseLstnSnd e sendStreamErr)
  | TcpStreamSrcSt.waitErrCloseConnRsp listenId e sendStreamErr =>
    NetBridgeActorStep.sendNet 0 (NetCap.closeReq listenId)
      (TcpStreamSrcSt.waitErrCloseLstnSnd e sendStreamErr)
  | TcpStreamSrcSt.waitErrCloseLstnSnd e sendStreamErr =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSrcSt.waitErrCloseLstnRsp e sendStreamErr)
    | _ =>
      if sendStreamErr then
        NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (TcpStreamSrcSt.waitErrSend e)
      else
        NetBridgeActorStep.log 659 e 0 (TcpStreamSrcSt.done e)
  | TcpStreamSrcSt.waitErrCloseLstnRsp e sendStreamErr =>
    if sendStreamErr then
      NetBridgeActorStep.sendStream 2 (StreamMsg.err e) (TcpStreamSrcSt.waitErrSend e)
    else
      NetBridgeActorStep.log 659 e 0 (TcpStreamSrcSt.done e)
  | TcpStreamSrcSt.waitErrSend e =>
    NetBridgeActorStep.log 659 e 0 (TcpStreamSrcSt.done e)
  | TcpStreamSrcSt.done code =>
    NetBridgeActorStep.exit code

/-- State machine for `ixNetStreamSinkStep` (`ix-tcp-sink <port>`, constructor 0 `init` nullary). -/
inductive TcpStreamSinkSt where
  | init
  | waitConnectSend     (port retries : UInt64)
  | waitConnectResp     (port retries : UInt64)
  | connectYield        (port retries : UInt64)
  | waitStream          (sockId totalBytes totalChunks : UInt64)
  | waitSendReq         (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks retries : UInt64)
  | waitSendResp        (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks retries : UInt64)
  | waitSendYield       (sockId : UInt64) (cur : ByteArray) (totalBytes totalChunks retries : UInt64)
  | waitCloseSend       (totalBytes totalChunks : UInt64)
  | waitCloseResp       (totalBytes totalChunks : UInt64)
  | waitNetErrCloseSend (errno : UInt64)
  | waitNetErrCloseResp (errno : UInt64)
  | waitErrCloseSend    (errno : UInt64)
  | waitErrCloseResp    (errno : UInt64)
  | done                (code : UInt64)

/-- Pure-Ix `StreamIn` (`Chan StreamMsg`) → `NetCap` TCP writer sink bridge (`ix-tcp-sink <port>`):
- `ch0` = `chanSend NetReq` (attenuated loopback `capTcpConnect` on `[port..port]`),
  `ch1` = `chanRecv NetResp`, `ch2` = `chanRecv StreamMsg`.
- Reads destination loopback port from startup `okCfg (StreamConfig.file portStr)`, connects to
  `127.0.0.1:<port>` (retrying cooperatively on `ECONNREFUSED`/`EAGAIN` via `yield`), writes
  every `StreamMsg.chunk` over TCP (handling partial writes & `EAGAIN`), closes the socket
  cleanly on `StreamMsg.eof`, and logs `tag=660`. -/
def ixNetStreamSinkStep (st : TcpStreamSinkSt) (ev : NetBridgeActorEvent) :
    NetBridgeActorStep TcpStreamSinkSt :=
  match st with
  | TcpStreamSinkSt.init =>
    match ev with
    | NetBridgeActorEvent.okCfg (StreamConfig.file portStr) _ =>
      match parsePortU64 portStr with
      | some p =>
        if u64Eq p 0 then
          NetBridgeActorStep.exit IxOS.Net.errInval
        else
          NetBridgeActorStep.sendNet 0 (NetCap.tcpConnectReq ipv4Loopback p)
            (TcpStreamSinkSt.waitConnectSend p 0)
      | none => NetBridgeActorStep.exit IxOS.Net.errInval
    | _ => NetBridgeActorStep.exit IxOS.Net.errInval
  | TcpStreamSinkSt.waitConnectSend port retries =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSinkSt.waitConnectResp port retries)
    | _ => NetBridgeActorStep.exit 81
  | TcpStreamSinkSt.waitConnectResp port retries =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | NetResp.okSocket sockId _ _ =>
        NetBridgeActorStep.recv 2 (TcpStreamSinkSt.waitStream sockId 0 0)
      | NetResp.err e =>
        if (u64Eq e errConnRefused || u64Eq e errAgain) && u64Lt retries maxPollRetries then
          NetBridgeActorStep.yield (TcpStreamSinkSt.connectYield port (retries + 1))
        else
          NetBridgeActorStep.log 663 e 0 (TcpStreamSinkSt.done e)
      | _ => NetBridgeActorStep.exit 82
    | _ => NetBridgeActorStep.exit 83
  | TcpStreamSinkSt.connectYield port retries =>
    NetBridgeActorStep.sendNet 0 (NetCap.tcpConnectReq ipv4Loopback port)
      (TcpStreamSinkSt.waitConnectSend port retries)
  | TcpStreamSinkSt.waitStream sockId totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okObj msg _ =>
      match msg with
      | StreamMsg.chunk _ data =>
        if u64Eq (byteArrayLenU64 data) 0 then
          NetBridgeActorStep.recv 2 (TcpStreamSinkSt.waitStream sockId totalBytes (totalChunks + 1))
        else
          NetBridgeActorStep.sendNet 0 (NetCap.sendReq sockId data)
            (TcpStreamSinkSt.waitSendReq sockId data totalBytes totalChunks 0)
      | StreamMsg.eof _ _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
          (TcpStreamSinkSt.waitCloseSend totalBytes totalChunks)
      | StreamMsg.err e =>
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
          (TcpStreamSinkSt.waitErrCloseSend e)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
        (TcpStreamSinkSt.waitErrCloseSend 85)
  | TcpStreamSinkSt.waitSendReq sockId cur totalBytes totalChunks retries =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1
        (TcpStreamSinkSt.waitSendResp sockId cur totalBytes totalChunks retries)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
        (TcpStreamSinkSt.waitNetErrCloseSend 86)
  | TcpStreamSinkSt.waitSendResp sockId cur totalBytes totalChunks retries =>
    match ev with
    | NetBridgeActorEvent.okReply r _ =>
      match r with
      | NetResp.okSent n =>
        let curLen := byteArrayLenU64 cur
        if u64Lt n curLen then
          let rem := ByteArray.mk (dropBytesU64 n cur.data.toList).toArray
          NetBridgeActorStep.yield
            (TcpStreamSinkSt.waitSendYield sockId rem (totalBytes + n) totalChunks 0)
        else
          NetBridgeActorStep.recv 2
            (TcpStreamSinkSt.waitStream sockId (totalBytes + n) (totalChunks + 1))
      | NetResp.err e =>
        if u64Eq e errAgain && u64Lt retries maxPollRetries then
          NetBridgeActorStep.yield
            (TcpStreamSinkSt.waitSendYield sockId cur totalBytes totalChunks (retries + 1))
        else
          NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
            (TcpStreamSinkSt.waitNetErrCloseSend e)
      | _ =>
        NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
          (TcpStreamSinkSt.waitNetErrCloseSend 87)
    | _ =>
      NetBridgeActorStep.sendNet 0 (NetCap.closeReq sockId)
        (TcpStreamSinkSt.waitNetErrCloseSend 88)
  | TcpStreamSinkSt.waitSendYield sockId cur totalBytes totalChunks retries =>
    NetBridgeActorStep.sendNet 0 (NetCap.sendReq sockId cur)
      (TcpStreamSinkSt.waitSendReq sockId cur totalBytes totalChunks retries)
  | TcpStreamSinkSt.waitCloseSend totalBytes totalChunks =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSinkSt.waitCloseResp totalBytes totalChunks)
    | _ => NetBridgeActorStep.log 660 totalBytes totalChunks (TcpStreamSinkSt.done 0)
  | TcpStreamSinkSt.waitCloseResp totalBytes totalChunks =>
    NetBridgeActorStep.log 660 totalBytes totalChunks (TcpStreamSinkSt.done 0)
  | TcpStreamSinkSt.waitNetErrCloseSend e =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSinkSt.waitNetErrCloseResp e)
    | _ => NetBridgeActorStep.log 663 e 0 (TcpStreamSinkSt.done e)
  | TcpStreamSinkSt.waitNetErrCloseResp e =>
    NetBridgeActorStep.log 663 e 0 (TcpStreamSinkSt.done e)
  | TcpStreamSinkSt.waitErrCloseSend e =>
    match ev with
    | NetBridgeActorEvent.okWord _ =>
      NetBridgeActorStep.recv 1 (TcpStreamSinkSt.waitErrCloseResp e)
    | _ => NetBridgeActorStep.log 669 e 0 (TcpStreamSinkSt.done e)
  | TcpStreamSinkSt.waitErrCloseResp e =>
    NetBridgeActorStep.log 669 e 0 (TcpStreamSinkSt.done e)
  | TcpStreamSinkSt.done code =>
    NetBridgeActorStep.exit code

/-! ## 5. 100% Pure-Ix Isolated DNS Resolver Client Actor (`ixNetDnsClientStep`) -/

inductive DnsActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : DnsResolveReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : DnsResolveResp) (info : UInt64)

inductive DnsActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : DnsResolveReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : DnsResolveReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)

inductive DnsClientSt where
  | init
  | waitSend1
  | waitResp1
  | waitSend2   (ip4 : UInt64)
  | waitResp2   (ip4 : UInt64)
  | waitQuitSnd (ip4 : UInt64)
  | waitQuitRsp (ip4 : UInt64)
  | done        (code : UInt64)

private def dnsClientFail (stage detail : UInt64) : DnsActorStep DnsClientSt :=
  DnsActorStep.log 749 stage detail (DnsClientSt.done (if u64Eq detail 0 then stage else detail))

/-- 100% pure-Ix DNS resolver client actor (`ch0 = chanSend DnsResolveReq`,
`ch1 = chanRecv DnsResolveResp`). Verifies cold miss (`fromCache = 0`) followed by zero-copy
`PF_R` TTL cache hit (`fromCache = 1`) for `"ixos.local"`, sends `quit 0`, and logs `tag=740`. -/
def ixNetDnsClientStep (st : DnsClientSt) (ev : DnsActorEvent) : DnsActorStep DnsClientSt :=
  match st with
  | DnsClientSt.init =>
    DnsActorStep.sendFrozen 0 (DnsCap.resolveAReq "ixos.local") DnsClientSt.waitSend1
  | DnsClientSt.waitSend1 =>
    match ev with
    | DnsActorEvent.okWord _ => DnsActorStep.recv 1 DnsClientSt.waitResp1
    | _ => dnsClientFail 1 0
  | DnsClientSt.waitResp1 =>
    match ev with
    | DnsActorEvent.okReply (DnsResolveResp.okA ip4 _ fromCache) _ =>
      if u64Eq fromCache 0 then
        DnsActorStep.sendFrozen 0 (DnsCap.resolveAReq "ixos.local") (DnsClientSt.waitSend2 ip4)
      else
        dnsClientFail 2 fromCache
    | DnsActorEvent.okReply (DnsResolveResp.err e) _ => dnsClientFail 3 e
    | _ => dnsClientFail 3 99
  | DnsClientSt.waitSend2 ip4 =>
    match ev with
    | DnsActorEvent.okWord _ => DnsActorStep.recv 1 (DnsClientSt.waitResp2 ip4)
    | _ => dnsClientFail 4 0
  | DnsClientSt.waitResp2 ip4 =>
    match ev with
    | DnsActorEvent.okReply (DnsResolveResp.okA ip4b _ fromCache) _ =>
      if u64Eq ip4b ip4 && u64Eq fromCache 1 then
        DnsActorStep.sendFrozen 0 (DnsCap.quitReq 0) (DnsClientSt.waitQuitSnd ip4)
      else
        dnsClientFail 5 fromCache
    | DnsActorEvent.okReply (DnsResolveResp.err e) _ => dnsClientFail 6 e
    | _ => dnsClientFail 6 99
  | DnsClientSt.waitQuitSnd ip4 =>
    match ev with
    | DnsActorEvent.okWord _ => DnsActorStep.recv 1 (DnsClientSt.waitQuitRsp ip4)
    | _ => dnsClientFail 7 0
  | DnsClientSt.waitQuitRsp ip4 =>
    DnsActorStep.log 740 ip4 1 (DnsClientSt.done 0)
  | DnsClientSt.done code =>
    DnsActorStep.exit code

/-! ## 6. 100% Pure-Ix ChaCha20-Poly1305 Transport Proxy Client Actor (`ixNetCryptoClientStep`) -/

inductive CryptoActorEvent where
  | init
  | okWord  (val : UInt64)
  | okObj   (obj : TlsProxyReq) (info : UInt64)
  | err     (code : UInt64)
  | okReply (rep : TlsProxyResp) (info : UInt64)
  | okCfg   (cfg : StreamConfig) (info : UInt64)

inductive CryptoActorStep (S : Type) where
  | exit       (code : UInt64)
  | yield      (next : S)
  | log        (code v0 v1 : UInt64) (next : S)
  | sendFrozen (chanIdx : UInt64) (val : TlsProxyReq) (next : S)
  | sendOwned  (chanIdx : UInt64) (val : TlsProxyReq) (next : S)
  | recv       (chanIdx : UInt64) (next : S)

inductive CryptoClientSt where
  | init
  | waitConnSend
  | waitConnResp
  | waitSendReq  (connId : UInt64)
  | waitSendResp (connId : UInt64)
  | waitRecvReq  (connId retries : UInt64)
  | waitRecvResp (connId retries : UInt64)
  | recvYield    (connId retries : UInt64)
  | waitCloseSnd (gotBytes : UInt64)
  | waitCloseRsp (gotBytes : UInt64)
  | waitQuitSnd  (gotBytes : UInt64)
  | waitQuitRsp  (gotBytes : UInt64)
  | done         (code : UInt64)

private def cryptoClientFail (stage detail : UInt64) : CryptoActorStep CryptoClientSt :=
  CryptoActorStep.log 759 stage detail
    (CryptoClientSt.done (if u64Eq detail 0 then stage else detail))

/-- 100% pure-Ix encrypted transport proxy client actor (`ch0 = chanSend TlsProxyReq`,
`ch1 = chanRecv TlsProxyResp`). Holds ZERO cryptographic keys and ZERO `NetCap`: delegates
ChaCha20-Poly1305 AEAD framing to the isolated proxy SIP, sends `"pure-ix-secret"`, verifies
`"ENC-ECHO:pure-ix-secret"`, closes + quits cleanly, and logs `tag=750`. -/
def ixNetCryptoClientStep (st : CryptoClientSt) (ev : CryptoActorEvent) :
    CryptoActorStep CryptoClientSt :=
  match st with
  | CryptoClientSt.init =>
    let port : UInt64 :=
      match ev with
      | CryptoActorEvent.okCfg (StreamConfig.file portStr) _ =>
        match parsePortU64 portStr with
        | some p => if u64Eq p 0 then cryptoDemoPort else p
        | none => cryptoDemoPort
      | _ => cryptoDemoPort
    CryptoActorStep.sendFrozen 0 (TlsProxyReq.connect ipv4Loopback port "ixos.local")
      CryptoClientSt.waitConnSend
  | CryptoClientSt.waitConnSend =>
    match ev with
    | CryptoActorEvent.okWord _ => CryptoActorStep.recv 1 CryptoClientSt.waitConnResp
    | _ => cryptoClientFail 1 0
  | CryptoClientSt.waitConnResp =>
    match ev with
    | CryptoActorEvent.okReply (TlsProxyResp.okConn connId) _ =>
      CryptoActorStep.sendFrozen 0 (TlsProxyReq.send connId cryptoPlainStr.toByteArray)
        (CryptoClientSt.waitSendReq connId)
    | CryptoActorEvent.okReply (TlsProxyResp.err e) _ => cryptoClientFail 2 e
    | _ => cryptoClientFail 2 99
  | CryptoClientSt.waitSendReq connId =>
    match ev with
    | CryptoActorEvent.okWord _ =>
      CryptoActorStep.recv 1 (CryptoClientSt.waitSendResp connId)
    | _ => cryptoClientFail 3 0
  | CryptoClientSt.waitSendResp connId =>
    match ev with
    | CryptoActorEvent.okReply (TlsProxyResp.okSent _) _ =>
      CryptoActorStep.sendFrozen 0 (TlsProxyReq.recv connId maxNetChunkBytes)
        (CryptoClientSt.waitRecvReq connId 0)
    | CryptoActorEvent.okReply (TlsProxyResp.err e) _ => cryptoClientFail 4 e
    | _ => cryptoClientFail 4 99
  | CryptoClientSt.waitRecvReq connId retries =>
    match ev with
    | CryptoActorEvent.okWord _ =>
      CryptoActorStep.recv 1 (CryptoClientSt.waitRecvResp connId retries)
    | _ => cryptoClientFail 5 0
  | CryptoClientSt.waitRecvResp connId retries =>
    match ev with
    | CryptoActorEvent.okReply (TlsProxyResp.okBytes eof data) _ =>
      let gotBytes := byteArrayLenU64 data
      if u64Eq gotBytes 0 && u64Eq eof 0 && u64Lt retries maxPollRetries then
        CryptoActorStep.yield (CryptoClientSt.recvYield connId (retries + 1))
      else
        let okPayload :=
          bytesEqList data.data.toList cryptoExpectedEchoStr.toByteArray.data.toList
        if u64Eq gotBytes 23 && okPayload then
          CryptoActorStep.sendFrozen 0 (TlsProxyReq.close connId)
            (CryptoClientSt.waitCloseSnd gotBytes)
        else
          cryptoClientFail 6 gotBytes
    | CryptoActorEvent.okReply (TlsProxyResp.err e) _ =>
      if u64Eq e errAgain && u64Lt retries maxPollRetries then
        CryptoActorStep.yield (CryptoClientSt.recvYield connId (retries + 1))
      else
        cryptoClientFail 7 e
    | _ => cryptoClientFail 7 99
  | CryptoClientSt.recvYield connId retries =>
    CryptoActorStep.sendFrozen 0 (TlsProxyReq.recv connId maxNetChunkBytes)
      (CryptoClientSt.waitRecvReq connId retries)
  | CryptoClientSt.waitCloseSnd gotBytes =>
    match ev with
    | CryptoActorEvent.okWord _ =>
      CryptoActorStep.recv 1 (CryptoClientSt.waitCloseRsp gotBytes)
    | _ => cryptoClientFail 8 0
  | CryptoClientSt.waitCloseRsp gotBytes =>
    CryptoActorStep.sendFrozen 0 (TlsProxyReq.quit 0)
      (CryptoClientSt.waitQuitSnd gotBytes)
  | CryptoClientSt.waitQuitSnd gotBytes =>
    match ev with
    | CryptoActorEvent.okWord _ =>
      CryptoActorStep.recv 1 (CryptoClientSt.waitQuitRsp gotBytes)
    | _ => cryptoClientFail 9 0
  | CryptoClientSt.waitQuitRsp gotBytes =>
    CryptoActorStep.log 750 gotBytes 1 (CryptoClientSt.done 0)
  | CryptoClientSt.done code =>
    CryptoActorStep.exit code

end IxNetMod
