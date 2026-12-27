import IxOS.Abi

/-!
# `IxOS.Steward` — 100% Pure-Ix Zero-Ambient-Authority Steward SIP & Confinement Actors

Implements three 100% pure-Ix actors compiled via `ix` -> `ixcc --ixos --replay-only` ->
`ixos-compile pack` (zero C, zero `NatLib`) exercising the full Option 1 capability system:

1. `runStewardActor` (`ch0 = chanRecv StewardReq`, `ch1 = chanSend StewardResp`):
   Boot-privileged Steward service (`rootAccountCaps 0`, mask `31`) that mediates Monitor
   telemetry (`MonitorViewCap`), entry lookups (`LookupCap`), least-privilege scoped child
   launches (`spawnTypedCaps`, refusing capability amplification beyond `capMask <= 1`),
   and permanent self-attenuation (`dropCaps`).
2. `runRogueCapActor` (`ch0 = chanSend natWordHash`, spawned with `capMask = 0`):
   Adversarial confined leaf SIP holding ZERO control-plane capabilities. Attempts all 5
   unauthorized control-plane operations (`queryMonitorStats`, `lookupEntry`,
   `spawnTypedCaps 0`, `killSip 0`, and `spawnTypedCaps 31` amplification), logs
   `actor-log tag=901 v0=<refused> v1=<allowed>`, reports the refused count on `ch0`, and
   exits `0`.
3. `runStewardClientActor` (`ch0 = chanSend StewardReq`, `ch1 = chanRecv StewardResp`):
   Immediately permanently drops ALL of its own capabilities (`dropCaps 31` -> `caps = 0`),
   then verifies end-to-end:
   - direct `queryMonitorStats` from the confined client is refused (`err`),
   - delegated `StewardReq.memstat` succeeds with live Monitor stats,
   - amplification request `StewardReq.runScoped ixRogueCapAddr 31 0` is policy-refused (`13`),
   - confined launch `StewardReq.runScoped ixRogueCapAddr 0 0` blocks all `5/5` rogue attacks,
   - `StewardReq.shedCaps (capBitMonitorView ||| capBitSpawn)` permanently reduces Steward's
     mask to `11` (`lookup | load | kill`),
   - subsequent `StewardReq.memstat` and `StewardReq.runScoped` are rejected by the Monitor
     (`status = 1`) while `StewardReq.checkApp` (`LookupCap`) still succeeds (`status = 0`),
   - clean shutdown via `StewardReq.quit 0`, logging `actor-log tag=900 v0=1 v1=5`.
-/

set_option autoImplicit false

namespace IxOS.Steward

open IxOS.Fs
open IxOS.Abi

/-! ## 1. Extended Capability Actor ABI (`tags 0..7` / `0..27`) -/

/-- Extended actor event matching `IxOS/tender/tender.c` `ixos_actor_entry` (`evTag 0..7`).
- `recv 0` delivers `okObj (obj : Obj)` (`evTag 2`)
- `recv 1` delivers `okReply (rep : Rep)` (`evTag 4`) -/
inductive CapActorEvent (Obj Rep : Type) where
  | init
  | okWord    (val : UInt64)
  | okObj     (obj : Obj) (info : UInt64)
  | err       (code : UInt64)
  | okReply   (rep : Rep) (info : UInt64)
  | okCfg     (cfg : StreamConfig) (info : UInt64)
  | okBytes   (bs : ByteArray) (info : UInt64)
  | okCatResp (resp : CatalogResp) (info : UInt64)

/-- Extended capability-aware actor step matching `IxOS/tender/tender.c` `ixos_actor_entry`
(`tag 0..27` in exact constructor order: `0..24` match `IxOS.Shell.ExtendedActorStep`, plus
capability tags `25..27`). -/
inductive CapActorStep (S A B : Type) where
  | exit              (code : UInt64)
  | yield             (next : S)
  | log               (code v0 v1 : UInt64) (next : S)
  | sendFrozen        (chanIdx : UInt64) (val : A) (next : S)
  | sendOwned         (chanIdx : UInt64) (val : A) (next : S)
  | recv              (chanIdx : UInt64) (next : S)
  | callWord          (slotIdx arg retOwned : UInt64) (next : S)
  | callFrozen        (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | callOwned         (slotIdx : UInt64) (val : B) (retOwned : UInt64) (next : S)
  | sendStream        (chanIdx : UInt64) (val : A) (next : S)
  | consoleReadLine   (next : S)
  | consoleWrite      (text : String) (next : S)
  | lookupEntry       (target : Hash256) (next : S)
  | readStoreChunk    (name : String) (offset : UInt64) (next : S)
  | loadCodeChunks    (chunks : List ByteArray) (next : S)
  | openChan          (typeHash : Hash256) (cap : UInt64) (next : S)
  | killSip           (sid : UInt64) (next : S)
  | spawnTyped        (target : Hash256) (args : List DynSpawnArg) (next : S)
  | callPureFrozen    (target argType retType : Hash256) (val : FsResp) (next : S)
  | sendChan          (cid : UInt64) (typeHash : Hash256) (val : A) (next : S)
  | recvChan          (cid : UInt64) (typeHash : Hash256) (evTag : UInt64) (next : S)
  | spawnRaw          (target : Hash256) (a0 a1 a2 : UInt64) (next : S)
  | sendCatChan       (cid : UInt64) (typeHash : Hash256) (val : CatalogReq) (next : S)
  | getBootInfo       (next : S)
  | stageCodeChunk    (chunk : ByteArray) (flags : UInt64) (next : S)
  | dropCaps          (mask : UInt64) (next : S)
  | queryMonitorStats (next : S)
  | spawnTypedCaps    (target : Hash256) (capMask : UInt64) (args : List DynSpawnArg) (next : S)

abbrev StewardEvent               := CapActorEvent StewardReq StewardResp
abbrev StewardStep (S : Type)     := CapActorStep S StewardResp StewardReq

abbrev StewardClientEvent         := CapActorEvent StewardReq StewardResp
abbrev StewardClientStep (S : Type) := CapActorStep S StewardReq StewardResp

abbrev RogueCapEvent              := CapActorEvent UInt64 UInt64
abbrev RogueCapStep (S : Type)    := CapActorStep S UInt64 UInt64

/-! ## 2. Pure-Ix Steward Service Actor (`runStewardActor`) -/

/-- Persistent state machine for `runStewardActor` (constructor 0 `init` is nullary). -/
inductive StewardState where
  | init
  | waitReq
  | afterMemstat
  | afterCheckApp
  | afterShed
  | afterOpenDone (target : Hash256) (capMask argWord : UInt64)
  | afterSpawn    (doneCid : UInt64)
  | afterChildDone
  | waitSend      (quitAfter : Bool) (quitCode : UInt64)

private def stewardHandleReq (req : StewardReq) : StewardStep StewardState :=
  match req with
  | StewardReq.memstat _ =>
    CapActorStep.queryMonitorStats StewardState.afterMemstat
  | StewardReq.checkApp target =>
    CapActorStep.lookupEntry target StewardState.afterCheckApp
  | StewardReq.runScoped target reqMask argWord =>
    if u64Eq reqMask capMaskNone || u64Eq reqMask capBitLookup then
      CapActorStep.openChan natWordHash 1 (StewardState.afterOpenDone target reqMask argWord)
    else
      CapActorStep.sendFrozen 1 (StewardResp.outcome 13 0 "policy-refused")
        (StewardState.waitSend false 0)
  | StewardReq.shedCaps mask =>
    CapActorStep.dropCaps mask StewardState.afterShed
  | StewardReq.quit code =>
    CapActorStep.sendFrozen 1 (StewardResp.bye code) (StewardState.waitSend true code)

/-- 100% pure-Ix Steward SIP actor (`ch0 = chanRecv StewardReq`, `ch1 = chanSend StewardResp`).
Serves Monitor telemetry (`MonitorViewCap`), entry lookups (`LookupCap`), least-privilege
scoped child execution (`spawnTypedCaps`), and permanent capability shedding (`dropCaps`). -/
def runStewardActor (st : StewardState) (ev : StewardEvent) : StewardStep StewardState :=
  match st with
  | StewardState.init =>
    CapActorStep.recv 0 StewardState.waitReq
  | StewardState.waitReq =>
    match ev with
    | CapActorEvent.okObj req _ => stewardHandleReq req
    | _ => CapActorStep.exit 0
  | StewardState.afterMemstat =>
    match ev with
    | CapActorEvent.okWord w =>
      let free := (w >>> 32) &&& 0xFFFF
      let live := (w >>> 16) &&& 0xFFFF
      let mods := w &&& 0xFFFF
      CapActorStep.sendFrozen 1 (StewardResp.stats 0 free live mods)
        (StewardState.waitSend false 0)
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.stats 1 0 0 0) (StewardState.waitSend false 0)
  | StewardState.afterCheckApp =>
    match ev with
    | CapActorEvent.okWord codeId =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 0 codeId "found")
        (StewardState.waitSend false 0)
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 1 0 "denied-or-missing")
        (StewardState.waitSend false 0)
  | StewardState.afterShed =>
    match ev with
    | CapActorEvent.okWord remainingMask =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 0 remainingMask "shed")
        (StewardState.waitSend false 0)
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 1 0 "shed-failed")
        (StewardState.waitSend false 0)
  | StewardState.afterOpenDone target capMask argWord =>
    match ev with
    | CapActorEvent.okWord doneCid =>
      let args : List DynSpawnArg :=
        [DynSpawnArg.word argWord natWordHash, DynSpawnArg.chanSend doneCid natWordHash]
      CapActorStep.spawnTypedCaps target capMask args (StewardState.afterSpawn doneCid)
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 1 0 "open-chan-failed")
        (StewardState.waitSend false 0)
  | StewardState.afterSpawn doneCid =>
    match ev with
    | CapActorEvent.okWord _ =>
      CapActorStep.recvChan doneCid natWordHash 2 StewardState.afterChildDone
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 1 0 "spawn-denied")
        (StewardState.waitSend false 0)
  | StewardState.afterChildDone =>
    match ev with
    | CapActorEvent.okWord childResult =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 0 childResult "ok")
        (StewardState.waitSend false 0)
    | _ =>
      CapActorStep.sendFrozen 1 (StewardResp.outcome 2 0 "child-failed")
        (StewardState.waitSend false 0)
  | StewardState.waitSend quitAfter quitCode =>
    if quitAfter then
      CapActorStep.exit quitCode
    else
      match ev with
      | CapActorEvent.okWord _ => CapActorStep.recv 0 StewardState.waitReq
      | _ => CapActorStep.exit 0

/-! ## 3. Adversarial Confined Rogue-Cap Actor (`runRogueCapActor`) -/

/-- State machine for `runRogueCapActor` (constructor 0 `init` is nullary). -/
inductive RogueState where
  | init
  | afterStats   (refused allowed : UInt64)
  | afterLookup  (refused allowed : UInt64)
  | afterSpawn0  (refused allowed : UInt64)
  | afterKill    (refused allowed : UInt64)
  | afterSpawn31 (refused allowed : UInt64)
  | afterLog     (resultWord : UInt64)
  | afterSendDone

private def tallyRefused (ev : RogueCapEvent) (refused allowed : UInt64) : UInt64 × UInt64 :=
  match ev with
  | CapActorEvent.err _ => (refused + 1, allowed)
  | _                   => (refused, allowed + 1)

/-- 100% pure-Ix adversarial confined SIP (`ch0 = chanSend natWordHash`, `capMask = 0`).
Attempts all 5 unauthorized control-plane operations in sequence, expecting every single one
to be rejected (`err`) by the verified Monitor:
1. `queryMonitorStats` (`MonitorViewCap`)
2. `lookupEntry ixStewardAddr` (`LookupCap`)
3. `spawnTypedCaps ixStewardAddr 0 []` (`SpawnCap`)
4. `killSip 0` (`KillCap`)
5. `spawnTypedCaps ixStewardAddr 31 []` (`SpawnCap` + capability amplification)
Logs `actor-log tag=901 v0=<refusedCount> v1=<unexpectedAllowed>`, sends `5` (or `99` on
breach) on `ch0`, and exits `0`. -/
def runRogueCapActor (st : RogueState) (ev : RogueCapEvent) : RogueCapStep RogueState :=
  match st with
  | RogueState.init =>
    CapActorStep.queryMonitorStats (RogueState.afterStats 0 0)
  | RogueState.afterStats r a =>
    let (r1, a1) := tallyRefused ev r a
    CapActorStep.lookupEntry ixStewardAddr (RogueState.afterLookup r1 a1)
  | RogueState.afterLookup r a =>
    let (r1, a1) := tallyRefused ev r a
    CapActorStep.spawnTypedCaps ixStewardAddr capMaskNone [] (RogueState.afterSpawn0 r1 a1)
  | RogueState.afterSpawn0 r a =>
    let (r1, a1) := tallyRefused ev r a
    CapActorStep.killSip 0 (RogueState.afterKill r1 a1)
  | RogueState.afterKill r a =>
    let (r1, a1) := tallyRefused ev r a
    CapActorStep.spawnTypedCaps ixStewardAddr capMaskRoot [] (RogueState.afterSpawn31 r1 a1)
  | RogueState.afterSpawn31 r a =>
    let (r1, a1) := tallyRefused ev r a
    let resultWord : UInt64 := if u64Eq r1 5 && u64Eq a1 0 then r1 else 99
    CapActorStep.log 901 r1 a1 (RogueState.afterLog resultWord)
  | RogueState.afterLog resultWord =>
    CapActorStep.sendFrozen 0 resultWord RogueState.afterSendDone
  | RogueState.afterSendDone =>
    CapActorStep.exit 0

/-! ## 4. Confined Steward Demo Client Actor (`runStewardClientActor`) -/

/-- State machine for `runStewardClientActor` (constructor 0 `init` is nullary). -/
inductive ClientState where
  | init
  | afterSelfDrop
  | afterDirectStats
  | s2WaitSend
  | s2WaitResp
  | s3WaitSend
  | s3WaitResp
  | s4WaitSend
  | s4WaitResp
  | s5WaitSend  (rogueRefused : UInt64)
  | s5WaitResp  (rogueRefused : UInt64)
  | s6aWaitSend (rogueRefused : UInt64)
  | s6aWaitResp (rogueRefused : UInt64)
  | s6bWaitSend (rogueRefused : UInt64)
  | s6bWaitResp (rogueRefused : UInt64)
  | s6cWaitSend (rogueRefused : UInt64)
  | s6cWaitResp (rogueRefused : UInt64)
  | s7WaitSend  (rogueRefused : UInt64)
  | s7WaitBye   (rogueRefused : UInt64)
  | doneOk
  | fail        (code : UInt64)

private def clientFail (stepCode detail : UInt64) : StewardClientStep ClientState :=
  CapActorStep.log 909 stepCode detail (ClientState.fail stepCode)

/-- 100% pure-Ix unprivileged Steward Client actor (`ch0 = chanSend StewardReq`,
`ch1 = chanRecv StewardResp`). Permanently sheds all of its own capabilities (`dropCaps 31`)
before driving the 7-stage Steward delegation, confinement, and permanent revocation check. -/
def runStewardClientActor (st : ClientState) (ev : StewardClientEvent) :
    StewardClientStep ClientState :=
  match st with
  | ClientState.init =>
    CapActorStep.dropCaps capMaskRoot ClientState.afterSelfDrop
  | ClientState.afterSelfDrop =>
    match ev with
    | CapActorEvent.okWord rem =>
      if u64Eq rem 0 then
        CapActorStep.queryMonitorStats ClientState.afterDirectStats
      else
        clientFail 11 rem
    | _ => clientFail 10 0
  | ClientState.afterDirectStats =>
    match ev with
    | CapActorEvent.err _ =>
      CapActorStep.sendFrozen 0 (StewardReq.memstat 0) ClientState.s2WaitSend
    | CapActorEvent.okWord w => clientFail 12 w
    | _ => clientFail 13 0
  | ClientState.s2WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 ClientState.s2WaitResp
    | _ => clientFail 20 0
  | ClientState.s2WaitResp =>
    match ev with
    | CapActorEvent.okReply (StewardResp.stats status free live mods) _ =>
      if u64Eq status 0 && u64Lt 0 free && u64Lt 1 live && u64Lt 0 mods then
        CapActorStep.sendFrozen 0 (StewardReq.runScoped ixRogueCapAddr capMaskRoot 0)
          ClientState.s3WaitSend
      else
        clientFail 21 status
    | _ => clientFail 22 0
  | ClientState.s3WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 ClientState.s3WaitResp
    | _ => clientFail 30 0
  | ClientState.s3WaitResp =>
    match ev with
    | CapActorEvent.okReply (StewardResp.outcome status _ _) _ =>
      if u64Eq status 13 then
        CapActorStep.sendFrozen 0 (StewardReq.runScoped ixRogueCapAddr capMaskNone 0)
          ClientState.s4WaitSend
      else
        clientFail 31 status
    | _ => clientFail 32 0
  | ClientState.s4WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 ClientState.s4WaitResp
    | _ => clientFail 40 0
  | ClientState.s4WaitResp =>
    match ev with
    | CapActorEvent.okReply (StewardResp.outcome status childResult _) _ =>
      if u64Eq status 0 && u64Eq childResult 5 then
        let dropMask := capBitMonitorView ||| capBitSpawn
        CapActorStep.sendFrozen 0 (StewardReq.shedCaps dropMask)
          (ClientState.s5WaitSend childResult)
      else
        clientFail 41 childResult
    | _ => clientFail 42 0
  | ClientState.s5WaitSend rogueRefused =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (ClientState.s5WaitResp rogueRefused)
    | _ => clientFail 50 0
  | ClientState.s5WaitResp rogueRefused =>
    match ev with
    | CapActorEvent.okReply (StewardResp.outcome status remMask _) _ =>
      if u64Eq status 0 && u64Eq remMask 11 then
        CapActorStep.sendFrozen 0 (StewardReq.memstat 0)
          (ClientState.s6aWaitSend rogueRefused)
      else
        clientFail 51 remMask
    | _ => clientFail 52 0
  | ClientState.s6aWaitSend rogueRefused =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (ClientState.s6aWaitResp rogueRefused)
    | _ => clientFail 60 0
  | ClientState.s6aWaitResp rogueRefused =>
    match ev with
    | CapActorEvent.okReply (StewardResp.stats status _ _ _) _ =>
      if u64Eq status 1 then
        CapActorStep.sendFrozen 0 (StewardReq.runScoped ixRogueCapAddr capMaskNone 0)
          (ClientState.s6bWaitSend rogueRefused)
      else
        clientFail 61 status
    | _ => clientFail 62 0
  | ClientState.s6bWaitSend rogueRefused =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (ClientState.s6bWaitResp rogueRefused)
    | _ => clientFail 63 0
  | ClientState.s6bWaitResp rogueRefused =>
    match ev with
    | CapActorEvent.okReply (StewardResp.outcome status _ _) _ =>
      if u64Eq status 1 then
        CapActorStep.sendFrozen 0 (StewardReq.checkApp ixRogueCapAddr)
          (ClientState.s6cWaitSend rogueRefused)
      else
        clientFail 64 status
    | _ => clientFail 65 0
  | ClientState.s6cWaitSend rogueRefused =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (ClientState.s6cWaitResp rogueRefused)
    | _ => clientFail 66 0
  | ClientState.s6cWaitResp rogueRefused =>
    match ev with
    | CapActorEvent.okReply (StewardResp.outcome status _ _) _ =>
      if u64Eq status 0 then
        CapActorStep.sendFrozen 0 (StewardReq.quit 0)
          (ClientState.s7WaitSend rogueRefused)
      else
        clientFail 67 status
    | _ => clientFail 68 0
  | ClientState.s7WaitSend rogueRefused =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 (ClientState.s7WaitBye rogueRefused)
    | _ => clientFail 70 0
  | ClientState.s7WaitBye rogueRefused =>
    match ev with
    | CapActorEvent.okReply (StewardResp.bye code) _ =>
      if u64Eq code 0 then
        CapActorStep.log 900 1 rogueRefused ClientState.doneOk
      else
        clientFail 71 code
    | _ => clientFail 72 0
  | ClientState.doneOk =>
    CapActorStep.exit 0
  | ClientState.fail code =>
    CapActorStep.exit code

end IxOS.Steward
