import IxOS.Mail

/-!
# `IxOS.MailClient` — 100% Pure-Ix Zero-Ambient-Authority Capability Mail Demo Client SIP

Implements the Phase 4 live end-to-end client actor (`runMailDemoClientActor`) paired with
`IxOS.Mail.runMailSipActor` on the 4-core `ixosd-native` Monitor (`ch0 = chanSend MailReq`,
`ch1 = chanRecv MailResp`, pure `Init`-only, zero C, zero `NatLib`):

1. Permanently sheds all of its own ambient capabilities (`dropCaps capMaskRoot` → `caps = 0`).
2. Drives 7 verified Capability Mail & lending policy checks over pinned α-invariant Ixon v5
   typed IPC (`MailReq` / `MailResp`):
   - Check 1: Owner (`0`) sets `LendingPolicy.autoWhenIdle 60` → `MailResp.accepted`.
   - Check 2: Borrower (`10`) requests `ResSpec.resGpu 0` (`ttl = 30`) while idle →
     `MailResp.accepted` with `leaseId = 1`.
   - Check 3: Adversarial second borrower (`20`) requests `ResSpec.resGpu 0` while lease `1`
     is active → `MailResp.rejected errMailBusy _` (single-active-lease exclusivity).
   - Check 4: Adversarial non-borrower (`20`) attempts `returnLease` for `leaseId = 1` →
     `MailResp.rejected errMailPerm _` (borrower-only return).
   - Check 5: Rightful borrower (`10`) returns `leaseId = 1` → `MailResp.accepted`.
   - Check 6: Owner (`0`) sets `setBusy 0 1` and borrower (`10`) requests `ResSpec.resBench 0`
     (`ttl = 20`) → `MailResp.escalatedToOwner` (busy holder escalates to human owner).
   - Check 7: Owner (`0`) sets `LendingPolicy.closed 0` and borrower (`10`) requests
     `ResSpec.resGpu 0` → `MailResp.rejected errMailAcces _` (closed policy fails closed).
3. Sends `MailReq.quit 0`, receives `MailResp.bye 0`, logs `actor-log tag=950 v0=1 v1=7`
   (or `actor-log tag=959 v0=<step> v1=<code_seen>` on any failure), and exits cleanly.
-/

set_option autoImplicit false

namespace IxOS.MailClient

open IxOS.Fs (u64Eq)
open IxOS.Abi (capMaskRoot)
open IxOS.Steward (CapActorEvent CapActorStep)
open IxOS.Mail

abbrev MailClientEvent           := CapActorEvent MailReq MailResp
abbrev MailClientStep (S : Type) := CapActorStep S MailReq MailResp

/-- Persistent state machine for `runMailDemoClientActor` (constructor 0 `init` is nullary so
`ctor0Word 0 = 1` matches `IxOS/tender/tender.c` `ixos_actor_entry`'s startup `state_word = 1ULL`). -/
inductive MailClientState where
  | init
  | afterSelfDrop
  | s1WaitSend
  | s1WaitResp
  | s2WaitSend
  | s2WaitResp
  | s3WaitSend
  | s3WaitResp
  | s4WaitSend
  | s4WaitResp
  | s5WaitSend
  | s5WaitResp
  | s6aWaitSend
  | s6aWaitResp
  | s6bWaitSend
  | s6bWaitResp
  | s7aWaitSend
  | s7aWaitResp
  | s7bWaitSend
  | s7bWaitResp
  | s8WaitSend
  | s8WaitBye
  | doneOk
  | fail (code : UInt64)
  deriving Repr

private def mailRespDetail : MailResp → UInt64
  | MailResp.accepted _ leaseId _   => leaseId
  | MailResp.escalatedToOwner mid _ => mid
  | MailResp.inboxSummary unread _  => unread
  | MailResp.rejected code _        => code
  | MailResp.bye code               => code

private def mailClientFail (stepCode detail : UInt64) : MailClientStep MailClientState :=
  CapActorStep.log 959 stepCode detail (MailClientState.fail stepCode)

/-- 100% pure-Ix zero-ambient-authority Capability Mail demo client actor
(`ch0 = chanSend MailReq`, `ch1 = chanRecv MailResp`). Permanently sheds all ambient
capabilities (`dropCaps capMaskRoot`) before exercising all 7 Capability Mail invariants
against `IxOS.Mail.runMailSipActor`. -/
def runMailDemoClientActor (st : MailClientState) (ev : MailClientEvent) :
    MailClientStep MailClientState :=
  match st with
  | MailClientState.init =>
    CapActorStep.dropCaps capMaskRoot MailClientState.afterSelfDrop
  | MailClientState.afterSelfDrop =>
    match ev with
    | CapActorEvent.okWord rem =>
      if u64Eq rem 0 then
        CapActorStep.sendFrozen 0 (MailReq.setPolicy 0 (LendingPolicy.autoWhenIdle 60))
          MailClientState.s1WaitSend
      else
        mailClientFail 1 rem
    | CapActorEvent.err c => mailClientFail 2 c
    | _ => mailClientFail 3 0
  | MailClientState.s1WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s1WaitResp
    | CapActorEvent.err c => mailClientFail 10 c
    | _ => mailClientFail 10 0
  | MailClientState.s1WaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.accepted _ _ _ =>
        CapActorStep.sendFrozen 0
          (MailReq.requestLease 10 0 (ResSpec.resGpu 0) 30 "gpu-render")
          MailClientState.s2WaitSend
      | other => mailClientFail 11 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 12 c
    | _ => mailClientFail 12 0
  | MailClientState.s2WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s2WaitResp
    | CapActorEvent.err c => mailClientFail 20 c
    | _ => mailClientFail 20 0
  | MailClientState.s2WaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.accepted _ leaseId _ =>
        if u64Eq leaseId 1 then
          CapActorStep.sendFrozen 0
            (MailReq.requestLease 20 0 (ResSpec.resGpu 0) 15 "double-lease")
            MailClientState.s3WaitSend
        else
          mailClientFail 21 leaseId
      | other => mailClientFail 22 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 23 c
    | _ => mailClientFail 23 0
  | MailClientState.s3WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s3WaitResp
    | CapActorEvent.err c => mailClientFail 30 c
    | _ => mailClientFail 30 0
  | MailClientState.s3WaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.rejected code _ =>
        if u64Eq code errMailBusy then
          CapActorStep.sendFrozen 0
            (MailReq.returnLease 20 0 1 (ResSpec.resGpu 0))
            MailClientState.s4WaitSend
        else
          mailClientFail 31 code
      | other => mailClientFail 32 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 33 c
    | _ => mailClientFail 33 0
  | MailClientState.s4WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s4WaitResp
    | CapActorEvent.err c => mailClientFail 40 c
    | _ => mailClientFail 40 0
  | MailClientState.s4WaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.rejected code _ =>
        if u64Eq code errMailPerm then
          CapActorStep.sendFrozen 0
            (MailReq.returnLease 10 0 1 (ResSpec.resGpu 0))
            MailClientState.s5WaitSend
        else
          mailClientFail 41 code
      | other => mailClientFail 42 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 43 c
    | _ => mailClientFail 43 0
  | MailClientState.s5WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s5WaitResp
    | CapActorEvent.err c => mailClientFail 50 c
    | _ => mailClientFail 50 0
  | MailClientState.s5WaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.accepted _ leaseId _ =>
        if u64Eq leaseId 1 then
          CapActorStep.sendFrozen 0 (MailReq.setBusy 0 1)
            MailClientState.s6aWaitSend
        else
          mailClientFail 51 leaseId
      | other => mailClientFail 52 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 53 c
    | _ => mailClientFail 53 0
  | MailClientState.s6aWaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s6aWaitResp
    | CapActorEvent.err c => mailClientFail 60 c
    | _ => mailClientFail 60 0
  | MailClientState.s6aWaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.accepted _ _ _ =>
        CapActorStep.sendFrozen 0
          (MailReq.requestLease 10 0 (ResSpec.resBench 0) 20 "bench-run")
          MailClientState.s6bWaitSend
      | other => mailClientFail 61 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 62 c
    | _ => mailClientFail 62 0
  | MailClientState.s6bWaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s6bWaitResp
    | CapActorEvent.err c => mailClientFail 63 c
    | _ => mailClientFail 63 0
  | MailClientState.s6bWaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.escalatedToOwner mailId _ =>
        if !u64Eq mailId 0 then
          CapActorStep.sendFrozen 0 (MailReq.setPolicy 0 (LendingPolicy.closed 0))
            MailClientState.s7aWaitSend
        else
          mailClientFail 64 mailId
      | other => mailClientFail 65 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 66 c
    | _ => mailClientFail 66 0
  | MailClientState.s7aWaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s7aWaitResp
    | CapActorEvent.err c => mailClientFail 70 c
    | _ => mailClientFail 70 0
  | MailClientState.s7aWaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.accepted _ _ _ =>
        CapActorStep.sendFrozen 0
          (MailReq.requestLease 10 0 (ResSpec.resGpu 0) 10 "closed-test")
          MailClientState.s7bWaitSend
      | other => mailClientFail 71 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 72 c
    | _ => mailClientFail 72 0
  | MailClientState.s7bWaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s7bWaitResp
    | CapActorEvent.err c => mailClientFail 73 c
    | _ => mailClientFail 73 0
  | MailClientState.s7bWaitResp =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.rejected code _ =>
        if u64Eq code errMailAcces then
          CapActorStep.sendFrozen 0 (MailReq.quit 0)
            MailClientState.s8WaitSend
        else
          mailClientFail 74 code
      | other => mailClientFail 75 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 76 c
    | _ => mailClientFail 76 0
  | MailClientState.s8WaitSend =>
    match ev with
    | CapActorEvent.okWord _ => CapActorStep.recv 1 MailClientState.s8WaitBye
    | CapActorEvent.err c => mailClientFail 80 c
    | _ => mailClientFail 80 0
  | MailClientState.s8WaitBye =>
    match ev with
    | CapActorEvent.okReply resp _ =>
      match resp with
      | MailResp.bye code =>
        if u64Eq code 0 then
          CapActorStep.log 950 1 7 MailClientState.doneOk
        else
          mailClientFail 81 code
      | other => mailClientFail 82 (mailRespDetail other)
    | CapActorEvent.err c => mailClientFail 83 c
    | _ => mailClientFail 83 0
  | MailClientState.doneOk =>
    CapActorStep.exit 0
  | MailClientState.fail code =>
    CapActorStep.exit code

/-! ## Machine-Checked Standard-Axiom Actor Proofs -/

/-- `runMailDemoClientActor` starts from nullary constructor 0 (`init`) by permanently
dropping all ambient Monitor capabilities (`capMaskRoot`) before running the 7 checks. -/
theorem runMailDemoClientActor_init_drops_caps_or_starts (ev : MailClientEvent) :
    runMailDemoClientActor .init ev =
      CapActorStep.dropCaps capMaskRoot .afterSelfDrop := rfl

/-- `runMailDemoClientActor` exits cleanly with status `0` once all 7 checks pass. -/
theorem runMailDemoClientActor_done_exits (ev : MailClientEvent) :
    runMailDemoClientActor .doneOk ev = CapActorStep.exit 0 := rfl

end IxOS.MailClient
