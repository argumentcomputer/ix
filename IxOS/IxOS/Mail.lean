import IxOS.Steward

/-!
# `IxOS.Mail` — 100% Pure-Ix Capability Mail SIP Actor & Lending Policy Engine

Implements the Phase 3 zero-ambient-authority Capability Mail broker and lending policy
engine compiled via `ix` -> `ixcc --ixos --replay-only` -> `ixos-compile pack` (pure
`Init`-only, zero C, zero `NatLib`, zero `sorry`, zero `partial`, zero `unsafe`):

1. **Zero-Nullary Native-`IxCC` Wire ADTs (`ResKindTag`, `ResSpec`, `LendingPolicy`,
   `MailReq`, `MailResp`):**
   Every constructor takes at least one argument so every wire message lowers to a uniform
   `IxCC` heap cell at slab offset `640`, matching the cross-SIP `PF_R` frozen-arena ABI.
2. **Deterministic Lending Policy Engine (`LendDecision`, `evalLendingPolicy`):**
   Evaluates `.closed` (always fail-closed), `.askOwner` (always escalate to human owner
   in IxDE), and `.autoWhenIdle maxTtl` (reject `0`-tick TTL, auto-grant iff holder is
   idle and `reqTtl ≤ maxTtl` under full 64-bit unsigned comparison, otherwise escalate).
3. **Exclusive-Lease Mail Broker State Machine (`MailBrokerState`, `stepMailBroker`):**
   Enforces single-active-lease exclusivity on `requestLease`/`offerLease`, owner-only
   `setPolicy`/`setBusy`/`offerLease`, borrower-only `returnLease`, lender/owner-only
   `revokeLease`, fail-closed `.closed` lending policy, and monotonic non-zero mail/lease IDs.
4. **Pure-Ix `CapActorStep` SIP Actor (`MailSipState`, `runMailSipActor`):**
   Communicates over `ch0 = chanRecv MailReq` and `ch1 = chanSend MailResp` using
   `IxOS.Steward.{CapActorEvent, CapActorStep}`, with nullary constructor 0 `init` matching
   `IxOS/tender/tender.c` `ixos_actor_entry`.
5. **Machine-Checked Standard-Axiom Proofs:**
   All policy, exclusivity, borrower-only return, lender/owner-only revocation, owner-only
   configuration, fail-closed policy, lease lifecycle, and actor dispatch theorems depend
   exclusively on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

namespace IxOS.Mail

open IxOS.Fs (u64Eq u64Lt)
open IxOS.Steward (CapActorEvent CapActorStep)

/-! ## 1. Full 64-Bit Zero-`NatLib` Word Helpers -/

/-- Full 64-bit branchless unsigned strict less-than (`0 ≤ a, b < 2^64`, zero `NatLib`).
Compares bit 63 first so untrusted `UInt64` inputs `≥ 2^63` can never wrap around sign bit 63. -/
def u64LtFull (a b : UInt64) : Bool :=
  let aHi := a >>> (63 : UInt64)
  let bHi := b >>> (63 : UInt64)
  if u64Eq aHi bHi then
    u64Lt a b
  else
    u64Eq aHi 0

/-- Full 64-bit branchless unsigned less-or-equal (`a ≤ b`, zero `NatLib`). -/
def u64LeFull (a b : UInt64) : Bool :=
  !u64LtFull b a

/-- Ensure a `UInt64` identifier is non-zero by mapping sentinel `0` to `1` (zero `NatLib`). -/
def nonZeroId (cur : UInt64) : UInt64 :=
  if u64Eq cur 0 then 1 else cur

/-- Advance a monotonic `UInt64` identifier while skipping sentinel `0` (zero `NatLib`). -/
def nextNonZeroId (cur : UInt64) : UInt64 :=
  let nxt := cur + 1
  if u64Eq nxt 0 then 1 else nxt

/-! ## 2. Zero-Nullary Native-`IxCC` Wire ADTs & Rejection Codes -/

/-- Positive POSIX-compatible rejection codes returned in `MailResp.rejected`. -/
def errMailPerm  : UInt64 := 1   -- EPERM: unauthorized principal
def errMailNoEnt : UInt64 := 2   -- ENOENT: no matching active lease
def errMailAcces : UInt64 := 13  -- EACCES: refused by lending policy
def errMailBusy  : UInt64 := 16  -- EBUSY: exclusive lease already active
def errMailInval : UInt64 := 22  -- EINVAL: invalid TTL / self-lease / target

/-- Resource kind tag (`UInt64` immediates matching `ResSpec` constructor tags `0..2`). -/
abbrev ResKindTag := UInt64

def resKindCoreSet : ResKindTag := 0
def resKindBench   : ResKindTag := 1
def resKindGpu     : ResKindTag := 2

/-- Zero-nullary native-`IxCC` resource specifier ADT (`tags 0..2`; uniform heap cell at
slab offset `640`). -/
inductive ResSpec where
  | resCoreSet (tokId : UInt64) (mask : UInt64)
  | resBench   (dummy : UInt64)
  | resGpu     (gpuId : UInt64)
  deriving BEq, DecidableEq, Repr

/-- Extract the immediate `ResKindTag` (`0..2`) of a `ResSpec` (zero `NatLib`). -/
def ResSpec.kindTag : ResSpec → ResKindTag
  | .resCoreSet _ _ => resKindCoreSet
  | .resBench _     => resKindBench
  | .resGpu _       => resKindGpu

/-- User-configured resource lending policy (`tags 0..2`; zero nullary constructors so every
value is a uniform `IxCC` heap cell at slab offset `640`). -/
inductive LendingPolicy where
  /-- Never lend automatically or via mail (always fails closed). -/
  | closed       (dummy : UInt64)
  /-- Escalate every lease request to the owner's approval queue in IxDE. -/
  | askOwner     (dummy : UInt64)
  /-- Automatically mint and mail a revocable `LeaseCap` when the holder is idle AND
      `0 < requestedTtl ≤ maxTtlTicks`; otherwise escalate to the owner. -/
  | autoWhenIdle (maxTtlTicks : UInt64)
  deriving BEq, DecidableEq, Repr

/-- Zero-nullary native-`IxCC` capability mail request ADT (`tags 0..7`; uniform heap cell at
slab offset `640`). -/
inductive MailReq where
  | requestLease (fromPrincipal : UInt64) (toPrincipal : UInt64) (res : ResSpec)
                 (ttlTicks : UInt64) (reason : String)
  | offerLease   (fromPrincipal : UInt64) (toPrincipal : UInt64) (leaseId : UInt64)
                 (res : ResSpec) (ttlTicks : UInt64)
  | returnLease  (fromPrincipal : UInt64) (toPrincipal : UInt64) (leaseId : UInt64)
                 (res : ResSpec)
  | revokeLease  (fromPrincipal : UInt64) (toPrincipal : UInt64) (leaseId : UInt64)
                 (reason : String)
  | setPolicy    (ownerPrincipal : UInt64) (policy : LendingPolicy)
  | setBusy      (ownerPrincipal : UInt64) (busy : UInt64)
  | queryInbox   (principal : UInt64)
  | quit         (code : UInt64)
  deriving BEq, DecidableEq, Repr

/-- Zero-nullary native-`IxCC` capability mail response ADT (`tags 0..4`; uniform `PF_R`
heap cell at slab offset `640`). -/
inductive MailResp where
  | accepted         (mailId : UInt64) (leaseId : UInt64) (statusNote : String)
  | escalatedToOwner (mailId : UInt64) (reason : String)
  | inboxSummary     (unreadCount : UInt64) (activeLeaseCount : UInt64)
  | rejected         (code : UInt64) (reason : String)
  | bye              (code : UInt64)
  deriving BEq, DecidableEq, Repr

/-! ## 3. Deterministic Lending Policy Engine (`LendDecision`, `evalLendingPolicy`) -/

/-- Deterministic lending policy decision. -/
inductive LendDecision where
  | autoGrant
  | escalateOwner
  | refusePolicy
  deriving BEq, DecidableEq, Repr

/-- Pure, total, zero-`NatLib` lending policy evaluator.
- `closed _` always fails closed (`.refusePolicy`).
- `askOwner _` always escalates to the owner's approval queue (`.escalateOwner`).
- `autoWhenIdle maxTtl`:
  - if `reqTtl = 0` → `.refusePolicy`
  - else if `!holderBusy && reqTtl ≤ maxTtl` (full 64-bit unsigned) → `.autoGrant`
  - else → `.escalateOwner` (holder is busy or `reqTtl > maxTtl`). -/
def evalLendingPolicy (policy : LendingPolicy) (holderBusy : Bool) (reqTtl : UInt64) :
    LendDecision :=
  match policy with
  | .closed _ => .refusePolicy
  | .askOwner _ => .escalateOwner
  | .autoWhenIdle maxTtl =>
    if u64Eq reqTtl 0 then
      .refusePolicy
    else if !holderBusy && u64LeFull reqTtl maxTtl then
      .autoGrant
    else
      .escalateOwner

/-! ## 4. Pure-Ix Mail Broker State Machine (`MailBrokerState`, `stepMailBroker`) -/

/-- Persistent broker state enforcing single-active-lease exclusivity (`activeLeaseId = 0`
when no exclusive lease is active), policy evaluation, owner-only policy/busy updates,
borrower-only returns, and lender/owner-only revocations. -/
structure MailBrokerState where
  nextMailId       : UInt64        := 1
  nextLeaseId      : UInt64        := 1
  policy           : LendingPolicy := .askOwner 0
  holderBusy       : Bool          := false
  unreadCount      : UInt64        := 0
  activeLeaseCount : UInt64        := 0
  activeLeaseId    : UInt64        := 0
  activeBorrower   : UInt64        := 0
  activeLender     : UInt64        := 0
  ownerPrincipal   : UInt64        := 0
  deriving BEq, DecidableEq, Repr

/-- Construct an initial broker state owned by `ownerPrincipal` (default `0`).
Starts with `policy := .askOwner 0` (zero automatic lending; every request escalates to the
owner's IxDE approval queue), `holderBusy := false`, `nextMailId := 1`, `nextLeaseId := 1`,
and no active lease (`activeLeaseId := 0`). -/
def MailBrokerState.init (ownerPrincipal : UInt64 := 0) : MailBrokerState :=
  { nextMailId       := 1
    nextLeaseId      := 1
    policy           := .askOwner 0
    holderBusy       := false
    unreadCount      := 0
    activeLeaseCount := 0
    activeLeaseId    := 0
    activeBorrower   := 0
    activeLender     := 0
    ownerPrincipal   := ownerPrincipal }

/-- Construct an initial strictly closed broker state (`policy := .closed 0`) owned by
`ownerPrincipal` (default `0`). -/
def MailBrokerState.initClosed (ownerPrincipal : UInt64 := 0) : MailBrokerState :=
  { MailBrokerState.init ownerPrincipal with policy := .closed 0 }

/-- Pure, total, zero-`NatLib` single-step transition for the Capability Mail broker.
Enforces:
- Single-active-lease exclusivity on `requestLease` and `offerLease` (`activeLeaseId ≠ 0`
  rejects with `errMailBusy` and zero state change);
- Fail-closed lending policy evaluation via `evalLendingPolicy` (and `.closed` blocks both
  `requestLease` and `offerLease`);
- Owner-only `setPolicy`, `setBusy`, and `offerLease`;
- Borrower-only `returnLease` (`fromPrincipal ≠ activeBorrower` rejects with `errMailPerm`
  and zero state change);
- Lender/owner-only `revokeLease` (`fromPrincipal ≠ activeLender ∧ fromPrincipal ≠ ownerPrincipal`
  rejects with `errMailPerm` and zero state change). -/
def stepMailBroker (st : MailBrokerState) (req : MailReq) : MailBrokerState × MailResp :=
  match req with
  | .requestLease fromPrincipal toPrincipal _res ttlTicks reason =>
    if !u64Eq st.activeLeaseId 0 then
      (st, .rejected errMailBusy "exclusive lease already active")
    else if !u64Eq toPrincipal st.ownerPrincipal then
      (st, .rejected errMailPerm "target principal is not broker owner")
    else if u64Eq fromPrincipal toPrincipal then
      (st, .rejected errMailInval "cannot lease resource to self")
    else
      match evalLendingPolicy st.policy st.holderBusy ttlTicks with
      | .refusePolicy =>
        (st, .rejected errMailAcces "lending policy refused request")
      | .escalateOwner =>
        let mailId := nonZeroId st.nextMailId
        let st' : MailBrokerState :=
          { st with
            nextMailId  := nextNonZeroId mailId
            unreadCount := st.unreadCount + 1 }
        (st', .escalatedToOwner mailId reason)
      | .autoGrant =>
        let mailId := nonZeroId st.nextMailId
        let leaseId := nonZeroId st.nextLeaseId
        let st' : MailBrokerState :=
          { st with
            nextMailId       := nextNonZeroId mailId
            nextLeaseId      := nextNonZeroId leaseId
            unreadCount      := st.unreadCount + 1
            activeLeaseCount := 1
            activeLeaseId    := leaseId
            activeBorrower   := fromPrincipal
            activeLender     := toPrincipal }
        (st', .accepted mailId leaseId "auto-granted")
  | .offerLease fromPrincipal toPrincipal leaseId _res ttlTicks =>
    if !u64Eq st.activeLeaseId 0 then
      (st, .rejected errMailBusy "exclusive lease already active")
    else
      match st.policy with
      | .closed _ =>
        (st, .rejected errMailAcces "lending policy is closed")
      | _ =>
        if !u64Eq fromPrincipal st.ownerPrincipal then
          (st, .rejected errMailPerm "only owner may offer lease")
        else if u64Eq fromPrincipal toPrincipal then
          (st, .rejected errMailInval "cannot offer lease to self")
        else if u64Eq ttlTicks 0 then
          (st, .rejected errMailInval "lease ttl must be nonzero")
        else
          let mailId := nonZeroId st.nextMailId
          let baseNext := nonZeroId st.nextLeaseId
          let grantedLeaseId := if u64Eq leaseId 0 then baseNext else leaseId
          let nextLid :=
            if u64LtFull baseNext grantedLeaseId then
              nextNonZeroId grantedLeaseId
            else
              nextNonZeroId baseNext
          let st' : MailBrokerState :=
            { st with
              nextMailId       := nextNonZeroId mailId
              nextLeaseId      := nextLid
              unreadCount      := st.unreadCount + 1
              activeLeaseCount := 1
              activeLeaseId    := grantedLeaseId
              activeBorrower   := toPrincipal
              activeLender     := fromPrincipal }
          (st', .accepted mailId grantedLeaseId "lease-offered")
  | .returnLease fromPrincipal toPrincipal leaseId _res =>
    if !u64Eq fromPrincipal st.activeBorrower then
      (st, .rejected errMailPerm "only active borrower may return lease")
    else if u64Eq st.activeLeaseId 0 then
      (st, .rejected errMailNoEnt "no active lease")
    else if !u64Eq leaseId st.activeLeaseId then
      (st, .rejected errMailNoEnt "lease id mismatch")
    else if !(u64Eq toPrincipal st.activeLender || u64Eq toPrincipal st.ownerPrincipal) then
      (st, .rejected errMailPerm "return recipient is not lender or owner")
    else
      let mailId := nonZeroId st.nextMailId
      let st' : MailBrokerState :=
        { st with
          nextMailId       := nextNonZeroId mailId
          activeLeaseCount := 0
          activeLeaseId    := 0
          activeBorrower   := 0
          activeLender     := 0 }
      (st', .accepted mailId leaseId "lease-returned")
  | .revokeLease fromPrincipal toPrincipal leaseId _reason =>
    if !(u64Eq fromPrincipal st.activeLender || u64Eq fromPrincipal st.ownerPrincipal) then
      (st, .rejected errMailPerm "only lender or owner may revoke lease")
    else if u64Eq st.activeLeaseId 0 then
      (st, .rejected errMailNoEnt "no active lease")
    else if !u64Eq leaseId st.activeLeaseId then
      (st, .rejected errMailNoEnt "lease id mismatch")
    else if !u64Eq toPrincipal st.activeBorrower then
      (st, .rejected errMailInval "revocation target is not active borrower")
    else
      let mailId := nonZeroId st.nextMailId
      let st' : MailBrokerState :=
        { st with
          nextMailId       := nextNonZeroId mailId
          unreadCount      := st.unreadCount + 1
          activeLeaseCount := 0
          activeLeaseId    := 0
          activeBorrower   := 0
          activeLender     := 0 }
      (st', .accepted mailId leaseId "lease-revoked")
  | .setPolicy ownerPrincipal policy =>
    if !u64Eq ownerPrincipal st.ownerPrincipal then
      (st, .rejected errMailPerm "only owner may update lending policy")
    else
      let mailId := nonZeroId st.nextMailId
      let st' : MailBrokerState :=
        { st with
          nextMailId := nextNonZeroId mailId
          policy     := policy }
      (st', .accepted mailId st.activeLeaseId "policy-updated")
  | .setBusy ownerPrincipal busy =>
    if !u64Eq ownerPrincipal st.ownerPrincipal then
      (st, .rejected errMailPerm "only owner may update busy state")
    else
      let mailId := nonZeroId st.nextMailId
      let isBusy := !u64Eq busy 0
      let st' : MailBrokerState :=
        { st with
          nextMailId := nextNonZeroId mailId
          holderBusy := isBusy }
      (st', .accepted mailId st.activeLeaseId (if isBusy then "holder-busy" else "holder-idle"))
  | .queryInbox _principal =>
    (st, .inboxSummary st.unreadCount st.activeLeaseCount)
  | .quit code =>
    (st, .bye code)

/-! ## 5. Pure-Ix `CapActorStep` Capability Mail SIP Actor (`runMailSipActor`) -/

abbrev MailEvent           := CapActorEvent MailReq MailResp
abbrev MailStep (S : Type) := CapActorStep S MailResp MailReq

/-- Persistent state machine for `runMailSipActor` (constructor 0 `init` is nullary so
`ctor0Word 0 = 1` matches `IxOS/tender/tender.c` `ixos_actor_entry`'s startup `state_word = 1ULL`). -/
inductive MailSipState where
  | init
  | waitReq  (broker : MailBrokerState)
  | waitSend (broker : MailBrokerState) (quitAfter : Bool) (quitCode : UInt64)
  deriving Repr

/-- 100% pure-Ix Capability Mail SIP actor (`ch0 = chanRecv MailReq`, `ch1 = chanSend MailResp`).
Zero C, zero `NatLib`, ready for `ix` -> `ixcc --ixos --replay-only` -> `ixos-compile pack`. -/
def runMailSipActor (st : MailSipState) (ev : CapActorEvent MailReq MailResp) :
    CapActorStep MailSipState MailResp MailReq :=
  match st with
  | MailSipState.init =>
    CapActorStep.recv 0 (MailSipState.waitReq (MailBrokerState.init 0))
  | MailSipState.waitReq broker =>
    match ev with
    | CapActorEvent.okObj req _ =>
      let (broker', resp) := stepMailBroker broker req
      match req with
      | MailReq.quit code =>
        CapActorStep.sendFrozen 1 resp (MailSipState.waitSend broker' true code)
      | _ =>
        CapActorStep.sendFrozen 1 resp (MailSipState.waitSend broker' false 0)
    | _ =>
      CapActorStep.exit 0
  | MailSipState.waitSend broker quitAfter quitCode =>
    if quitAfter then
      CapActorStep.exit quitCode
    else
      match ev with
      | CapActorEvent.okWord _ =>
        CapActorStep.recv 0 (MailSipState.waitReq broker)
      | _ =>
        CapActorStep.exit 0

/-! ## 6. Machine-Checked Standard-Axiom Proofs -/

private theorem u64Eq_iff (a b : UInt64) : u64Eq a b = true ↔ a = b := by
  unfold u64Eq
  constructor
  · intro h
    cases hx : (a ^^^ b).toNat with
    | zero =>
      have h0 : a ^^^ b = 0 := UInt64.toNat_inj.mp hx
      have hxor : (a ^^^ b) ^^^ b = 0 ^^^ b := congrArg (· ^^^ b) h0
      have hcancel : (a ^^^ b) ^^^ b = a := by
        apply UInt64.toBitVec_inj.mp
        simp [BitVec.xor_assoc]
      have hzero : (0 : UInt64) ^^^ b = b := by
        apply UInt64.toBitVec_inj.mp
        simp
      rw [hcancel, hzero] at hxor
      exact hxor
    | succ _ => rw [hx] at h; cases h
  · intro h
    subst h
    have h0 : (a ^^^ a).toNat = 0 := by
      have : a ^^^ a = 0 := by apply UInt64.toBitVec_inj.mp; simp
      rw [this]; rfl
    rw [h0]

private theorem u64Eq_eq_false_of_ne {a b : UInt64} (hne : a ≠ b) : u64Eq a b = false := by
  cases h : u64Eq a b with
  | false => rfl
  | true => exact False.elim (hne ((u64Eq_iff a b).mp h))

private theorem u64Lt_iff_same_hi {a b : UInt64}
    (hsame : a.toNat / 2 ^ 63 = b.toNat / 2 ^ 63) :
    u64Lt a b = true ↔ a.toNat < b.toNat := by
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  unfold u64Lt
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hshr, hne⟩
    have hneq : a ≠ b := fun h => by rw [(u64Eq_iff a b).mpr h] at hne; cases hne
    have hnatNeq : a.toNat ≠ b.toNat := fun h => hneq (UInt64.toNat_inj.mp h)
    rcases Nat.lt_or_gt_of_ne hnatNeq with hlt | hgt
    · exact hlt
    · exfalso
      have hsub : (b - a).toNat = 2 ^ 64 - a.toNat + b.toNat := by
        rw [UInt64.toNat_sub, Nat.mod_eq_of_lt (by omega)]
      have hshr0 : ((b - a) >>> (63 : UInt64)) = 0 := (u64Eq_iff _ 0).mp hshr
      have hshrNat : ((b - a) >>> (63 : UInt64)).toNat = 0 := by rw [hshr0]; rfl
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow, hsub] at hshrNat
      omega
  · intro hlt
    constructor
    · apply (u64Eq_iff _ 0).mpr
      apply UInt64.toNat_inj.mp
      have hle : a ≤ b := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)
      have hsub : (b - a).toNat = b.toNat - a.toNat := UInt64.toNat_sub_of_le b a hle
      rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
        Nat.shiftRight_eq_div_pow, hsub]
      change (b.toNat - a.toNat) / 2 ^ 63 = 0
      omega
    · cases heq : u64Eq a b with
      | false => rfl
      | true =>
        have hab : a = b := (u64Eq_iff a b).mp heq
        subst hab
        omega

/-- Exact full-64-bit unsigned strict comparison soundness (`u64LtFull a b = true ↔ a < b`). -/
theorem u64LtFull_iff (a b : UInt64) : u64LtFull a b = true ↔ a < b := by
  rw [UInt64.lt_iff_toNat_lt]
  have ha64 : a.toNat < 2 ^ 64 := a.toBitVec.isLt
  have hb64 : b.toNat < 2 ^ 64 := b.toBitVec.isLt
  have haHi : (a >>> (63 : UInt64)).toNat = a.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
  have hbHi : (b >>> (63 : UInt64)).toNat = b.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight, show (63 : UInt64).toNat % 64 = 63 by decide,
      Nat.shiftRight_eq_div_pow]
  unfold u64LtFull
  dsimp only
  cases hhi : u64Eq (a >>> (63 : UInt64)) (b >>> (63 : UInt64)) with
  | true =>
    simp only [↓reduceIte]
    have heq : a >>> (63 : UInt64) = b >>> (63 : UInt64) := (u64Eq_iff _ _).mp hhi
    have hsame : a.toNat / 2 ^ 63 = b.toNat / 2 ^ 63 := by
      rw [← haHi, ← hbHi, heq]
    exact u64Lt_iff_same_hi hsame
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : a.toNat / 2 ^ 63 ≠ b.toNat / 2 ^ 63 := by
      intro hsame
      have heq : a >>> (63 : UInt64) = b >>> (63 : UInt64) :=
        UInt64.toNat_inj.mp (by rw [haHi, hbHi, hsame])
      rw [(u64Eq_iff _ _).mpr heq] at hhi
      cases hhi
    rw [u64Eq_iff]
    constructor
    · intro ha0
      have h0 : a.toNat / 2 ^ 63 = 0 := by rw [← haHi, ha0]; rfl
      omega
    · intro hlt
      apply UInt64.toNat_inj.mp
      rw [haHi]
      change a.toNat / 2 ^ 63 = 0
      omega

/-- Exact full-64-bit unsigned non-strict comparison soundness (`u64LeFull a b = true ↔ a ≤ b`). -/
theorem u64LeFull_iff (a b : UInt64) : u64LeFull a b = true ↔ a ≤ b := by
  unfold u64LeFull
  rw [Bool.not_eq_true']
  rw [UInt64.le_iff_toNat_le]
  cases h : u64LtFull b a with
  | true =>
    have hlt : b.toNat < a.toNat := UInt64.lt_iff_toNat_lt.mp ((u64LtFull_iff b a).mp h)
    constructor
    · intro hc; cases hc
    · intro hle; omega
  | false =>
    constructor
    · intro _
      by_cases hlt : b.toNat < a.toNat
      · have ht : u64LtFull b a = true := (u64LtFull_iff b a).mpr (UInt64.lt_iff_toNat_lt.mpr hlt)
        rw [h] at ht
        cases ht
      · omega
    · intro _; rfl

theorem nonZeroId_ne_zero (x : UInt64) : nonZeroId x ≠ 0 := by
  unfold nonZeroId
  cases h : u64Eq x 0 with
  | true =>
    simp only [↓reduceIte]
    decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hx0
    rw [(u64Eq_iff x 0).mpr hx0] at h
    cases h

theorem nextNonZeroId_ne_zero (x : UInt64) : nextNonZeroId x ≠ 0 := by
  unfold nextNonZeroId
  dsimp only
  cases h : u64Eq (x + 1) 0 with
  | true =>
    simp only [↓reduceIte]
    decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    intro hx0
    rw [(u64Eq_iff (x + 1) 0).mpr hx0] at h
    cases h

/-! ### Lending Policy Soundness Theorems -/

/-- **Fail-Closed Policy (`evalLendingPolicy_closed_refuses`):** `.closed` unconditionally
refuses every lease request regardless of busy state or requested TTL. -/
theorem evalLendingPolicy_closed_refuses (d : UInt64) (busy : Bool) (ttl : UInt64) :
    evalLendingPolicy (.closed d) busy ttl = .refusePolicy := rfl

/-- **Human-In-The-Loop Policy (`evalLendingPolicy_askOwner_escalates`):** `.askOwner`
unconditionally escalates every lease request to the owner's IxDE approval queue. -/
theorem evalLendingPolicy_askOwner_escalates (d : UInt64) (busy : Bool) (ttl : UInt64) :
    evalLendingPolicy (.askOwner d) busy ttl = .escalateOwner := rfl

/-- **Zero-TTL Refusal (`evalLendingPolicy_auto_zero_ttl_refuses`):** `.autoWhenIdle` refuses
zero-tick lease requests regardless of busy state. -/
theorem evalLendingPolicy_auto_zero_ttl_refuses (maxTtl : UInt64) (busy : Bool) :
    evalLendingPolicy (.autoWhenIdle maxTtl) busy 0 = .refusePolicy := rfl

/-- **Busy-Holder Escalation (`evalLendingPolicy_auto_busy_escalates`):** under `.autoWhenIdle`,
any non-zero TTL request while the holder is busy escalates to the human owner. -/
theorem evalLendingPolicy_auto_busy_escalates (maxTtl ttl : UInt64) (httl : ttl ≠ 0) :
    evalLendingPolicy (.autoWhenIdle maxTtl) true ttl = .escalateOwner := by
  unfold evalLendingPolicy
  simp [u64Eq_eq_false_of_ne httl]

/-- **Over-TTL Escalation (`evalLendingPolicy_auto_over_ttl_escalates`):** under `.autoWhenIdle`,
any non-zero TTL exceeding `maxTtl` escalates to the human owner even when the holder is idle
(exact for all 64-bit `UInt64` values, including `≥ 2^63`). -/
theorem evalLendingPolicy_auto_over_ttl_escalates (maxTtl ttl : UInt64)
    (httl : ttl ≠ 0) (hover : maxTtl < ttl) :
    evalLendingPolicy (.autoWhenIdle maxTtl) false ttl = .escalateOwner := by
  unfold evalLendingPolicy
  have hlt : u64LtFull maxTtl ttl = true := (u64LtFull_iff maxTtl ttl).mpr hover
  have hle : u64LeFull ttl maxTtl = false := by
    unfold u64LeFull
    rw [hlt]
    rfl
  simp [u64Eq_eq_false_of_ne httl, hle]

/-- **Idle Auto-Grant (`evalLendingPolicy_auto_idle_within_ttl_grants`):** under `.autoWhenIdle`,
when the holder is idle and `0 < ttl ≤ maxTtl`, the policy deterministically auto-grants. -/
theorem evalLendingPolicy_auto_idle_within_ttl_grants (maxTtl ttl : UInt64)
    (httl : ttl ≠ 0) (hle : ttl ≤ maxTtl) :
    evalLendingPolicy (.autoWhenIdle maxTtl) false ttl = .autoGrant := by
  unfold evalLendingPolicy
  have hleB : u64LeFull ttl maxTtl = true := (u64LeFull_iff ttl maxTtl).mpr hle
  simp [u64Eq_eq_false_of_ne httl, hleB]

/-! ### Broker Exclusivity, Authorization & Lifecycle Theorems -/

/-- **Single-Active-Lease Exclusivity on Offer (`stepMailBroker_offer_rejects_double_lease`):**
whenever an exclusive lease is already active (`st.activeLeaseId ≠ 0`), any `offerLease`
is unconditionally rejected with `errMailBusy` and zero state change. -/
theorem stepMailBroker_offer_rejects_double_lease (st : MailBrokerState)
    (fromPrincipal toPrincipal leaseId : UInt64) (res : ResSpec) (ttlTicks : UInt64)
    (hactive : st.activeLeaseId ≠ 0) :
    stepMailBroker st (.offerLease fromPrincipal toPrincipal leaseId res ttlTicks) =
      (st, .rejected errMailBusy "exclusive lease already active") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hactive]

/-- **Single-Active-Lease Exclusivity on Request (`stepMailBroker_request_rejects_double_lease`):**
whenever an exclusive lease is already active (`st.activeLeaseId ≠ 0`), any `requestLease`
is unconditionally rejected with `errMailBusy` and zero state change. -/
theorem stepMailBroker_request_rejects_double_lease (st : MailBrokerState)
    (fromPrincipal toPrincipal : UInt64) (res : ResSpec) (ttlTicks : UInt64) (reason : String)
    (hactive : st.activeLeaseId ≠ 0) :
    stepMailBroker st (.requestLease fromPrincipal toPrincipal res ttlTicks reason) =
      (st, .rejected errMailBusy "exclusive lease already active") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hactive]

/-- **Borrower-Only Return (`stepMailBroker_return_rejects_wrong_borrower`):**
whenever `fromPrincipal ≠ st.activeBorrower`, `returnLease` is unconditionally rejected
with `errMailPerm` and zero state change. -/
theorem stepMailBroker_return_rejects_wrong_borrower (st : MailBrokerState)
    (fromPrincipal toPrincipal leaseId : UInt64) (res : ResSpec)
    (hwrong : fromPrincipal ≠ st.activeBorrower) :
    stepMailBroker st (.returnLease fromPrincipal toPrincipal leaseId res) =
      (st, .rejected errMailPerm "only active borrower may return lease") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hwrong]

/-- **Lender/Owner-Only Revocation (`stepMailBroker_revoke_rejects_non_lender`):**
whenever `fromPrincipal` is neither `st.activeLender` nor `st.ownerPrincipal`, `revokeLease`
is unconditionally rejected with `errMailPerm` and zero state change. -/
theorem stepMailBroker_revoke_rejects_non_lender (st : MailBrokerState)
    (fromPrincipal toPrincipal leaseId : UInt64) (reason : String)
    (hneLender : fromPrincipal ≠ st.activeLender)
    (hneOwner : fromPrincipal ≠ st.ownerPrincipal) :
    stepMailBroker st (.revokeLease fromPrincipal toPrincipal leaseId reason) =
      (st, .rejected errMailPerm "only lender or owner may revoke lease") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hneLender, u64Eq_eq_false_of_ne hneOwner]

/-- **Owner-Only Policy Configuration (`stepMailBroker_setPolicy_rejects_non_owner`):**
any non-owner attempting `setPolicy` is rejected with `errMailPerm` and zero state change. -/
theorem stepMailBroker_setPolicy_rejects_non_owner (st : MailBrokerState)
    (caller : UInt64) (policy : LendingPolicy) (hne : caller ≠ st.ownerPrincipal) :
    stepMailBroker st (.setPolicy caller policy) =
      (st, .rejected errMailPerm "only owner may update lending policy") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hne]

/-- **Owner-Only Busy State Update (`stepMailBroker_setBusy_rejects_non_owner`):**
any non-owner attempting `setBusy` is rejected with `errMailPerm` and zero state change. -/
theorem stepMailBroker_setBusy_rejects_non_owner (st : MailBrokerState)
    (caller busy : UInt64) (hne : caller ≠ st.ownerPrincipal) :
    stepMailBroker st (.setBusy caller busy) =
      (st, .rejected errMailPerm "only owner may update busy state") := by
  unfold stepMailBroker
  simp [u64Eq_eq_false_of_ne hne]

/-- **Closed Policy Refuses All Requests (`stepMailBroker_closed_request_refuses`):**
when `st.policy = .closed d`, `requestLease` leaves broker state unchanged and always
returns `.rejected`. -/
theorem stepMailBroker_closed_request_refuses (st : MailBrokerState) (d : UInt64)
    (fromPrincipal toPrincipal : UInt64) (res : ResSpec) (ttlTicks : UInt64) (reason : String)
    (hclosed : st.policy = .closed d) :
    (stepMailBroker st (.requestLease fromPrincipal toPrincipal res ttlTicks reason)).1 = st ∧
    ∃ code msg,
      (stepMailBroker st (.requestLease fromPrincipal toPrincipal res ttlTicks reason)).2 =
        .rejected code msg := by
  unfold stepMailBroker
  cases hact : u64Eq st.activeLeaseId 0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨trivial, errMailBusy, "exclusive lease already active", rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hown : u64Eq toPrincipal st.ownerPrincipal with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨trivial, errMailPerm, "target principal is not broker owner", rfl⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hself : u64Eq fromPrincipal toPrincipal with
      | true =>
        simp only [↓reduceIte]
        exact ⟨trivial, errMailInval, "cannot lease resource to self", rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hclosed, evalLendingPolicy]
        exact ⟨trivial, errMailAcces, "lending policy refused request", rfl⟩

/-- **Closed Policy Refuses All Offers (`stepMailBroker_closed_offer_refuses`):**
when `st.policy = .closed d`, `offerLease` leaves broker state unchanged and always
returns `.rejected`. -/
theorem stepMailBroker_closed_offer_refuses (st : MailBrokerState) (d : UInt64)
    (fromPrincipal toPrincipal leaseId : UInt64) (res : ResSpec) (ttlTicks : UInt64)
    (hclosed : st.policy = .closed d) :
    (stepMailBroker st (.offerLease fromPrincipal toPrincipal leaseId res ttlTicks)).1 = st ∧
    ∃ code msg,
      (stepMailBroker st (.offerLease fromPrincipal toPrincipal leaseId res ttlTicks)).2 =
        .rejected code msg := by
  unfold stepMailBroker
  cases hact : u64Eq st.activeLeaseId 0 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    exact ⟨trivial, errMailBusy, "exclusive lease already active", rfl⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hclosed]
    exact ⟨trivial, errMailAcces, "lending policy is closed", rfl⟩

/-- **Auto-Grant Establishes Exclusive Non-Zero Lease (`stepMailBroker_autoGrant_establishes_lease`):**
under `.autoWhenIdle maxTtl`, an idle owner with no active lease automatically grants a
non-zero exclusive lease to a distinct borrower requesting `0 < ttlTicks ≤ maxTtl`. -/
theorem stepMailBroker_autoGrant_establishes_lease (st : MailBrokerState)
    (maxTtl fromPrincipal toPrincipal ttlTicks : UInt64) (res : ResSpec) (reason : String)
    (hnoActive : st.activeLeaseId = 0)
    (hpol : st.policy = .autoWhenIdle maxTtl)
    (hidle : st.holderBusy = false)
    (htarget : toPrincipal = st.ownerPrincipal)
    (hdistinct : fromPrincipal ≠ toPrincipal)
    (httl : ttlTicks ≠ 0)
    (hle : ttlTicks ≤ maxTtl) :
    let (st', resp) := stepMailBroker st (.requestLease fromPrincipal toPrincipal res ttlTicks reason)
    st'.activeLeaseId ≠ 0 ∧
    st'.activeLeaseCount = 1 ∧
    st'.activeBorrower = fromPrincipal ∧
    st'.activeLender = toPrincipal ∧
    resp = .accepted (nonZeroId st.nextMailId) (nonZeroId st.nextLeaseId) "auto-granted" := by
  unfold stepMailBroker
  have hact : u64Eq st.activeLeaseId 0 = true := (u64Eq_iff _ _).mpr hnoActive
  have hown : u64Eq toPrincipal st.ownerPrincipal = true := (u64Eq_iff _ _).mpr htarget
  have hself : u64Eq fromPrincipal toPrincipal = false := u64Eq_eq_false_of_ne hdistinct
  have heval : evalLendingPolicy st.policy st.holderBusy ttlTicks = .autoGrant := by
    rw [hpol, hidle]
    exact evalLendingPolicy_auto_idle_within_ttl_grants maxTtl ttlTicks httl hle
  simp only [hact, hown, hself, Bool.not_true, Bool.false_eq_true, ↓reduceIte, heval]
  exact ⟨nonZeroId_ne_zero st.nextLeaseId, trivial, trivial, trivial, trivial⟩

/-- **Return Clears Exclusive Lease (`stepMailBroker_return_clears_lease`):**
when the active borrower returns the matching `activeLeaseId` to the owner, the broker clears
the active lease and acknowledges return. -/
theorem stepMailBroker_return_clears_lease (st : MailBrokerState) (res : ResSpec)
    (hactive : st.activeLeaseId ≠ 0) :
    let (st', resp) :=
      stepMailBroker st (.returnLease st.activeBorrower st.ownerPrincipal st.activeLeaseId res)
    st'.activeLeaseId = 0 ∧
    st'.activeLeaseCount = 0 ∧
    st'.activeBorrower = 0 ∧
    st'.activeLender = 0 ∧
    resp = .accepted (nonZeroId st.nextMailId) st.activeLeaseId "lease-returned" := by
  unfold stepMailBroker
  have hbor : u64Eq st.activeBorrower st.activeBorrower = true := (u64Eq_iff _ _).mpr rfl
  have hact : u64Eq st.activeLeaseId 0 = false := u64Eq_eq_false_of_ne hactive
  have hlid : u64Eq st.activeLeaseId st.activeLeaseId = true := (u64Eq_iff _ _).mpr rfl
  have hown : u64Eq st.ownerPrincipal st.ownerPrincipal = true := (u64Eq_iff _ _).mpr rfl
  simp only [hbor, hact, hlid, hown, Bool.not_true, Bool.false_eq_true, Bool.or_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- **Owner Revocation Clears Exclusive Lease (`stepMailBroker_revoke_clears_lease`):**
when the owner revokes the active lease for the active borrower, the broker immediately clears
the active lease and acknowledges revocation. -/
theorem stepMailBroker_revoke_clears_lease (st : MailBrokerState) (reason : String)
    (hactive : st.activeLeaseId ≠ 0) :
    let (st', resp) :=
      stepMailBroker st (.revokeLease st.ownerPrincipal st.activeBorrower st.activeLeaseId reason)
    st'.activeLeaseId = 0 ∧
    st'.activeLeaseCount = 0 ∧
    st'.activeBorrower = 0 ∧
    st'.activeLender = 0 ∧
    resp = .accepted (nonZeroId st.nextMailId) st.activeLeaseId "lease-revoked" := by
  unfold stepMailBroker
  have hown : u64Eq st.ownerPrincipal st.ownerPrincipal = true := (u64Eq_iff _ _).mpr rfl
  have hact : u64Eq st.activeLeaseId 0 = false := u64Eq_eq_false_of_ne hactive
  have hlid : u64Eq st.activeLeaseId st.activeLeaseId = true := (u64Eq_iff _ _).mpr rfl
  have hbor : u64Eq st.activeBorrower st.activeBorrower = true := (u64Eq_iff _ _).mpr rfl
  simp only [hown, hact, hlid, hbor, Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-! ### Executed SIP Actor Dispatch Theorems (`runMailSipActor`) -/

/-- `runMailSipActor` starts in `init` by listening on `ch0` with `MailBrokerState.init 0`. -/
theorem runMailSipActor_init_recvs (ev : MailEvent) :
    runMailSipActor .init ev =
      CapActorStep.recv 0 (.waitReq (MailBrokerState.init 0)) := rfl

/-- `runMailSipActor` dispatches every non-quit request through the exact verified
`stepMailBroker` function and sends the resulting `MailResp` frozen on `ch1`. -/
theorem runMailSipActor_waitReq_dispatches (broker : MailBrokerState) (req : MailReq)
    (info : UInt64) (hnotQuit : ∀ code, req ≠ .quit code) :
    runMailSipActor (.waitReq broker) (.okObj req info) =
      let (broker', resp) := stepMailBroker broker req
      CapActorStep.sendFrozen 1 resp (.waitSend broker' false 0) := by
  cases req with
  | quit code => exact False.elim (hnotQuit code rfl)
  | requestLease _ _ _ _ _ => rfl
  | offerLease _ _ _ _ _ => rfl
  | returnLease _ _ _ _ => rfl
  | revokeLease _ _ _ _ => rfl
  | setPolicy _ _ => rfl
  | setBusy _ _ => rfl
  | queryInbox _ => rfl

/-- `runMailSipActor` replies `.bye code` on `ch1` and exits with `code` after send completes. -/
theorem runMailSipActor_quit_exits (broker : MailBrokerState) (code info : UInt64)
    (evDone : MailEvent) :
    runMailSipActor (.waitReq broker) (.okObj (.quit code) info) =
      CapActorStep.sendFrozen 1 (.bye code) (.waitSend broker true code) ∧
    runMailSipActor (.waitSend broker true code) evDone =
      CapActorStep.exit code :=
  ⟨rfl, rfl⟩

end IxOS.Mail
