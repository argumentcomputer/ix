import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.AgentM.Wire
import IxDE.AgentM.Core
import IxDE.AgentM.Meter
import IxDE.AgentM.Turn

/-!
# `IxDE.AgentM.Episode` — Replay-Checked Episodes (`E9 0B`) & Ordinal `CommandReceipt`

Implements:
1. **`runLogged` & `Episode.check_sound`**:
   Replays a recorded episode against a plan via `Turn.resume` without re-executing tools,
   proving that every checked episode corresponds to a genuine `AgentM.Runs` execution with
   exact outcome and exact logical cost.
2. **Canonical Binary `E9 0B` (`eventsLog`) Encoding (ZERO JSON, Ordered `B2M16` Chain):**
   Encodes `EpisodeEnvelope` (`E9 0B`, validated via `Ix.TagRegistry.peekHeader`) with an
   order-sensitive chained `B2M16` digest (`Wire.chainHashList`, obeying Ontology Rule R8).
3. **Ordinal-Addressed `CommandReceipt` & `CommandLedger` (MCP Ingress Wrapper):**
   Enforces exact sequential ordinals `[0, commandLimit)` and rejects ANY duplicate ordinal
   with mutated source bytes (`.error .duplicateOrdinalMutatedSource`), while allowing exact
   byte-identical retries idempotently.

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM

open AgentM Turn

/-! ## 1. Recording Runtime & Replay-Checked `Episode` -/

/-- Execute a plan against a monadic handler, recording every event in execution order. -/
def runLogged {S : Sig} {α : Type} {m : Type → Type} [Monad m]
    (h : ∀ o : S.Op, m (S.Res o)) :
    Nat → AgentM S α → List (Event S) → m (Option α × List (Event S))
  | 0, _, log => pure (none, log)
  | _ + 1, .ret a, log => pure (some a, log)
  | fuel + 1, .tau t, log => runLogged h fuel t log
  | fuel + 1, .vis o k, log => do
      let r ← h o
      runLogged h fuel (k r) (log ++ [⟨o, r⟩])

theorem runLogged_runs {S : Sig} {α : Type} (env : ∀ o : S.Op, S.Res o) :
    ∀ (fuel : Nat) (t : AgentM S α) (log out : List (Event S)) (a : α),
      runLogged (m := Id) (fun o => pure (env o)) fuel t log = (some a, out) →
      ∃ tr, out = log ++ tr ∧ Runs t tr a := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ log out a h
      change ((none, log) : Option α × List (Event S)) = (some a, out) at h
      simp at h
  | succ fuel ih =>
      intro t log out a h
      cases t with
      | ret b =>
          change ((some b, log) : Option α × List (Event S)) = (some a, out) at h
          simp only [Prod.mk.injEq, Option.some.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], by simp, .ret⟩
      | tau t =>
          obtain ⟨tr, hout, hr⟩ := ih t log out a h
          exact ⟨tr, hout, .tau hr⟩
      | vis o k =>
          change runLogged (m := Id) (fun o => pure (env o)) fuel (k (env o))
            (log ++ [⟨o, env o⟩]) = (some a, out) at h
          obtain ⟨tr, hout, hr⟩ := ih (k (env o)) (log ++ [⟨o, env o⟩]) out a h
          exact ⟨⟨o, env o⟩ :: tr, by simp [hout], .vis hr⟩

/-- Content-addressed header of an `Episode` (pinned by `64 B` `B2M16` addresses). -/
structure EpisodeHeader where
  signatureName : String
  planAddr      : Address
  grantAddr     : Address
  envRoot       : Address
  budget        : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Durable execution record of one `AgentM` episode. -/
structure Episode (S : Sig) (α : Type) where
  header  : EpisodeHeader
  events  : List (Event S)
  outcome : Option α
  charged : Nat

def Episode.record {S : Sig} {α : Type} {m : Type → Type} [Monad m]
    (header : EpisodeHeader) (c : S.Op → Nat)
    (h : ∀ o : S.Op, m (S.Res o)) (fuel : Nat) (plan : AgentM S α) : m (Episode S α) := do
  let (outcome, events) ← runLogged h fuel plan []
  return { header, events, outcome, charged := traceCost c events }

/-- Verify a recorded episode purely by replay (`Turn.resume`) — ZERO tool re-execution! -/
def Episode.check {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    (plan : AgentM S α) (c : S.Op → Nat) (ep : Episode S α) : Bool :=
  match resume plan ep.events with
  | some (.ret a) => ep.outcome == some a && ep.charged == traceCost c ep.events
  | _ => false

/-- **Episode soundness (`Episode.check_sound`)**: a replay-checked episode is a genuine
    run of `plan` with exact recorded outcome and exact logical charge. -/
theorem Episode.check_sound {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {plan : AgentM S α} {c : S.Op → Nat} {ep : Episode S α}
    (h : ep.check plan c = true) :
    ∃ a, Runs plan ep.events a ∧ ep.outcome = some a ∧ ep.charged = traceCost c ep.events := by
  unfold Episode.check at h
  split at h
  · rename_i a hres
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨a, runs_of_resume hres, h.1, h.2⟩
  · exact absurd h (by simp)

/-- If `plan` carries a `GasBound c plan n`, then EVERY checked episode has `ep.charged ≤ n`. -/
theorem Episode.check_respects_gasBound {S : Sig} {α : Type} [DecidableEq S.Op] [DecidableEq α]
    {plan : AgentM S α} {c : S.Op → Nat} {n : Nat} {ep : Episode S α}
    (hg : GasBound c plan n) (hchk : ep.check plan c = true) :
    ep.charged ≤ n := by
  obtain ⟨_, hrun, _, hchg⟩ := Episode.check_sound hchk
  rw [hchg]
  exact hrun.gas_le hg

/-! ## 2. Canonical Binary `E9 0B` (`eventsLog`) Wire Envelope (ZERO JSON, Ordered `B2M16` Chain) -/

/-- One content-addressed entry in an `E9 0B` ordered event log (never hashes its own proof!). -/
structure WireEventEntry where
  ordinal      : UInt64
  opAddr       : Address
  responseAddr : Address
  meterDelta   : Meter
  deriving BEq, DecidableEq, Repr, Inhabited

namespace WireEventEntry

open Wire in
def encodeBytes (e : WireEventEntry) : List UInt8 :=
  encU64LE e.ordinal ++ encAddr64 e.opAddr ++ encAddr64 e.responseAddr ++ e.meterDelta.encodeBytes

open Wire in
def decodeBytes (bs : List UInt8) : Option (WireEventEntry × List UInt8) := do
  let (ordinal, r1) ← decU64LE bs
  let (opAddr, r2) ← decAddr64 r1
  let (responseAddr, r3) ← decAddr64 r2
  let (meterDelta, r4) ← Meter.decodeBytes r3
  return ({ ordinal, opAddr, responseAddr, meterDelta }, r4)

def address (e : WireEventEntry) : Address :=
  Address.b2m16Pure (ByteArray.mk e.encodeBytes.toArray)

end WireEventEntry

/-- Canonical `E9 0B` (`eventsLog`) binary envelope over an ordered `B2M16` event chain. -/
structure EventsLogEnvelope where
  header      : EpisodeHeader
  entries     : List WireEventEntry
  chainDigest : Address
  meterTotal  : Meter
  deriving BEq, DecidableEq, Repr, Inhabited

namespace EventsLogEnvelope

open Wire

/-- Unique sub-kind discriminant byte under `E9 0B 00 06` (`eventsLog`) for `EventsLogEnvelope`,
    disjoint from `0x01`/`0x02` (`agents`), `0x13` (`Store.Core.OpEntry`), `0x40..0x42` (`Server.Journal`),
    and `0x4E` (`IxNS.Notary`). -/
def SUBKIND_EPISODE : UInt8 := 0x20

/-- Build a canonical `EventsLogEnvelope` with order-sensitive `B2M16` `chainDigest` (R8). -/
def build (header : EpisodeHeader) (entries : List WireEventEntry) (meterTotal : Meter) :
    EventsLogEnvelope :=
  { header
    entries
    chainDigest := chainHashList "ixde.events.log" (entries.map WireEventEntry.address)
    meterTotal }

def encodeBytes (env : EventsLogEnvelope) (ver : Ix.IxVersion := Ix.IxVersion.current) :
    List UInt8 :=
  e9Header TAG_E9_EVENTS_LOG ver ++
    [SUBKIND_EPISODE] ++
    encString env.header.signatureName ++
    encAddr64 env.header.planAddr ++
    encAddr64 env.header.grantAddr ++
    encAddr64 env.header.envRoot ++
    encU64LE env.header.budget ++
    encList WireEventEntry.encodeBytes env.entries ++
    encAddr64 env.chainDigest ++
    env.meterTotal.encodeBytes

def encode (env : EventsLogEnvelope) (ver : Ix.IxVersion := Ix.IxVersion.current) : ByteArray :=
  ByteArray.mk (env.encodeBytes ver).toArray

/-- Fail-closed decode of `E9 0B` `eventsLog`: validates `Ix.TagRegistry.peekHeader`,
    strict `SUBKIND_EPISODE = 0x20` framing (failing closed on unknown sub-kinds),
    zero trailing bytes, AND recomputes the exact ordered `B2M16` `chainDigest`! -/
def decode (bytes : ByteArray) : Except String EventsLogEnvelope :=
  match stripTagRegistryHeader .eventsLog bytes with
  | .error e => .error e
  | .ok bodyWithSk =>
    match bodyWithSk with
    | [] => .error "eventsLog: missing sub-kind byte"
    | sk :: rest =>
      if sk != SUBKIND_EPISODE then
        .error s!"eventsLog: unexpected sub-kind {sk} (expected {SUBKIND_EPISODE})"
      else
        match requireNoTrailing "eventsLog" (do
          let (signatureName, r1) ← decString rest
          let (planAddr, r2) ← decAddr64 r1
          let (grantAddr, r3) ← decAddr64 r2
          let (envRoot, r4) ← decAddr64 r3
          let (budget, r5) ← decU64LE r4
          let (entries, r6) ← decList WireEventEntry.decodeBytes r5
          let (chainDigest, r7) ← decAddr64 r6
          let (meterTotal, r8) ← Meter.decodeBytes r7
          return ({ header := { signatureName, planAddr, grantAddr, envRoot, budget },
                    entries, chainDigest, meterTotal }, r8)) with
        | .error e => .error e
        | .ok env =>
          let expected := chainHashList "ixde.events.log" (env.entries.map WireEventEntry.address)
          if env.chainDigest != expected then
            .error "eventsLog: ordered B2M16 chainDigest mismatch (tampered or reordered log)"
          else
            .ok env

theorem decode_rejects_unknown_subkind (bytes : ByteArray) (sk : UInt8) (rest : List UInt8)
    (hstrip : stripTagRegistryHeader .eventsLog bytes = .ok (sk :: rest))
    (hne : sk ≠ SUBKIND_EPISODE) :
    (decode bytes).isOk = false := by
  have hneB : (sk != SUBKIND_EPISODE) = true := by simp [bne_iff_ne, hne]
  unfold decode
  rw [hstrip]
  simp [hneB, Except.isOk, Except.toBool]

theorem decode_rejects_subkind_0x01 :
    (decode (ByteArray.mk #[0xE9, 0x0B, 0x00, 0x06, 0x01])).isOk = false := by decide

theorem decode_rejects_subkind_0x13 :
    (decode (ByteArray.mk #[0xE9, 0x0B, 0x00, 0x06, 0x13])).isOk = false := by decide

theorem decode_rejects_subkind_0x40 :
    (decode (ByteArray.mk #[0xE9, 0x0B, 0x00, 0x06, 0x40])).isOk = false := by decide

def address (env : EventsLogEnvelope) : Address :=
  Address.b2m16Pure env.encode

end EventsLogEnvelope

/-! ## 3. Ordinal-Addressed `CommandReceipt` & Mutated-Duplicate Rejection (`ixde-mcp`) -/

inductive CommandOutcome where
  | accepted
  | rejected (reason : String)
  | budgetExhausted
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical ordinal-addressed `CommandReceipt` binding command ordinal `N` to the exact
    `64 B` `B2M16` digest of its submitted source bytes. -/
structure CommandReceipt where
  commandOrdinal      : UInt64
  commandLimit        : UInt64
  sessionManifestAddr : Address
  sourceAddr          : Address
  termAddr            : Address
  normalFormAddr      : Address
  meterTotal          : Meter
  outcome             : CommandOutcome
  deriving BEq, DecidableEq, Repr, Inhabited

inductive CommandSubmitError where
  | limitExceeded (ordinal limit : UInt64)
  | duplicateOrdinalMutatedSource (ordinal : UInt64) (expected actual : Address)
  | outOfOrderOrdinal (expected actual : UInt64)
  deriving BEq, DecidableEq, Repr

structure CommandLedger where
  sessionManifestAddr : Address
  commandLimit        : UInt64
  receipts            : List CommandReceipt := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace CommandLedger

def findByOrdinal (ledger : CommandLedger) (ordinal : UInt64) : Option CommandReceipt :=
  ledger.receipts.find? fun r => r.commandOrdinal == ordinal

def nextOrdinal (ledger : CommandLedger) : UInt64 :=
  UInt64.ofNat ledger.receipts.length

/-- Submit command at `ordinal` with raw `sourceBytes`:
    - If `ordinal ≥ commandLimit`: fail closed (`limitExceeded`).
    - If `ordinal` already exists in `ledger`:
      * exact same `B2M16` `sourceAddr` → idempotent retry returning the existing receipt!
      * mutated `sourceBytes` (`B2M16` mismatch) → **FAIL CLOSED** (`duplicateOrdinalMutatedSource`)!
    - If `ordinal` is fresh: must equal `ledger.nextOrdinal` (`outOfOrderOrdinal` otherwise). -/
def submit (ledger : CommandLedger) (ordinal : UInt64) (sourceBytes : ByteArray)
    (termAddr normalFormAddr : Address) (meterTotal : Meter)
    (outcome : CommandOutcome := .accepted) :
    Except CommandSubmitError (CommandLedger × CommandReceipt) :=
  if !(ordinal < ledger.commandLimit) then
    .error (.limitExceeded ordinal ledger.commandLimit)
  else
    let actualSourceAddr := Address.b2m16Pure sourceBytes
    match ledger.findByOrdinal ordinal with
    | some existing =>
        if decide (existing.sourceAddr = actualSourceAddr) then
          .ok (ledger, existing)
        else
          .error (.duplicateOrdinalMutatedSource ordinal existing.sourceAddr actualSourceAddr)
    | none =>
        if ordinal != ledger.nextOrdinal then
          .error (.outOfOrderOrdinal ledger.nextOrdinal ordinal)
        else
          let receipt : CommandReceipt := {
            commandOrdinal := ordinal
            commandLimit := ledger.commandLimit
            sessionManifestAddr := ledger.sessionManifestAddr
            sourceAddr := actualSourceAddr
            termAddr := termAddr
            normalFormAddr := normalFormAddr
            meterTotal := meterTotal
            outcome := outcome
          }
          .ok ({ ledger with receipts := ledger.receipts ++ [receipt] }, receipt)

/-- **Duplicate-ordinal tamper rejection**: retrying an already-recorded ordinal with
    source bytes whose `B2M16` digest differs ALWAYS fails closed! -/
theorem submit_rejects_mutated_duplicate
    {ledger : CommandLedger} {ordinal : UInt64} {existing : CommandReceipt}
    {sourceBytes : ByteArray} {termAddr normalFormAddr : Address}
    {meterTotal : Meter} {outcome : CommandOutcome}
    (hlt : ordinal < ledger.commandLimit)
    (hfound : ledger.findByOrdinal ordinal = some existing)
    (hmut : existing.sourceAddr ≠ Address.b2m16Pure sourceBytes) :
    ledger.submit ordinal sourceBytes termAddr normalFormAddr meterTotal outcome =
      .error (.duplicateOrdinalMutatedSource ordinal existing.sourceAddr (Address.b2m16Pure sourceBytes)) := by
  simp [submit, hlt, hfound, hmut]

/-- Idempotent retry with exact matching source bytes returns the original receipt untouched. -/
theorem submit_idempotent_same_source
    {ledger : CommandLedger} {ordinal : UInt64} {existing : CommandReceipt}
    {sourceBytes : ByteArray} {termAddr normalFormAddr : Address}
    {meterTotal : Meter} {outcome : CommandOutcome}
    (hlt : ordinal < ledger.commandLimit)
    (hfound : ledger.findByOrdinal ordinal = some existing)
    (hsame : existing.sourceAddr = Address.b2m16Pure sourceBytes) :
    ledger.submit ordinal sourceBytes termAddr normalFormAddr meterTotal outcome =
      .ok (ledger, existing) := by
  simp [submit, hlt, hfound, hsame]

end CommandLedger

end IxDE.AgentM
