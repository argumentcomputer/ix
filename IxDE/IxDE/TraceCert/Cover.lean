import Ix.Address
import IxDE.AgentM.Wire
import IxDE.AgentM.Episode

/-!
# `IxDE.TraceCert.Cover` — Progressive Proof Covers (`a ≤ p ≤ c`) over `E9 0B` `EventsLogEnvelope` Chains

Implements IxDE 0.7 §6.2 & `cybernetix-whitepaper` progressive proof covers:
- **`c` (`committedLen`)**: total committed events in an ordered `E9 0B` `EventsLogEnvelope` chain
- **`p` (`provedLen`)**: prefix covered by verified receipts (`F8 03` Speed 1, interactive ms)
- **`a` (`ackedLen`)**: prefix acknowledged/checkpointed downstream (e.g., `< 500 KiB` `CertiWHIR`
  `F9 04`/`F9 05`, Speed 2)
- Invariant **`a ≤ p ≤ c`** maintained across every valid step (`commitEvent`, `advanceProved`,
  `advanceAcked`), proved monotonic (`cover_extends_monotonically`) and sound (`cover_sound`)!

Zero Mathlib, zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.TraceCert

open IxDE.AgentM
open IxDE.AgentM.Wire

/-! ## 1. Ordered `B2M16` Prefix Chain Digests (Ontology Rule R8) -/

/-- Compute the exact ordered `B2M16` chain digest for every prefix `0..entries.length`
    of an `E9 0B` event log (`prefixDigests[k]` = chain hash of the first `k` entries). -/
def prefixChainDigestsGo (idx : UInt64) (acc : Address) : List Address → List Address
  | [] => [acc]
  | a :: rest => acc :: prefixChainDigestsGo (idx + 1) (chainHashStep acc idx a) rest

def prefixChainDigests (entries : List WireEventEntry) : List Address :=
  prefixChainDigestsGo 0 (chainHashInit "ixde.events.log") (entries.map WireEventEntry.address)

private theorem prefixChainDigestsGo_length (idx : UInt64) (acc : Address) (xs : List Address) :
    (prefixChainDigestsGo idx acc xs).length = xs.length + 1 := by
  induction xs generalizing idx acc with
  | nil => rfl
  | cons x rest ih =>
    simp [prefixChainDigestsGo, ih]

theorem prefixChainDigests_length (entries : List WireEventEntry) :
    (prefixChainDigests entries).length = entries.length + 1 := by
  unfold prefixChainDigests
  rw [prefixChainDigestsGo_length, List.length_map]

private theorem prefixChainDigestsGo_last (idx : UInt64) (acc : Address) (xs : List Address) :
    (prefixChainDigestsGo idx acc xs)[xs.length]? =
      some (chainHashList.go idx acc xs) := by
  induction xs generalizing idx acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, prefixChainDigestsGo, chainHashList.go]
    exact ih (idx + 1) (chainHashStep acc idx x)

/-- The `entries.length`-th element of `prefixChainDigests entries` equals the exact
    `E9 0B` ordered `B2M16` `chainDigest` (`chainHashList "ixde.events.log" ...`). -/
theorem prefixChainDigests_last_eq (entries : List WireEventEntry) :
    (prefixChainDigests entries)[entries.length]? =
      some (chainHashList "ixde.events.log" (entries.map WireEventEntry.address)) := by
  unfold prefixChainDigests chainHashList
  have hlen : entries.length = (entries.map WireEventEntry.address).length :=
    (List.length_map _).symm
  rw [hlen]
  exact prefixChainDigestsGo_last 0 (chainHashInit "ixde.events.log")
    (entries.map WireEventEntry.address)

private theorem prefixChainDigestsGo_append_singleton (idx : UInt64) (acc : Address)
    (xs : List Address) (x : Address) :
    prefixChainDigestsGo idx acc (xs ++ [x]) =
      prefixChainDigestsGo idx acc xs ++
        [chainHashStep (chainHashList.go idx acc xs) (idx + UInt64.ofNat xs.length) x] := by
  induction xs generalizing idx acc with
  | nil =>
    simp [prefixChainDigestsGo, chainHashList.go]
  | cons a rest ih =>
    simp only [List.cons_append, prefixChainDigestsGo, chainHashList.go, List.length_cons]
    rw [ih (idx + 1) (chainHashStep acc idx a)]
    have hidx : (idx + 1) + UInt64.ofNat rest.length = idx + UInt64.ofNat (rest.length + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
      omega
    rw [hidx]

/-! ## 2. Progressive Proof Cover (`a ≤ p ≤ c`) -/

/-- Progressive proof cover tracking `a ≤ p ≤ c` over an `E9 0B` `EventsLogEnvelope` chain:
    - `ackedLen` (`a`): acknowledged / checkpointed prefix (Speed 2 `CertiWHIR` `F9 04`/`F9 05`)
    - `provedLen` (`p`): proved prefix (Speed 1 `F8 03` `HostAdmissionReceipt`)
    - `committedLen` (`c`): committed event prefix in `EventsLogEnvelope`. -/
structure ProgressiveCover where
  logChainDigest : Address
  committedLen   : Nat
  provedLen      : Nat
  ackedLen       : Nat
  prefixDigests  : List Address
  speed1Receipt? : Option Address := none
  speed2Whir?    : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ProgressiveCover

/-- Structural & cryptographic validity of a progressive cover against an `E9 0B` log. -/
structure Valid (cov : ProgressiveCover) (env : EventsLogEnvelope) : Prop where
  ackLeProved      : cov.ackedLen ≤ cov.provedLen
  provedLeCommit   : cov.provedLen ≤ cov.committedLen
  commitEqLen      : cov.committedLen = env.entries.length
  chainEq          : cov.logChainDigest = env.chainDigest
  prefixesEq       : cov.prefixDigests = prefixChainDigests env.entries
  logChainWellForm : env.chainDigest =
                       chainHashList "ixde.events.log" (env.entries.map WireEventEntry.address)

/-- Executable validity check mirroring `ProgressiveCover.Valid`. -/
def isValidB (cov : ProgressiveCover) (env : EventsLogEnvelope) : Bool :=
  decide (cov.ackedLen ≤ cov.provedLen) &&
  decide (cov.provedLen ≤ cov.committedLen) &&
  decide (cov.committedLen = env.entries.length) &&
  decide (cov.logChainDigest = env.chainDigest) &&
  decide (cov.prefixDigests = prefixChainDigests env.entries) &&
  decide (env.chainDigest = chainHashList "ixde.events.log" (env.entries.map WireEventEntry.address))

theorem isValidB_iff {cov : ProgressiveCover} {env : EventsLogEnvelope} :
    cov.isValidB env = true ↔ cov.Valid env := by
  constructor
  · intro h
    simp only [isValidB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h
    cases h
    simp only [isValidB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨by assumption, by assumption⟩, by assumption⟩, by assumption⟩, by assumption⟩, by assumption⟩

/-- Initialize a `(0, 0, 0)` progressive cover for a fresh empty `E9 0B` log. -/
def init : ProgressiveCover :=
  let d0 := chainHashInit "ixde.events.log"
  { logChainDigest := d0
    committedLen := 0
    provedLen := 0
    ackedLen := 0
    prefixDigests := [d0]
    speed1Receipt? := none
    speed2Whir? := none }

theorem init_valid (header : EpisodeHeader) (meter : Meter) :
    init.Valid (EventsLogEnvelope.build header [] meter) := by
  refine ⟨Nat.le_refl 0, Nat.le_refl 0, rfl, rfl, rfl, rfl⟩

/-- Initialize a `(0, 0, c)` progressive cover over an existing `EventsLogEnvelope` (validating
    its `E9 0B` chain digest fail-closed). -/
def ofEventsLog (env : EventsLogEnvelope) : Except String ProgressiveCover :=
  let expected := chainHashList "ixde.events.log" (env.entries.map WireEventEntry.address)
  if decide (env.chainDigest ≠ expected) then
    .error "progressiveCover: EventsLogEnvelope chainDigest mismatch"
  else
    .ok {
      logChainDigest := env.chainDigest
      committedLen := env.entries.length
      provedLen := 0
      ackedLen := 0
      prefixDigests := prefixChainDigests env.entries
      speed1Receipt? := none
      speed2Whir? := none
    }

theorem ofEventsLog_valid {env : EventsLogEnvelope} {cov : ProgressiveCover}
    (h : ofEventsLog env = .ok cov) : cov.Valid env := by
  unfold ofEventsLog at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hnot
    have heq : env.chainDigest =
        chainHashList "ixde.events.log" (env.entries.map WireEventEntry.address) := by
      simpa using hnot
    cases h
    exact ⟨Nat.zero_le 0, Nat.zero_le _, rfl, rfl, rfl, heq⟩

/-- Append one committed event (`c ↦ c + 1`), keeping `a` and `p` intact (`a ≤ p ≤ c + 1`). -/
def commitEvent (cov : ProgressiveCover) (entry : WireEventEntry) : ProgressiveCover :=
  let nextDigest := chainHashStep cov.logChainDigest (UInt64.ofNat cov.committedLen) entry.address
  { cov with
    logChainDigest := nextDigest
    committedLen := cov.committedLen + 1
    prefixDigests := cov.prefixDigests ++ [nextDigest] }

/-- Advance the Speed-1 proved prefix `p ↦ p'` (`cov.provedLen ≤ p' ≤ cov.committedLen`),
    attaching a verified `F8 03` `HostAdmissionReceipt` address. -/
def advanceProved (cov : ProgressiveCover) (p' : Nat) (receiptAddr : Address) :
    Except String ProgressiveCover :=
  if p' < cov.provedLen then
    .error s!"progressiveCover: proved prefix cannot regress ({p'} < {cov.provedLen})"
  else if p' > cov.committedLen then
    .error s!"progressiveCover: proved prefix exceeds committed prefix ({p'} > {cov.committedLen})"
  else
    .ok { cov with provedLen := p', speed1Receipt? := some receiptAddr }

/-- Advance the Speed-2 acknowledged prefix `a ↦ a'` (`cov.ackedLen ≤ a' ≤ cov.provedLen`),
    optionally attaching an Option D2 `< 500 KiB` `CertiWHIR` (`F9 04`/`F9 05`) proof address. -/
def advanceAcked (cov : ProgressiveCover) (a' : Nat) (whirAddr? : Option Address := none) :
    Except String ProgressiveCover :=
  if a' < cov.ackedLen then
    .error s!"progressiveCover: acked prefix cannot regress ({a'} < {cov.ackedLen})"
  else if a' > cov.provedLen then
    .error s!"progressiveCover: acked prefix exceeds proved prefix ({a'} > {cov.provedLen})"
  else
    .ok { cov with ackedLen := a', speed2Whir? := whirAddr?.orElse (fun _ => cov.speed2Whir?) }

/-- Retrieve the committed `64 B` `B2M16` chain digest for prefix length `k ≤ c`. -/
def prefixDigestAt (cov : ProgressiveCover) (k : Nat) : Option Address :=
  cov.prefixDigests[k]?

/-- True iff the cover is complete (`a = p = c`). -/
def isComplete (cov : ProgressiveCover) : Bool :=
  cov.ackedLen == cov.committedLen && cov.provedLen == cov.committedLen

/-- Valid single-step progressive cover transitions. -/
inductive CoverStep : ProgressiveCover → ProgressiveCover → Prop where
  | commit {cov : ProgressiveCover} (entry : WireEventEntry) :
      cov.ackedLen ≤ cov.provedLen → cov.provedLen ≤ cov.committedLen →
      CoverStep cov (cov.commitEvent entry)
  | prove {cov cov' : ProgressiveCover} (p' : Nat) (receiptAddr : Address) :
      cov.ackedLen ≤ cov.provedLen → cov.provedLen ≤ cov.committedLen →
      cov.advanceProved p' receiptAddr = .ok cov' →
      CoverStep cov cov'
  | ack {cov cov' : ProgressiveCover} (a' : Nat) (whirAddr? : Option Address) :
      cov.ackedLen ≤ cov.provedLen → cov.provedLen ≤ cov.committedLen →
      cov.advanceAcked a' whirAddr? = .ok cov' →
      CoverStep cov cov'

/-! ## 3. Machine-Checked Monotonicity & Soundness Theorems (`a ≤ p ≤ c`) -/

/-- **Monotonicity of Progressive Proof Covers (`cover_extends_monotonically`):**
    Every valid cover step monotonically extends `(a, p, c)` without regression AND
    preserves the core invariant **`a' ≤ p' ≤ c'`**! -/
theorem cover_extends_monotonically {cov cov' : ProgressiveCover}
    (hstep : CoverStep cov cov') :
    cov.ackedLen ≤ cov'.ackedLen ∧
    cov.provedLen ≤ cov'.provedLen ∧
    cov.committedLen ≤ cov'.committedLen ∧
    cov'.ackedLen ≤ cov'.provedLen ∧
    cov'.provedLen ≤ cov'.committedLen := by
  cases hstep with
  | commit entry hap hpc =>
    simp only [commitEvent]
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_succ _, hap, Nat.le_trans hpc (Nat.le_succ _)⟩
  | prove p' rAddr hap hpc hok =>
    unfold advanceProved at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · cases hok
        rename_i hnotLt hnotGt
        dsimp only
        refine ⟨Nat.le_refl _, by omega, Nat.le_refl _, by omega, by omega⟩
  | ack a' wAddr hap hpc hok =>
    unfold advanceAcked at hok
    split at hok
    · cases hok
    · split at hok
      · cases hok
      · cases hok
        rename_i hnotLt hnotGt
        dsimp only
        refine ⟨by omega, Nat.le_refl _, Nat.le_refl _, by omega, hpc⟩

private theorem chainHashList_go_append_singleton (idx : UInt64) (acc : Address)
    (xs : List Address) (x : Address) :
    chainHashList.go idx acc (xs ++ [x]) =
      chainHashStep (chainHashList.go idx acc xs) (idx + UInt64.ofNat xs.length) x := by
  induction xs generalizing idx acc with
  | nil => simp [chainHashList.go]
  | cons a rest ih =>
    simp only [List.cons_append, chainHashList.go, List.length_cons]
    rw [ih (idx + 1) (chainHashStep acc idx a)]
    have hidx : (idx + 1) + UInt64.ofNat rest.length = idx + UInt64.ofNat (rest.length + 1) := by
      apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
      omega
    rw [hidx]

/-- Appending a committed event to both `cov` and `env` preserves `ProgressiveCover.Valid`! -/
theorem commitEvent_preserves_valid {cov : ProgressiveCover} {env : EventsLogEnvelope}
    (hv : cov.Valid env) (entry : WireEventEntry) (newMeter : Meter) :
    (cov.commitEvent entry).Valid
      (EventsLogEnvelope.build env.header (env.entries ++ [entry]) newMeter) := by
  have hprev : chainHashList.go 0 (chainHashInit "ixde.events.log")
      (env.entries.map WireEventEntry.address) = cov.logChainDigest := by
    rw [hv.chainEq, hv.logChainWellForm]; rfl
  have h0add : (0 : UInt64) + UInt64.ofNat cov.committedLen = UInt64.ofNat cov.committedLen := by
    simp
  have hchain : (EventsLogEnvelope.build env.header (env.entries ++ [entry]) newMeter).chainDigest =
      chainHashStep cov.logChainDigest (UInt64.ofNat cov.committedLen) entry.address := by
    dsimp only [EventsLogEnvelope.build]
    unfold chainHashList
    rw [List.map_append, List.map_singleton, chainHashList_go_append_singleton,
        hprev, List.length_map, ← hv.commitEqLen, h0add]
  have hpref : prefixChainDigests (env.entries ++ [entry]) =
      cov.prefixDigests ++ [chainHashStep cov.logChainDigest (UInt64.ofNat cov.committedLen) entry.address] := by
    unfold prefixChainDigests
    rw [List.map_append, List.map_singleton, prefixChainDigestsGo_append_singleton,
        hprev, List.length_map, ← hv.commitEqLen, h0add]
    change prefixChainDigests env.entries ++ _ = _
    rw [hv.prefixesEq]
  refine {
    ackLeProved := ?_
    provedLeCommit := ?_
    commitEqLen := ?_
    chainEq := ?_
    prefixesEq := ?_
    logChainWellForm := ?_
  }
  · dsimp only [commitEvent]; exact hv.ackLeProved
  · dsimp only [commitEvent]; exact Nat.le_trans hv.provedLeCommit (Nat.le_succ _)
  · dsimp only [commitEvent, EventsLogEnvelope.build]
    rw [List.length_append, List.length_singleton, hv.commitEqLen]
  · dsimp only [commitEvent]
    exact hchain.symm
  · dsimp only [commitEvent, EventsLogEnvelope.build]
    exact hpref.symm
  · dsimp only [EventsLogEnvelope.build]

/-- **Soundness of Progressive Proof Covers (`cover_sound`):**
    For any valid progressive cover `cov` over an `E9 0B` `EventsLogEnvelope` `env`:
    1. `a ≤ p ≤ c` holds,
    2. The committed prefix digest at index `c` equals `env.chainDigest`,
    3. Whenever the cover reaches completion (`cov.ackedLen = cov.committedLen`),
       `a = p = c` AND the acknowledged prefix digest at index `a` cryptographically equals
       `env.chainDigest` (the entire ordered `E9 0B` event chain)! -/
theorem cover_sound {cov : ProgressiveCover} {env : EventsLogEnvelope}
    (hv : cov.Valid env) :
    cov.ackedLen ≤ cov.provedLen ∧
    cov.provedLen ≤ cov.committedLen ∧
    cov.prefixDigestAt cov.committedLen = some env.chainDigest ∧
    (cov.ackedLen = cov.committedLen →
      cov.ackedLen = cov.provedLen ∧
      cov.provedLen = cov.committedLen ∧
      cov.prefixDigestAt cov.ackedLen = some env.chainDigest) := by
  have hlast : cov.prefixDigestAt cov.committedLen = some env.chainDigest := by
    unfold prefixDigestAt
    rw [hv.prefixesEq, hv.commitEqLen, prefixChainDigests_last_eq, ← hv.logChainWellForm]
  refine ⟨hv.ackLeProved, hv.provedLeCommit, hlast, ?_⟩
  intro hdone
  have hap : cov.ackedLen = cov.provedLen := by
    have := hv.ackLeProved; have := hv.provedLeCommit; omega
  have hpc : cov.provedLen = cov.committedLen := by
    have := hv.ackLeProved; have := hv.provedLeCommit; omega
  refine ⟨hap, hpc, ?_⟩
  rw [hdone]
  exact hlast

end ProgressiveCover

end IxDE.TraceCert
