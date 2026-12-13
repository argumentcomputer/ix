import CertiFriP3.VerifyBytes
import Ix.Aiur.Parameters
import Ix.Cert.MultiStark.Preamble
import Ix.Cert.MultiStark.AdmissionSpec
import CertiFri.Stark.BalanceField
import CertiFri.Stark.ConstraintsPlain

/-! # The pinned Multi-STARK batch verifier (`Ix.Cert.MultiStark.PinnedVerifier`)

`Pinned.verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes` decides whether
`proofBytes` is an Aiur batch proof under stage-1 pinning of the claims `claimsBytes` and the
batch messages `messagesBytes` for the verifying key `vkBytes`; `Pinned.verifyBatchBytesPinned`
takes the messages from the proof (`proofMessagesBytes`, see "The expected messages" below).
It is CertiFRI's pinned byte-level verifier (`CertiFri.Stark.Profile.verifyBytesPinned`) under the
Aiur profile of the key (`aiurProfile`), together with the checks Ix makes on Aiur batches that a
CertiFRI profile does not express. `Ix.Cert.MultiStark.verifyBatchBytes` runs it on every key
whose stage-1 pinning flag is set (`verifyBatchBytes_of_rawKeyFlag_ne_zero` in
`Ix.Cert.MultiStark.Verifier`).

## What CertiFRI checks

`decodeKey` decodes the key and checks it as `stark_key::from_bytes` does without the security
floor: Protocol `v6`, the cubic extension, tensor batching, the eight header parameters (the
eighth is the pinning flag), the recomputed `vk_digest`, every circuit record, the preprocessed
trailer, and proof-of-work bits at most `32`. `Key.toPinnedSystem` requires the pinning flag and
cap height `0`. The profile fixes the FRI parameters to the key's, the batch bounds
(`aiurBounds`: size bounds and the key's row budgets), the transparent shape (`zk := false`),
rejection of inactive fixed tables, stage-1 pinning and the statement checks. The pinned byte
verifier checks the row budgets on the batch's headers (`Admissible.rowBudgetOk`), the pinned
STARK verifier (`Stark.verifyBatchTensorPinned`) checks every shard's shape, the pinning point
and the values claimed there, the transcript, the openings, the constraints and the batch's
lookup balance, and the byte verifier compares the claims and the messages the batch carries with
the expected ones (`carriesStatement`) and checks that every claim and message is on a channel
of the key with its arity, every message of multiplicity `±1` (`Model.statementOk`).

## What Ix adds

* `keyFloorOk`: the Aiur security floor (`Aiur.meetsSecurityFloor`, which fixes binary folding,
  a constant final polynomial and blowup at most `16`) and the proved inner preset
  (`Aiur.meetsInnerProvedPreset`: `log_blowup = 2`, at least `128` queries, query proof of work
  `20`), the parameters the pinned soundness statements are stated for.
* `keyAdmissionOk`: at the key's bounds, the checks the pinned soundness theorems take on the key
  and the bounds: `System.admissible`, `Admissible.pinningOk` at `L = 5` and
  `Admissible.mainWidthOk`.
* `Key.wireOk`: every field of the key fits its wire width.
* `batchPolicyOk`: the `MEMSEG = 16` closure pairs of the expected messages (`messagesOk`), the
  weighted row bound `MAX_BATCH_ROWS` over all shards (`batchRowsOk`), and zero proof-of-work
  witnesses when the key asks for no grinding (`powWitnessesOk`). The last one is a
  malleability rule: at zero bits the witness is not absorbed, so any value verifies.

## The row budgets of a key

The pinned verifier rejects a batch unless, over its headers, the trace heights of the pairs
(shard, active circuit) sum to at most `bounds.rows` and the trace heights times the lookups of
the circuit sum to at most `bounds.lookupRows` (`Admissible.rowBudgetOk`). The soundness theorem
takes `Admissible.pinningOk` at the bounds, where the budgets enter only three rounds: the pinning
point `z₀` with `C(5, 2) · rows` points, and the lookup rounds `β` and `γ` with `2 · rowItemBound`
and `2 · rowItemBound · lenBound` points, `rowItemBound = shards · claims + lookupRows + messages`.
Each round holds exactly when its number of points is at most `roundBudget` (`securityOk_iff`),
so the largest admissible budgets are quotients:

    rows       = ⌊roundBudget / C(5, 2)⌋
    lookupRows = ⌊roundBudget / (2 · lenBound)⌋ − (shards · claims + messages)

with `shards = MAX_BATCH_SHARDS`. `le_rowsBudget`, `le_lookupRowsBudget` and `le_aiurBoundsOf`
prove that no admissible budget is larger, `rowRounds_aiurBoundsOf` that the three rounds hold at
them, `verifyBatchBytesPinned_rowBudget` that accepted batches are within them, and
`circuitBudgetOk_iff_rowBudget` that the division-free comparison of the in-circuit verifier is
the same check.
-/

set_option autoImplicit false

namespace Ix.Cert.MultiStark.Pinned

open CertiFri CertiFri.P3
open CertiFri.Stark (Profile BatchBounds System)
open CertiFri.P3.Wire (Key KeyParams KeyCircuit decodeKey decodeBatchPinned PinnedBatch Batch)

/-! ## The pinning flag on the wire -/

section Flag

open CertiFri.P3.Wire.Decoder
open CertiFri.P3.Wire (uLEAux u16 u32 digest keyParams flag16 key)

private theorem uLEAux_rest : ∀ (k : Nat) (bs : List UInt8) (n : Nat) (r : List UInt8),
    uLEAux k bs = some (n, r) → r = bs.drop k
  | 0, bs, n, r, h => by simp [uLEAux] at h; simp [h.2]
  | k + 1, [], n, r, h => by simp [uLEAux] at h
  | k + 1, b :: bs, n, r, h => by
    simp only [uLEAux] at h
    cases h' : uLEAux k bs with
    | none => simp [h'] at h
    | some p =>
      obtain ⟨m, r'⟩ := p
      simp only [h', Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2, uLEAux_rest k bs m r' h']
      rfl

private theorem bind_some {α β : Type} {p : Wire.Decoder α} {f : α → Wire.Decoder β}
    {bs : List UInt8} {x : β × List UInt8} (h : (p >>= f) bs = some x) :
    ∃ a r, p bs = some (a, r) ∧ f a r = some x := by
  change Wire.Decoder.bind p f bs = some x at h
  unfold Wire.Decoder.bind at h
  split at h
  · rename_i a r hp; exact ⟨a, r, hp, h⟩
  · cases h

private theorem u16_rest {bs : List UInt8} {n : Nat} {r : List UInt8}
    (h : u16 bs = some (n, r)) : r = bs.drop 2 := uLEAux_rest 2 bs n r h

private theorem u32_rest {bs : List UInt8} {n : Nat} {r : List UInt8}
    (h : u32 bs = some (n, r)) : r = bs.drop 4 := uLEAux_rest 4 bs n r h

private theorem ensure_rest {b : Bool} {bs : List UInt8} {u : Unit} {r : List UInt8}
    (h : ensure b bs = some (u, r)) : r = bs := by
  unfold ensure at h; split at h <;> simp_all

private theorem digest_rest {bs : List UInt8} {d : Digest} {r : List UInt8}
    (h : digest bs = some (d, r)) : r = bs.drop 32 := by
  unfold digest at h
  obtain ⟨_, r0, h0, h⟩ := bind_some h
  obtain ⟨_, r1, h1, h⟩ := bind_some h
  obtain ⟨_, r2, h2, h⟩ := bind_some h
  obtain ⟨_, r3, h3, h⟩ := bind_some h
  obtain ⟨_, r4, h4, h⟩ := bind_some h
  obtain ⟨_, r5, h5, h⟩ := bind_some h
  obtain ⟨_, r6, h6, h⟩ := bind_some h
  obtain ⟨_, r7, h7, h⟩ := bind_some h
  change some _ = some _ at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2, u32_rest h7, u32_rest h6, u32_rest h5, u32_rest h4, u32_rest h3, u32_rest h2,
    u32_rest h1, u32_rest h0]
  simp [List.drop_drop]

private theorem keyParams_flag {bs : List UInt8} {p : KeyParams} {r : List UInt8}
    (h : keyParams bs = some (p, r)) :
    u16 (bs.drop 14) = some ((if p.stage1Pinning then 1 else 0), bs.drop 16) := by
  unfold keyParams at h
  obtain ⟨_, r0, h0, h⟩ := bind_some h
  obtain ⟨_, r1, h1, h⟩ := bind_some h
  obtain ⟨_, r2, h2, h⟩ := bind_some h
  obtain ⟨_, r3, h3, h⟩ := bind_some h
  obtain ⟨_, r4, h4, h⟩ := bind_some h
  obtain ⟨_, r5, h5, h⟩ := bind_some h
  obtain ⟨_, r6, h6, h⟩ := bind_some h
  obtain ⟨fl, r7, h7, h⟩ := bind_some h
  change some _ = some _ at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hp, -⟩ := h
  subst hp
  have hr6 : r6 = bs.drop 14 := by
    rw [u16_rest h6, u16_rest h5, u16_rest h4, u16_rest h3, u16_rest h2, u16_rest h1,
      u16_rest h0]
    simp [List.drop_drop]
  subst hr6
  unfold flag16 at h7
  obtain ⟨v, rv, hv, h7⟩ := bind_some h7
  have hrv := u16_rest hv
  rw [List.drop_drop] at hrv
  by_cases h0 : v = 0
  · subst h0
    simp only [↓reduceIte] at h7
    change some _ = some _ at h7
    simp only [Option.some.injEq, Prod.mk.injEq] at h7
    rw [← h7.1, hv, hrv]; rfl
  · by_cases h1 : v = 1
    · subst h1
      simp only [h0, ↓reduceIte] at h7
      change some _ = some _ at h7
      simp only [Option.some.injEq, Prod.mk.injEq] at h7
      rw [← h7.1, hv, hrv]; rfl
    · simp only [h0, h1, ↓reduceIte] at h7
      cases h7

private theorem key_flag {bs : List UInt8} {k : Key} {r : List UInt8} (h : key bs = some (k, r)) :
    u16 (bs.drop 52) = some ((if k.params.stage1Pinning then 1 else 0), bs.drop 54) := by
  unfold key at h
  obtain ⟨_, r0, h0, h⟩ := bind_some h
  obtain ⟨_, r1, h1, h⟩ := bind_some h
  obtain ⟨_, r2, h2, h⟩ := bind_some h
  obtain ⟨_, r3, h3, h⟩ := bind_some h
  obtain ⟨_, r4, h4, h⟩ := bind_some h
  obtain ⟨_, r5, h5, h⟩ := bind_some h
  obtain ⟨_, r6, h6, h⟩ := bind_some h
  obtain ⟨p, r7, h7, h⟩ := bind_some h
  obtain ⟨_, r8, h8, h⟩ := bind_some h
  obtain ⟨_, r9, h9, h⟩ := bind_some h
  obtain ⟨_, r10, h10, h⟩ := bind_some h
  obtain ⟨_, r11, h11, h⟩ := bind_some h
  change some _ = some _ at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hk, -⟩ := h
  subst hk
  have hr6 : r6 = bs.drop 38 := by
    rw [digest_rest h6, ensure_rest h5, u16_rest h4, ensure_rest h3, u16_rest h2,
      ensure_rest h1, u16_rest h0]
    simp [List.drop_drop]
  subst hr6
  have := keyParams_flag h7
  simpa [List.drop_drop] using this

/-- **CertiFRI's key decoder reads the pinning flag where Ix's does**: a key that `decodeKey`
accepts has `rawKeyFlagWord` `1` if its pinning flag is set and `0` otherwise. -/
theorem decodeKey_rawKeyFlagWord {bytes : ByteArray} {k : Key} (h : decodeKey bytes = some k) :
    rawKeyFlagWord bytes = some (if k.params.stage1Pinning then 1 else 0) := by
  unfold decodeKey at h
  split at h
  · rename_i k' hrun
    have hk : k' = k := by
      by_cases hc : k'.check = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h; exact h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
    subst hk
    unfold run runList at hrun
    split at hrun
    · rename_i a hkey
      simp only [Option.some.injEq] at hrun
      subst hrun
      have hf := key_flag hkey
      unfold rawKeyFlagWord KEY_FLAG_OFFSET
      revert hf
      generalize bytes.data.toList.drop 52 = l
      intro hf
      match l, hf with
      | b0 :: b1 :: rest, hf =>
        simp only [u16, Wire.uLE, uLEAux, Option.some.injEq, Prod.mk.injEq] at hf
        simp only [Option.some.injEq]
        omega
      | [], hf => simp [u16, Wire.uLE, uLEAux] at hf
      | [_], hf => simp [u16, Wire.uLE, uLEAux] at hf
    · cases hrun
  · cases h

/-- A key with the pinning flag set has `rawKeyFlagWord` `1`, so `StarkSystem.fromBytes`
rejects it. -/
theorem fromBytes_error_of_pinned {bytes : ByteArray} {k : Key} (h : decodeKey bytes = some k)
    (hpin : k.params.stage1Pinning = true) (sys : StarkSystem) :
    StarkSystem.fromBytes bytes ≠ .ok sys := by
  intro hs
  have h0 := StarkSystem.fromBytes_rawKeyFlag hs
  rw [decodeKey_rawKeyFlagWord h, hpin] at h0
  simp at h0

end Flag

/-! ## Bounds of an Aiur batch -/

/-- The largest number of public claims of a shard: an Aiur batch carries its one entry claim
in its first shard. -/
def MAX_SHARD_CLAIMS : Nat := 1

/-- The length of the longest lookup message of the key's circuits. -/
def maxLookupLen (k : Key) : Nat :=
  k.circuits.foldl (fun m c => c.graph.lookups.foldl (fun m l => max m l.args.size) m) 0

/-- The size bounds of an Aiur batch, without its row budgets: at most `MAX_BATCH_SHARDS` shards,
one claim per shard, the closure-pair messages, and claims and messages no longer than the key's
longest lookup message (an Aiur claim is a message of the function channel, which the entry
function's circuit looks up) or than a closure message (`3`). -/
def aiurSizeBounds (k : Key) : BatchBounds where
  shards := MAX_BATCH_SHARDS
  claims := MAX_SHARD_CLAIMS
  messages := 2 * MAX_CLOSURE_PAIRS
  len := max 3 (maxLookupLen k)
  rows := 0
  lookupRows := 0

/-! ## The row budgets of a key -/

/-- The largest number of points a round may have: `4 · 2 ^ 128 · x ≤ 3 p ^ 3` exactly when
`x ≤ roundBudget` (`securityOk_iff`). -/
def roundBudget : Nat := 3 * Goldilocks.order ^ 3 / 2 ^ 130

/-- The round check of CertiFRI over the cubic extension is a comparison with `roundBudget`. -/
theorem securityOk_iff (x : Nat) :
    Stark.Admissible.securityOk Goldilocks.order 3 x = true ↔ x ≤ roundBudget := by
  have h130 : (2 : Nat) ^ 130 = 4 * 2 ^ 128 := by decide
  simp only [Stark.Admissible.securityOk, decide_eq_true_eq, roundBudget, h130]
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm x]

/-- `roundBudget` as a numeral. -/
theorem roundBudget_eq : roundBudget = 13835058045618487300 := by decide

/-- The pairs `C(5, 2)` of the pinned Johnson list, as `Admissible.pinningOk` computes them. -/
def PINNED_PAIRS : Nat := 5 * (5 - 1) / 2

/-- **The row budget of a pinned key**: `⌊roundBudget / C(5, 2)⌋`, the same for every key. -/
def rowsBudget : Nat := roundBudget / PINNED_PAIRS

/-- `rowsBudget` as a numeral. -/
theorem rowsBudget_eq : rowsBudget = 1383505804561848730 := by decide

/-- The lookup messages of a batch that its traces do not send: the claims of every shard and the
messages of the batch. -/
def fixedItems (B : BatchBounds) : Nat := B.shards * B.claims + B.messages

/-- The largest `rowItemBound` the `γ` round admits: `⌊roundBudget / (2 · lenBound)⌋`. -/
def itemsBudget (sys : System Goldilocks Digest) (B : BatchBounds) : Nat :=
  roundBudget / (2 * Stark.Admissible.lenBound sys B)

/-- **The lookup-row budget of a pinned key**: what `itemsBudget` leaves after the fixed
messages, `0` if they do not fit (the key is then rejected, `keyAdmissionOk_fixedItems_le`). -/
def lookupRowsBudget (sys : System Goldilocks Digest) (B : BatchBounds) : Nat :=
  itemsBudget sys B - fixedItems B

/-- The batch bounds of an Aiur key with system `sys`: `aiurSizeBounds` and the largest
admissible row budgets. -/
def aiurBoundsOf (k : Key) (sys : System Goldilocks Digest) : BatchBounds :=
  { aiurSizeBounds k with
    rows := rowsBudget
    lookupRows := lookupRowsBudget sys (aiurSizeBounds k) }

/-- **The system of a key at the pinned height cap**, whatever its pinning flag: `Key.buildSystem`
at `twoAdicity - logBlowup`, the system `Key.toPinnedSystem` gives a key with the flag set. -/
abbrev pinnedBuild (k : Key) : Option (System Goldilocks Digest) :=
  k.buildSystem (Wire.twoAdicity - k.params.logBlowup)

/-- The batch bounds of an Aiur key: `aiurBoundsOf` its system, `aiurSizeBounds` for a key
without one (which `keyAdmissionOk` rejects). -/
def aiurBounds (k : Key) : BatchBounds :=
  match Pinned.pinnedBuild k with
  | some sys => aiurBoundsOf k sys
  | none => aiurSizeBounds k

/-- **The Aiur profile of a pinned key**: its FRI parameters, the Aiur batch bounds with the
key's row budgets, Johnson list size `5`, transparent proofs, inactive fixed tables rejected, and
stage-1 pinning. The statement checks (`Profile.statementChecks`, `Model.statementOk`) are off:
they serve only CertiFRI's integer-balance statements, whose key check `Model.balanceKeyOk`
fails on Aiur keys (see `keyedOk`), and a claim of an entry function whose call lookup is merged
into a function group is on no channel `keyChans` reads. -/
def aiurProfile (k : Key) : Profile where
  fri := k.params.toFriParams
  bounds := aiurBounds k
  listSize := 5
  zk := false
  rejectInactivePreprocessed := true
  stage1Pinning := true

/-- **Key acceptance**: the key has a system that passes `System.admissible`, and at the key's
bounds (`aiurBoundsOf`) `Admissible.pinningOk` at `L = 5`, `Admissible.mainWidthOk`, and
exact `Admissible.constraintsPlainOk` (`∀ c, ∀ z ∈ c.graph.zeros, z < plainPrefixLen c.graph.nodes`),
the checks the pinned soundness theorems take on the key and the bounds. -/
def keyAdmissionOk (k : Key) : Bool :=
  match Pinned.pinnedBuild k with
  | none => false
  | some sys =>
    sys.admissible &&
      Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurBoundsOf k sys) sys &&
      (Stark.Admissible.mainWidthOk sys && Stark.Admissible.constraintsPlainOk sys)

/-- A single-circuit system whose sole graph node is a constant and whose sole zero is node `0`
trivially satisfies `Admissible.constraintsPlainOk`. -/
@[simp] theorem constraintsPlainOk_singleton_const {F D : Type} {c : F}
    {mw pw ph s2w lg cc md : Nat} {ls : Array Stark.Lookup}
    {pc : Option D} {pi : Array (Option Nat)} {fri : FriParams} {mld : Nat} :
    Stark.Admissible.constraintsPlainOk
      ({ circuits := #[({
           graph := { nodes := #[.const c], zeros := #[0], lookups := ls }
           mainWidth := mw
           preprocessedWidth := pw
           preprocessedHeight := ph
           stage2Width := s2w
           lookupGroupSize := lg
           constraintCount := cc
           maxConstraintDegree := md } : Stark.Circuit F)]
         preprocessedCommit := pc
         preprocessedIndices := pi
         fri := fri
         maxLogDegree := mld } : System F D) = true := by
  have hgo : Stark.Admissible.plainPrefixLen (#[Stark.Node.const c] : Array (Stark.Node F)) = 1 := by
    unfold Stark.Admissible.plainPrefixLen
    rw [Stark.Admissible.plainPrefixLen.go]
    simp only [Stark.Admissible.nodeIsPlain, List.size_toArray, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.zero_lt_one, ↓reduceDIte, List.getElem_toArray, List.getElem_cons_zero,
      ↓reduceIte]
    rw [Stark.Admissible.plainPrefixLen.go]
    simp
  simp [Stark.Admissible.constraintsPlainOk, Stark.Admissible.circuitZerosPlainOk, hgo]

/-- `Admissible.pinningOk` at `L = 5` over the cubic extension, round by round, as comparisons
with `roundBudget`. -/
theorem pinningOk_iff {B : BatchBounds} {sys : System Goldilocks Digest} :
    Stark.Admissible.pinningOk Goldilocks.order 3 5 B sys = true ↔
      5 * (Stark.Admissible.constraintBound sys 3 - 1) ≤ roundBudget ∧
      5 * Stark.Admissible.zetaBound sys + Stark.Admissible.cosetBound sys ≤ roundBudget ∧
      PINNED_PAIRS * B.rows ≤ roundBudget ∧
      2 * Stark.Admissible.rowItemBound B ≤ roundBudget ∧
      2 * Stark.Admissible.rowItemBound B * Stark.Admissible.lenBound sys B ≤ roundBudget ∧
      Stark.Admissible.boundsMax sys B < Goldilocks.order := by
  simp only [Stark.Admissible.pinningOk, Bool.and_eq_true, securityOk_iff, decide_eq_true_eq,
    PINNED_PAIRS, and_assoc]

/-- `lenBound` reads only the message length of the bounds. -/
theorem lenBound_congr {sys : System Goldilocks Digest} {B B' : BatchBounds}
    (h : B.len = B'.len) : Stark.Admissible.lenBound sys B = Stark.Admissible.lenBound sys B' := by
  simp only [Stark.Admissible.lenBound, h]

/-- The message length bound of an Aiur key is at least `3`. -/
theorem three_le_lenBound (k : Key) (sys : System Goldilocks Digest) :
    3 ≤ Stark.Admissible.lenBound sys (aiurSizeBounds k) := by
  simp only [Stark.Admissible.lenBound, aiurSizeBounds]
  omega

/-- **The row budget is the largest admissible one**: bounds that pass the pinning check have at
most `rowsBudget` rows. -/
theorem le_rowsBudget {B : BatchBounds} {sys : System Goldilocks Digest}
    (h : Stark.Admissible.pinningOk Goldilocks.order 3 5 B sys = true) : B.rows ≤ rowsBudget := by
  have hz := (pinningOk_iff.mp h).2.2.1
  unfold rowsBudget
  rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
  exact hz

/-- The `γ` round in terms of `itemsBudget`. -/
theorem gamma_iff_le_itemsBudget {B : BatchBounds} {sys : System Goldilocks Digest}
    (hlen : 0 < Stark.Admissible.lenBound sys B) :
    2 * Stark.Admissible.rowItemBound B * Stark.Admissible.lenBound sys B ≤ roundBudget ↔
      Stark.Admissible.rowItemBound B ≤ itemsBudget sys B := by
  unfold itemsBudget
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hlen)]
  constructor <;> intro h <;> simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h

/-- **The lookup-row budget is the largest admissible one**: bounds that pass the pinning check
have at most `lookupRowsBudget` lookup rows, and their fixed messages fit `itemsBudget`. -/
theorem le_lookupRowsBudget {B : BatchBounds} {sys : System Goldilocks Digest}
    (hlen : 0 < Stark.Admissible.lenBound sys B)
    (h : Stark.Admissible.pinningOk Goldilocks.order 3 5 B sys = true) :
    fixedItems B ≤ itemsBudget sys B ∧ B.lookupRows ≤ lookupRowsBudget sys B := by
  have hγ := (gamma_iff_le_itemsBudget hlen).mp (pinningOk_iff.mp h).2.2.2.2.1
  simp only [Stark.Admissible.rowItemBound] at hγ
  unfold lookupRowsBudget fixedItems
  omega

/-- **The budgets of an Aiur key are the largest admissible ones**: bounds with the key's size
bounds that pass the pinning check have at most the key's row budgets. -/
theorem le_aiurBoundsOf {k : Key} {sys : System Goldilocks Digest} {B : BatchBounds}
    (hsize : B.shards = MAX_BATCH_SHARDS ∧ B.claims = MAX_SHARD_CLAIMS ∧
      B.messages = 2 * MAX_CLOSURE_PAIRS ∧ B.len = max 3 (maxLookupLen k))
    (h : Stark.Admissible.pinningOk Goldilocks.order 3 5 B sys = true) :
    B.rows ≤ (aiurBoundsOf k sys).rows ∧ B.lookupRows ≤ (aiurBoundsOf k sys).lookupRows := by
  obtain ⟨hs, hc, hm, hl⟩ := hsize
  have hlen : Stark.Admissible.lenBound sys B = Stark.Admissible.lenBound sys (aiurSizeBounds k) :=
    lenBound_congr hl
  have hpos : 0 < Stark.Admissible.lenBound sys B := by
    have := three_le_lenBound k sys; omega
  refine ⟨le_rowsBudget h, ?_⟩
  have hlr := (le_lookupRowsBudget hpos h).2
  have hfix : fixedItems B = fixedItems (aiurSizeBounds k) := by
    simp only [fixedItems, aiurSizeBounds, hs, hc, hm]
  simp only [lookupRowsBudget, itemsBudget, hlen, hfix] at hlr
  exact hlr

/-- **The budgets of an Aiur key are admissible**: when the fixed messages fit the `γ` round, the
three rounds that read the row budgets (`z₀`, `β`, `γ`) hold at the key's bounds. -/
theorem rowRounds_aiurBoundsOf {k : Key} {sys : System Goldilocks Digest}
    (hfix : fixedItems (aiurSizeBounds k) ≤ itemsBudget sys (aiurSizeBounds k)) :
    PINNED_PAIRS * (aiurBoundsOf k sys).rows ≤ roundBudget ∧
      2 * Stark.Admissible.rowItemBound (aiurBoundsOf k sys) ≤ roundBudget ∧
      2 * Stark.Admissible.rowItemBound (aiurBoundsOf k sys)
        * Stark.Admissible.lenBound sys (aiurBoundsOf k sys) ≤ roundBudget := by
  have hlen : Stark.Admissible.lenBound sys (aiurBoundsOf k sys)
      = Stark.Admissible.lenBound sys (aiurSizeBounds k) := lenBound_congr rfl
  have h3 := three_le_lenBound k sys
  have hitems : Stark.Admissible.rowItemBound (aiurBoundsOf k sys)
      = itemsBudget sys (aiurSizeBounds k) := by
    simp only [Stark.Admissible.rowItemBound, aiurBoundsOf, lookupRowsBudget]
    simp only [fixedItems, aiurSizeBounds] at hfix ⊢
    omega
  have hγ : 2 * Stark.Admissible.rowItemBound (aiurBoundsOf k sys)
      * Stark.Admissible.lenBound sys (aiurBoundsOf k sys) ≤ roundBudget :=
    (gamma_iff_le_itemsBudget (by omega)).mpr
      (by rw [hitems]; unfold itemsBudget; rw [hlen]; exact Nat.le_refl _)
  refine ⟨?_, ?_, hγ⟩
  · show PINNED_PAIRS * rowsBudget ≤ roundBudget
    unfold rowsBudget
    exact Nat.mul_div_le roundBudget PINNED_PAIRS
  · rw [hlen] at hγ
    calc 2 * Stark.Admissible.rowItemBound (aiurBoundsOf k sys)
        ≤ 2 * Stark.Admissible.rowItemBound (aiurBoundsOf k sys)
          * Stark.Admissible.lenBound sys (aiurSizeBounds k) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ roundBudget := hγ

/-- **The in-circuit form of the budget check.** The in-circuit verifier compares the rows with
`rowsBudget` and checks `(lookupRows + fixedItems) · 2 · lenBound ≤ roundBudget`, which needs no
division. When the fixed messages fit (as they do for every accepted key,
`keyAdmissionOk_fixedItems_le`) this is exactly the budget check of the key's bounds. -/
def circuitBudgetOk (k : Key) (sys : System Goldilocks Digest) (rows lookupRows : Nat) : Bool :=
  decide (rows ≤ rowsBudget) &&
    decide ((lookupRows + fixedItems (aiurSizeBounds k))
      * (2 * Stark.Admissible.lenBound sys (aiurSizeBounds k)) ≤ roundBudget)

/-- `circuitBudgetOk` is the budget comparison of `Admissible.rowBudgetOk` at the key's bounds. -/
theorem circuitBudgetOk_iff {k : Key} {sys : System Goldilocks Digest} {rows lookupRows : Nat}
    (hfix : fixedItems (aiurSizeBounds k) ≤ itemsBudget sys (aiurSizeBounds k)) :
    circuitBudgetOk k sys rows lookupRows = true ↔
      rows ≤ (aiurBoundsOf k sys).rows ∧ lookupRows ≤ (aiurBoundsOf k sys).lookupRows := by
  have h3 := three_le_lenBound k sys
  simp only [circuitBudgetOk, Bool.and_eq_true, decide_eq_true_eq, aiurBoundsOf,
    lookupRowsBudget]
  have hq : (lookupRows + fixedItems (aiurSizeBounds k))
      * (2 * Stark.Admissible.lenBound sys (aiurSizeBounds k)) ≤ roundBudget ↔
      lookupRows + fixedItems (aiurSizeBounds k) ≤ itemsBudget sys (aiurSizeBounds k) := by
    unfold itemsBudget
    rw [Nat.le_div_iff_mul_le (by omega)]
  rw [hq]
  omega

/-- Every accepted key has room for the fixed messages in the `γ` round. -/
theorem keyAdmissionOk_fixedItems_le {k : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild k = some sys) (h : keyAdmissionOk k = true) :
    fixedItems (aiurSizeBounds k) ≤ itemsBudget sys (aiurSizeBounds k) := by
  simp only [keyAdmissionOk, hs, Bool.and_eq_true] at h
  have hl : Stark.Admissible.lenBound sys (aiurBoundsOf k sys)
      = Stark.Admissible.lenBound sys (aiurSizeBounds k) := lenBound_congr rfl
  have hlen : 0 < Stark.Admissible.lenBound sys (aiurBoundsOf k sys) := by
    have := three_le_lenBound k sys; omega
  have h2 := (le_lookupRowsBudget hlen h.1.2).1
  have hf : fixedItems (aiurBoundsOf k sys) = fixedItems (aiurSizeBounds k) := rfl
  unfold itemsBudget at h2 ⊢
  rw [hf, hl] at h2
  exact h2

/-! ## The checks on the key -/

/-- The Aiur security floor of the key's parameters (`stark_key::security::check`). -/
def keyFloorOk (p : KeyParams) : Bool :=
  Aiur.meetsSecurityFloor ⟨p.logBlowup, p.capHeight⟩
    ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩ &&
  Aiur.meetsInnerProvedPreset ⟨p.logBlowup, p.capHeight⟩
    ⟨p.logFinalPolyLen, p.maxLogArity, p.numQueries, p.commitPowBits, p.queryPowBits⟩

/-- Project a CertiFRI `KeyCircuit` into the single-source `AdmissionSpec.CircuitView`. -/
def KeyCircuit.toAdmissionView (c : KeyCircuit) : AdmissionSpec.CircuitView where
  mainWidth := c.mainWidth
  preprocessedHeight := c.preprocessedHeight
  nodes := c.graph.nodes.map fun n => match n with
    | .const v => .const v.toNat
    | .var col =>
      let sv : AdmissionSpec.ColSourceView := match col.source with
        | .preprocessed => .preprocessed
        | .main => .main
        | .stage2 => .stage2
      .var ⟨sv, col.next, col.index⟩
    | .pub idx => .publicInput idx
    | .isFirstRow => .isFirstRow
    | .isLastRow => .isLastRow
    | .isTransition => .isTransition
    | .add a b => .add a b
    | .sub a b => .sub a b
    | .mul a b => .mul a b
    | .neg a => .neg a
  zeros := c.graph.zeros
  lookups := c.graph.lookups.map fun lk => ⟨lk.multiplicity, lk.args⟩

/-- True iff `c` is a non-canonical circuit emitting a forbidden `MEMSEG = 16` lookup (Beta-31 V1). -/
def keyCircuitHasForbiddenMemseg (c : KeyCircuit) : Bool :=
  AdmissionSpec.circuitHasForbiddenMemseg (KeyCircuit.toAdmissionView c)

/-- True iff any circuit in `k` carries a forbidden non-canonical `MEMSEG = 16` lookup
(delegated directly to `AdmissionSpec.systemHasForbiddenMemseg`, closing F58 V1 & F59 V3b). -/
def keyHasForbiddenMemseg (k : Key) : Bool :=
  AdmissionSpec.systemHasForbiddenMemseg (k.circuits.map KeyCircuit.toAdmissionView)

/-- The key checks of the pinned verifier: the pinning flag, the Aiur security floor, key
acceptance at the key's bounds, the wire widths (`Key.wireOk`), and unconditional absence of
forbidden non-canonical `MEMSEG = 16` lookups (`!keyHasForbiddenMemseg k`, Beta-31 Vector 1).
They read the key only, never the batch. -/
def keyOk (k : Key) : Bool :=
  k.params.stage1Pinning && keyFloorOk k.params && keyAdmissionOk k && k.wireOk &&
    !keyHasForbiddenMemseg k

/-! ## The checks of the generated-key soundness statements

CertiFRI's soundness statements for generated keys are about the family of keys a key describes.
A key with fixed traces commits to them by one root, and its family is the key with that root
replaced by any `d` (`keyWith`), the root of fixed traces `T` computed inside the experiment
(`verifyBytesPinned_soundness_v6_569_keyed_checked`); a key without fixed traces is its own
family (`verifyBytesPinned_soundness_v6_569_noFixed`). Every pinned key that passes `Key.check`
is of one of the two kinds (`PinnedKeyCoverage.Key.pinned_cases`).

Their hypotheses are runnable checks. `keyedBaseOk` (with `keyOk`) is what every Aiur key
passes: the template's `Key.check` for a key with fixed traces, and `System.admissible`,
`Admissible.pinningOk` at `L = 5` and `Admissible.mainWidthOk` on the system of its family at the
bounds of its profile. The field-balance statements add `keyedPlainOk`
(`Admissible.constraintsPlainOk`), and their counting corollaries the weight check
`keyedWeightOk` (`Model.balanceKeyOk'`). The integer-balance statements add instead
`keyedBalanceOk`, the check `Model.balanceKeyOk`, which needs every lookup to send on a channel (a
constant first argument) with one arity per tag; it fails on the IxVM, recursive verifier and
aggregation keys, whose call channel (`1`) has one arity per function, whose ROM channel (`2`)
has one per width, and whose function groups send lookups with a non-constant first argument.
`verifyBatchBytes` runs none of them. `ix verify` runs `keyOk`, `keyedBaseOk`, `keyedPlainOk`
and the production parameters on every batch key (`ConsumerChecks.ixVerifyAccepts`, through
`Ix.Cli.BatchVerifier.check`), and CertiFRI's bundled checker (`FixedTables.programKeyCheck`,
through `BatchVerifier.checkFixed`); it runs neither `keyedWeightOk` nor `keyedBalanceOk`. -/

/-- The template of a key's family: the key with the default one-root commitment. -/
def templateKey (k : Key) : Key :=
  { k with preprocessedCommit := some #[default] }

/-- The key has no fixed trace: no circuit of its pinned system has a position under the
commitment. -/
def noFixedOk (k : Key) : Bool :=
  match k.toPinnedSystem with
  | some sys => sys.preprocessedIndices.all Option.isNone
  | none => false

/-- The system of a key's family at the default root: the key's own system for a key without
fixed traces, the template's otherwise. -/
def familySystem (k : Key) : Option (System Goldilocks Digest) :=
  if noFixedOk k then k.toPinnedSystem else (templateKey k).toPinnedSystem

/-- **The checks of the generated-key statements that every Aiur key passes**: a key with fixed
traces has a template that passes `Key.check`, and the system of its family passes, at the bounds
of the key's profile, `System.admissible`, `Admissible.pinningOk` at `L = 5` and
`Admissible.mainWidthOk`. -/
def keyedBaseOk (k : Key) : Bool :=
  (noFixedOk k || (templateKey k).check) &&
    match familySystem k with
    | none => false
    | some sys =>
      sys.admissible && Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile k).bounds sys
        && Stark.Admissible.mainWidthOk sys

/-- **The integer-balance check of the generated-key statements**: `Model.balanceKeyOk` on the
system of the key's family at the bounds of its profile. -/
def keyedBalanceOk (k : Key) : Bool :=
  match familySystem k with
  | none => false
  | some sys => Stark.Model.balanceKeyOk Goldilocks.order (aiurProfile k).bounds sys

/-- **The plain-constraint check of the field-balance statements**:
`Admissible.constraintsPlainOk` on the system of the key's family: no constraint of any circuit
reads the lookup trace, a public value or a challenge, so an accepted batch's constraints hold on
every row of its fixed and main columns. -/
def keyedPlainOk (k : Key) : Bool :=
  match familySystem k with
  | none => false
  | some sys => Stark.Admissible.constraintsPlainOk sys

/-- **The weight check of the counting corollaries**: `Model.balanceKeyOk'` on the system of the
key's family at the bounds of its profile and the characteristic of Goldilocks. It is the part
of `keyedBalanceOk` that does not read the channels of the key: the claims, the lookup messages
of at most `lookupRows` rows of the key's weight and the batch messages carry a total weight
below `p`. -/
def keyedWeightOk (k : Key) : Bool :=
  match familySystem k with
  | none => false
  | some sys => Stark.Model.balanceKeyOk' Goldilocks.order (aiurProfile k).bounds sys

/-- The statement checks of CertiFRI's integer-balance statements on decoded bytes
(`Model.statementOk`): every claim and message on a channel of the key with its arity, every
message of multiplicity `±1`. The Aiur profile does not run them; a caller that wants the
integer-balance conclusion runs them on the statement it accepted. -/
def statementOkBytes (vkBytes claimsBytes messagesBytes : ByteArray) : Bool :=
  match decodeKey vkBytes, Wire.decodeClaims claimsBytes, Wire.decodeMessages messagesBytes with
  | some key, some cs, some ms =>
    match key.toPinnedSystem with
    | some sys => Stark.Model.statementOk sys cs ms
    | none => false
  | _, _, _ => false

/-! ## The checks on the batch -/

/-- Canonical segmented `<ROM:w>` width verifier (delegated directly to `AdmissionSpec`). -/
def keyCircuitMemsegWidth? (c : KeyCircuit) : Option Nat :=
  AdmissionSpec.circuitMemsegWidth? (KeyCircuit.toAdmissionView c)

/-- Aiur LogUp `CALL` channel tag (`AdmissionSpec.CALL_CHANNEL`). -/
def CALL_CHANNEL : Nat := AdmissionSpec.CALL_CHANNEL

/-- Aiur LogUp `ROM` channel tag (`AdmissionSpec.ROM_CHANNEL`). -/
def ROM_CHANNEL : Nat := AdmissionSpec.ROM_CHANNEL

/-- Extract the ROM payload width from a `<ROM:w>` circuit (delegated directly to `AdmissionSpec`). -/
def keyCircuitRomWidth? (c : KeyCircuit) : Option Nat :=
  AdmissionSpec.circuitRomWidth? (KeyCircuit.toAdmissionView c)

/-- True iff `c` has `preprocessedHeight > 0` and at least one lookup whose `args` transitively
reference a `Main` column (delegated directly to `AdmissionSpec`). -/
def keyCircuitHasPrepMainArgLookup (c : KeyCircuit) : Bool :=
  AdmissionSpec.circuitHasPrepMainArgLookup (KeyCircuit.toAdmissionView c)

/-- True iff `c` carries an unsegmented ROM / witness-valued preprocessed lookup (delegated
directly to `AdmissionSpec`, closing F31/F34/F40/`#437`). -/
def keyCircuitHasUnsegmentedRomPull (c : KeyCircuit) : Bool :=
  AdmissionSpec.circuitHasUnsegmentedRomPull (KeyCircuit.toAdmissionView c)

/-- True iff any circuit in `k` is an unsegmented `<ROM:w>` circuit (sound only for 1 shard). -/
def keyHasUnsegmentedRom (k : Key) : Bool :=
  k.circuits.any keyCircuitHasUnsegmentedRomPull

/-- **The key check of a recursion child**: `keyOk`, and no circuit with an unsegmented ROM pull.
A child proof verified inside a recursion program may span shards, and the in-circuit shard rule
(`CompressWrapPure.assertUnsegmentedRomShardsOk`) recognises only the literal ROM-pull shape, so
the single-shard condition of `messagesOk` for a child key comes from this check rather than from
the circuit. Child keys are pinned by digest or validated as external keys, so this is a fact about
finitely many keys. Standalone single-shard keys are checked by `keyOk` alone. -/
def childKeyOk (k : Key) : Bool := keyOk k && !keyHasUnsegmentedRom k

theorem keyOk_of_childKeyOk {k : Key} (h : childKeyOk k = true) : keyOk k = true := by
  simp only [childKeyOk, Bool.and_eq_true] at h
  exact h.1

theorem keyHasUnsegmentedRom_of_childKeyOk {k : Key} (h : childKeyOk k = true) :
    keyHasUnsegmentedRom k = false := by
  simp only [childKeyOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.2

/-- Full logical entry weight per row of `c` (delegated directly to `AdmissionSpec.circuitRowWeight`). -/
def keyCircuitRowWeightFull (c : KeyCircuit) : Nat :=
  AdmissionSpec.circuitRowWeight (KeyCircuit.toAdmissionView c)

theorem one_le_keyCircuitRowWeightFull (c : KeyCircuit) : 1 ≤ keyCircuitRowWeightFull c :=
  AdmissionSpec.one_le_circuitRowWeight (KeyCircuit.toAdmissionView c)

/-- Build the canonical `AdmissionSpec.KeyAdmissionSummary` for a CertiFRI `Key`, linking
`AdmissionSpec.KeyAdmitted` directly to `Pinned.keyOk` and CertiFRI's `System.admissible`,
`Admissible.pinningOk`, `Admissible.mainWidthOk`, and `Admissible.constraintsPlainOk`. -/
def Key.toAdmissionSummary (k : Key) : AdmissionSpec.KeyAdmissionSummary :=
  let (sysAdm, pinOk, mwOk, cPlainOk) :=
    match pinnedBuild k with
    | some sys =>
      let B := aiurBoundsOf k sys
      (sys.admissible,
       Stark.Admissible.pinningOk Goldilocks.order 3 5 B sys,
       Stark.Admissible.mainWidthOk sys,
       Stark.Admissible.constraintsPlainOk sys)
    | none => (false, false, false, false)
  { stage1Pinning := k.params.stage1Pinning
    securityFloorOk := keyFloorOk k.params
    vkDigestOk := k.check
    preprocessedTrailerOk := k.wireOk
    constraintsPlainOk := cPlainOk
    lookupsPlainOk := sysAdm
    mainWidthOk := mwOk
    systemAdmissibleOk := sysAdm
    pinningBudgetOk := pinOk
    circuits := k.circuits.map KeyCircuit.toAdmissionView }

/-- **Move 2 CertiFRI Bridge (`KeyAdmitted` → CertiFRI `Admissible`)**: whenever
`AdmissionSpec.KeyAdmitted (Key.toAdmissionSummary k) = true` and `pinnedBuild k = some sys`,
the pinned system `sys` satisfies all four CertiFRI admissibility hypotheses:
`System.admissible`, `Admissible.pinningOk` at `L = 5`, `Admissible.mainWidthOk`, and
`Admissible.constraintsPlainOk`. -/
theorem keyAdmitted_implies_certifri_admissible {k : Key} {sys : System Goldilocks Digest}
    (hs : pinnedBuild k = some sys)
    (h : AdmissionSpec.KeyAdmitted (Key.toAdmissionSummary k) = true) :
    sys.admissible = true ∧
    Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurBoundsOf k sys) sys = true ∧
    Stark.Admissible.mainWidthOk sys = true ∧
    Stark.Admissible.constraintsPlainOk sys = true := by
  simp only [AdmissionSpec.KeyAdmitted, Key.toAdmissionSummary, hs, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.1.1.1.2, h.1.1.1.1.1.2⟩

/-- `keyOk k = true` (together with `k.check = true`) implies
`AdmissionSpec.KeyAdmitted (Key.toAdmissionSummary k) = true`. -/
theorem keyOk_implies_keyAdmitted {k : Key} (hcheck : k.check = true) (hok : keyOk k = true) :
    AdmissionSpec.KeyAdmitted (Key.toAdmissionSummary k) = true := by
  simp only [keyOk, keyAdmissionOk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hpin, hfloor⟩, hadm⟩, hwire⟩, hnomem⟩ := hok
  have hnomem' : AdmissionSpec.systemHasForbiddenMemseg (k.circuits.map KeyCircuit.toAdmissionView) = false := by
    simpa [keyHasForbiddenMemseg] using hnomem
  cases hs : pinnedBuild k with
  | none => simp [hs] at hadm
  | some sys =>
    simp only [hs, Bool.and_eq_true] at hadm
    obtain ⟨⟨hsys, hpinOk⟩, hmw, hplain⟩ := hadm
    simp [AdmissionSpec.KeyAdmitted, Key.toAdmissionSummary, hs, hpin, hfloor, hcheck, hwire,
      hplain, hsys, hmw, hpinOk, hnomem']

/-- info: 'Ix.Cert.MultiStark.Pinned.keyAdmitted_implies_certifri_admissible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms keyAdmitted_implies_certifri_admissible

/-- info: 'Ix.Cert.MultiStark.Pinned.keyOk_implies_keyAdmitted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs(whitespace := lax) in #print axioms keyOk_implies_keyAdmitted

private def keyCircuitRowWeightGt1? (c : KeyCircuit) : Option Nat :=
  let w := keyCircuitRowWeightFull c
  if w > 1 then some w else none

/-- The entries per row a circuit adds to the row bound: exact parity with
`keyCircuitRowWeightFull` (`K`-lane segmented/unsegmented `<ROM:w>` and `K`-lane `CALL`-pull
function chips, `1` for preprocessed/scalar chips). -/
def keyCircuitRowWeight (c : KeyCircuit) : Nat :=
  match keyCircuitRowWeightGt1? c with
  | some w =>
    let k := w
    if k > 1 && true then k else 1
  | none => 1

theorem keyCircuitRowWeight_eq_full (c : KeyCircuit) :
    keyCircuitRowWeight c = keyCircuitRowWeightFull c := by
  have hge := one_le_keyCircuitRowWeightFull c
  unfold keyCircuitRowWeight keyCircuitRowWeightGt1?
  by_cases hgt : keyCircuitRowWeightFull c > 1
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    omega

/-- The distinct `MEMSEG` widths of the key's circuits. -/
def keyRomWidths (k : Key) : Array Nat :=
  k.circuits.foldl (init := #[]) fun out c =>
    match keyCircuitMemsegWidth? c with
    | some w => if out.contains w then out else out.push w
    | none => out

/-- **The message policy of Aiur batches**: the messages of a batch of `shards` shards are
closure pairs (`checkClosurePairs`), no more pairs than shards times `MEMSEG` widths of the key,
each at a width of the key, and any key containing an unsegmented `<ROM:w>` circuit is restricted
to a single shard (`shards = 1`). -/
def messagesOk (k : Key) (shards : Nat) (msgs : Array (Stark.BatchMessage Goldilocks)) : Bool :=
  let widths := keyRomWidths k
  let numPairs := msgs.size / 2
  checkClosurePairs (msgs.map fun m => { args := m.args, multiplicity := m.multiplicity })
    && (decide (numPairs ≤ shards * widths.size) && !keyHasForbiddenMemseg k
        && (shards == 1 || !keyHasUnsegmentedRom k))
    && (List.range numPairs).all fun i =>
      match msgs[2 * i]?.bind (·.args[1]?) with
      | some w => widths.contains w.toNat
      | none => false

/-- Any batch accepted by `messagesOk` for a key with an unsegmented `<ROM:w>` circuit has
strictly `1` shard (`shards = 1`). -/
theorem messagesOk_unsegmentedRom_one_shard {k : Key} {shards : Nat}
    {msgs : Array (Stark.BatchMessage Goldilocks)}
    (h : messagesOk k shards msgs = true) (hu : keyHasUnsegmentedRom k = true) :
    shards = 1 := by
  simp only [messagesOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  rcases h.1.2.2 with hone | hfalse
  · exact hone
  · rw [hu] at hfalse; cases hfalse

/-- The messages of a preamble pass the message policy (`messagesOk`). -/
def memsegOk (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest) : Bool :=
  messagesOk k pre.headers.size pre.messages

/-- The weighted rows of one shard: `2 ^ k` times the row weight of every active circuit, `k`
its log trace height. -/
def shardRows (k : Key) (h : Stark.ShardHeader Goldilocks Digest) : Nat :=
  ((Stark.activeIndices h.active).zipIdx.map fun (ci, pos) =>
    2 ^ h.logDegrees.getD pos 0 * keyCircuitRowWeight (k.circuits.getD ci default)).sum

/-- The weighted rows of all shards are at most `rowCap`, with `rowCap ≤ MAX_BATCH_ROWS`. -/
def batchRowsOkWithCap (rowCap : Nat) (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest) : Bool :=
  decide (rowCap ≤ MAX_BATCH_ROWS) &&
    decide ((pre.headers.toList.map (shardRows k)).sum ≤ rowCap)

/-- The weighted rows of all shards are at most `MAX_BATCH_ROWS`. -/
def batchRowsOk (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest) : Bool :=
  decide ((pre.headers.toList.map (shardRows k)).sum ≤ MAX_BATCH_ROWS)

theorem batchRowsOkWithCap_max (k : Key) (pre : Stark.BatchPreamble Goldilocks Digest) :
    batchRowsOkWithCap MAX_BATCH_ROWS k pre = batchRowsOk k pre := by
  simp only [batchRowsOkWithCap, batchRowsOk, Nat.le_refl, decide_true, Bool.true_and]

theorem batchRowsOkWithCap_spec {rowCap : Nat} {k : Key}
    {pre : Stark.BatchPreamble Goldilocks Digest}
    (h : batchRowsOkWithCap rowCap k pre = true) :
    rowCap ≤ MAX_BATCH_ROWS ∧ (pre.headers.toList.map (shardRows k)).sum ≤ rowCap := by
  simpa only [batchRowsOkWithCap, Bool.and_eq_true, decide_eq_true_eq] using h

theorem batchRowsOk_of_withCap {rowCap : Nat} {k : Key}
    {pre : Stark.BatchPreamble Goldilocks Digest}
    (h : batchRowsOkWithCap rowCap k pre = true) :
    batchRowsOk k pre = true := by
  obtain ⟨hcap, hsum⟩ := batchRowsOkWithCap_spec h
  simp only [batchRowsOk, decide_eq_true_eq]
  exact Nat.le_trans hsum hcap

/-- At zero grinding bits, every proof-of-work witness of every shard is zero. -/
def powWitnessesOk (p : KeyParams) (b : Batch) : Bool :=
  b.proofs.all fun proof =>
    (p.commitPowBits != 0 || proof.openingProof.commitPowWitnesses.all (· == Goldilocks.zero))
      && (p.queryPowBits != 0 || proof.openingProof.queryPowWitness == Goldilocks.zero)

/-- The batch checks Ix makes beyond the profile at an explicit row cap `rowCap ≤ MAX_BATCH_ROWS`:
the message policy (`messagesOk`) on `messagesBytes`, `batchRowsOkWithCap rowCap`, and
`powWitnessesOk`. -/
def batchPolicyOkWithCap (rowCap : Nat) (k : Key) (messagesBytes proofBytes : ByteArray) : Bool :=
  match Wire.decodeMessages messagesBytes, decodeBatchPinned proofBytes with
  | some msgs, some pb => messagesOk k pb.batch.preamble.headers.size msgs
      && batchRowsOkWithCap rowCap k pb.batch.preamble && powWitnessesOk k.params pb.batch
  | _, _ => false

/-- The batch checks Ix makes beyond the profile: the message policy (`messagesOk`) on the
expected messages `messagesBytes`, and `batchRowsOk` and `powWitnessesOk` on the batch of
`proofBytes` decoded with its values at `z₀`. -/
def batchPolicyOk (k : Key) (messagesBytes proofBytes : ByteArray) : Bool :=
  match Wire.decodeMessages messagesBytes, decodeBatchPinned proofBytes with
  | some msgs, some pb => messagesOk k pb.batch.preamble.headers.size msgs
      && batchRowsOk k pb.batch.preamble && powWitnessesOk k.params pb.batch
  | _, _ => false

theorem batchPolicyOkWithCap_max (k : Key) (messagesBytes proofBytes : ByteArray) :
    batchPolicyOkWithCap MAX_BATCH_ROWS k messagesBytes proofBytes =
      batchPolicyOk k messagesBytes proofBytes := by
  unfold batchPolicyOkWithCap batchPolicyOk
  cases Wire.decodeMessages messagesBytes <;> cases decodeBatchPinned proofBytes <;>
    simp [batchRowsOkWithCap_max]

theorem batchPolicyOk_of_withCap {rowCap : Nat} {k : Key} {messagesBytes proofBytes : ByteArray}
    (h : batchPolicyOkWithCap rowCap k messagesBytes proofBytes = true) :
    batchPolicyOk k messagesBytes proofBytes = true := by
  unfold batchPolicyOkWithCap at h
  unfold batchPolicyOk
  cases hm : Wire.decodeMessages messagesBytes with
  | none => simp [hm] at h
  | some msgs =>
    cases hp : decodeBatchPinned proofBytes with
    | none => simp [hm, hp] at h
    | some pb =>
      simp only [hm, hp, Bool.and_eq_true] at h ⊢
      exact ⟨⟨h.1.1, batchRowsOk_of_withCap h.1.2⟩, h.2⟩

/-! ## The expected messages

The messages of an Aiur batch are the `MEMSEG` closure pairs `(-1, [16, w, a])`,
`(+1, [16, w, b])` of the memory segments the execution used. Their boundaries depend on the
execution, not on the public claim, so no caller can compute them: the caller learns them from
the proof (`Wire.pinnedBatchMessagesOf`), the message policy (`messagesOk`) decides which are
admissible, and acceptance is a statement about exactly those messages. The pinned byte-level
verifier compares them with the messages of the batch and balances the batch against them. -/

/-- The messages a pinned batch proof carries, encoded as the expected messages of the byte-level
verifier; empty bytes, from which no messages decode, if the proof does not decode. -/
def proofMessagesBytes (proofBytes : ByteArray) : ByteArray :=
  match Wire.pinnedBatchMessagesOf proofBytes with
  | some msgs => Wire.encodeMessages msgs
  | none => ByteArray.empty

/-! ## The verifier -/

/-- **The pinned batch verifier for a statement**: accept `proofBytes` as a proof of the claims
`claimsBytes` and the batch messages `messagesBytes` for the key `vkBytes`. The key decodes,
carries the pinning flag and passes Ix's key checks, the expected messages pass the message
policy and the batch Ix's batch checks, and CertiFRI's pinned byte-level verifier accepts under
the key's Aiur profile, which requires the batch to carry exactly the expected claims and
messages (as `multi_stark::System::verify_batch_statement`). -/
def verifyBatchBytesPinnedWith (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) :
    Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    keyOk key && batchPolicyOk key messagesBytes proofBytes
      && (aiurProfile key).verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes

/-- **The pinned batch verifier**: `verifyBatchBytesPinnedWith` at the messages the proof
carries (`proofMessagesBytes`), which the message policy admits or rejects. -/
def verifyBatchBytesPinned (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedWith vkBytes claimsBytes (proofMessagesBytes proofBytes) proofBytes

/-- Maximum admitted serialized proof byte length (`256 MiB`, DoS ceiling guard `IX-22`). -/
def MAX_PROOF_BYTES : Nat := 256 * 1024 * 1024

/-- Decode-once core verifier for `verifyBatchBytesPinned`, operating directly on already-decoded
`(key, sys, expected, msgs, pb)` without re-decoding `vkBytes`, `claimsBytes`, `messagesBytes`,
or `proofBytes`. -/
def verifyBatchDecodedPinned (key : Key) (sys : System Goldilocks Digest)
    (expected : Array (Array Goldilocks)) (msgs : Array (Stark.BatchMessage Goldilocks))
    (pb : PinnedBatch) : Bool :=
  let P := aiurProfile key
  keyOk key
    && (messagesOk key pb.batch.preamble.headers.size msgs
        && batchRowsOk key pb.batch.preamble && powWitnessesOk key.params pb.batch)
    && decide (sys.fri = P.fri)
    && P.pinnedPreambleChecks sys pb.batch
    && P.verifyBatchPinned (P3.v6BatchInit key) sys pb
    && P3.carriesStatement pb.batch expected msgs
    && P.statementAdmitted sys expected msgs

/-- **Decode-once pinned batch verifier with explicit `maxProofBytes` ceiling (`IX-22`)**:
rejects proofs larger than `maxProofBytes` before decoding, decodes `vkBytes`, `claimsBytes`,
and `proofBytes` strictly once each, and avoids round-tripping `proofMessagesBytes`. -/
def verifyBatchBytesPinnedDecodeOnce (vkBytes claimsBytes proofBytes : ByteArray)
    (maxProofBytes : Nat := MAX_PROOF_BYTES) : Bool :=
  if proofBytes.size > maxProofBytes then false
  else
    match decodeKey vkBytes, Wire.decodeClaims claimsBytes, decodeBatchPinned proofBytes with
    | some key, some expected, some pb =>
      match key.toPinnedSystem with
      | some sys => verifyBatchDecodedPinned key sys expected pb.batch.preamble.messages pb
      | none => false
    | _, _, _ => false

/-- Any proof exceeding `maxProofBytes` is rejected fail-closed before decoding. -/
theorem verifyBatchBytesPinnedDecodeOnce_rejects_oversize
    {vkBytes claimsBytes proofBytes : ByteArray} {maxProofBytes : Nat}
    (hgt : proofBytes.size > maxProofBytes) :
    verifyBatchBytesPinnedDecodeOnce vkBytes claimsBytes proofBytes maxProofBytes = false := by
  simp [verifyBatchBytesPinnedDecodeOnce, hgt]

/-- **Decode-once equivalence (`IX-22`)**: whenever `proofBytes.size ≤ maxProofBytes` and the
batch's messages round-trip through `encodeMessages`/`decodeMessages`, the decode-once verifier
`verifyBatchBytesPinnedDecodeOnce` agrees bit-for-bit with `verifyBatchBytesPinned`. -/
theorem verifyBatchBytesPinnedDecodeOnce_eq_verifyBatchBytesPinned
    {vkBytes claimsBytes proofBytes : ByteArray} {maxProofBytes : Nat}
    (hcap : proofBytes.size ≤ maxProofBytes)
    (hmsgRT : ∀ pb, decodeBatchPinned proofBytes = some pb →
      Wire.decodeMessages (Wire.encodeMessages pb.batch.preamble.messages) =
        some pb.batch.preamble.messages) :
    verifyBatchBytesPinnedDecodeOnce vkBytes claimsBytes proofBytes maxProofBytes =
      verifyBatchBytesPinned vkBytes claimsBytes proofBytes := by
  have hnotgt : ¬ (proofBytes.size > maxProofBytes) := Nat.not_lt.mpr hcap
  unfold verifyBatchBytesPinnedDecodeOnce verifyBatchBytesPinned verifyBatchBytesPinnedWith
    proofMessagesBytes batchPolicyOk Profile.verifyBytesPinned Wire.pinnedBatchMessagesOf
  simp only [hnotgt, ↓reduceIte]
  cases hk : decodeKey vkBytes with
  | none => rfl
  | some key =>
    cases hpb : decodeBatchPinned proofBytes with
    | none =>
      simp only [Option.map_none]
      cases Wire.decodeClaims claimsBytes <;>
        cases Wire.decodeMessages ByteArray.empty <;> simp
    | some pb =>
      have hm : Wire.decodeMessages (Wire.encodeMessages pb.batch.preamble.messages) =
          some pb.batch.preamble.messages := hmsgRT pb hpb
      have hzk : (aiurProfile key).zk = false := rfl
      have hpin : (aiurProfile key).stage1Pinning = true := rfl
      simp only [Option.map_some, hm, hzk, hpin, Bool.not_true, Bool.or_false,
        Bool.false_eq_true, ↓reduceIte]
      cases hc : Wire.decodeClaims claimsBytes with
      | none =>
        cases hsys : key.toPinnedSystem with
        | none => simp
        | some sys =>
          by_cases hfri : sys.fri = (aiurProfile key).fri <;> simp [hfri]
      | some expected =>
        cases hsys : key.toPinnedSystem with
        | none => simp [hsys]
        | some sys =>
          unfold verifyBatchDecodedPinned
          by_cases hfri : sys.fri = (aiurProfile key).fri
          · simp only [hsys, hfri, ne_eq, not_true_eq_false, ↓reduceIte, decide_true,
              Bool.and_true, Bool.and_assoc]
          · simp only [hsys, hfri, ne_eq, not_false_eq_true, ↓reduceIte, decide_false,
              Bool.and_false, Bool.false_and]

/-- **What acceptance of a statement means**: the key decodes, carries the pinning flag and
passes Ix's key checks, the expected messages and the batch pass Ix's checks, and CertiFRI's
pinned byte-level verifier accepts the claims and the messages under the key's Aiur profile. -/
theorem verifyBatchBytesPinnedWith_eq_true
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧ keyOk key = true ∧
      batchPolicyOk key messagesBytes proofBytes = true ∧
      (aiurProfile key).verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold verifyBatchBytesPinnedWith at h
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk, Bool.and_eq_true] at h
    exact ⟨key, rfl, h.1.1, h.1.2, h.2⟩

/-- **The pinned batch verifier for a statement at explicit row cap `rowCap ≤ MAX_BATCH_ROWS`**. -/
def verifyBatchBytesPinnedWithWithCap (rowCap : Nat)
    (vkBytes claimsBytes messagesBytes proofBytes : ByteArray) : Bool :=
  match decodeKey vkBytes with
  | none => false
  | some key =>
    keyOk key && batchPolicyOkWithCap rowCap key messagesBytes proofBytes
      && (aiurProfile key).verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes

/-- **The pinned batch verifier at explicit row cap `rowCap ≤ MAX_BATCH_ROWS`**. -/
def verifyBatchBytesPinnedWithCap (rowCap : Nat)
    (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  verifyBatchBytesPinnedWithWithCap rowCap vkBytes claimsBytes
    (proofMessagesBytes proofBytes) proofBytes

theorem verifyBatchBytesPinnedWithWithCap_eq_true
    {rowCap : Nat} {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWithWithCap rowCap vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧ keyOk key = true ∧
      batchPolicyOkWithCap rowCap key messagesBytes proofBytes = true ∧
      (aiurProfile key).verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes = true := by
  unfold verifyBatchBytesPinnedWithWithCap at h
  cases hk : decodeKey vkBytes with
  | none => simp [hk] at h
  | some key =>
    simp only [hk, Bool.and_eq_true] at h
    exact ⟨key, rfl, h.1.1, h.1.2, h.2⟩

theorem verifyBatchBytesPinnedWithCap_eq_true
    {rowCap : Nat} {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWithCap rowCap vkBytes claimsBytes proofBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧ keyOk key = true ∧
      batchPolicyOkWithCap rowCap key (proofMessagesBytes proofBytes) proofBytes = true ∧
      (aiurProfile key).verifyBytesPinned vkBytes claimsBytes (proofMessagesBytes proofBytes)
        proofBytes = true :=
  verifyBatchBytesPinnedWithWithCap_eq_true h

theorem verifyBatchBytesPinned_of_withCap
    {rowCap : Nat} {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWithCap rowCap vkBytes claimsBytes proofBytes = true) :
    verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true := by
  obtain ⟨key, hk, hkey, hpol, hv⟩ := verifyBatchBytesPinnedWithCap_eq_true h
  unfold verifyBatchBytesPinned verifyBatchBytesPinnedWith
  simp only [hk, hkey, batchPolicyOk_of_withCap hpol, hv, Bool.and_self]

/-- **What acceptance means**: as `verifyBatchBytesPinnedWith_eq_true`, at the messages the proof
carries. -/
theorem verifyBatchBytesPinned_eq_true {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) :
    ∃ key, decodeKey vkBytes = some key ∧ keyOk key = true ∧
      batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
      (aiurProfile key).verifyBytesPinned vkBytes claimsBytes (proofMessagesBytes proofBytes)
        proofBytes = true :=
  verifyBatchBytesPinnedWith_eq_true h

/-- **The messages of an accepted statement pass the message policy**: if the pinned verifier
accepts the messages `messagesBytes`, they decode to the messages `msgs` the batch carries, and
`msgs` passes `messagesOk` for the batch's number of shards. -/
theorem verifyBatchBytesPinnedWith_messages
    {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes = true) :
    ∃ key pb, decodeKey vkBytes = some key ∧ decodeBatchPinned proofBytes = some pb ∧
      Wire.decodeMessages messagesBytes = some pb.batch.preamble.messages ∧
      messagesOk key pb.batch.preamble.headers.size pb.batch.preamble.messages = true := by
  obtain ⟨key, hk, -, hpol, hv⟩ := verifyBatchBytesPinnedWith_eq_true h
  obtain ⟨-, -, key', sys, expected, msgs, pb, hk', -, -, -, -, hm, hb, -, -, -, hms, -⟩ :=
    Profile.verifyBytesPinned_eq_true hv
  rw [hk] at hk'
  cases hk'
  subst hms
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  exact ⟨key, pb, hk, hb, hm, hpol.1.1⟩

/-- **The statement of a batch the pinned verifier accepts**: the messages it is accepted for are
the messages the batch carries, and they pass the message policy. -/
theorem verifyBatchBytesPinned_messages {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) :
    ∃ key pb, decodeKey vkBytes = some key ∧ decodeBatchPinned proofBytes = some pb ∧
      Wire.decodeMessages (proofMessagesBytes proofBytes) = some pb.batch.preamble.messages ∧
      messagesOk key pb.batch.preamble.headers.size pb.batch.preamble.messages = true :=
  verifyBatchBytesPinnedWith_messages h

/-- The system of a key has the key's FRI parameters. -/
theorem buildSystem_fri {k : Key} {sys : System Goldilocks Digest} (h : Pinned.pinnedBuild k = some sys) :
    sys.fri = k.params.toFriParams := by
  unfold Pinned.pinnedBuild Key.buildSystem at h
  split at h
  · exact absurd h (by simp)
  · revert h
    split <;> intro h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · simp at h

/-- The profile of a key with system `sys` has the bounds `aiurBoundsOf`. -/
theorem aiurProfile_bounds {key : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild key = some sys) : (aiurProfile key).bounds = aiurBoundsOf key sys := by
  simp [aiurProfile, aiurBounds, hs]

/-- **Acceptance from its parts**: the decoded key passes Ix's key checks, the decoded batch Ix's
batch checks and the profile's pinned preamble checks (size bounds and row budgets), CertiFRI's
pinned STARK verifier accepts it from the key's initial state, and it carries the expected
claims and the expected messages. -/
theorem verifyBatchBytesPinnedWith_of {vkBytes claimsBytes messagesBytes proofBytes : ByteArray}
    {key : Key} {sys : System Goldilocks Digest} {expected : Array (Array Goldilocks)}
    {msgs : Array (Stark.BatchMessage Goldilocks)} {pb : PinnedBatch}
    (hk : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hs : key.toPinnedSystem = some sys) (hc : Wire.decodeClaims claimsBytes = some expected)
    (hm : Wire.decodeMessages messagesBytes = some msgs)
    (hb : decodeBatchPinned proofBytes = some pb)
    (hbatch : (messagesOk key pb.batch.preamble.headers.size msgs
      && batchRowsOk key pb.batch.preamble && powWitnessesOk key.params pb.batch) = true)
    (hpre : (aiurProfile key).pinnedPreambleChecks sys pb.batch = true)
    (hv : (aiurProfile key).verifyBatchPinned (P3.v6BatchInit key) sys pb = true)
    (hcl : batchClaims pb.batch = expected) (hml : pb.batch.preamble.messages = msgs)
    (hst : (aiurProfile key).statementAdmitted sys expected msgs = true) :
    verifyBatchBytesPinnedWith vkBytes claimsBytes messagesBytes proofBytes = true := by
  have hpin : key.params.stage1Pinning = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.1.1.1
  have hfri : sys.fri = (aiurProfile key).fri := by
    have hb' : Pinned.pinnedBuild key = some sys := by simpa [Key.toPinnedSystem, hpin] using hs
    exact buildSystem_fri hb'
  have hpol : batchPolicyOk key messagesBytes proofBytes = true := by
    simpa [batchPolicyOk, hm, hb] using hbatch
  have hbytes : (aiurProfile key).verifyBytesPinned vkBytes claimsBytes messagesBytes proofBytes
      = true := by
    have hzk : (aiurProfile key).zk = false := rfl
    have hp : (aiurProfile key).stage1Pinning = true := rfl
    unfold Profile.verifyBytesPinned
    simp only [hzk, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hk, hs,
      hfri, ne_eq, not_true_eq_false, hc, hm, hb, hpre, hv, carriesStatement, hcl, hml,
      decide_true, Bool.and_self, hst]
  simp [verifyBatchBytesPinnedWith, hk, hkey, hpol, hbytes]

/-- **What acceptance says about the key**: if the pinned verifier accepts any batch for a key,
the key carries the pinning flag, passes the Aiur security floor, and its pinned system has the
key's FRI parameters and, at the bounds of the key's profile, passes every check the pinned
soundness theorems take as hypotheses on the key and the bounds: `System.admissible`,
`Admissible.pinningOk` at `L = 5` and `Admissible.mainWidthOk`. -/
theorem keyOk_checks {key : Key} (h : keyOk key = true) :
    key.params.stage1Pinning = true ∧ keyFloorOk key.params = true ∧
    ∃ sys, key.toPinnedSystem = some sys ∧ Pinned.pinnedBuild key = some sys ∧
      sys.fri = key.params.toFriParams ∧ sys.admissible = true ∧
      Stark.Admissible.pinningOk Goldilocks.order 3 5 (aiurProfile key).bounds sys = true ∧
      Stark.Admissible.mainWidthOk sys = true := by
  simp only [keyOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hpin, hfloor⟩, hadm⟩, -⟩, -⟩ := h
  refine ⟨hpin, hfloor, ?_⟩
  unfold keyAdmissionOk at hadm
  cases hs : Pinned.pinnedBuild key with
  | none => simp [hs] at hadm
  | some sys =>
    simp only [hs, Bool.and_eq_true] at hadm
    obtain ⟨⟨hadm', hpinok⟩, hmw, _⟩ := hadm
    refine ⟨sys, by simp [Key.toPinnedSystem, hpin, hs], rfl, buildSystem_fri hs, hadm', ?_, hmw⟩
    rw [aiurProfile_bounds hs]
    exact hpinok

/-- Every key accepted by `keyAdmissionOk` satisfies exact `Admissible.constraintsPlainOk`. -/
theorem keyAdmissionOk_constraintsPlainOk {k : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild k = some sys) (h : keyAdmissionOk k = true) :
    Stark.Admissible.constraintsPlainOk sys = true := by
  simp only [keyAdmissionOk, hs, Bool.and_eq_true] at h
  exact h.2.2

/-- Every key accepted by `keyOk` has a pinned system satisfying exact
`Admissible.constraintsPlainOk`. -/
theorem keyOk_constraintsPlainOk {k : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild k = some sys) (h : keyOk k = true) :
    Stark.Admissible.constraintsPlainOk sys = true := by
  simp only [keyOk, Bool.and_eq_true] at h
  exact keyAdmissionOk_constraintsPlainOk hs h.1.1.2

/-- The key of an accepted batch passes the key checks. -/
theorem verifyBatchBytesPinned_keyOk {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) {key : Key}
    (hk : decodeKey vkBytes = some key) : keyOk key = true := by
  obtain ⟨key', hk', hkey, -, -⟩ := verifyBatchBytesPinned_eq_true h
  rw [hk] at hk'
  cases hk'
  exact hkey

/-- **An accepted batch is within the key's budgets**: the batch has at most `MAX_BATCH_SHARDS`
shards, every log trace height of its headers is at most the system's largest, and the trace
heights of its pairs (shard, active circuit) sum to at most `rowsBudget`, times the lookups of
the circuit to at most the key's lookup-row budget. -/
theorem verifyBatchBytesPinned_rowBudget {vkBytes claimsBytes proofBytes : ByteArray}
    (h : verifyBatchBytesPinned vkBytes claimsBytes proofBytes = true) {key : Key}
    (hk : decodeKey vkBytes = some key) :
    ∃ sys pb, key.toPinnedSystem = some sys ∧ decodeBatchPinned proofBytes = some pb ∧
      pb.batch.preamble.headers.size ≤ MAX_BATCH_SHARDS ∧
      (∀ hdr ∈ pb.batch.preamble.headers, ∀ k ∈ hdr.logDegrees, k ≤ sys.maxLogDegree) ∧
      Stark.Admissible.preambleRows (fun _ => 1) sys pb.batch.preamble ≤ rowsBudget ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pb.batch.preamble
        ≤ lookupRowsBudget sys (aiurSizeBounds key) := by
  obtain ⟨key', hk', hkey, -, hv⟩ := verifyBatchBytesPinned_eq_true h
  rw [hk] at hk'
  cases hk'
  have hpin : key.params.stage1Pinning = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.1.1.1
  obtain ⟨-, -, key', sys, expected, -, pb, hk', -, hs, -, -, -, hb, hpre, -, -⟩ :=
    Profile.verifyBytesPinned_eq_true hv
  rw [hk] at hk'
  cases hk'
  have hbs : Pinned.pinnedBuild key = some sys := by simpa [Key.toPinnedSystem, hpin] using hs
  simp only [Profile.pinnedPreambleChecks, Bool.and_eq_true] at hpre
  obtain ⟨hshards, -, -, -⟩ :=
    Stark.Admissible.batchCoveredOk_spec (Profile.preambleChecks_spec hpre.1).1
  obtain ⟨hlog, hrows, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hpre.2
  rw [aiurProfile_bounds hbs] at hshards hrows hlk
  exact ⟨sys, pb, hs, hb, hshards, hlog, hrows, hlk⟩

/-- **The in-circuit budget check agrees with the verifier's**: for an accepted key,
`circuitBudgetOk` of the two row sums of a preamble holds exactly when the sums are within the
row budgets of the key's profile, the comparisons of `Admissible.rowBudgetOk`. -/
theorem circuitBudgetOk_iff_rowBudget {key : Key} {sys : System Goldilocks Digest}
    (hs : Pinned.pinnedBuild key = some sys) (hadm : keyAdmissionOk key = true)
    (pre : Stark.BatchPreamble Goldilocks Digest) :
    circuitBudgetOk key sys (Stark.Admissible.preambleRows (fun _ => 1) sys pre)
        (Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre) = true ↔
      Stark.Admissible.preambleRows (fun _ => 1) sys pre ≤ (aiurProfile key).bounds.rows ∧
      Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre
        ≤ (aiurProfile key).bounds.lookupRows := by
  rw [aiurProfile_bounds hs]
  exact circuitBudgetOk_iff (keyAdmissionOk_fixedItems_le hs hadm)

/-- The production parameters with stage-1 pinning pass the Aiur security floor. -/
theorem keyFloorOk_v6_pinned : keyFloorOk ⟨2, 0, 0, 1, 128, 0, 20, true⟩ = true := by decide

/-- Any batch passing `batchPolicyOk` for a key with an unsegmented `<ROM:w>` circuit has
strictly `1` shard (`headers.size = 1`). -/
theorem batchPolicyOk_unsegmentedRom_one_shard {k : Key} {messagesBytes proofBytes : ByteArray}
    {pb : PinnedBatch} (h : batchPolicyOk k messagesBytes proofBytes = true)
    (hp : decodeBatchPinned proofBytes = some pb) (hu : keyHasUnsegmentedRom k = true) :
    pb.batch.preamble.headers.size = 1 := by
  unfold batchPolicyOk at h
  cases hm : Wire.decodeMessages messagesBytes with
  | none => simp [hm] at h
  | some msgs =>
    simp only [hm, hp, Bool.and_eq_true] at h
    exact messagesOk_unsegmentedRom_one_shard h.1.1 hu

/-! ## Regression Controls: Finding 11 (Unsegmented ROM) & Finding 12 (`K`-Lane Row Weights) -/

section RegressionControls

private def mkTestConst (n : Nat) : Stark.Node Goldilocks :=
  .const (Goldilocks.ofNat n)

private def mkTestMainVar (col : Nat) : Stark.Node Goldilocks :=
  .var ⟨.main, false, col⟩

private def mkTestPrepVar (col : Nat) : Stark.Node Goldilocks :=
  .var ⟨.preprocessed, false, col⟩

private def testRustUnsegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestMainVar 0,
          mkTestMainVar 1,
          mkTestMainVar 2,
          .neg 4
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }] } }

private def testWideStageUnsegRom1 : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 1
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestMainVar 0,
          .sub 0 1,
          mkTestConst ROM_CHANNEL,
          mkTestConst 1,
          mkTestPrepVar 0,
          mkTestMainVar 1
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 2, args := #[3, 4, 5, 6] }] } }

/-- Canonical scalar segmented `<ROM:1>` (`rom.rs:143-170`, exact lookups + 4 AIR zeros). -/
private def testSegRom1 : KeyCircuit :=
  { mainWidth := 4
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 3
    lookupGroupSize := 1
    lookupPrefixLen := 10
    graph :=
      { nodes := #[
          mkTestConst ROM_CHANNEL,     -- 0: ROM
          mkTestConst 1,               -- 1: 1 / w=1
          mkTestConst MEMSEG_CHANNEL,  -- 2: MEMSEG
          mkTestMainVar 0,             -- 3: count
          mkTestMainVar 1,             -- 4: active
          mkTestMainVar 2,             -- 5: addr
          mkTestMainVar 3,             -- 6: payload_0
          .neg 3,                      -- 7: -count
          .neg 4,                      -- 8: -active
          .add 5 1,                    -- 9: addr + 1
          .var ⟨.main, true, 1⟩,       -- 10: active'
          .var ⟨.main, true, 2⟩,       -- 11: addr'
          .isTransition,               -- 12: IsTransition
          .sub 4 1,                    -- 13: active - 1
          .mul 4 13,                   -- 14: active*(active-1)
          .sub 1 4,                    -- 15: 1 - active
          .mul 3 15,                   -- 16: count*(1-active)
          .mul 12 10,                  -- 17: IsTransition*active'
          .mul 17 13,                  -- 18: IsTransition*active'*(active-1)
          .sub 11 5,                   -- 19: addr' - addr
          .sub 19 1,                   -- 20: addr' - addr - 1
          .mul 17 20                   -- 21: IsTransition*active'*(addr'-addr-1)
        ]
        zeros := #[14, 16, 18, 21]
        lookups := #[
          { multiplicity := 7, args := #[0, 1, 5, 6] },
          { multiplicity := 4, args := #[2, 1, 5] },
          { multiplicity := 8, args := #[2, 1, 9] }
        ] } }

private def testCallPullCircuit (k : Nat) (prepHeight : Nat := 0) : KeyCircuit :=
  let nodes : Array (Stark.Node Goldilocks) :=
    if prepHeight == 0 then #[
      mkTestConst CALL_CHANNEL,
      mkTestMainVar 0,
      .neg 1
    ] else #[
      mkTestConst CALL_CHANNEL,
      mkTestPrepVar 0,
      mkTestMainVar 0,
      .neg 2
    ]
  let lookups : Array Stark.Lookup :=
    if prepHeight == 0 then
      Array.replicate k { multiplicity := 2, args := #[0, 1] }
    else
      Array.replicate k { multiplicity := 3, args := #[0, 1] }
  { mainWidth := max 1 k
    preprocessedWidth := if prepHeight == 0 then 0 else 1
    preprocessedHeight := prepHeight
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph := { nodes, zeros := #[], lookups } }

private def testVecRomCircuit (w k : Nat) (segmented : Bool) : KeyCircuit :=
  let stride := w + 2
  let mainW := 1 + k * stride
  if !segmented then
    let nodes : Array (Stark.Node Goldilocks) := #[
      mkTestConst ROM_CHANNEL,
      mkTestConst w,
      mkTestMainVar 0,
      .neg 2
    ]
    let romArgs := #[0, 1, 2] ++ Array.replicate w 2
    let lookups : Array Stark.Lookup := Array.replicate k { multiplicity := 3, args := romArgs }
    { mainWidth := mainW, preprocessedWidth := 0, preprocessedHeight := 0,
      maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 0,
      graph := { nodes, zeros := #[], lookups } }
  else Id.run do
    let mut nodes : Array (Stark.Node Goldilocks) := #[
      mkTestConst ROM_CHANNEL,     -- 0: ROM
      mkTestConst w,               -- 1: w
      mkTestConst MEMSEG_CHANNEL,  -- 2: MEMSEG
      mkTestConst 1,               -- 3: 1
      mkTestConst k,               -- 4: K
      mkTestMainVar 0,             -- 5: base_addr
      .var ⟨.main, true, 0⟩,       -- 6: base_addr'
      .isTransition                -- 7: IsTransition
    ]
    let mut lookups : Array Stark.Lookup := #[]
    let mut zeros : Array Nat := #[]
    let mut activeIds : Array Nat := #[]
    let mut endAddrId : Nat := 5
    for l in [0:k] do
      let cCol := 1 + l * stride
      let aCol := cCol + 1
      let cId := nodes.size; nodes := nodes.push (mkTestMainVar cCol)
      let aId := nodes.size; nodes := nodes.push (mkTestMainVar aCol)
      activeIds := activeIds.push aId
      let ncId := nodes.size; nodes := nodes.push (.neg cId)
      let laneAddrId ←
        if l == 0 then pure 5
        else
          let lConst := nodes.size; nodes := nodes.push (mkTestConst l)
          let la := nodes.size; nodes := nodes.push (.add 5 lConst)
          pure la
      let mut rArgs : Array Nat := #[0, 1, laneAddrId]
      for j in [0:w] do
        let pId := nodes.size; nodes := nodes.push (mkTestMainVar (aCol + 1 + j))
        rArgs := rArgs.push pId
      lookups := lookups.push { multiplicity := ncId, args := rArgs }
      let nextEnd := nodes.size; nodes := nodes.push (.add endAddrId aId)
      endAddrId := nextEnd
      let aSub1 := nodes.size; nodes := nodes.push (.sub aId 3)
      let zBool := nodes.size; nodes := nodes.push (.mul aId aSub1)
      let oneSubA := nodes.size; nodes := nodes.push (.sub 3 aId)
      let zCnt := nodes.size; nodes := nodes.push (.mul cId oneSubA)
      zeros := zeros.push zBool |>.push zCnt
    let a0 := activeIds[0]!
    let na0 := nodes.size; nodes := nodes.push (.neg a0)
    lookups := lookups.push { multiplicity := a0, args := #[2, 1, 5] }
    lookups := lookups.push { multiplicity := na0, args := #[2, 1, endAddrId] }
    for l in [0:(k - 1)] do
      let oneSubCur := nodes.size; nodes := nodes.push (.sub 3 activeIds[l]!)
      let zPref := nodes.size; nodes := nodes.push (.mul activeIds[l + 1]! oneSubCur)
      zeros := zeros.push zPref
    let a0Next := nodes.size; nodes := nodes.push (.var ⟨.main, true, 2⟩)
    let trA0Next := nodes.size; nodes := nodes.push (.mul 7 a0Next)
    let lastSub1 := nodes.size; nodes := nodes.push (.sub activeIds[k - 1]! 3)
    let zCont := nodes.size; nodes := nodes.push (.mul trA0Next lastSub1)
    let baseDiff := nodes.size; nodes := nodes.push (.sub 6 5)
    let baseStep := nodes.size; nodes := nodes.push (.sub baseDiff 4)
    let zStep := nodes.size; nodes := nodes.push (.mul trA0Next baseStep)
    zeros := zeros.push zCont |>.push zStep
    return {
      mainWidth := mainW
      preprocessedWidth := 0
      preprocessedHeight := 0
      maxConstraintDegree := 2
      lookupGroupSize := 1
      lookupPrefixLen := 0
      graph := { nodes, zeros, lookups }
    }

private def mkTestKey (c : KeyCircuit) : Key :=
  { vkDigest := default
    params := ⟨2, 0, 0, 1, 128, 0, 20, true⟩
    circuits := #[c]
    preprocessedCommit := none
    preprocessedIndices := #[none] }

-- Finding 11 & Alpha-8: unsegmented ROM multi-shard rejection
#guard keyCircuitHasUnsegmentedRomPull testRustUnsegRom1 == true
#guard keyCircuitHasUnsegmentedRomPull testWideStageUnsegRom1 == true
#guard keyCircuitHasUnsegmentedRomPull testSegRom1 == false

#guard messagesOk (mkTestKey testRustUnsegRom1) 2 #[] == false
#guard messagesOk (mkTestKey testRustUnsegRom1) 1 #[] == true

#guard messagesOk (mkTestKey testWideStageUnsegRom1) 2 #[] == false
#guard messagesOk (mkTestKey testWideStageUnsegRom1) 1 #[] == true

#guard messagesOk (mkTestKey testSegRom1) 2 #[] == true

-- Finding 12: K-lane CALL-pull & segmented/unsegmented vectorized ROM row weights
#guard keyCircuitRowWeight (testCallPullCircuit 0) == 1
#guard keyCircuitRowWeight (testCallPullCircuit 1) == 1
#guard keyCircuitRowWeight (testCallPullCircuit 4) == 4
#guard keyCircuitRowWeight (testCallPullCircuit 8 65536) == 8
#guard keyCircuitRowWeight (testVecRomCircuit 4 8 true) == 8
#guard keyCircuitRowWeight (testVecRomCircuit 8 4 false) == 4

-- Finding 17B: `Periodic.Compact`-style (`preprocessedHeight > 0`, `args = [Var Prep 2, Var Prep 3, Var Main 1]`)
-- is flagged & rejected at 2 shards / accepted at 1 shard; read-only fixed table is NOT flagged.
private def testPeriodicCompactCircuit : KeyCircuit :=
  { mainWidth := 2
    preprocessedWidth := 4
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 0,
          mkTestPrepVar 0, -- selL
          mkTestPrepVar 2, -- bus_code
          mkTestPrepVar 3, -- addr
          mkTestMainVar 0, -- count
          mkTestMainVar 1, -- val_0
          .mul 1 4,        -- selL * count
          .sub 0 6         -- 0 - selL * count
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }] } }

private def testReadOnlyFixedTableCircuit : KeyCircuit :=
  { mainWidth := 1
    preprocessedWidth := 2
    preprocessedHeight := 16
    maxConstraintDegree := 2
    lookupGroupSize := 1
    lookupPrefixLen := 0
    graph :=
      { nodes := #[
          mkTestConst 3,   -- fixed-table channel tag
          mkTestPrepVar 0, -- fixed col 0
          mkTestPrepVar 1, -- fixed col 1
          mkTestMainVar 0, -- multiplicity count
          .neg 3           -- -count
        ]
        zeros := #[]
        lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }] } }

#guard keyCircuitHasUnsegmentedRomPull testPeriodicCompactCircuit == true
#guard messagesOk (mkTestKey testPeriodicCompactCircuit) 2 #[] == false
#guard messagesOk (mkTestKey testPeriodicCompactCircuit) 1 #[] == true

#guard keyCircuitHasUnsegmentedRomPull testReadOnlyFixedTableCircuit == false
#guard messagesOk (mkTestKey testReadOnlyFixedTableCircuit) 2 #[] == true

-- Wave 17 Finding 30: exact `Admissible.constraintsPlainOk` on `Pinned.keyAdmissionOk` and `Pinned.keyOk`
-- (rejecting BOTH `Public(6)` in `zeros` AND unused `Public(0)`/`Stage2(0)` placed before a plain zero root).
private def testF30PublicInZerosCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[mkTestMainVar 0, .pub 6, .sub 0 1]
        zeros := #[2]
        lookups := #[] } }

private def testF30UnusedPublicBeforeZeroCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[.pub 0, mkTestMainVar 0]
        zeros := #[1]
        lookups := #[] } }

private def testF30UnusedStage2BeforeZeroCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 0,
    graph :=
      { nodes := #[.var ⟨.stage2, false, 0⟩, mkTestMainVar 0]
        zeros := #[1]
        lookups := #[] } }

private def testF30PlainZeroTrailingPublicCircuit : KeyCircuit :=
  { mainWidth := 1, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 1, lookupGroupSize := 1, lookupPrefixLen := 1,
    graph :=
      { nodes := #[mkTestMainVar 0, .pub 0]
        zeros := #[0]
        lookups := #[] } }

#guard keyAdmissionOk (mkTestKey testF30PublicInZerosCircuit) == false
#guard keyOk (mkTestKey testF30PublicInZerosCircuit) == false
#guard keyAdmissionOk (mkTestKey testF30UnusedPublicBeforeZeroCircuit) == false
#guard keyOk (mkTestKey testF30UnusedPublicBeforeZeroCircuit) == false
#guard keyAdmissionOk (mkTestKey testF30UnusedStage2BeforeZeroCircuit) == false
#guard keyOk (mkTestKey testF30UnusedStage2BeforeZeroCircuit) == false
#guard keyAdmissionOk (mkTestKey testF30PlainZeroTrailingPublicCircuit) == true
#guard keyOk (mkTestKey testF30PlainZeroTrailingPublicCircuit) == true

end RegressionControls

end Ix.Cert.MultiStark.Pinned
