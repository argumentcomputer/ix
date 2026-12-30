import Aiur.Generic.ObserveG
import Aiur.Generic.Refinement.ObsG
import Aiur.Library.U32.Goldilocks
import Cryptix.CertiFRI.P3.Digest
import Cryptix.CertiFRI.P3.Blake2b
import Cryptix.CertiFRI.P3.Goldilocks
import Cryptix.CertiFRI.P3.GoldilocksExt5
import Cryptix.CertiFRI.P3.V7Transcript
import CryptixProofs.CertiFRI.P3.V7TranscriptSound
import Ix.Cert.V7.Params
import Ix.Cert.V7.Envelope

/-! # Oracle-Parameterized Pure Mirror of the Protocol `v7` / `v7-zk` Verifier

Instantiates `Aiur.Generic.SourceSemantics.ObsFnG` for Protocol `v7-128` (`F9 00`) and
`v7-128-zk` (`F9 02`) over RFC 7693 `BLAKE2b-512` (`Cryptix.CertiFRI.P3.Digest64`, 15
`Cryptix.CertiFRI.P3.V7.Blake2bDomain` personal tags) and `GoldilocksExt5` (`Fp[X] / (X^5 - 3)`):

1. **Keyed oracle & domain separation:**
   - `V7KeyedInput := Blake2bDomain × ByteArray`, `Digest64 := Cryptix.CertiFRI.P3.Digest64`,
     `V7ByteOracleFn := V7KeyedInput → Digest64`, `V7Entry := V7KeyedInput × Digest64`.
   - `blake2b512KeyedDigest : V7ByteOracleFn := fun k => k.1.hashBytes k.2`.
   - Disjointness & injectivity of all 15 `Blake2bDomain` tags via
     `Cryptix.CertiFRI.P3.V7.blake2bDomain_initState_injective`,
     `blake2bDomain_personalBytes_injective`, and `v7_absorb_squeeze_domains_disjoint`.
2. **Pure oracle-parametric transcript, Merkle, FRI, shard, batch, and root verifier mirror:**
   - `V7ChallengerG` mirroring `Cryptix.CertiFRI.P3.V7.V7Challenger` with exact single-block
     (`80 ≤ 128`) counter-mode squeeze and canonical `GoldilocksExt5` sampling.
   - `v7MerkleLeafG` (supporting optional `64 B` `F9 02` ZK salt for `v7ZkMerkleLeaf`) and
     `v7MerkleCompressG` (128-byte single-block 2-to-1 compression).
   - `v7MmcsVerifyPathG`, `v7VerifyFriMultiG`, `v7VerifyShardG`, `v7VerifyBatchG`,
     `v7VerifyRootG`, together with `*WithLog` query-logging twins, `*_blake2b512`
     specializations, `*_congr` domain-agreement lemmas, and `*_tracksV7` proofs.
   - Shard caps and CDHZ25 query floors are polymorphic over caller-supplied predicates
     (`floorOk : V7Params → Bool`, `shardCapOk : ExtDegree → Nat → Bool`), defaulting to
     `Ix.Cert.V7.meetsCdhz25Floor` and `Ix.Cert.V7.validBatchShards`.
3. **`ObserveG.ObsFnG` instantiation:**
   - `v7IsOracle` selects the three Protocol `v7` keyed `BLAKE2b-512` entry points:
     `TranscriptV7::ch_sample8`, `PcsV7::leaf_hash_at`, and `MmcsV7::mmcs_compress`.
   - `V7OracleRel (G : V7ByteOracleFn) : OracleSpec F V7Entry` and
     `ObsFnV7 (world : World F) (G : V7ByteOracleFn) := ObsFnG world v7IsOracle (V7OracleRel G)`.
   - Structural lemmas (`v7OracleRel_isOracle`, `v7OracleRel_heap_extends`,
     `v7OracleRel_traceConsistent`, `v7OracleRel_allV7Batch`, `obsFnG_v7_heap_extends`,
     `obsFnG_v7_traceConsistent`, `obsFnG_v7_allV7Batch`, `obsFnG_v7_log_length_le`,
     `obsFnG_v7_toObsFn_of_no_oracle`), primitive refinements, concrete specialization at
     `G = blake2b512KeyedDigest`, and unconditional non-vacuity witness for every `G`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`/`unsafe`; standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace Oracle.V7.CompressWrapPureV7G

open Aiur (SourceValue Heap loadValue Value)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5)
open Cryptix.CertiFRI.P3.Blake2b
open Cryptix.CertiFRI.P3.V7
open Ix.Cert.V7 (ExtDegree V7Params V7Header zkLeafSaltBytes meetsCdhz25Floor validBatchShards)

/-- Goldilocks base field `F`, definitionally equal to `MultiStark.F`. -/
abbrev F : Type := Aiur.Library.U32.Goldilocks.F

/-! ## Section 1: Oracle Type, 15-Domain Separation, and Trace Combinators -/

/-- RFC 7693 `BLAKE2b-512` 64-byte digest type. -/
abbrev V7Digest64 : Type := Digest64

/-- Keyed input pairing one of the 15 `Blake2bDomain` personalization roles with a message. -/
abbrev V7KeyedInput : Type := Blake2bDomain × ByteArray

/-- A byte-level Protocol `v7` oracle mapping `(domain, message)` to a 64-byte digest. -/
abbrev V7ByteOracleFn : Type := V7KeyedInput → Digest64

/-- One logged oracle query-response pair. -/
abbrev V7Entry : Type := V7KeyedInput × Digest64

/-- A trace of oracle query-response pairs. -/
abbrev V7OracleTrace : Type := List V7Entry

/-- Concrete RFC 7693 personalized `BLAKE2b-512` oracle. -/
def blake2b512KeyedDigest : V7ByteOracleFn :=
  fun k => k.1.hashBytes k.2

/-- All 15 `Blake2bDomain` tags fit within the 16-byte RFC 7693 `personal` field. -/
theorem v7_personal_size_le_16 (d : Blake2bDomain) : d.personalBytes.size ≤ 16 :=
  blake2bDomain_personalBytes_size_le_16 d

/-- Pairwise distinctness of initial chaining states across all 15 `Blake2bDomain` tags. -/
theorem v7_domain_initState_injective : Function.Injective Blake2bDomain.initState :=
  blake2bDomain_initState_injective

/-- Pairwise distinctness of personal tags across all 15 `Blake2bDomain` tags. -/
theorem v7_domain_personalBytes_injective : Function.Injective Blake2bDomain.personalBytes :=
  blake2bDomain_personalBytes_injective

/-- Absorb, squeeze, Merkle, VK, transparent/ZK, and single/batch domains are pairwise disjoint. -/
theorem v7_domains_disjoint :
    (∀ d1 d2 : Blake2bDomain, d1.isAbsorb = true →
      (d2.isSqueeze = true ∨ d2.isMerkle = true ∨ d2.isVerifyingKey = true) →
      d1.initState ≠ d2.initState) ∧
    (∀ d1 d2 : Blake2bDomain, d1.isV7 = true → d2.isV7Zk = true →
      d1.initState ≠ d2.initState) ∧
    (∀ d1 d2 : Blake2bDomain, d1.isSingle = true → d2.isBatch = true →
      d1.initState ≠ d2.initState) :=
  v7_absorb_squeeze_domains_disjoint

/-- Merkle leaf domain for transparent (`v7`) vs ZK (`v7-zk`) proofs. -/
def v7LeafDomain (zk : Bool) : Blake2bDomain :=
  if zk then .v7ZkMerkleLeaf else .v7MerkleLeaf

/-- Merkle 2-to-1 compression domain for transparent (`v7`) vs ZK (`v7-zk`) proofs. -/
def v7NodeDomain (zk : Bool) : Blake2bDomain :=
  if zk then .v7ZkMerkleCompress else .v7MerkleCompress

/-- Batch transcript absorb domain for transparent (`v7`) vs ZK (`v7-zk`) proofs. -/
def v7AbsorbBatchDomain (zk : Bool) : Blake2bDomain :=
  if zk then .v7ZkTranscriptAbsorbBatch else .v7TranscriptAbsorbBatch

/-- Batch transcript squeeze domain for transparent (`v7`) vs ZK (`v7-zk`) proofs. -/
def v7SqueezeBatchDomain (zk : Bool) : Blake2bDomain :=
  if zk then .v7ZkTranscriptSqueezeBatch else .v7TranscriptSqueezeBatch

/-- Verifying-key digest domain for transparent (`v7`) vs ZK (`v7-zk`) proofs. -/
def v7VkDomain (zk : Bool) : Blake2bDomain :=
  if zk then .v7ZkVerifyingKey else .v7VerifyingKey

/-- Predicate identifying the 4 batch-verifier keyed domains for a given `zk` mode. -/
def IsV7BatchDomain (zk : Bool) (d : Blake2bDomain) : Prop :=
  d = v7AbsorbBatchDomain zk ∨
  d = v7SqueezeBatchDomain zk ∨
  d = v7LeafDomain zk ∨
  d = v7NodeDomain zk

/-- Predicate identifying keyed inputs in the 4 batch-verifier domains for mode `zk`. -/
def IsV7BatchQueryFor (zk : Bool) (k : V7KeyedInput) : Prop :=
  IsV7BatchDomain zk k.1

/-- Predicate identifying keyed inputs in any of the 8 `v7` / `v7-zk` batch-verifier domains. -/
def IsV7BatchQuery (k : V7KeyedInput) : Prop :=
  IsV7BatchQueryFor false k ∨ IsV7BatchQueryFor true k

/-- Transparent `v7` and ZK `v7-zk` batch domains have completely disjoint chaining states. -/
theorem v7_transparent_zk_batch_disjoint {d1 d2 : Blake2bDomain}
    (h1 : IsV7BatchDomain false d1) (h2 : IsV7BatchDomain true d2) :
    d1.initState ≠ d2.initState := by
  apply v7_domains_disjoint.2.1
  · rcases h1 with rfl | rfl | rfl | rfl <;> rfl
  · rcases h2 with rfl | rfl | rfl | rfl <;> rfl

/-- Batch-verifier domains are disjoint from `.plain`, verifying-key, and single-proof domains. -/
theorem v7_batch_domain_not_vk_or_single {zk : Bool} {d : Blake2bDomain}
    (h : IsV7BatchDomain zk d) :
    d ≠ .plain ∧ d.isVerifyingKey = false ∧ d.isSingle = false := by
  cases zk <;> rcases h with rfl | rfl | rfl | rfl <;> exact ⟨by decide, rfl, rfl⟩

/-- Two `V7ByteOracleFn` oracles agree on every `v7` and `v7-zk` batch-verifier keyed input. -/
def AgreeOnV7Batch (G₁ G₂ : V7ByteOracleFn) : Prop :=
  ∀ k, IsV7BatchQuery k → G₁ k = G₂ k

/-- Every entry of `tr` belongs to one of the 8 `v7` / `v7-zk` batch-verifier domains. -/
def AllV7BatchQueries (tr : V7OracleTrace) : Prop :=
  ∀ e ∈ tr, IsV7BatchQuery e.1

/-- Every entry of `tr` agrees with oracle `G`. -/
def TraceConsistent (G : V7ByteOracleFn) (tr : V7OracleTrace) : Prop :=
  ∀ e ∈ tr, G e.1 = e.2

/-- A trace assigns at most one digest to each keyed input. -/
def TraceFunctional (tr : V7OracleTrace) : Prop :=
  ∀ e₁ ∈ tr, ∀ e₂ ∈ tr, e₁.1 = e₂.1 → e₁.2 = e₂.2

theorem traceConsistent_nil (G : V7ByteOracleFn) : TraceConsistent G [] :=
  fun _ h => by cases h

theorem traceConsistent_singleton (G : V7ByteOracleFn) (k : V7KeyedInput) :
    TraceConsistent G [(k, G k)] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  rfl

theorem traceConsistent_cons_iff {G : V7ByteOracleFn} {e : V7Entry} {tr : V7OracleTrace} :
    TraceConsistent G (e :: tr) ↔ G e.1 = e.2 ∧ TraceConsistent G tr := by
  constructor
  · intro h
    exact ⟨h e List.mem_cons_self, fun e' he' => h e' (List.mem_cons_of_mem e he')⟩
  · rintro ⟨he, htr⟩ e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact he
    · exact htr e' hmem

theorem traceConsistent_append_iff {G : V7ByteOracleFn} {tr₁ tr₂ : V7OracleTrace} :
    TraceConsistent G (tr₁ ++ tr₂) ↔ TraceConsistent G tr₁ ∧ TraceConsistent G tr₂ := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h

theorem traceConsistent_of_sublist {G : V7ByteOracleFn} {tr₁ tr₂ : V7OracleTrace}
    (hsub : tr₁.Sublist tr₂) (h : TraceConsistent G tr₂) : TraceConsistent G tr₁ :=
  fun e he => h e (hsub.subset he)

theorem traceConsistent_of_infix {G : V7ByteOracleFn} {tr₁ tr₂ : V7OracleTrace}
    (hinf : tr₁ <:+: tr₂) (h : TraceConsistent G tr₂) : TraceConsistent G tr₁ :=
  traceConsistent_of_sublist hinf.sublist h

theorem traceFunctional_of_consistent {G : V7ByteOracleFn} {tr : V7OracleTrace}
    (h : TraceConsistent G tr) : TraceFunctional tr := by
  intro e₁ h₁ e₂ h₂ hk
  have a := h e₁ h₁
  have b := h e₂ h₂
  rw [← a, hk, b]

theorem allV7BatchQueries_nil : AllV7BatchQueries [] :=
  fun _ h => by cases h

theorem allV7BatchQueries_singleton {k : V7KeyedInput} {d : Digest64} (hk : IsV7BatchQuery k) :
    AllV7BatchQueries [(k, d)] := by
  intro e he
  rw [List.mem_singleton] at he
  subst he
  exact hk

theorem allV7BatchQueries_append_iff {tr₁ tr₂ : V7OracleTrace} :
    AllV7BatchQueries (tr₁ ++ tr₂) ↔ AllV7BatchQueries tr₁ ∧ AllV7BatchQueries tr₂ := by
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩
  · rintro ⟨h₁, h₂⟩ e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h

theorem allV7BatchQueries_of_sublist {tr₁ tr₂ : V7OracleTrace}
    (hsub : tr₁.Sublist tr₂) (h : AllV7BatchQueries tr₂) : AllV7BatchQueries tr₁ :=
  fun e he => h e (hsub.subset he)

theorem allV7BatchQueries_of_infix {tr₁ tr₂ : V7OracleTrace}
    (hinf : tr₁ <:+: tr₂) (h : AllV7BatchQueries tr₂) : AllV7BatchQueries tr₁ :=
  allV7BatchQueries_of_sublist hinf.sublist h

/-- Pure value paired with its emitted oracle query trace. -/
def logPure {α : Type} (x : α) : α × V7OracleTrace := (x, [])

/-- Sequential composition of logging computations. -/
def logBind {α β : Type} (m : α × V7OracleTrace) (f : α → β × V7OracleTrace) :
    β × V7OracleTrace :=
  let r := f m.1
  (r.1, m.2 ++ r.2)

/-- Functorial map preserving the emitted oracle query trace. -/
def logMap {α β : Type} (f : α → β) (m : α × V7OracleTrace) : β × V7OracleTrace :=
  (f m.1, m.2)

/-- `logRes` computes `pureRes` with a `G`-consistent trace. -/
def TracksQueries {α : Type} (G : V7ByteOracleFn) (logRes : α × V7OracleTrace)
    (pureRes : α) : Prop :=
  logRes.1 = pureRes ∧ TraceConsistent G logRes.2

/-- `logRes` computes `pureRes` with a `G`-consistent trace inside the 8 `v7`/`v7-zk` batch domains. -/
def TracksV7Queries {α : Type} (G : V7ByteOracleFn) (logRes : α × V7OracleTrace)
    (pureRes : α) : Prop :=
  TracksQueries G logRes pureRes ∧ AllV7BatchQueries logRes.2

theorem TracksV7Queries.consistent {α : Type} {G : V7ByteOracleFn}
    {logRes : α × V7OracleTrace} {pureRes : α}
    (h : TracksV7Queries G logRes pureRes) : TraceConsistent G logRes.2 := h.1.2

theorem TracksV7Queries.allBatch {α : Type} {G : V7ByteOracleFn}
    {logRes : α × V7OracleTrace} {pureRes : α}
    (h : TracksV7Queries G logRes pureRes) : AllV7BatchQueries logRes.2 := h.2

theorem TracksV7Queries.val_eq {α : Type} {G : V7ByteOracleFn}
    {logRes : α × V7OracleTrace} {pureRes : α}
    (h : TracksV7Queries G logRes pureRes) : logRes.1 = pureRes := h.1.1

theorem tracksV7_pure {α : Type} (G : V7ByteOracleFn) (x : α) :
    TracksV7Queries G (logPure x) x :=
  ⟨⟨rfl, traceConsistent_nil G⟩, allV7BatchQueries_nil⟩

theorem tracksV7_bind {α β : Type} {G : V7ByteOracleFn}
    {m : α × V7OracleTrace} {a : α} {f : α → β × V7OracleTrace} {g : α → β}
    (hm : TracksV7Queries G m a)
    (hf : ∀ x, TracksV7Queries G (f x) (g x)) :
    TracksV7Queries G (logBind m f) (g a) := by
  have h1 := hm.val_eq
  have h2 := hf m.1
  refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hm.consistent, h2.consistent⟩⟩,
    allV7BatchQueries_append_iff.mpr ⟨hm.allBatch, h2.allBatch⟩⟩
  dsimp [logBind]
  rw [h2.val_eq, h1]

theorem tracksV7_map {α β : Type} {G : V7ByteOracleFn}
    {m : α × V7OracleTrace} {a : α} (f : α → β)
    (hm : TracksV7Queries G m a) :
    TracksV7Queries G (logMap f m) (f a) :=
  ⟨⟨congrArg f hm.val_eq, hm.consistent⟩, hm.allBatch⟩

theorem tracksV7_congr {α : Type} {G : V7ByteOracleFn}
    {m : α × V7OracleTrace} {a b : α}
    (hm : TracksV7Queries G m a) (hab : a = b) :
    TracksV7Queries G m b :=
  hab ▸ hm

/-- Single oracle query with logging. -/
def v7QueryWithLog (G : V7ByteOracleFn) (k : V7KeyedInput) : Digest64 × V7OracleTrace :=
  let d := G k
  (d, [(k, d)])

theorem v7QueryWithLog_tracksV7 (G : V7ByteOracleFn) {k : V7KeyedInput}
    (hk : IsV7BatchQuery k) :
    TracksV7Queries G (v7QueryWithLog G k) (G k) :=
  ⟨⟨rfl, traceConsistent_singleton G k⟩, allV7BatchQueries_singleton hk⟩

/-! ## Section 2: Oracle-Parametric `V7ChallengerG` Mirroring `Cryptix.CertiFRI.P3.V7.V7Challenger` -/

/-- Exact single-block squeeze length theorem inherited from `V7TranscriptSound`. -/
theorem v7_squeeze_msg_bounds (r : UInt64) (st : Digest64) (ctr : UInt64) :
    (squeezeMsg r st ctr).size = 80 ∧ (squeezeMsg r st ctr).size ≤ 128 :=
  ⟨squeezeMsg_size r st ctr, squeezeMsg_size_le_128 r st ctr⟩

/-- Every squeeze hash executes a single RFC 7693 `BLAKE2b-512` compression call. -/
theorem v7_squeeze_msg_single_compress (d : Blake2bDomain) (r : UInt64) (st : Digest64)
    (ctr : UInt64) :
    d.hashBytes (squeezeMsg r st ctr) =
      compress d.initState (bytesBlock (squeezeMsg r st ctr) 0) 80 0 true :=
  v7_squeeze_single_compress d r st ctr

/-- Initialize a `V7Challenger` via oracle `G`. -/
def v7InitG (G : V7ByteOracleFn) (seed : ByteArray)
    (absorbDomain squeezeDomain : Blake2bDomain) : V7Challenger :=
  let st0 := G (absorbDomain, absorbMsg 0 V7Challenger.zeroDigest seed)
  { absorbDomain := absorbDomain
    squeezeDomain := squeezeDomain
    state := st0
    round := 0
    pending := ByteArray.empty
    squeezeCtr := 0
    outWords := #[]
    outPos := 8 }

/-- Logging twin of `v7InitG`. -/
def v7InitGWithLog (G : V7ByteOracleFn) (seed : ByteArray)
    (absorbDomain squeezeDomain : Blake2bDomain) : V7Challenger × V7OracleTrace :=
  logMap (fun st0 =>
    { absorbDomain := absorbDomain
      squeezeDomain := squeezeDomain
      state := st0
      round := 0
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 })
    (v7QueryWithLog G (absorbDomain, absorbMsg 0 V7Challenger.zeroDigest seed))

theorem v7InitG_blake2b512 (seed : ByteArray) (absDom sqzDom : Blake2bDomain) :
    v7InitG blake2b512KeyedDigest seed absDom sqzDom = V7Challenger.init seed absDom sqzDom := rfl

theorem v7InitG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (seed : ByteArray) {absDom : Blake2bDomain} (sqzDom : Blake2bDomain)
    (habs : IsV7BatchDomain false absDom ∨ IsV7BatchDomain true absDom) :
    v7InitG G₁ seed absDom sqzDom = v7InitG G₂ seed absDom sqzDom := by
  unfold v7InitG
  have hq : IsV7BatchQuery (absDom, absorbMsg 0 V7Challenger.zeroDigest seed) := habs
  simp only [hG _ hq]

theorem v7InitGWithLog_tracksV7 (G : V7ByteOracleFn) (seed : ByteArray)
    {absDom : Blake2bDomain} (sqzDom : Blake2bDomain)
    (habs : IsV7BatchDomain false absDom ∨ IsV7BatchDomain true absDom) :
    TracksV7Queries G (v7InitGWithLog G seed absDom sqzDom)
      (v7InitG G seed absDom sqzDom) :=
  tracksV7_map _ (v7QueryWithLog_tracksV7 G habs)

/-- Flush pending observed bytes into the chained state via oracle `G`. -/
def v7FlushIfPendingG (G : V7ByteOracleFn) (c : V7Challenger) : V7Challenger :=
  if c.pending.size == 0 then c
  else
    let nextRound := c.round + 1
    let nextState := G (c.absorbDomain, absorbMsg nextRound c.state c.pending)
    { c with
      state := nextState
      round := nextRound
      pending := ByteArray.empty
      squeezeCtr := 0
      outWords := #[]
      outPos := 8 }

/-- Logging twin of `v7FlushIfPendingG`. -/
def v7FlushIfPendingGWithLog (G : V7ByteOracleFn) (c : V7Challenger) :
    V7Challenger × V7OracleTrace :=
  if c.pending.size == 0 then logPure c
  else
    let nextRound := c.round + 1
    logMap (fun nextState =>
      { c with
        state := nextState
        round := nextRound
        pending := ByteArray.empty
        squeezeCtr := 0
        outWords := #[]
        outPos := 8 })
      (v7QueryWithLog G (c.absorbDomain, absorbMsg nextRound c.state c.pending))

theorem v7FlushIfPendingG_blake2b512 (c : V7Challenger) :
    v7FlushIfPendingG blake2b512KeyedDigest c = c.flushIfPending := rfl

theorem v7FlushIfPendingG_pending_zero (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7FlushIfPendingG G c).pending.size = 0 ∨ c.pending.size = 0 := by
  unfold v7FlushIfPendingG
  split
  · next h => exact Or.inr (beq_iff_eq.mp h)
  · exact Or.inl rfl

theorem v7FlushIfPendingG_absorbDomain (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7FlushIfPendingG G c).absorbDomain = c.absorbDomain := by
  unfold v7FlushIfPendingG
  split <;> rfl

theorem v7FlushIfPendingG_squeezeDomain (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7FlushIfPendingG G c).squeezeDomain = c.squeezeDomain := by
  unfold v7FlushIfPendingG
  split <;> rfl

theorem v7FlushIfPendingG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain) :
    v7FlushIfPendingG G₁ c = v7FlushIfPendingG G₂ c := by
  unfold v7FlushIfPendingG
  split
  · rfl
  · have hq : IsV7BatchQuery (c.absorbDomain, absorbMsg (c.round + 1) c.state c.pending) := habs
    have hval := hG _ hq
    dsimp only
    rw [hval]

theorem v7FlushIfPendingGWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain) :
    TracksV7Queries G (v7FlushIfPendingGWithLog G c) (v7FlushIfPendingG G c) := by
  unfold v7FlushIfPendingGWithLog v7FlushIfPendingG
  split
  · exact tracksV7_pure G c
  · have hq : IsV7BatchQuery (c.absorbDomain, absorbMsg (c.round + 1) c.state c.pending) := habs
    exact tracksV7_map _ (v7QueryWithLog_tracksV7 G hq)

/-- Squeeze a single 64-byte (8-`UInt64`) counter-mode block (80-byte input ≤ 128 bytes). -/
def v7SqueezeBlockG (G : V7ByteOracleFn) (c : V7Challenger) : V7Challenger × Array UInt64 :=
  let c := v7FlushIfPendingG G c
  let d := G (c.squeezeDomain, squeezeMsg c.round c.state c.squeezeCtr)
  let words := digest64Words d
  ({ c with squeezeCtr := c.squeezeCtr + 1, outWords := words, outPos := 0 }, words)

/-- Logging twin of `v7SqueezeBlockG`. -/
def v7SqueezeBlockGWithLog (G : V7ByteOracleFn) (c : V7Challenger) :
    (V7Challenger × Array UInt64) × V7OracleTrace :=
  logBind (v7FlushIfPendingGWithLog G c) fun cf =>
    logMap (fun d =>
      let words := digest64Words d
      ({ cf with squeezeCtr := cf.squeezeCtr + 1, outWords := words, outPos := 0 }, words))
      (v7QueryWithLog G (cf.squeezeDomain, squeezeMsg cf.round cf.state cf.squeezeCtr))

theorem v7SqueezeBlockG_blake2b512 (c : V7Challenger) :
    v7SqueezeBlockG blake2b512KeyedDigest c = c.squeezeBlock := rfl

theorem v7SqueezeBlockG_domains (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7SqueezeBlockG G c).1.absorbDomain = c.absorbDomain ∧
    (v7SqueezeBlockG G c).1.squeezeDomain = c.squeezeDomain := by
  unfold v7SqueezeBlockG
  exact ⟨v7FlushIfPendingG_absorbDomain G c, v7FlushIfPendingG_squeezeDomain G c⟩

theorem v7SqueezeBlockG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    v7SqueezeBlockG G₁ c = v7SqueezeBlockG G₂ c := by
  unfold v7SqueezeBlockG
  have hf := v7FlushIfPendingG_congr hG c habs
  have hsd : (v7FlushIfPendingG G₂ c).squeezeDomain = c.squeezeDomain :=
    v7FlushIfPendingG_squeezeDomain G₂ c
  rw [hf]
  have hq : IsV7BatchQuery ((v7FlushIfPendingG G₂ c).squeezeDomain,
      squeezeMsg (v7FlushIfPendingG G₂ c).round (v7FlushIfPendingG G₂ c).state
        (v7FlushIfPendingG G₂ c).squeezeCtr) := by
    rw [IsV7BatchQuery, IsV7BatchQueryFor, IsV7BatchQueryFor, hsd]
    exact hsqz
  simp only [hG _ hq]

theorem v7SqueezeBlockGWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SqueezeBlockGWithLog G c) (v7SqueezeBlockG G c) := by
  unfold v7SqueezeBlockGWithLog v7SqueezeBlockG
  have hfl := v7FlushIfPendingGWithLog_tracksV7 G c habs
  have hsqzStep : ∀ cf : V7Challenger,
      cf.squeezeDomain = c.squeezeDomain →
      TracksV7Queries G
        (logMap (fun d =>
          let words := digest64Words d
          ({ cf with squeezeCtr := cf.squeezeCtr + 1, outWords := words, outPos := 0 }, words))
          (v7QueryWithLog G (cf.squeezeDomain, squeezeMsg cf.round cf.state cf.squeezeCtr)))
        (let d := G (cf.squeezeDomain, squeezeMsg cf.round cf.state cf.squeezeCtr)
         let words := digest64Words d
         ({ cf with squeezeCtr := cf.squeezeCtr + 1, outWords := words, outPos := 0 }, words)) := by
    intro cf hsd
    have hq : IsV7BatchQuery (cf.squeezeDomain, squeezeMsg cf.round cf.state cf.squeezeCtr) := by
      rw [IsV7BatchQuery, IsV7BatchQueryFor, IsV7BatchQueryFor, hsd]
      exact hsqz
    exact tracksV7_map _ (v7QueryWithLog_tracksV7 G hq)
  have hcfEq : (v7FlushIfPendingGWithLog G c).1 = v7FlushIfPendingG G c := hfl.val_eq
  have hsd : (v7FlushIfPendingGWithLog G c).1.squeezeDomain = c.squeezeDomain := by
    rw [hcfEq]; exact v7FlushIfPendingG_squeezeDomain G c
  have hstep := hsqzStep (v7FlushIfPendingGWithLog G c).1 hsd
  refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hfl.consistent, hstep.consistent⟩⟩,
    allV7BatchQueries_append_iff.mpr ⟨hfl.allBatch, hstep.allBatch⟩⟩
  dsimp [logBind]
  rw [hstep.val_eq, hcfEq]

/-- Sample the next raw `UInt64` word from `V7Challenger` under oracle `G`. -/
def v7SampleU64G (G : V7ByteOracleFn) (c : V7Challenger) : V7Challenger × UInt64 :=
  let c := v7FlushIfPendingG G c
  if h : c.outPos < c.outWords.size then
    ({ c with outPos := c.outPos + 1 }, c.outWords[c.outPos])
  else
    let (c', words) := v7SqueezeBlockG G c
    ({ c' with outPos := 1 }, words.getD 0 0)

/-- Logging twin of `v7SampleU64G`. -/
def v7SampleU64GWithLog (G : V7ByteOracleFn) (c : V7Challenger) :
    (V7Challenger × UInt64) × V7OracleTrace :=
  logBind (v7FlushIfPendingGWithLog G c) fun cf =>
    if h : cf.outPos < cf.outWords.size then
      logPure ({ cf with outPos := cf.outPos + 1 }, cf.outWords[cf.outPos])
    else
      logMap (fun p => ({ p.1 with outPos := 1 }, p.2.getD 0 0))
        (v7SqueezeBlockGWithLog G cf)

theorem v7SampleU64G_blake2b512 (c : V7Challenger) :
    v7SampleU64G blake2b512KeyedDigest c = c.sampleU64 := by
  unfold v7SampleU64G V7Challenger.sampleU64
  rw [v7FlushIfPendingG_blake2b512]
  dsimp only
  split
  · rfl
  · rw [v7SqueezeBlockG_blake2b512]

theorem v7SampleU64G_domains (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7SampleU64G G c).1.absorbDomain = c.absorbDomain ∧
    (v7SampleU64G G c).1.squeezeDomain = c.squeezeDomain := by
  unfold v7SampleU64G
  dsimp only
  split
  · exact ⟨v7FlushIfPendingG_absorbDomain G c, v7FlushIfPendingG_squeezeDomain G c⟩
  · have h1 := v7SqueezeBlockG_domains G (v7FlushIfPendingG G c)
    exact ⟨h1.1.trans (v7FlushIfPendingG_absorbDomain G c),
      h1.2.trans (v7FlushIfPendingG_squeezeDomain G c)⟩

theorem v7SampleU64G_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    v7SampleU64G G₁ c = v7SampleU64G G₂ c := by
  unfold v7SampleU64G
  have hf := v7FlushIfPendingG_congr hG c habs
  have ha := v7FlushIfPendingG_absorbDomain G₂ c
  have hs := v7FlushIfPendingG_squeezeDomain G₂ c
  rw [hf]
  dsimp only
  split
  · rfl
  · rw [v7SqueezeBlockG_congr hG _ (ha ▸ habs) (hs ▸ hsqz)]

theorem v7SampleU64GWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SampleU64GWithLog G c) (v7SampleU64G G c) := by
  unfold v7SampleU64GWithLog v7SampleU64G
  have hfl := v7FlushIfPendingGWithLog_tracksV7 G c habs
  have hcfEq : (v7FlushIfPendingGWithLog G c).1 = v7FlushIfPendingG G c := hfl.val_eq
  have ha : (v7FlushIfPendingGWithLog G c).1.absorbDomain = c.absorbDomain := by
    rw [hcfEq]; exact v7FlushIfPendingG_absorbDomain G c
  have hs : (v7FlushIfPendingGWithLog G c).1.squeezeDomain = c.squeezeDomain := by
    rw [hcfEq]; exact v7FlushIfPendingG_squeezeDomain G c
  refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hfl.consistent, ?_⟩⟩,
    allV7BatchQueries_append_iff.mpr ⟨hfl.allBatch, ?_⟩⟩
  · dsimp only [logBind]
    rw [hcfEq]
    split
    · rfl
    · exact (tracksV7_map (fun p => ({ p.1 with outPos := 1 }, p.2.getD 0 0))
        (v7SqueezeBlockGWithLog_tracksV7 G (v7FlushIfPendingG G c)
          (v7FlushIfPendingG_absorbDomain G c ▸ habs)
          (v7FlushIfPendingG_squeezeDomain G c ▸ hsqz))).val_eq
  · dsimp only [logBind]
    split
    · exact traceConsistent_nil G
    · exact (tracksV7_map (fun p => ({ p.1 with outPos := 1 }, p.2.getD 0 0))
        (v7SqueezeBlockGWithLog_tracksV7 G (v7FlushIfPendingGWithLog G c).1
          (ha ▸ habs) (hs ▸ hsqz))).consistent
  · dsimp only [logBind]
    split
    · exact allV7BatchQueries_nil
    · exact (tracksV7_map (fun p => ({ p.1 with outPos := 1 }, p.2.getD 0 0))
        (v7SqueezeBlockGWithLog_tracksV7 G (v7FlushIfPendingGWithLog G c).1
          (ha ▸ habs) (hs ▸ hsqz))).allBatch

/-- Canonical Goldilocks rejection-sampling loop under oracle `G`. -/
def v7SampleBaseAuxG (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    V7Challenger × Option Goldilocks :=
  match fuel with
  | 0 => (c, none)
  | n + 1 =>
    let (c', w) := v7SampleU64G G c
    match Goldilocks.ofCanonical? w with
    | some x => (c', some x)
    | none => v7SampleBaseAuxG G n c'

/-- Logging twin of `v7SampleBaseAuxG`. -/
def v7SampleBaseAuxGWithLog (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    (V7Challenger × Option Goldilocks) × V7OracleTrace :=
  match fuel with
  | 0 => logPure (c, none)
  | n + 1 =>
    logBind (v7SampleU64GWithLog G c) fun p =>
      match Goldilocks.ofCanonical? p.2 with
      | some x => logPure (p.1, some x)
      | none => v7SampleBaseAuxGWithLog G n p.1

theorem v7SampleBaseAuxG_blake2b512 (fuel : Nat) (c : V7Challenger) :
    v7SampleBaseAuxG blake2b512KeyedDigest fuel c = V7Challenger.sampleBaseAux fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    unfold v7SampleBaseAuxG V7Challenger.sampleBaseAux
    rw [v7SampleU64G_blake2b512]
    dsimp only
    cases Goldilocks.ofCanonical? (c.sampleU64).2 with
    | some x => rfl
    | none => exact ih _

theorem v7SampleBaseAuxG_domains (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    (v7SampleBaseAuxG G fuel c).1.absorbDomain = c.absorbDomain ∧
    (v7SampleBaseAuxG G fuel c).1.squeezeDomain = c.squeezeDomain := by
  induction fuel generalizing c with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    unfold v7SampleBaseAuxG
    have hd := v7SampleU64G_domains G c
    dsimp only
    cases Goldilocks.ofCanonical? (v7SampleU64G G c).2 with
    | some _ => exact hd
    | none =>
      have hd2 := ih (v7SampleU64G G c).1
      exact ⟨hd2.1.trans hd.1, hd2.2.trans hd.2⟩

theorem v7SampleBaseAuxG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (fuel : Nat) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    v7SampleBaseAuxG G₁ fuel c = v7SampleBaseAuxG G₂ fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ n ih =>
    unfold v7SampleBaseAuxG
    rw [v7SampleU64G_congr hG c habs hsqz]
    have hd := v7SampleU64G_domains G₂ c
    dsimp only
    cases Goldilocks.ofCanonical? (v7SampleU64G G₂ c).2 with
    | some _ => rfl
    | none => exact ih _ (hd.1 ▸ habs) (hd.2 ▸ hsqz)

theorem v7SampleBaseAuxGWithLog_tracksV7 (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SampleBaseAuxGWithLog G fuel c) (v7SampleBaseAuxG G fuel c) := by
  induction fuel generalizing c with
  | zero => exact tracksV7_pure G _
  | succ n ih =>
    unfold v7SampleBaseAuxGWithLog v7SampleBaseAuxG
    have hu := v7SampleU64GWithLog_tracksV7 G c habs hsqz
    have hdP : (v7SampleU64GWithLog G c).1.1.absorbDomain = c.absorbDomain ∧
        (v7SampleU64GWithLog G c).1.1.squeezeDomain = c.squeezeDomain := by
      rw [hu.val_eq]; exact v7SampleU64G_domains G c
    have hstepFn : ∀ (p : V7Challenger × UInt64),
        p.1.absorbDomain = c.absorbDomain ∧ p.1.squeezeDomain = c.squeezeDomain →
        TracksV7Queries G
          (match Goldilocks.ofCanonical? p.2 with
            | some x => logPure (p.1, some x)
            | none => v7SampleBaseAuxGWithLog G n p.1)
          (match Goldilocks.ofCanonical? p.2 with
            | some x => (p.1, some x)
            | none => v7SampleBaseAuxG G n p.1) := by
      intro p hdp
      cases Goldilocks.ofCanonical? p.2 with
      | some x => exact tracksV7_pure G _
      | none => exact ih p.1 (hdp.1 ▸ habs) (hdp.2 ▸ hsqz)
    have hstep := hstepFn (v7SampleU64GWithLog G c).1 hdP
    refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hu.consistent, hstep.consistent⟩⟩,
      allV7BatchQueries_append_iff.mpr ⟨hu.allBatch, hstep.allBatch⟩⟩
    dsimp only [logBind]
    rw [hstep.val_eq, hu.val_eq]

/-- Canonical `GoldilocksExt5` (`X^5 - 3`) challenge sampling under oracle `G`. -/
def v7SampleExt5AuxG (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    V7Challenger × Option GoldilocksExt5 :=
  let (c, x0) := v7SampleBaseAuxG G fuel c
  let (c, x1) := v7SampleBaseAuxG G fuel c
  let (c, x2) := v7SampleBaseAuxG G fuel c
  let (c, x3) := v7SampleBaseAuxG G fuel c
  let (c, x4) := v7SampleBaseAuxG G fuel c
  match x0, x1, x2, x3, x4 with
  | some c0, some c1, some c2, some c3, some c4 => (c, some ⟨c0, c1, c2, c3, c4⟩)
  | _, _, _, _, _ => (c, none)

/-- Default fuel-64 `GoldilocksExt5` sampler. -/
def v7SampleExt5G (G : V7ByteOracleFn) (c : V7Challenger) :
    V7Challenger × Option GoldilocksExt5 :=
  v7SampleExt5AuxG G 64 c

/-- Logging twin of `v7SampleExt5AuxG`. -/
def v7SampleExt5AuxGWithLog (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    (V7Challenger × Option GoldilocksExt5) × V7OracleTrace :=
  logBind (v7SampleBaseAuxGWithLog G fuel c) fun r0 =>
  logBind (v7SampleBaseAuxGWithLog G fuel r0.1) fun r1 =>
  logBind (v7SampleBaseAuxGWithLog G fuel r1.1) fun r2 =>
  logBind (v7SampleBaseAuxGWithLog G fuel r2.1) fun r3 =>
  logBind (v7SampleBaseAuxGWithLog G fuel r3.1) fun r4 =>
    logPure <| match r0.2, r1.2, r2.2, r3.2, r4.2 with
      | some c0, some c1, some c2, some c3, some c4 => (r4.1, some ⟨c0, c1, c2, c3, c4⟩)
      | _, _, _, _, _ => (r4.1, none)

/-- Default fuel-64 logging twin of `v7SampleExt5G`. -/
def v7SampleExt5GWithLog (G : V7ByteOracleFn) (c : V7Challenger) :
    (V7Challenger × Option GoldilocksExt5) × V7OracleTrace :=
  v7SampleExt5AuxGWithLog G 64 c

theorem v7SampleExt5AuxG_blake2b512 (fuel : Nat) (c : V7Challenger) :
    v7SampleExt5AuxG blake2b512KeyedDigest fuel c = V7Challenger.sampleExt5Aux fuel c := by
  unfold v7SampleExt5AuxG V7Challenger.sampleExt5Aux
  simp only [v7SampleBaseAuxG_blake2b512]
  rfl

theorem v7SampleExt5G_blake2b512 (c : V7Challenger) :
    v7SampleExt5G blake2b512KeyedDigest c = V7Challenger.sampleExt5Aux 64 c :=
  v7SampleExt5AuxG_blake2b512 64 c

theorem v7SampleExt5AuxG_domains (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger) :
    (v7SampleExt5AuxG G fuel c).1.absorbDomain = c.absorbDomain ∧
    (v7SampleExt5AuxG G fuel c).1.squeezeDomain = c.squeezeDomain := by
  unfold v7SampleExt5AuxG
  have d0 := v7SampleBaseAuxG_domains G fuel c
  cases h0 : v7SampleBaseAuxG G fuel c with
  | mk c0 x0 =>
    rw [h0] at d0; dsimp only at d0 ⊢
    have d1 := v7SampleBaseAuxG_domains G fuel c0
    cases h1 : v7SampleBaseAuxG G fuel c0 with
    | mk c1 x1 =>
      rw [h1] at d1; dsimp only at d1 ⊢
      have d1' : c1.absorbDomain = c.absorbDomain ∧ c1.squeezeDomain = c.squeezeDomain :=
        ⟨d1.1.trans d0.1, d1.2.trans d0.2⟩
      have d2 := v7SampleBaseAuxG_domains G fuel c1
      cases h2 : v7SampleBaseAuxG G fuel c1 with
      | mk c2 x2 =>
        rw [h2] at d2; dsimp only at d2 ⊢
        have d2' : c2.absorbDomain = c.absorbDomain ∧ c2.squeezeDomain = c.squeezeDomain :=
          ⟨d2.1.trans d1'.1, d2.2.trans d1'.2⟩
        have d3 := v7SampleBaseAuxG_domains G fuel c2
        cases h3 : v7SampleBaseAuxG G fuel c2 with
        | mk c3 x3 =>
          rw [h3] at d3; dsimp only at d3 ⊢
          have d3' : c3.absorbDomain = c.absorbDomain ∧ c3.squeezeDomain = c.squeezeDomain :=
            ⟨d3.1.trans d2'.1, d3.2.trans d2'.2⟩
          have d4 := v7SampleBaseAuxG_domains G fuel c3
          cases h4 : v7SampleBaseAuxG G fuel c3 with
          | mk c4 x4 =>
            rw [h4] at d4; dsimp only at d4 ⊢
            have d4' : c4.absorbDomain = c.absorbDomain ∧ c4.squeezeDomain = c.squeezeDomain :=
              ⟨d4.1.trans d3'.1, d4.2.trans d3'.2⟩
            cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> exact d4'

theorem v7SampleExt5AuxG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (fuel : Nat) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    v7SampleExt5AuxG G₁ fuel c = v7SampleExt5AuxG G₂ fuel c := by
  unfold v7SampleExt5AuxG
  have e0 := v7SampleBaseAuxG_congr hG fuel c habs hsqz
  rw [e0]
  have d0 := v7SampleBaseAuxG_domains G₂ fuel c
  cases h0 : v7SampleBaseAuxG G₂ fuel c with
  | mk c0 x0 =>
    have d0' : c0.absorbDomain = c.absorbDomain ∧ c0.squeezeDomain = c.squeezeDomain := by
      simpa [h0] using d0
    have e1 := v7SampleBaseAuxG_congr hG fuel c0 (d0'.1 ▸ habs) (d0'.2 ▸ hsqz)
    dsimp only; rw [e1]
    have d1 := v7SampleBaseAuxG_domains G₂ fuel c0
    cases h1 : v7SampleBaseAuxG G₂ fuel c0 with
    | mk c1 x1 =>
      have d1' : c1.absorbDomain = c.absorbDomain ∧ c1.squeezeDomain = c.squeezeDomain := by
        have h : c1.absorbDomain = c0.absorbDomain ∧ c1.squeezeDomain = c0.squeezeDomain := by
          simpa [h1] using d1
        exact ⟨h.1.trans d0'.1, h.2.trans d0'.2⟩
      have e2 := v7SampleBaseAuxG_congr hG fuel c1 (d1'.1 ▸ habs) (d1'.2 ▸ hsqz)
      dsimp only; rw [e2]
      have d2 := v7SampleBaseAuxG_domains G₂ fuel c1
      cases h2 : v7SampleBaseAuxG G₂ fuel c1 with
      | mk c2 x2 =>
        have d2' : c2.absorbDomain = c.absorbDomain ∧ c2.squeezeDomain = c.squeezeDomain := by
          have h : c2.absorbDomain = c1.absorbDomain ∧ c2.squeezeDomain = c1.squeezeDomain := by
            simpa [h2] using d2
          exact ⟨h.1.trans d1'.1, h.2.trans d1'.2⟩
        have e3 := v7SampleBaseAuxG_congr hG fuel c2 (d2'.1 ▸ habs) (d2'.2 ▸ hsqz)
        dsimp only; rw [e3]
        have d3 := v7SampleBaseAuxG_domains G₂ fuel c2
        cases h3 : v7SampleBaseAuxG G₂ fuel c2 with
        | mk c3 x3 =>
          have d3' : c3.absorbDomain = c.absorbDomain ∧ c3.squeezeDomain = c.squeezeDomain := by
            have h : c3.absorbDomain = c2.absorbDomain ∧ c3.squeezeDomain = c2.squeezeDomain := by
              simpa [h3] using d3
            exact ⟨h.1.trans d2'.1, h.2.trans d2'.2⟩
          have e4 := v7SampleBaseAuxG_congr hG fuel c3 (d3'.1 ▸ habs) (d3'.2 ▸ hsqz)
          dsimp only; rw [e4]

theorem v7SampleExt5AuxGWithLog_tracksV7 (G : V7ByteOracleFn) (fuel : Nat) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SampleExt5AuxGWithLog G fuel c) (v7SampleExt5AuxG G fuel c) := by
  unfold v7SampleExt5AuxGWithLog v7SampleExt5AuxG
  have hbind : ∀ {α β : Type} {m : α × V7OracleTrace} {a : α}
      {f : α → β × V7OracleTrace} {g : α → β},
      TracksV7Queries G m a → TracksV7Queries G (f a) (g a) →
      TracksV7Queries G (logBind m f) (g a) := by
    intro α β m a f g hm hf
    have heq := hm.val_eq
    refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hm.consistent, ?_⟩⟩,
      allV7BatchQueries_append_iff.mpr ⟨hm.allBatch, ?_⟩⟩
    · show (f m.1).1 = g a; rw [heq, hf.val_eq]
    · show TraceConsistent G (f m.1).2; rw [heq]; exact hf.consistent
    · show AllV7BatchQueries (f m.1).2; rw [heq]; exact hf.allBatch
  have t0 := v7SampleBaseAuxGWithLog_tracksV7 G fuel c habs hsqz
  have d0 := v7SampleBaseAuxG_domains G fuel c
  cases h0 : v7SampleBaseAuxG G fuel c with
  | mk c0 x0 =>
    rw [h0] at t0 d0; dsimp only at d0 ⊢
    refine hbind t0 (g := fun r0 =>
      match v7SampleBaseAuxG G fuel r0.1 with
      | (c, x1) =>
        match v7SampleBaseAuxG G fuel c with
        | (c, x2) =>
          match v7SampleBaseAuxG G fuel c with
          | (c, x3) =>
            match v7SampleBaseAuxG G fuel c with
            | (c, x4) =>
              match r0.2, x1, x2, x3, x4 with
              | some c0, some c1, some c2, some c3, some c4 =>
                (c, some (GoldilocksExt5.mk c0 c1 c2 c3 c4))
              | _, _, _, _, _ => (c, none)) ?_
    have t1 := v7SampleBaseAuxGWithLog_tracksV7 G fuel c0 (d0.1 ▸ habs) (d0.2 ▸ hsqz)
    have d1 := v7SampleBaseAuxG_domains G fuel c0
    cases h1 : v7SampleBaseAuxG G fuel c0 with
    | mk c1 x1 =>
      rw [h1] at t1 d1; dsimp only at d1 ⊢
      have d1' : c1.absorbDomain = c.absorbDomain ∧ c1.squeezeDomain = c.squeezeDomain :=
        ⟨d1.1.trans d0.1, d1.2.trans d0.2⟩
      refine hbind t1 (g := fun r1 =>
        match v7SampleBaseAuxG G fuel r1.1 with
        | (c, x2) =>
          match v7SampleBaseAuxG G fuel c with
          | (c, x3) =>
            match v7SampleBaseAuxG G fuel c with
            | (c, x4) =>
              match x0, r1.2, x2, x3, x4 with
              | some c0, some c1, some c2, some c3, some c4 =>
                (c, some (GoldilocksExt5.mk c0 c1 c2 c3 c4))
              | _, _, _, _, _ => (c, none)) ?_
      have t2 := v7SampleBaseAuxGWithLog_tracksV7 G fuel c1 (d1'.1 ▸ habs) (d1'.2 ▸ hsqz)
      have d2 := v7SampleBaseAuxG_domains G fuel c1
      cases h2 : v7SampleBaseAuxG G fuel c1 with
      | mk c2 x2 =>
        rw [h2] at t2 d2; dsimp only at d2 ⊢
        have d2' : c2.absorbDomain = c.absorbDomain ∧ c2.squeezeDomain = c.squeezeDomain :=
          ⟨d2.1.trans d1'.1, d2.2.trans d1'.2⟩
        refine hbind t2 (g := fun r2 =>
          match v7SampleBaseAuxG G fuel r2.1 with
          | (c, x3) =>
            match v7SampleBaseAuxG G fuel c with
            | (c, x4) =>
              match x0, x1, r2.2, x3, x4 with
              | some c0, some c1, some c2, some c3, some c4 =>
                (c, some (GoldilocksExt5.mk c0 c1 c2 c3 c4))
              | _, _, _, _, _ => (c, none)) ?_
        have t3 := v7SampleBaseAuxGWithLog_tracksV7 G fuel c2 (d2'.1 ▸ habs) (d2'.2 ▸ hsqz)
        have d3 := v7SampleBaseAuxG_domains G fuel c2
        cases h3 : v7SampleBaseAuxG G fuel c2 with
        | mk c3 x3 =>
          rw [h3] at t3 d3; dsimp only at d3 ⊢
          have d3' : c3.absorbDomain = c.absorbDomain ∧ c3.squeezeDomain = c.squeezeDomain :=
            ⟨d3.1.trans d2'.1, d3.2.trans d2'.2⟩
          refine hbind t3 (g := fun r3 =>
            match v7SampleBaseAuxG G fuel r3.1 with
            | (c, x4) =>
              match x0, x1, x2, r3.2, x4 with
              | some c0, some c1, some c2, some c3, some c4 =>
                (c, some (GoldilocksExt5.mk c0 c1 c2 c3 c4))
              | _, _, _, _, _ => (c, none)) ?_
          have t4 := v7SampleBaseAuxGWithLog_tracksV7 G fuel c3 (d3'.1 ▸ habs) (d3'.2 ▸ hsqz)
          cases h4 : v7SampleBaseAuxG G fuel c3 with
          | mk c4 x4 =>
            rw [h4] at t4
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · simp only [logBind, logPure, t4.val_eq]
            · simp only [logBind, logPure, List.append_nil]; exact t4.consistent
            · simp only [logBind, logPure, List.append_nil]; exact t4.allBatch

theorem v7SampleExt5GWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SampleExt5GWithLog G c) (v7SampleExt5G G c) :=
  v7SampleExt5AuxGWithLog_tracksV7 G 64 c habs hsqz

/-- Sample the low `bits` bits of the next `UInt64` word under oracle `G`. -/
def v7SampleBitsG (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat) :
    V7Challenger × UInt64 :=
  let (c', w) := v7SampleU64G G c
  if bits == 0 then (c', 0)
  else
    let mask : UInt64 := (1 <<< bits.toUInt64) - 1
    (c', w &&& mask)

/-- Logging twin of `v7SampleBitsG`. -/
def v7SampleBitsGWithLog (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat) :
    (V7Challenger × UInt64) × V7OracleTrace :=
  logMap (fun p =>
    if bits == 0 then (p.1, 0)
    else
      let mask : UInt64 := (1 <<< bits.toUInt64) - 1
      (p.1, p.2 &&& mask))
    (v7SampleU64GWithLog G c)

theorem v7SampleBitsG_blake2b512 (c : V7Challenger) (bits : Nat) :
    v7SampleBitsG blake2b512KeyedDigest c bits = c.sampleBits bits := rfl

theorem v7SampleBitsG_domains (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat) :
    (v7SampleBitsG G c bits).1.absorbDomain = c.absorbDomain ∧
    (v7SampleBitsG G c bits).1.squeezeDomain = c.squeezeDomain := by
  unfold v7SampleBitsG
  dsimp only
  split <;> exact v7SampleU64G_domains G c

theorem v7SampleBitsGWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7SampleBitsGWithLog G c bits) (v7SampleBitsG G c bits) :=
  tracksV7_map _ (v7SampleU64GWithLog_tracksV7 G c habs hsqz)

/-- Verify a proof-of-work grinding witness under oracle `G`. -/
def v7CheckWitnessG (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat)
    (witness : Goldilocks) : V7Challenger × Bool :=
  let c1 := c.observeBase witness
  if bits == 0 then (c1, true)
  else
    let (c2, sampled) := v7SampleBitsG G c1 bits
    (c2, sampled == 0)

/-- Logging twin of `v7CheckWitnessG`. -/
def v7CheckWitnessGWithLog (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat)
    (witness : Goldilocks) : (V7Challenger × Bool) × V7OracleTrace :=
  let c1 := c.observeBase witness
  if bits == 0 then logPure (c1, true)
  else logMap (fun p => (p.1, p.2 == 0)) (v7SampleBitsGWithLog G c1 bits)

theorem v7CheckWitnessG_blake2b512 (c : V7Challenger) (bits : Nat) (witness : Goldilocks) :
    v7CheckWitnessG blake2b512KeyedDigest c bits witness = c.checkWitness bits witness := rfl

theorem v7CheckWitnessG_domains (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat)
    (witness : Goldilocks) :
    (v7CheckWitnessG G c bits witness).1.absorbDomain = c.absorbDomain ∧
    (v7CheckWitnessG G c bits witness).1.squeezeDomain = c.squeezeDomain := by
  unfold v7CheckWitnessG
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · exact v7SampleBitsG_domains G (c.observeBase witness) bits

theorem v7CheckWitnessGWithLog_tracksV7 (G : V7ByteOracleFn) (c : V7Challenger) (bits : Nat)
    (witness : Goldilocks)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7CheckWitnessGWithLog G c bits witness)
      (v7CheckWitnessG G c bits witness) := by
  unfold v7CheckWitnessGWithLog v7CheckWitnessG
  split
  · exact tracksV7_pure G _
  · exact tracksV7_map _ (v7SampleBitsGWithLog_tracksV7 G (c.observeBase witness) bits habs hsqz)

/-! ## Section 3: Merkle Leaf (with Optional 64B `F9 02` ZK Salt) & 2-to-1 Compress -/

/-- Validate the optional Merkle leaf salt length (`0` bytes for `v7`, `64` bytes for `v7-zk`). -/
def v7LeafSaltOk (zk : Bool) (salt : ByteArray) : Bool :=
  if zk then salt.size == zkLeafSaltBytes else salt.size == 0

/-- Canonical Merkle leaf payload: `salt || payload`. -/
def v7LeafInputBytes (salt payload : ByteArray) : ByteArray :=
  salt ++ payload

/-- Oracle-parameterized Protocol `v7` / `v7-zk` Merkle leaf hash.
Fails closed with `none` if the salt length violates `v7LeafSaltOk zk salt`. -/
def v7MerkleLeafG (G : V7ByteOracleFn) (zk : Bool) (salt payload : ByteArray) :
    Option Digest64 :=
  if v7LeafSaltOk zk salt then
    some (G (v7LeafDomain zk, v7LeafInputBytes salt payload))
  else
    none

/-- Logging twin of `v7MerkleLeafG`. -/
def v7MerkleLeafGWithLog (G : V7ByteOracleFn) (zk : Bool) (salt payload : ByteArray) :
    Option Digest64 × V7OracleTrace :=
  if v7LeafSaltOk zk salt then
    logMap some (v7QueryWithLog G (v7LeafDomain zk, v7LeafInputBytes salt payload))
  else
    logPure none

/-- Oracle-parameterized single-block (128-byte) 2-to-1 Protocol `v7` / `v7-zk` Merkle node hash. -/
def v7MerkleCompressG (G : V7ByteOracleFn) (zk : Bool) (left right : Digest64) : Digest64 :=
  G (v7NodeDomain zk, left.toBytes ++ right.toBytes)

/-- Logging twin of `v7MerkleCompressG`. -/
def v7MerkleCompressGWithLog (G : V7ByteOracleFn) (zk : Bool) (left right : Digest64) :
    Digest64 × V7OracleTrace :=
  v7QueryWithLog G (v7NodeDomain zk, left.toBytes ++ right.toBytes)

theorem v7MerkleLeafG_blake2b512 (zk : Bool) (salt payload : ByteArray) :
    v7MerkleLeafG blake2b512KeyedDigest zk salt payload =
      if v7LeafSaltOk zk salt then
        some ((v7LeafDomain zk).hashBytes (salt ++ payload))
      else none := rfl

private theorem pushWord64_data_toList (bs : ByteArray) (w : UInt64) :
    (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).data.toList =
      bs.data.toList ++
        [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
         (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] := by
  simp [Cryptix.CertiFRI.P3.LittleEndian.pushWord64, ByteArray.push, List.append_assoc]

private theorem byteOrZero_pushWord64_lt (bs : ByteArray) (w : UInt64) (i : Nat)
    (hi : i < bs.size) :
    Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w) i =
      Cryptix.CertiFRI.P3.LittleEndian.byteOrZero bs i := by
  have hsz : (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).size = bs.size + 8 := by
    simp [Cryptix.CertiFRI.P3.LittleEndian.pushWord64, ByteArray.size_push]
  have hlt : i < (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).size := by omega
  simp only [Cryptix.CertiFRI.P3.LittleEndian.byteOrZero, hi, hlt, ↓reduceDIte]
  change (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).data.toList[i]'(by
      rw [Array.length_toList]; exact hlt) =
    bs.data.toList[i]'(by rw [Array.length_toList]; exact hi)
  have hlen : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
  simp only [pushWord64_data_toList]
  exact List.getElem_append_left hlen

private theorem uint64_eq_of_bytes_v7 {a b : UInt64}
    (h0 : a.toUInt8 = b.toUInt8)
    (h1 : (a >>> 8).toUInt8 = (b >>> 8).toUInt8)
    (h2 : (a >>> 16).toUInt8 = (b >>> 16).toUInt8)
    (h3 : (a >>> 24).toUInt8 = (b >>> 24).toUInt8)
    (h4 : (a >>> 32).toUInt8 = (b >>> 32).toUInt8)
    (h5 : (a >>> 40).toUInt8 = (b >>> 40).toUInt8)
    (h6 : (a >>> 48).toUInt8 = (b >>> 48).toUInt8)
    (h7 : (a >>> 56).toUInt8 = (b >>> 56).toUInt8) : a = b := by
  have hb (k : UInt64) (hk : k.toNat % 64 = k.toNat) (hx : (a >>> k).toUInt8 = (b >>> k).toUInt8) :
      (a.toNat / 2 ^ k.toNat) % 256 = (b.toNat / 2 ^ k.toNat) % 256 := by
    have := congrArg UInt8.toNat hx
    simpa [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hk] using this
  have e0 := hb 0 (by decide) h0
  have e1 := hb 8 (by decide) h1
  have e2 := hb 16 (by decide) h2
  have e3 := hb 24 (by decide) h3
  have e4 := hb 32 (by decide) h4
  have e5 := hb 40 (by decide) h5
  have e6 := hb 48 (by decide) h6
  have e7 := hb 56 (by decide) h7
  have ha := a.toNat_lt
  have hbLt := b.toNat_lt
  have hv0 : (0 : UInt64).toNat = 0 := rfl
  have hv8 : (8 : UInt64).toNat = 8 := rfl
  have hv16 : (16 : UInt64).toNat = 16 := rfl
  have hv24 : (24 : UInt64).toNat = 24 := rfl
  have hv32 : (32 : UInt64).toNat = 32 := rfl
  have hv40 : (40 : UInt64).toNat = 40 := rfl
  have hv48 : (48 : UInt64).toNat = 48 := rfl
  have hv56 : (56 : UInt64).toNat = 56 := rfl
  rw [hv0] at e0; rw [hv8] at e1; rw [hv16] at e2; rw [hv24] at e3
  rw [hv32] at e4; rw [hv40] at e5; rw [hv48] at e6; rw [hv56] at e7
  exact UInt64.toNat_inj.mp (by omega)

theorem word64_of_shift_bytes_v7 (w : UInt64) :
    w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) |||
      ((w >>> 16).toUInt8.toUInt64 <<< 16) ||| ((w >>> 24).toUInt8.toUInt64 <<< 24) |||
      ((w >>> 32).toUInt8.toUInt64 <<< 32) ||| ((w >>> 40).toUInt8.toUInt64 <<< 40) |||
      ((w >>> 48).toUInt8.toUInt64 <<< 48) ||| ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  have hbyte (k : Nat) (hk : k % 64 = k) (j : Nat) :
      ((w >>> k.toUInt64).toUInt8.toUInt64 <<< k.toUInt64).toNat.testBit j =
        (decide (k ≤ j ∧ j < k + 8) && w.toNat.testBit j) := by
    have hkNat : k.toUInt64.toNat = k := by show k % 2 ^ 64 = k; omega
    simp only [UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, hkNat, hk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]
    by_cases h1 : j < 64
    · by_cases h2 : k ≤ j
      · by_cases h3 : j - k < 8
        · have hjlt : j < k + 8 := by omega
          have hsub : k + (j - k) = j := by omega
          simp [h1, h2, h3, hjlt, hsub]
        · have hjge : ¬ j < k + 8 := by omega
          simp [h1, h2, h3, hjge]
      · simp [h1, h2]
    · have hw : w.toNat.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, hw]
  simp only [UInt64.toNat_or, Nat.testBit_or]
  have h0 : w.toUInt8.toUInt64.toNat.testBit i =
      (decide (0 ≤ i ∧ i < 8) && w.toNat.testBit i) := by
    simpa using hbyte 0 (by decide) i
  rw [h0,
      show (8 : UInt64) = (8 : Nat).toUInt64 from rfl, hbyte 8 (by decide) i,
      show (16 : UInt64) = (16 : Nat).toUInt64 from rfl, hbyte 16 (by decide) i,
      show (24 : UInt64) = (24 : Nat).toUInt64 from rfl, hbyte 24 (by decide) i,
      show (32 : UInt64) = (32 : Nat).toUInt64 from rfl, hbyte 32 (by decide) i,
      show (40 : UInt64) = (40 : Nat).toUInt64 from rfl, hbyte 40 (by decide) i,
      show (48 : UInt64) = (48 : Nat).toUInt64 from rfl, hbyte 48 (by decide) i,
      show (56 : UInt64) = (56 : Nat).toUInt64 from rfl, hbyte 56 (by decide) i]
  by_cases h64 : i < 64
  · cases w.toNat.testBit i
    · simp
    · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
      omega
  · have hw : w.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [hw]

private theorem word64_pushWord64_at (bs : ByteArray) (w : UInt64) :
    Cryptix.CertiFRI.P3.LittleEndian.word64 (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w) bs.size = w := by
  have hlist := pushWord64_data_toList bs w
  have hb (k : Nat) (hk : k < 8) :
      Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w) (bs.size + k) =
        ([w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8,
          (w >>> 32).toUInt8, (w >>> 40).toUInt8, (w >>> 48).toUInt8, (w >>> 56).toUInt8] :
          List UInt8)[k]'(by simp; omega) := by
    have hsz : (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).size = bs.size + 8 := by
      simp [Cryptix.CertiFRI.P3.LittleEndian.pushWord64, ByteArray.size_push]
    have hlt : bs.size + k < (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).size := by omega
    simp only [Cryptix.CertiFRI.P3.LittleEndian.byteOrZero, hlt, ↓reduceDIte]
    have hget : (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w)[bs.size + k]'hlt =
        (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).data.toList[bs.size + k]'(by
          rw [Array.length_toList]; exact hlt) := rfl
    rw [hget]
    simp only [hlist]
    have hlen : bs.data.toList.length = bs.size := by rw [Array.length_toList]; rfl
    rw [List.getElem_append_right (by omega)]
    simp [hlen]
  unfold Cryptix.CertiFRI.P3.LittleEndian.word64
  rw [show bs.size = bs.size + 0 by omega, hb 0 (by decide)]
  simp only [Nat.add_assoc, Nat.zero_add]
  rw [hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
      hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  exact word64_of_shift_bytes_v7 w

private theorem word64_append_left {a b : ByteArray} {i : Nat} (hi : i + 8 ≤ a.size) :
    Cryptix.CertiFRI.P3.LittleEndian.word64 (a ++ b) i = Cryptix.CertiFRI.P3.LittleEndian.word64 a i := by
  have hbyte (k : Nat) (hk : k < 8) :
      Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (a ++ b) (i + k) = Cryptix.CertiFRI.P3.LittleEndian.byteOrZero a (i + k) := by
    have hlt : i + k < a.size := by omega
    have hlt' : i + k < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [Cryptix.CertiFRI.P3.LittleEndian.byteOrZero, hlt, hlt', ↓reduceDIte, ByteArray.getElem_append_left hlt]
  unfold Cryptix.CertiFRI.P3.LittleEndian.word64
  have h0 : Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (a ++ b) i = Cryptix.CertiFRI.P3.LittleEndian.byteOrZero a i := by
    simpa using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem word64_append_right {a b : ByteArray} {i : Nat} (hi : i + 8 ≤ b.size) :
    Cryptix.CertiFRI.P3.LittleEndian.word64 (a ++ b) (a.size + i) = Cryptix.CertiFRI.P3.LittleEndian.word64 b i := by
  have hbyte (k : Nat) (hk : k < 8) :
      Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (a ++ b) (a.size + i + k) = Cryptix.CertiFRI.P3.LittleEndian.byteOrZero b (i + k) := by
    have hlt : i + k < b.size := by omega
    have hlt' : a.size + i + k < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [Cryptix.CertiFRI.P3.LittleEndian.byteOrZero, hlt, hlt', ↓reduceDIte]
    have hge : a.size ≤ a.size + i + k := by omega
    rw [ByteArray.getElem_append_right hge]
    congr 1; omega
  unfold Cryptix.CertiFRI.P3.LittleEndian.word64
  have h0 : Cryptix.CertiFRI.P3.LittleEndian.byteOrZero (a ++ b) (a.size + i) = Cryptix.CertiFRI.P3.LittleEndian.byteOrZero b i := by
    simpa using hbyte 0 (by decide)
  rw [h0]
  simp only [Nat.add_assoc] at hbyte ⊢
  rw [hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]

private theorem digest64_toBytes_word64 (d : Digest64) :
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 0 = d.w0 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 8 = d.w1 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 16 = d.w2 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 24 = d.w3 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 32 = d.w4 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 40 = d.w5 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 48 = d.w6 ∧
    Cryptix.CertiFRI.P3.LittleEndian.word64 d.toBytes 56 = d.w7 := by
  have hsz_push (bs : ByteArray) (w : UInt64) :
      (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w).size = bs.size + 8 := by
    simp [Cryptix.CertiFRI.P3.LittleEndian.pushWord64, ByteArray.size_push]
  have hw_le (bs : ByteArray) (w : UInt64) (k : Nat) (hk : k + 8 ≤ bs.size) :
      Cryptix.CertiFRI.P3.LittleEndian.word64 (Cryptix.CertiFRI.P3.LittleEndian.pushWord64 bs w) k = Cryptix.CertiFRI.P3.LittleEndian.word64 bs k := by
    unfold Cryptix.CertiFRI.P3.LittleEndian.word64
    rw [byteOrZero_pushWord64_lt bs w k (by omega),
        byteOrZero_pushWord64_lt bs w (k + 1) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 2) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 3) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 4) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 5) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 6) (by omega),
        byteOrZero_pushWord64_lt bs w (k + 7) (by omega)]
  unfold Digest64.toBytes
  simp only [List.foldl_cons, List.foldl_nil]
  set b0 := ByteArray.emptyWithCapacity 64
  have s0 : b0.size = 0 := rfl
  set b1 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b0 d.w0
  have s1 : b1.size = 8 := by rw [hsz_push, s0]
  set b2 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b1 d.w1
  have s2 : b2.size = 16 := by rw [hsz_push, s1]
  set b3 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b2 d.w2
  have s3 : b3.size = 24 := by rw [hsz_push, s2]
  set b4 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b3 d.w3
  have s4 : b4.size = 32 := by rw [hsz_push, s3]
  set b5 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b4 d.w4
  have s5 : b5.size = 40 := by rw [hsz_push, s4]
  set b6 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b5 d.w5
  have s6 : b6.size = 48 := by rw [hsz_push, s5]
  set b7 := Cryptix.CertiFRI.P3.LittleEndian.pushWord64 b6 d.w6
  have s7 : b7.size = 56 := by rw [hsz_push, s6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw_le b7 _ 0 (by omega), hw_le b6 _ 0 (by omega), hw_le b5 _ 0 (by omega),
        hw_le b4 _ 0 (by omega), hw_le b3 _ 0 (by omega), hw_le b2 _ 0 (by omega),
        hw_le b1 _ 0 (by omega), ← s0]; exact word64_pushWord64_at b0 d.w0
  · rw [hw_le b7 _ 8 (by omega), hw_le b6 _ 8 (by omega), hw_le b5 _ 8 (by omega),
        hw_le b4 _ 8 (by omega), hw_le b3 _ 8 (by omega), hw_le b2 _ 8 (by omega),
        ← s1]; exact word64_pushWord64_at b1 d.w1
  · rw [hw_le b7 _ 16 (by omega), hw_le b6 _ 16 (by omega), hw_le b5 _ 16 (by omega),
        hw_le b4 _ 16 (by omega), hw_le b3 _ 16 (by omega),
        ← s2]; exact word64_pushWord64_at b2 d.w2
  · rw [hw_le b7 _ 24 (by omega), hw_le b6 _ 24 (by omega), hw_le b5 _ 24 (by omega),
        hw_le b4 _ 24 (by omega), ← s3]; exact word64_pushWord64_at b3 d.w3
  · rw [hw_le b7 _ 32 (by omega), hw_le b6 _ 32 (by omega), hw_le b5 _ 32 (by omega),
        ← s4]; exact word64_pushWord64_at b4 d.w4
  · rw [hw_le b7 _ 40 (by omega), hw_le b6 _ 40 (by omega),
        ← s5]; exact word64_pushWord64_at b5 d.w5
  · rw [hw_le b7 _ 48 (by omega), ← s6]; exact word64_pushWord64_at b6 d.w6
  · rw [← s7]; exact word64_pushWord64_at b7 d.w7

theorem bytesBlock_pair_toBytes (left right : Digest64) :
    bytesBlock (left.toBytes ++ right.toBytes) 0 = pair64Block left right := by
  have hlSz : left.toBytes.size = 64 := Digest64.toBytes_size left
  have hrSz : right.toBytes.size = 64 := Digest64.toBytes_size right
  have hl := digest64_toBytes_word64 left
  have hr := digest64_toBytes_word64 right
  unfold bytesBlock pair64Block
  simp only [Nat.zero_add]
  have hL (k : Nat) (hk : k + 8 ≤ 64) :
      Cryptix.CertiFRI.P3.LittleEndian.word64 (left.toBytes ++ right.toBytes) k =
        Cryptix.CertiFRI.P3.LittleEndian.word64 left.toBytes k :=
    word64_append_left (by omega)
  have hR (k : Nat) (hk : k + 8 ≤ 64) :
      Cryptix.CertiFRI.P3.LittleEndian.word64 (left.toBytes ++ right.toBytes) (64 + k) =
        Cryptix.CertiFRI.P3.LittleEndian.word64 right.toBytes k := by
    rw [← hlSz]; exact word64_append_right (by omega)
  rw [hL 0 (by decide), hL 8 (by decide), hL 16 (by decide), hL 24 (by decide),
      hL 32 (by decide), hL 40 (by decide), hL 48 (by decide), hL 56 (by decide),
      show (64 : Nat) = 64 + 0 by decide, hR 0 (by decide),
      show (72 : Nat) = 64 + 8 by decide, hR 8 (by decide),
      show (80 : Nat) = 64 + 16 by decide, hR 16 (by decide),
      show (88 : Nat) = 64 + 24 by decide, hR 24 (by decide),
      show (96 : Nat) = 64 + 32 by decide, hR 32 (by decide),
      show (104 : Nat) = 64 + 40 by decide, hR 40 (by decide),
      show (112 : Nat) = 64 + 48 by decide, hR 48 (by decide),
      show (120 : Nat) = 64 + 56 by decide, hR 56 (by decide),
      hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1,
      hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2,
      hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2]

/-- Single-block specialization: `v7MerkleCompressG` at `blake2b512KeyedDigest` equals
`Blake2bDomain.compressPair` (exact 128-byte single RFC 7693 compression). -/
theorem v7MerkleCompressG_blake2b512 (zk : Bool) (left right : Digest64) :
    v7MerkleCompressG blake2b512KeyedDigest zk left right =
      (v7NodeDomain zk).compressPair left right := by
  unfold v7MerkleCompressG blake2b512KeyedDigest Blake2bDomain.hashBytes
    Blake2bDomain.compressPair hashWithInit hashBlocksFrom hashPair64WithInit
  have hsz : (left.toBytes ++ right.toBytes).size = 128 := by
    rw [ByteArray.size_append, Digest64.toBytes_size, Digest64.toBytes_size]
  rw [hsz]
  have hne : (128 : Nat) ≠ 0 := by decide
  have hfull : (128 - 1) / 128 = 0 := by decide
  have h128 : (0 : UInt64) + (128 : Nat).toUInt64 = 128 := by decide
  have hlt : ¬ ((128 : UInt64) < 0) := by decide
  simp only [hne, ↓reduceIte, hfull, Nat.mul_zero, Nat.sub_zero, chainBlocks, addCounter,
    h128, hlt, bytesBlock_pair_toBytes]

theorem v7MerkleLeafG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (zk : Bool) (salt payload : ByteArray) :
    v7MerkleLeafG G₁ zk salt payload = v7MerkleLeafG G₂ zk salt payload := by
  unfold v7MerkleLeafG
  split
  · have hq : IsV7BatchQuery (v7LeafDomain zk, v7LeafInputBytes salt payload) := by
      cases zk
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    simp only [hG _ hq]
  · rfl

theorem v7MerkleCompressG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (zk : Bool) (left right : Digest64) :
    v7MerkleCompressG G₁ zk left right = v7MerkleCompressG G₂ zk left right := by
  have hq : IsV7BatchQuery (v7NodeDomain zk, left.toBytes ++ right.toBytes) := by
    cases zk
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  exact hG _ hq

theorem v7MerkleLeafGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool)
    (salt payload : ByteArray) :
    TracksV7Queries G (v7MerkleLeafGWithLog G zk salt payload)
      (v7MerkleLeafG G zk salt payload) := by
  unfold v7MerkleLeafGWithLog v7MerkleLeafG
  split
  · have hq : IsV7BatchQuery (v7LeafDomain zk, v7LeafInputBytes salt payload) := by
      cases zk
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    exact tracksV7_map some (v7QueryWithLog_tracksV7 G hq)
  · exact tracksV7_pure G none

theorem v7MerkleCompressGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool)
    (left right : Digest64) :
    TracksV7Queries G (v7MerkleCompressGWithLog G zk left right)
      (v7MerkleCompressG G zk left right) := by
  have hq : IsV7BatchQuery (v7NodeDomain zk, left.toBytes ++ right.toBytes) := by
    cases zk
    · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  exact v7QueryWithLog_tracksV7 G hq

/-! ## Section 4: Pure Verifier Mirror (`FRI`, `Shard`, `Batch`, `Root`) -/

/-- Merkle authentication path step: `(sibling, dirIsRight)`. -/
abbrev V7MerkleStep : Type := Digest64 × Bool

/-- One multi-arity FRI folding round proof. -/
structure V7FriRound where
  commit : Digest64
  logArity : Nat
  leafSalt : ByteArray
  leafPayload : ByteArray
  path : List V7MerkleStep
  evals : List GoldilocksExt5
  deriving DecidableEq

/-- Full Protocol `v7` / `v7-zk` multi-arity FRI proof. -/
structure V7FriProof where
  rounds : List V7FriRound
  finalPoly : List GoldilocksExt5
  powWitness : Goldilocks
  deriving DecidableEq

/-- Per-shard Protocol `v7` / `v7-zk` proof payload. -/
structure V7ShardProof where
  shardIndex : Nat
  logDegree : Nat
  activeMask : Nat
  stage2Commit : Digest64
  quotientCommit : Digest64
  stage1PinOpenings : List GoldilocksExt5
  openedValues : List GoldilocksExt5
  friProof : V7FriProof
  deriving DecidableEq

/-- Full Protocol `v7` / `v7-zk` batch proof payload. -/
structure V7BatchProof where
  zk : Bool
  extDegree : ExtDegree
  params : V7Params
  fixedOuterShape : Bool
  saltBytes : UInt8
  seed : ByteArray
  prepCommit : Digest64
  vkDigest : Digest64
  claimDigest : Digest64
  shards : List V7ShardProof
  deriving DecidableEq

/-- Fold a Merkle authentication path upward from `curr`. -/
def v7MmcsFoldPathG (G : V7ByteOracleFn) (zk : Bool) (curr : Digest64) :
    List V7MerkleStep → Digest64
  | [] => curr
  | (sib, isRight) :: rest =>
    let next := if isRight then v7MerkleCompressG G zk sib curr
                else v7MerkleCompressG G zk curr sib
    v7MmcsFoldPathG G zk next rest

/-- Logging twin of `v7MmcsFoldPathG`. -/
def v7MmcsFoldPathGWithLog (G : V7ByteOracleFn) (zk : Bool) (curr : Digest64) :
    List V7MerkleStep → Digest64 × V7OracleTrace
  | [] => logPure curr
  | (sib, isRight) :: rest =>
    let step := if isRight then v7MerkleCompressGWithLog G zk sib curr
                else v7MerkleCompressGWithLog G zk curr sib
    logBind step fun next => v7MmcsFoldPathGWithLog G zk next rest

/-- Verify a salted/unsalted Merkle leaf opening against `expectedRoot`. -/
def v7MmcsVerifyPathG (G : V7ByteOracleFn) (zk : Bool) (expectedRoot : Digest64)
    (salt payload : ByteArray) (path : List V7MerkleStep) : Bool :=
  match v7MerkleLeafG G zk salt payload with
  | none => false
  | some leaf => v7MmcsFoldPathG G zk leaf path == expectedRoot

/-- Logging twin of `v7MmcsVerifyPathG`. -/
def v7MmcsVerifyPathGWithLog (G : V7ByteOracleFn) (zk : Bool) (expectedRoot : Digest64)
    (salt payload : ByteArray) (path : List V7MerkleStep) : Bool × V7OracleTrace :=
  logBind (v7MerkleLeafGWithLog G zk salt payload) fun
    | none => logPure false
    | some leaf => logMap (· == expectedRoot) (v7MmcsFoldPathGWithLog G zk leaf path)

theorem v7MmcsFoldPathGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool)
    (curr : Digest64) (path : List V7MerkleStep) :
    TracksV7Queries G (v7MmcsFoldPathGWithLog G zk curr path)
      (v7MmcsFoldPathG G zk curr path) := by
  induction path generalizing curr with
  | nil => exact tracksV7_pure G curr
  | cons hd rest ih =>
    rcases hd with ⟨sib, isRight⟩
    unfold v7MmcsFoldPathGWithLog v7MmcsFoldPathG
    cases isRight
    · exact tracksV7_bind (v7MerkleCompressGWithLog_tracksV7 G zk curr sib) (ih ·)
    · exact tracksV7_bind (v7MerkleCompressGWithLog_tracksV7 G zk sib curr) (ih ·)

theorem v7MmcsVerifyPathGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool)
    (expectedRoot : Digest64) (salt payload : ByteArray) (path : List V7MerkleStep) :
    TracksV7Queries G (v7MmcsVerifyPathGWithLog G zk expectedRoot salt payload path)
      (v7MmcsVerifyPathG G zk expectedRoot salt payload path) := by
  unfold v7MmcsVerifyPathGWithLog v7MmcsVerifyPathG
  refine tracksV7_bind (g := fun
      | none => false
      | some leaf => v7MmcsFoldPathG G zk leaf path == expectedRoot)
    (v7MerkleLeafGWithLog_tracksV7 G zk salt payload) ?_
  intro o
  cases o with
  | none => exact tracksV7_pure G false
  | some leaf => exact tracksV7_map (· == expectedRoot) (v7MmcsFoldPathGWithLog_tracksV7 G zk leaf path)

theorem v7MmcsFoldPathG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (zk : Bool) (curr : Digest64) (path : List V7MerkleStep) :
    v7MmcsFoldPathG G₁ zk curr path = v7MmcsFoldPathG G₂ zk curr path := by
  induction path generalizing curr with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨sib, isRight⟩
    unfold v7MmcsFoldPathG
    cases isRight <;> simp only [v7MerkleCompressG_congr hG, ih]

theorem v7MmcsVerifyPathG_congr {G₁ G₂ : V7ByteOracleFn} (hG : AgreeOnV7Batch G₁ G₂)
    (zk : Bool) (expectedRoot : Digest64) (salt payload : ByteArray) (path : List V7MerkleStep) :
    v7MmcsVerifyPathG G₁ zk expectedRoot salt payload path =
      v7MmcsVerifyPathG G₂ zk expectedRoot salt payload path := by
  unfold v7MmcsVerifyPathG
  rw [v7MerkleLeafG_congr hG]
  cases v7MerkleLeafG G₂ zk salt payload with
  | none => rfl
  | some leaf => simp only [v7MmcsFoldPathG_congr hG]

/-- Verify multi-arity FRI folding rounds, sampling `beta` challenges in `GoldilocksExt5`. -/
def v7FriRoundsG (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) : List V7FriRound → V7Challenger × Bool
  | [] => (c, true)
  | r :: rest =>
    let arityOk := decide (1 ≤ r.logArity ∧ r.logArity ≤ params.maxLogArity)
    let evalsOk := decide (r.evals.length == 2 ^ r.logArity)
    let merkleOk := v7MmcsVerifyPathG G zk r.commit r.leafSalt r.leafPayload r.path
    let c1 := c.observeDigest64 r.commit
    let (c2, beta?) := v7SampleExt5G G c1
    match beta? with
    | none => (c2, false)
    | some _ =>
      if arityOk && evalsOk && merkleOk then
        v7FriRoundsG G zk params c2 rest
      else (c2, false)

/-- Logging twin of `v7FriRoundsG`. -/
def v7FriRoundsGWithLog (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) : List V7FriRound → (V7Challenger × Bool) × V7OracleTrace
  | [] => logPure (c, true)
  | r :: rest =>
    let arityOk := decide (1 ≤ r.logArity ∧ r.logArity ≤ params.maxLogArity)
    let evalsOk := decide (r.evals.length == 2 ^ r.logArity)
    logBind (v7MmcsVerifyPathGWithLog G zk r.commit r.leafSalt r.leafPayload r.path) fun merkleOk =>
      let c1 := c.observeDigest64 r.commit
      logBind (v7SampleExt5GWithLog G c1) fun sb =>
        match sb.2 with
        | none => logPure (sb.1, false)
        | some _ =>
          if arityOk && evalsOk && merkleOk then
            v7FriRoundsGWithLog G zk params sb.1 rest
          else logPure (sb.1, false)

/-- Verify a full Protocol `v7` / `v7-zk` multi-arity FRI proof under oracle `G`. -/
def v7VerifyFriMultiG (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (proof : V7FriProof) : V7Challenger × Bool :=
  let (c1, roundsOk) := v7FriRoundsG G zk params c proof.rounds
  let finalLenOk := decide (proof.finalPoly.length == 2 ^ params.logFinalPolyLen)
  let c2 := proof.finalPoly.foldl V7Challenger.observeExt5 c1
  let (c3, powOk) := v7CheckWitnessG G c2 params.queryPowBits proof.powWitness
  (c3, roundsOk && finalLenOk && powOk)

/-- Logging twin of `v7VerifyFriMultiG`. -/
def v7VerifyFriMultiGWithLog (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (proof : V7FriProof) : (V7Challenger × Bool) × V7OracleTrace :=
  logBind (v7FriRoundsGWithLog G zk params c proof.rounds) fun rp =>
    let finalLenOk := decide (proof.finalPoly.length == 2 ^ params.logFinalPolyLen)
    let c2 := proof.finalPoly.foldl V7Challenger.observeExt5 rp.1
    logMap (fun pp => (pp.1, rp.2 && finalLenOk && pp.2))
      (v7CheckWitnessGWithLog G c2 params.queryPowBits proof.powWitness)

/-- Verify one Protocol `v7` / `v7-zk` shard proof (stage-1 pinning + alpha/zeta + FRI). -/
def v7VerifyShardG (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (s : V7ShardProof) : V7Challenger × Bool :=
  let c0 := c.observeDigest64 s.stage2Commit
  let (c1, alpha?) := v7SampleExt5G G c0
  match alpha? with
  | none => (c1, false)
  | some _ =>
    let c2 := c1.observeDigest64 s.quotientCommit
    let (c3, zeta?) := v7SampleExt5G G c2
    match zeta? with
    | none => (c3, false)
    | some _ =>
      let c4 := s.openedValues.foldl V7Challenger.observeExt5
        (s.stage1PinOpenings.foldl V7Challenger.observeExt5 c3)
      let pinOk := !s.stage1PinOpenings.isEmpty
      let (c5, friOk) := v7VerifyFriMultiG G zk params c4 s.friProof
      (c5, pinOk && friOk)

/-- Logging twin of `v7VerifyShardG`. -/
def v7VerifyShardGWithLog (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (s : V7ShardProof) : (V7Challenger × Bool) × V7OracleTrace :=
  let c0 := c.observeDigest64 s.stage2Commit
  logBind (v7SampleExt5GWithLog G c0) fun sa =>
    match sa.2 with
    | none => logPure (sa.1, false)
    | some _ =>
      let c2 := sa.1.observeDigest64 s.quotientCommit
      logBind (v7SampleExt5GWithLog G c2) fun sz =>
        match sz.2 with
        | none => logPure (sz.1, false)
        | some _ =>
          let c4 := s.openedValues.foldl V7Challenger.observeExt5
            (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)
          let pinOk := !s.stage1PinOpenings.isEmpty
          logMap (fun fp => (fp.1, pinOk && fp.2))
            (v7VerifyFriMultiGWithLog G zk params c4 s.friProof)

/-- Fold shard verification across all shards in a batch proof. -/
def v7VerifyShardsG (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) : List V7ShardProof → V7Challenger × Bool
  | [] => (c, true)
  | s :: rest =>
    let (c', ok) := v7VerifyShardG G zk params c s
    if ok then v7VerifyShardsG G zk params c' rest else (c', false)

/-- Logging twin of `v7VerifyShardsG`. -/
def v7VerifyShardsGWithLog (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) : List V7ShardProof → (V7Challenger × Bool) × V7OracleTrace
  | [] => logPure (c, true)
  | s :: rest =>
    logBind (v7VerifyShardGWithLog G zk params c s) fun r =>
      if r.2 then v7VerifyShardsGWithLog G zk params r.1 rest else logPure (r.1, false)

/-- Envelope policy check for `V7BatchProof` (polymorphic in `floorOk` and `shardCapOk` so
CDHZ25 query-floor updates like `185 → 187`, `140 → 142`, and `1000 → 4096` require zero churn). -/
def v7BatchPolicyOkWith (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (proof : V7BatchProof) : Bool :=
  floorOk proof.params &&
  shardCapOk proof.extDegree proof.shards.length &&
  (if proof.zk then proof.fixedOuterShape && proof.saltBytes == zkLeafSaltBytes.toUInt8
   else proof.saltBytes == 0)

/-- Verify a Protocol `v7` / `v7-zk` batch proof with caller-supplied floor and shard-cap checks. -/
def v7VerifyBatchGWith (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (proof : V7BatchProof) : Bool :=
  if !v7BatchPolicyOkWith floorOk shardCapOk proof then false
  else
    let c0 := v7InitG G proof.seed (v7AbsorbBatchDomain proof.zk) (v7SqueezeBatchDomain proof.zk)
    let c1 := (c0.observeDigest64 proof.vkDigest).observeDigest64 proof.claimDigest
    let c2 := c1.observeDigest64 proof.prepCommit
    let (c3, lch?) := v7SampleExt5G G c2
    match lch? with
    | none => false
    | some _ =>
      let (c4, fch?) := v7SampleExt5G G c3
      match fch? with
      | none => false
      | some _ => (v7VerifyShardsG G proof.zk proof.params c4 proof.shards).2

/-- Default `v7VerifyBatchG` using `Ix.Cert.V7.meetsCdhz25Floor` and `validBatchShards`. -/
def v7VerifyBatchG (G : V7ByteOracleFn) (proof : V7BatchProof) : Bool :=
  v7VerifyBatchGWith meetsCdhz25Floor validBatchShards G proof

/-- Logging twin of `v7VerifyBatchGWith`. -/
def v7VerifyBatchGWithLogWith (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (proof : V7BatchProof) : Bool × V7OracleTrace :=
  if !v7BatchPolicyOkWith floorOk shardCapOk proof then logPure false
  else
    logBind (v7InitGWithLog G proof.seed
      (v7AbsorbBatchDomain proof.zk) (v7SqueezeBatchDomain proof.zk)) fun c0 =>
    let c2 := ((c0.observeDigest64 proof.vkDigest).observeDigest64 proof.claimDigest).observeDigest64
      proof.prepCommit
    logBind (v7SampleExt5GWithLog G c2) fun sl =>
      match sl.2 with
      | none => logPure false
      | some _ =>
        logBind (v7SampleExt5GWithLog G sl.1) fun sf =>
          match sf.2 with
          | none => logPure false
          | some _ => logMap Prod.snd (v7VerifyShardsGWithLog G proof.zk proof.params sf.1 proof.shards)

/-- Default logging twin of `v7VerifyBatchG`. -/
def v7VerifyBatchGWithLog (G : V7ByteOracleFn) (proof : V7BatchProof) : Bool × V7OracleTrace :=
  v7VerifyBatchGWithLogWith meetsCdhz25Floor validBatchShards G proof

/-- Verify a Protocol `v7` / `v7-zk` root envelope (`F9 00` / `F9 02`) + batch proof. -/
def v7VerifyRootGWith (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (headerBytes : ByteArray) (expectedVk expectedClaim : Digest64)
    (proof : V7BatchProof) : Bool :=
  match V7Header.decode headerBytes with
  | .error _ => false
  | .ok hdr =>
    hdr.zk == proof.zk &&
    hdr.extDegree == proof.extDegree &&
    hdr.params == proof.params &&
    hdr.fixedOuterShape == proof.fixedOuterShape &&
    hdr.saltBytes == proof.saltBytes &&
    hdr.shrinkerVkDigest64.toBytes == expectedVk.toBytes &&
    hdr.claimDigest64.toBytes == expectedClaim.toBytes &&
    proof.vkDigest == expectedVk &&
    proof.claimDigest == expectedClaim &&
    v7VerifyBatchGWith floorOk shardCapOk G proof

/-- Default `v7VerifyRootG`. -/
def v7VerifyRootG (G : V7ByteOracleFn) (headerBytes : ByteArray)
    (expectedVk expectedClaim : Digest64) (proof : V7BatchProof) : Bool :=
  v7VerifyRootGWith meetsCdhz25Floor validBatchShards G headerBytes expectedVk expectedClaim proof

/-- Logging twin of `v7VerifyRootGWith`. -/
def v7VerifyRootGWithLogWith (floorOk : V7Params → Bool) (shardCapOk : ExtDegree → Nat → Bool)
    (G : V7ByteOracleFn) (headerBytes : ByteArray) (expectedVk expectedClaim : Digest64)
    (proof : V7BatchProof) : Bool × V7OracleTrace :=
  match V7Header.decode headerBytes with
  | .error _ => logPure false
  | .ok hdr =>
    let hdrOk :=
      hdr.zk == proof.zk &&
      hdr.extDegree == proof.extDegree &&
      hdr.params == proof.params &&
      hdr.fixedOuterShape == proof.fixedOuterShape &&
      hdr.saltBytes == proof.saltBytes &&
      hdr.shrinkerVkDigest64.toBytes == expectedVk.toBytes &&
      hdr.claimDigest64.toBytes == expectedClaim.toBytes &&
      proof.vkDigest == expectedVk &&
      proof.claimDigest == expectedClaim
    if hdrOk then v7VerifyBatchGWithLogWith floorOk shardCapOk G proof else logPure false

/-- Default logging twin of `v7VerifyRootG`. -/
def v7VerifyRootGWithLog (G : V7ByteOracleFn) (headerBytes : ByteArray)
    (expectedVk expectedClaim : Digest64) (proof : V7BatchProof) : Bool × V7OracleTrace :=
  v7VerifyRootGWithLogWith meetsCdhz25Floor validBatchShards G headerBytes expectedVk expectedClaim proof

/-! ### Domain preservation & `TracksV7Queries` across the entire verifier mirror -/

private theorem foldl_observeExt5_domains (c : V7Challenger) (xs : List GoldilocksExt5) :
    (xs.foldl V7Challenger.observeExt5 c).absorbDomain = c.absorbDomain ∧
    (xs.foldl V7Challenger.observeExt5 c).squeezeDomain = c.squeezeDomain := by
  induction xs generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ rest ih => exact ih _

private theorem v7SampleExt5G_domains (G : V7ByteOracleFn) (c : V7Challenger) :
    (v7SampleExt5G G c).1.absorbDomain = c.absorbDomain ∧
    (v7SampleExt5G G c).1.squeezeDomain = c.squeezeDomain := by
  unfold v7SampleExt5G
  exact v7SampleExt5AuxG_domains G 64 c

theorem v7FriRoundsG_domains (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (rs : List V7FriRound) :
    (v7FriRoundsG G zk params c rs).1.absorbDomain = c.absorbDomain ∧
    (v7FriRoundsG G zk params c rs).1.squeezeDomain = c.squeezeDomain := by
  induction rs generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    unfold v7FriRoundsG
    dsimp only
    have hd := v7SampleExt5G_domains G (c.observeDigest64 r.commit)
    generalize v7SampleExt5G G (c.observeDigest64 r.commit) = sb at hd ⊢
    rcases sb with ⟨c2, beta?⟩
    have hd' : c2.absorbDomain = c.absorbDomain ∧ c2.squeezeDomain = c.squeezeDomain := hd
    cases beta? with
    | none => exact hd'
    | some _ =>
      dsimp only
      split
      · have h2 := ih c2
        exact ⟨h2.1.trans hd'.1, h2.2.trans hd'.2⟩
      · exact hd'

theorem v7VerifyFriMultiG_domains (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (p : V7FriProof) :
    (v7VerifyFriMultiG G zk params c p).1.absorbDomain = c.absorbDomain ∧
    (v7VerifyFriMultiG G zk params c p).1.squeezeDomain = c.squeezeDomain := by
  unfold v7VerifyFriMultiG
  have d1 := v7FriRoundsG_domains G zk params c p.rounds
  cases hrf : v7FriRoundsG G zk params c p.rounds with
  | mk c1 roundsOk =>
    rw [hrf] at d1
    dsimp only
    have d2 := foldl_observeExt5_domains c1 p.finalPoly
    have d3 := v7CheckWitnessG_domains G (p.finalPoly.foldl V7Challenger.observeExt5 c1)
      params.queryPowBits p.powWitness
    exact ⟨d3.1.trans (d2.1.trans d1.1), d3.2.trans (d2.2.trans d1.2)⟩

theorem v7VerifyShardG_domains (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (s : V7ShardProof) :
    (v7VerifyShardG G zk params c s).1.absorbDomain = c.absorbDomain ∧
    (v7VerifyShardG G zk params c s).1.squeezeDomain = c.squeezeDomain := by
  unfold v7VerifyShardG
  dsimp only
  have da := v7SampleExt5G_domains G (c.observeDigest64 s.stage2Commit)
  generalize v7SampleExt5G G (c.observeDigest64 s.stage2Commit) = sa at da ⊢
  rcases sa with ⟨c1, alpha?⟩
  have da' : c1.absorbDomain = c.absorbDomain ∧ c1.squeezeDomain = c.squeezeDomain := da
  cases alpha? with
  | none => exact da'
  | some _ =>
    dsimp only
    have dz := v7SampleExt5G_domains G (c1.observeDigest64 s.quotientCommit)
    generalize v7SampleExt5G G (c1.observeDigest64 s.quotientCommit) = sz at dz ⊢
    rcases sz with ⟨c3, zeta?⟩
    have dz' : c3.absorbDomain = c.absorbDomain ∧ c3.squeezeDomain = c.squeezeDomain :=
      ⟨dz.1.trans da'.1, dz.2.trans da'.2⟩
    cases zeta? with
    | none => exact dz'
    | some _ =>
      dsimp only
      have dp1 := foldl_observeExt5_domains c3 s.stage1PinOpenings
      have dp2 := foldl_observeExt5_domains (s.stage1PinOpenings.foldl V7Challenger.observeExt5 c3)
        s.openedValues
      have df := v7VerifyFriMultiG_domains G zk params
        (s.openedValues.foldl V7Challenger.observeExt5
          (s.stage1PinOpenings.foldl V7Challenger.observeExt5 c3)) s.friProof
      exact ⟨df.1.trans (dp2.1.trans (dp1.1.trans dz'.1)),
        df.2.trans (dp2.2.trans (dp1.2.trans dz'.2))⟩

private theorem v7FriRoundsGWithLog_tracksV7' (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (rs : List V7FriRound)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7FriRoundsGWithLog G zk params c rs)
      (v7FriRoundsG G zk params c rs) := by
  induction rs generalizing c with
  | nil => exact tracksV7_pure G _
  | cons r rest ih =>
    unfold v7FriRoundsGWithLog v7FriRoundsG
    have hm := v7MmcsVerifyPathGWithLog_tracksV7 G zk r.commit r.leafSalt r.leafPayload r.path
    have hs := v7SampleExt5GWithLog_tracksV7 G (c.observeDigest64 r.commit) habs hsqz
    have hd : (v7SampleExt5GWithLog G (c.observeDigest64 r.commit)).1.1.absorbDomain = c.absorbDomain ∧
        (v7SampleExt5GWithLog G (c.observeDigest64 r.commit)).1.1.squeezeDomain = c.squeezeDomain := by
      rw [hs.val_eq]; exact v7SampleExt5G_domains G (c.observeDigest64 r.commit)
    have hstep : ∀ (mOk : Bool) (sb : V7Challenger × Option GoldilocksExt5),
        sb.1.absorbDomain = c.absorbDomain ∧ sb.1.squeezeDomain = c.squeezeDomain →
        TracksV7Queries G
          (match sb.2 with
            | none => logPure (sb.1, false)
            | some _ =>
              if (decide (1 ≤ r.logArity ∧ r.logArity ≤ params.maxLogArity) &&
                  decide (r.evals.length == 2 ^ r.logArity) && mOk) then
                v7FriRoundsGWithLog G zk params sb.1 rest
              else logPure (sb.1, false))
          (match sb.2 with
            | none => (sb.1, false)
            | some _ =>
              if (decide (1 ≤ r.logArity ∧ r.logArity ≤ params.maxLogArity) &&
                  decide (r.evals.length == 2 ^ r.logArity) && mOk) then
                v7FriRoundsG G zk params sb.1 rest
              else (sb.1, false)) := by
      intro mOk sb hdsb
      cases sb.2 with
      | none => exact tracksV7_pure G _
      | some _ =>
        by_cases hcond : (decide (1 ≤ r.logArity ∧ r.logArity ≤ params.maxLogArity) &&
            decide (r.evals.length == 2 ^ r.logArity) && mOk) = true
        · simp only [hcond, ↓reduceIte]
          exact ih sb.1 (hdsb.1 ▸ habs) (hdsb.2 ▸ hsqz)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact tracksV7_pure G _
    have hrest := hstep
      (v7MmcsVerifyPathGWithLog G zk r.commit r.leafSalt r.leafPayload r.path).1
      (v7SampleExt5GWithLog G (c.observeDigest64 r.commit)).1 hd
    refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hm.consistent,
        traceConsistent_append_iff.mpr ⟨hs.consistent, hrest.consistent⟩⟩⟩,
      allV7BatchQueries_append_iff.mpr ⟨hm.allBatch,
        allV7BatchQueries_append_iff.mpr ⟨hs.allBatch, hrest.allBatch⟩⟩⟩
    dsimp only [logBind]
    rw [hrest.val_eq, hs.val_eq, hm.val_eq]

theorem v7FriRoundsGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (rs : List V7FriRound)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7FriRoundsGWithLog G zk params c rs)
      (v7FriRoundsG G zk params c rs) :=
  v7FriRoundsGWithLog_tracksV7' G zk params c rs habs hsqz

theorem v7VerifyFriMultiGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (p : V7FriProof)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7VerifyFriMultiGWithLog G zk params c p)
      (v7VerifyFriMultiG G zk params c p) := by
  unfold v7VerifyFriMultiGWithLog v7VerifyFriMultiG
  have hr := v7FriRoundsGWithLog_tracksV7' G zk params c p.rounds habs hsqz
  have hd1 : (v7FriRoundsGWithLog G zk params c p.rounds).1.1.absorbDomain = c.absorbDomain ∧
      (v7FriRoundsGWithLog G zk params c p.rounds).1.1.squeezeDomain = c.squeezeDomain := by
    rw [hr.val_eq]; exact v7FriRoundsG_domains G zk params c p.rounds
  have hd2 := foldl_observeExt5_domains (v7FriRoundsGWithLog G zk params c p.rounds).1.1 p.finalPoly
  have hw := tracksV7_map (fun pp => (pp.1, (v7FriRoundsGWithLog G zk params c p.rounds).1.2 &&
      decide (p.finalPoly.length == 2 ^ params.logFinalPolyLen) && pp.2))
    (v7CheckWitnessGWithLog_tracksV7 G _ params.queryPowBits p.powWitness
      (hd2.1.trans hd1.1 ▸ habs) (hd2.2.trans hd1.2 ▸ hsqz))
  refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hr.consistent, hw.consistent⟩⟩,
    allV7BatchQueries_append_iff.mpr ⟨hr.allBatch, hw.allBatch⟩⟩
  dsimp only [logBind]
  rw [hw.val_eq, hr.val_eq]

theorem v7VerifyShardGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (s : V7ShardProof)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7VerifyShardGWithLog G zk params c s)
      (v7VerifyShardG G zk params c s) := by
  unfold v7VerifyShardGWithLog v7VerifyShardG
  have ha := v7SampleExt5GWithLog_tracksV7 G (c.observeDigest64 s.stage2Commit) habs hsqz
  have hda : (v7SampleExt5GWithLog G (c.observeDigest64 s.stage2Commit)).1.1.absorbDomain = c.absorbDomain ∧
      (v7SampleExt5GWithLog G (c.observeDigest64 s.stage2Commit)).1.1.squeezeDomain = c.squeezeDomain := by
    rw [ha.val_eq]; exact v7SampleExt5G_domains G _
  have hinnerFn : ∀ (sa : V7Challenger × Option GoldilocksExt5),
      sa.1.absorbDomain = c.absorbDomain ∧ sa.1.squeezeDomain = c.squeezeDomain →
      TracksV7Queries G
        (match sa.2 with
          | none => logPure (sa.1, false)
          | some _ =>
            logBind (v7SampleExt5GWithLog G (sa.1.observeDigest64 s.quotientCommit)) fun sz =>
              match sz.2 with
              | none => logPure (sz.1, false)
              | some _ =>
                logMap (fun fp => (fp.1, !s.stage1PinOpenings.isEmpty && fp.2))
                  (v7VerifyFriMultiGWithLog G zk params
                    (s.openedValues.foldl V7Challenger.observeExt5
                      (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)) s.friProof))
        (match sa.2 with
          | none => (sa.1, false)
          | some _ =>
            let sz := v7SampleExt5G G (sa.1.observeDigest64 s.quotientCommit)
            match sz.2 with
            | none => (sz.1, false)
            | some _ =>
              let fp := v7VerifyFriMultiG G zk params
                (s.openedValues.foldl V7Challenger.observeExt5
                  (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)) s.friProof
              (fp.1, !s.stage1PinOpenings.isEmpty && fp.2)) := by
    intro sa hdsa
    cases sa.2 with
    | none => exact tracksV7_pure G _
    | some _ =>
      have hz := v7SampleExt5GWithLog_tracksV7 G (sa.1.observeDigest64 s.quotientCommit)
        (hdsa.1 ▸ habs) (hdsa.2 ▸ hsqz)
      have hdz : (v7SampleExt5GWithLog G (sa.1.observeDigest64 s.quotientCommit)).1.1.absorbDomain = c.absorbDomain ∧
          (v7SampleExt5GWithLog G (sa.1.observeDigest64 s.quotientCommit)).1.1.squeezeDomain = c.squeezeDomain := by
        rw [hz.val_eq]
        have h := v7SampleExt5G_domains G (sa.1.observeDigest64 s.quotientCommit)
        exact ⟨h.1.trans hdsa.1, h.2.trans hdsa.2⟩
      have htailFn : ∀ (sz : V7Challenger × Option GoldilocksExt5),
          sz.1.absorbDomain = c.absorbDomain ∧ sz.1.squeezeDomain = c.squeezeDomain →
          TracksV7Queries G
            (match sz.2 with
              | none => logPure (sz.1, false)
              | some _ =>
                logMap (fun fp => (fp.1, !s.stage1PinOpenings.isEmpty && fp.2))
                  (v7VerifyFriMultiGWithLog G zk params
                    (s.openedValues.foldl V7Challenger.observeExt5
                      (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)) s.friProof))
            (match sz.2 with
              | none => (sz.1, false)
              | some _ =>
                let fp := v7VerifyFriMultiG G zk params
                  (s.openedValues.foldl V7Challenger.observeExt5
                    (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)) s.friProof
                (fp.1, !s.stage1PinOpenings.isEmpty && fp.2)) := by
        intro sz hdsz
        cases sz.2 with
        | none => exact tracksV7_pure G _
        | some _ =>
          have dp1 := foldl_observeExt5_domains sz.1 s.stage1PinOpenings
          have dp2 := foldl_observeExt5_domains (s.stage1PinOpenings.foldl V7Challenger.observeExt5 sz.1)
            s.openedValues
          exact tracksV7_map _ (v7VerifyFriMultiGWithLog_tracksV7 G zk params _ s.friProof
            (dp2.1.trans (dp1.1.trans hdsz.1) ▸ habs) (dp2.2.trans (dp1.2.trans hdsz.2) ▸ hsqz))
      have htail := htailFn (v7SampleExt5GWithLog G (sa.1.observeDigest64 s.quotientCommit)).1 hdz
      refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hz.consistent, htail.consistent⟩⟩,
        allV7BatchQueries_append_iff.mpr ⟨hz.allBatch, htail.allBatch⟩⟩
      exact htail.val_eq.trans (by rw [hz.val_eq])
  have hinner := hinnerFn (v7SampleExt5GWithLog G (c.observeDigest64 s.stage2Commit)).1 hda
  refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨ha.consistent, hinner.consistent⟩⟩,
    allV7BatchQueries_append_iff.mpr ⟨ha.allBatch, hinner.allBatch⟩⟩
  exact hinner.val_eq.trans (by rw [ha.val_eq])

theorem v7VerifyShardsGWithLog_tracksV7 (G : V7ByteOracleFn) (zk : Bool) (params : V7Params)
    (c : V7Challenger) (shards : List V7ShardProof)
    (habs : IsV7BatchDomain false c.absorbDomain ∨ IsV7BatchDomain true c.absorbDomain)
    (hsqz : IsV7BatchDomain false c.squeezeDomain ∨ IsV7BatchDomain true c.squeezeDomain) :
    TracksV7Queries G (v7VerifyShardsGWithLog G zk params c shards)
      (v7VerifyShardsG G zk params c shards) := by
  induction shards generalizing c with
  | nil => exact tracksV7_pure G _
  | cons s rest ih =>
    unfold v7VerifyShardsGWithLog v7VerifyShardsG
    have hs := v7VerifyShardGWithLog_tracksV7 G zk params c s habs hsqz
    have hds : (v7VerifyShardGWithLog G zk params c s).1.1.absorbDomain = c.absorbDomain ∧
        (v7VerifyShardGWithLog G zk params c s).1.1.squeezeDomain = c.squeezeDomain := by
      rw [hs.val_eq]; exact v7VerifyShardG_domains G zk params c s
    have htailFn : ∀ (r : V7Challenger × Bool),
        r.1.absorbDomain = c.absorbDomain ∧ r.1.squeezeDomain = c.squeezeDomain →
        TracksV7Queries G
          (if r.2 then v7VerifyShardsGWithLog G zk params r.1 rest else logPure (r.1, false))
          (if r.2 then v7VerifyShardsG G zk params r.1 rest else (r.1, false)) := by
      intro r hdr
      split
      · exact ih r.1 (hdr.1 ▸ habs) (hdr.2 ▸ hsqz)
      · exact tracksV7_pure G _
    have htail := htailFn (v7VerifyShardGWithLog G zk params c s).1 hds
    refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hs.consistent, htail.consistent⟩⟩,
      allV7BatchQueries_append_iff.mpr ⟨hs.allBatch, htail.allBatch⟩⟩
    dsimp only [logBind]
    rw [htail.val_eq, hs.val_eq]

private theorem v7AbsorbBatchDomain_isBatch (zk : Bool) :
    IsV7BatchDomain false (v7AbsorbBatchDomain zk) ∨
    IsV7BatchDomain true (v7AbsorbBatchDomain zk) := by
  cases zk
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)

private theorem v7SqueezeBatchDomain_isBatch (zk : Bool) :
    IsV7BatchDomain false (v7SqueezeBatchDomain zk) ∨
    IsV7BatchDomain true (v7SqueezeBatchDomain zk) := by
  cases zk
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem v7VerifyBatchGWithLogWith_tracksV7 (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn) (proof : V7BatchProof) :
    TracksV7Queries G (v7VerifyBatchGWithLogWith floorOk shardCapOk G proof)
      (v7VerifyBatchGWith floorOk shardCapOk G proof) := by
  unfold v7VerifyBatchGWithLogWith v7VerifyBatchGWith
  split
  · exact tracksV7_pure G false
  · have habs := v7AbsorbBatchDomain_isBatch proof.zk
    have hsqz := v7SqueezeBatchDomain_isBatch proof.zk
    have hinit := v7InitGWithLog_tracksV7 G proof.seed
      (v7SqueezeBatchDomain proof.zk) habs
    have hrestC0 : ∀ (c0 : V7Challenger),
        c0.absorbDomain = v7AbsorbBatchDomain proof.zk ∧
        c0.squeezeDomain = v7SqueezeBatchDomain proof.zk →
        let c2 := ((c0.observeDigest64 proof.vkDigest).observeDigest64 proof.claimDigest).observeDigest64
          proof.prepCommit
        TracksV7Queries G
          (logBind (v7SampleExt5GWithLog G c2) fun sl =>
            match sl.2 with
            | none => logPure false
            | some _ =>
              logBind (v7SampleExt5GWithLog G sl.1) fun sf =>
                match sf.2 with
                | none => logPure false
                | some _ =>
                  logMap Prod.snd (v7VerifyShardsGWithLog G proof.zk proof.params sf.1 proof.shards))
          (let sl := v7SampleExt5G G c2
           match sl.2 with
           | none => false
           | some _ =>
             let sf := v7SampleExt5G G sl.1
             match sf.2 with
             | none => false
             | some _ => (v7VerifyShardsG G proof.zk proof.params sf.1 proof.shards).2) := by
      intro c0 hdc0 c2
      have hl := v7SampleExt5GWithLog_tracksV7 G c2 (hdc0.1 ▸ habs) (hdc0.2 ▸ hsqz)
      have hdl : (v7SampleExt5GWithLog G c2).1.1.absorbDomain = v7AbsorbBatchDomain proof.zk ∧
          (v7SampleExt5GWithLog G c2).1.1.squeezeDomain = v7SqueezeBatchDomain proof.zk := by
        rw [hl.val_eq]
        have h := v7SampleExt5G_domains G c2
        exact ⟨h.1.trans hdc0.1, h.2.trans hdc0.2⟩
      have hrestSl : ∀ (sl : V7Challenger × Option GoldilocksExt5),
          sl.1.absorbDomain = v7AbsorbBatchDomain proof.zk ∧
          sl.1.squeezeDomain = v7SqueezeBatchDomain proof.zk →
          TracksV7Queries G
            (match sl.2 with
              | none => logPure false
              | some _ =>
                logBind (v7SampleExt5GWithLog G sl.1) fun sf =>
                  match sf.2 with
                  | none => logPure false
                  | some _ =>
                    logMap Prod.snd (v7VerifyShardsGWithLog G proof.zk proof.params sf.1 proof.shards))
            (match sl.2 with
              | none => false
              | some _ =>
                let sf := v7SampleExt5G G sl.1
                match sf.2 with
                | none => false
                | some _ => (v7VerifyShardsG G proof.zk proof.params sf.1 proof.shards).2) := by
        intro sl hdsl
        cases sl.2 with
        | none => exact tracksV7_pure G false
        | some _ =>
          have hf := v7SampleExt5GWithLog_tracksV7 G sl.1 (hdsl.1 ▸ habs) (hdsl.2 ▸ hsqz)
          have hdf : (v7SampleExt5GWithLog G sl.1).1.1.absorbDomain = v7AbsorbBatchDomain proof.zk ∧
              (v7SampleExt5GWithLog G sl.1).1.1.squeezeDomain = v7SqueezeBatchDomain proof.zk := by
            rw [hf.val_eq]
            have h := v7SampleExt5G_domains G sl.1
            exact ⟨h.1.trans hdsl.1, h.2.trans hdsl.2⟩
          have hsSf : ∀ (sf : V7Challenger × Option GoldilocksExt5),
              sf.1.absorbDomain = v7AbsorbBatchDomain proof.zk ∧
              sf.1.squeezeDomain = v7SqueezeBatchDomain proof.zk →
              TracksV7Queries G
                (match sf.2 with
                  | none => logPure false
                  | some _ =>
                    logMap Prod.snd (v7VerifyShardsGWithLog G proof.zk proof.params sf.1 proof.shards))
                (match sf.2 with
                  | none => false
                  | some _ => (v7VerifyShardsG G proof.zk proof.params sf.1 proof.shards).2) := by
            intro sf hdsf
            cases sf.2 with
            | none => exact tracksV7_pure G false
            | some _ =>
              exact tracksV7_map Prod.snd (v7VerifyShardsGWithLog_tracksV7 G proof.zk proof.params
                sf.1 proof.shards (hdsf.1 ▸ habs) (hdsf.2 ▸ hsqz))
          have hs := hsSf (v7SampleExt5GWithLog G sl.1).1 hdf
          refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hf.consistent, hs.consistent⟩⟩,
            allV7BatchQueries_append_iff.mpr ⟨hf.allBatch, hs.allBatch⟩⟩
          exact hs.val_eq.trans (by rw [hf.val_eq])
      have hrest := hrestSl (v7SampleExt5GWithLog G c2).1 hdl
      refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hl.consistent, hrest.consistent⟩⟩,
        allV7BatchQueries_append_iff.mpr ⟨hl.allBatch, hrest.allBatch⟩⟩
      exact hrest.val_eq.trans (by rw [hl.val_eq])
    have hdc0 : (v7InitGWithLog G proof.seed (v7AbsorbBatchDomain proof.zk) (v7SqueezeBatchDomain proof.zk)).1.absorbDomain =
          v7AbsorbBatchDomain proof.zk ∧
        (v7InitGWithLog G proof.seed (v7AbsorbBatchDomain proof.zk) (v7SqueezeBatchDomain proof.zk)).1.squeezeDomain =
          v7SqueezeBatchDomain proof.zk := by
      rw [hinit.val_eq]; exact ⟨rfl, rfl⟩
    have hrest := hrestC0
      (v7InitGWithLog G proof.seed (v7AbsorbBatchDomain proof.zk) (v7SqueezeBatchDomain proof.zk)).1 hdc0
    refine ⟨⟨?_, traceConsistent_append_iff.mpr ⟨hinit.consistent, hrest.consistent⟩⟩,
      allV7BatchQueries_append_iff.mpr ⟨hinit.allBatch, hrest.allBatch⟩⟩
    have hval := hrest.val_eq
    have heq0 := hinit.val_eq
    dsimp only [logBind] at hval ⊢
    rw [heq0] at hval ⊢
    exact hval

theorem v7VerifyBatchGWithLog_tracksV7 (G : V7ByteOracleFn) (proof : V7BatchProof) :
    TracksV7Queries G (v7VerifyBatchGWithLog G proof) (v7VerifyBatchG G proof) :=
  v7VerifyBatchGWithLogWith_tracksV7 meetsCdhz25Floor validBatchShards G proof

theorem v7VerifyRootGWithLogWith_tracksV7 (floorOk : V7Params → Bool)
    (shardCapOk : ExtDegree → Nat → Bool) (G : V7ByteOracleFn)
    (headerBytes : ByteArray) (expectedVk expectedClaim : Digest64) (proof : V7BatchProof) :
    TracksV7Queries G
      (v7VerifyRootGWithLogWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof)
      (v7VerifyRootGWith floorOk shardCapOk G headerBytes expectedVk expectedClaim proof) := by
  unfold v7VerifyRootGWithLogWith v7VerifyRootGWith
  cases V7Header.decode headerBytes with
  | error _ => exact tracksV7_pure G false
  | ok hdr =>
    dsimp only
    split
    · next h =>
      have htr := v7VerifyBatchGWithLogWith_tracksV7 floorOk shardCapOk G proof
      exact ⟨⟨by rw [htr.val_eq]; simp [h], htr.consistent⟩, htr.allBatch⟩
    · next h =>
      have : (hdr.zk == proof.zk && hdr.extDegree == proof.extDegree &&
          hdr.params == proof.params && hdr.fixedOuterShape == proof.fixedOuterShape &&
          hdr.saltBytes == proof.saltBytes &&
          hdr.shrinkerVkDigest64.toBytes == expectedVk.toBytes &&
          hdr.claimDigest64.toBytes == expectedClaim.toBytes &&
          proof.vkDigest == expectedVk && proof.claimDigest == expectedClaim) = false :=
        Bool.eq_false_iff.mpr h
      exact ⟨⟨by simp [this, logPure], traceConsistent_nil G⟩, allV7BatchQueries_nil⟩

theorem v7VerifyRootGWithLog_tracksV7 (G : V7ByteOracleFn)
    (headerBytes : ByteArray) (expectedVk expectedClaim : Digest64) (proof : V7BatchProof) :
    TracksV7Queries G (v7VerifyRootGWithLog G headerBytes expectedVk expectedClaim proof)
      (v7VerifyRootG G headerBytes expectedVk expectedClaim proof) :=
  v7VerifyRootGWithLogWith_tracksV7 meetsCdhz25Floor validBatchShards G headerBytes
    expectedVk expectedClaim proof

/-! ## Section 5: `ObserveG.ObsFnG` Instantiation (`v7IsOracle`, `V7OracleRel`, `ObsFnV7`) -/

/-- The three Protocol `v7` keyed `BLAKE2b-512` oracle entry points under `ObsFnG`. -/
abbrev v7IsOracle (name : String) : Bool :=
  name == "TranscriptV7::ch_sample8" ||
  name == "PcsV7::leaf_hash_at" ||
  name == "MmcsV7::mmcs_compress"

theorem v7IsOracle_ch_sample8 : v7IsOracle "TranscriptV7::ch_sample8" = true := rfl
theorem v7IsOracle_leaf_hash_at : v7IsOracle "PcsV7::leaf_hash_at" = true := rfl
theorem v7IsOracle_mmcs_compress : v7IsOracle "MmcsV7::mmcs_compress" = true := rfl

/-- Canonical 8-byte little-endian representation of a `UInt64` word as `SourceValue F`. -/
def u64ToV7Val (w : UInt64) : SourceValue F :=
  .tuple [
    .field ((w.toUInt8.toNat : Nat) : F),
    .field (((w >>> 8).toUInt8.toNat : Nat) : F),
    .field (((w >>> 16).toUInt8.toNat : Nat) : F),
    .field (((w >>> 24).toUInt8.toNat : Nat) : F),
    .field (((w >>> 32).toUInt8.toNat : Nat) : F),
    .field (((w >>> 40).toUInt8.toNat : Nat) : F),
    .field (((w >>> 48).toUInt8.toNat : Nat) : F),
    .field (((w >>> 56).toUInt8.toNat : Nat) : F)]

/-- Canonical `[[Field; 8]; 8]` representation of a 64-byte `Digest64` as `SourceValue F`. -/
def digest64V (d : Digest64) : SourceValue F :=
  .tuple [u64ToV7Val d.w0, u64ToV7Val d.w1, u64ToV7Val d.w2, u64ToV7Val d.w3,
          u64ToV7Val d.w4, u64ToV7Val d.w5, u64ToV7Val d.w6, u64ToV7Val d.w7]

/-- Canonical byte-array encoding as a tuple of `field` bytes `< 256`. -/
def bytesV7 (bs : ByteArray) : SourceValue F :=
  .tuple (bs.data.toList.map fun b => .field (b.toNat : F))

/-- `natCast` injectivity for bytes `< 256` in Goldilocks `F`. -/
theorem v7ByteCast_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : (a : F) = (b : F)) :
    a = b := by
  have hv := congrArg ZMod.val h
  have hp : 256 < Aiur.Library.U32.Goldilocks.modulus := by
    unfold Aiur.Library.U32.Goldilocks.modulus; decide
  rwa [ZMod.val_natCast_of_lt (Nat.lt_trans ha hp),
       ZMod.val_natCast_of_lt (Nat.lt_trans hb hp)] at hv

/-- `u64ToV7Val` is injective on `UInt64`. -/
theorem u64ToV7Val_inj {a b : UInt64} (h : u64ToV7Val a = u64ToV7Val b) : a = b := by
  simp only [u64ToV7Val, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hb (x y : UInt8) (he : (x.toNat : F) = (y.toNat : F)) : x = y :=
    UInt8.toNat_inj.mp (v7ByteCast_inj x.toNat_lt y.toNat_lt he)
  exact uint64_eq_of_bytes_v7 (hb _ _ h0) (hb _ _ h1) (hb _ _ h2) (hb _ _ h3)
    (hb _ _ h4) (hb _ _ h5) (hb _ _ h6) (hb _ _ h7)

/-- `digest64V` is injective on `Digest64`. -/
theorem digest64V_inj {a b : Digest64} (h : digest64V a = digest64V b) : a = b := by
  cases a; cases b
  simp only [digest64V, Value.tuple.injEq, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [u64ToV7Val_inj h0, u64ToV7Val_inj h1, u64ToV7Val_inj h2, u64ToV7Val_inj h3,
      u64ToV7Val_inj h4, u64ToV7Val_inj h5, u64ToV7Val_inj h6, u64ToV7Val_inj h7]

/-- `bytesV7` is injective on `ByteArray`. -/
theorem bytesV7_inj {a b : ByteArray} (h : bytesV7 a = bytesV7 b) : a = b := by
  simp only [bytesV7, Value.tuple.injEq] at h
  have hlist : a.data.toList = b.data.toList := by
    have go : ∀ (xs ys : List UInt8),
        xs.map (fun b => (Value.field (b.toNat : F) : SourceValue F)) =
        ys.map (fun b => (Value.field (b.toNat : F) : SourceValue F)) → xs = ys := by
      intro xs ys heq
      induction xs generalizing ys with
      | nil => cases ys <;> simp at heq ⊢
      | cons x xs ih =>
        cases ys with
        | nil => simp at heq
        | cons y ys =>
          simp only [List.map_cons, List.cons.injEq, Value.field.injEq] at heq
          rw [UInt8.toNat_inj.mp (v7ByteCast_inj x.toNat_lt y.toNat_lt heq.1), ih ys heq.2]
    exact go a.data.toList b.data.toList h
  exact ByteArray.ext (Array.toList_inj.mp hlist)

/-- Heap pointer representation of a 64-byte `Digest64`. -/
def RepDigest64P (h : Heap F) (d : Digest64) (ptr : SourceValue F) : Prop :=
  loadValue h ptr = .ok (digest64V d)

theorem repDigest64P_inj {h : Heap F} {a b : Digest64} {p : SourceValue F}
    (ha : RepDigest64P h a p) (hb : RepDigest64P h b p) : a = b :=
  digest64V_inj (Except.ok.inj (ha.symm.trans hb))

theorem repDigest64P_mono {h h' : Heap F} {d : Digest64} {p : SourceValue F}
    (ext : Heap.Extends h h') (hr : RepDigest64P h d p) : RepDigest64P h' d p :=
  Heap.Extends.loadValue_eq ext hr

/-- Heap pointer representation of a raw `ByteArray`. -/
def RepBytesV7 (h : Heap F) (bs : ByteArray) (ptr : SourceValue F) : Prop :=
  loadValue h ptr = .ok (bytesV7 bs)

theorem repBytesV7_inj {h : Heap F} {a b : ByteArray} {p : SourceValue F}
    (ha : RepBytesV7 h a p) (hb : RepBytesV7 h b p) : a = b :=
  bytesV7_inj (Except.ok.inj (ha.symm.trans hb))

theorem repBytesV7_mono {h h' : Heap F} {bs : ByteArray} {p : SourceValue F}
    (ext : Heap.Extends h h') (hr : RepBytesV7 h bs p) : RepBytesV7 h' bs p :=
  Heap.Extends.loadValue_eq ext hr

/-- Boolean flag encoding (`0` = `false`, `1` = `true`). -/
def boolV7 (zk : Bool) : SourceValue F := .field (if zk then 1 else 0)

theorem boolV7_inj {a b : Bool} (h : boolV7 a = boolV7 b) : a = b := by
  cases a <;> cases b <;> simp only [boolV7, Value.field.injEq] at h ⊢
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Heap representation of a flushed Protocol `v7` / `v7-zk` batch challenger state
`(round, state, ctr, zk)` for single-block counter-mode squeeze. -/
def RepV7SqueezeState (h : Heap F) (zk : Bool) (roundW : UInt64) (state : Digest64)
    (ctr : UInt64) (zkV rV sV cV : SourceValue F) : Prop :=
  zkV = boolV7 zk ∧ rV = u64ToV7Val roundW ∧ RepDigest64P h state sV ∧ cV = u64ToV7Val ctr

/-- Oracle relation for the three Protocol `v7` keyed `BLAKE2b-512` entry points relative to `G`.
Outside those three names the relation is `False`. -/
def V7OracleRel (G : V7ByteOracleFn) : OracleSpec F V7Entry :=
  fun name args before result after log =>
    match name with
    | "TranscriptV7::ch_sample8" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV7BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (zk : Bool) (roundW ctr : UInt64) (state : Digest64)
          (zkV rV sV cV : SourceValue F),
          args = [zkV, rV, sV, cV] →
          RepV7SqueezeState before zk roundW state ctr zkV rV sV cV →
          let k : V7KeyedInput := (v7SqueezeBatchDomain zk, squeezeMsg roundW state ctr)
          RepDigest64P after (G k) result ∧ log = [(k, G k)]
    | "PcsV7::leaf_hash_at" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV7BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (zk : Bool) (salt payload : ByteArray) (zkV sp pp : SourceValue F),
          args = [zkV, sp, pp] →
          zkV = boolV7 zk →
          RepBytesV7 before salt sp →
          RepBytesV7 before payload pp →
          v7LeafSaltOk zk salt = true ∧
            (∃ d, v7MerkleLeafG G zk salt payload = some d ∧ RepDigest64P after d result) ∧
            log = (v7MerkleLeafGWithLog G zk salt payload).2
    | "MmcsV7::mmcs_compress" =>
      Heap.Extends before after ∧
        TraceConsistent G log ∧
        AllV7BatchQueries log ∧
        log.length ≤ 1 ∧
        ∀ (zk : Bool) (a b : Digest64) (zkV ap bp : SourceValue F),
          args = [zkV, ap, bp] →
          zkV = boolV7 zk →
          RepDigest64P before a ap →
          RepDigest64P before b bp →
          RepDigest64P after (v7MerkleCompressG G zk a b) result ∧
            log = (v7MerkleCompressGWithLog G zk a b).2
    | _ => False

/-- Observed source evaluation parameterized by the Protocol `v7` oracle `G`. -/
abbrev ObsFnV7 (world : World F) (G : V7ByteOracleFn) :
    String → List (SourceValue F) → Heap F → SourceValue F → Heap F →
      List (Call F) → List V7Entry → Prop :=
  ObsFnG world v7IsOracle (V7OracleRel G)

theorem v7OracleRel_isOracle {G : V7ByteOracleFn} {name : String} {args : List (SourceValue F)}
    {before after : Heap F} {result : SourceValue F} {log : List V7Entry}
    (h : V7OracleRel G name args before result after log) : v7IsOracle name = true := by
  unfold V7OracleRel at h
  split at h <;> first | rfl | exact h.elim

theorem v7OracleRel_heap_extends {G : V7ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V7Entry}
    (h : V7OracleRel G name args before result after log) : Heap.Extends before after := by
  unfold V7OracleRel at h
  split at h <;> first | exact h.1 | exact h.elim

theorem v7OracleRel_traceConsistent {G : V7ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V7Entry}
    (h : V7OracleRel G name args before result after log) : TraceConsistent G log := by
  unfold V7OracleRel at h
  split at h <;> first | exact h.2.1 | exact h.elim

theorem v7OracleRel_allV7Batch {G : V7ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V7Entry}
    (h : V7OracleRel G name args before result after log) : AllV7BatchQueries log := by
  unfold V7OracleRel at h
  split at h <;> first | exact h.2.2.1 | exact h.elim

theorem v7OracleRel_log_length_le_one {G : V7ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {before after : Heap F} {result : SourceValue F}
    {log : List V7Entry}
    (h : V7OracleRel G name args before result after log) : log.length ≤ 1 := by
  unfold V7OracleRel at h
  split at h <;> first | exact h.2.2.2.1 | exact h.elim

private def ListAllV7P (P : V7Entry → Prop) (l : List V7Entry) : Prop := ∀ e ∈ l, P e

/-- Lift any per-oracle-step entry predicate across an entire `ObsFnV7` derivation. -/
theorem obsFnG_v7_log_all {world : World F} {G : V7ByteOracleFn} {P : V7Entry → Prop}
    (hO : ∀ n a b r a' l, v7IsOracle n = true → V7OracleRel G n a b r a' l → ∀ e ∈ l, P e)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log) :
    ∀ e ∈ log, P e := by
  change ListAllV7P P log
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ _ _ _ _ _ lg _ => ListAllV7P P lg)
    (motive_2 := fun _ _ _ _ _ _ _ lg _ => ListAllV7P P lg)
    (motive_4 := fun _ _ _ _ _ _ _ _ lg _ => ListAllV7P P lg)
    (motive_5 := fun _ _ _ _ _ _ _ _ lg _ => ListAllV7P P lg) with
  | literal | var | nil => intro _ he; cases he
  | oracle ho spec => exact hO _ _ _ _ _ _ ho spec
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | call _ _ ih₁ ih₂ | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂ | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂ | matchBody _ _ _ ih₁ ih₂
  | tail _ _ ih₁ ih₂ =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih₁ e he
    · exact ih₂ e he
  | block _ ih | blockExit _ ih | global _ _ _ ih | tuple _ ih | array _ ih | «repeat» _ ih
  | index _ _ ih | slice _ _ ih | builtin _ _ ih | update _ _ ih | record _ ih | member _ _ ih
  | construct _ ih | constructAs _ ih | project _ _ ih | store _ ih | load _ _ ih | hint _ _ ih
  | neg _ _ ih | intro _ _ _ ih | returned _ _ _ ih | exit _ ih | exitPayload _ ih
  | fromBlock _ _ ih | fromGlobal _ _ _ ih | fromTuple _ ih | fromArray _ ih | fromRepeat _ ih
  | fromIndex _ ih | fromSlice _ ih | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih
  | fromMember _ ih | fromConstruct _ ih | fromConstructAs _ ih | fromProject _ ih
  | fromLetValue _ ih | fromStore _ ih | fromLoad _ ih | fromHint _ ih | fromNeg _ ih
  | binaryLeft _ ih | fromCall _ ih | fromMatchValue _ ih | head _ ih => exact ih

theorem obsFnG_v7_heap_extends {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log) :
    Heap.Extends before after :=
  h.heap_extends fun _ _ _ _ _ _ _ hs => v7OracleRel_heap_extends hs

theorem obsFnG_v7_traceConsistent {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log) :
    TraceConsistent G log :=
  obsFnG_v7_log_all (fun _ _ _ _ _ _ _ hs => v7OracleRel_traceConsistent hs) h

theorem obsFnG_v7_allV7Batch {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log) :
    AllV7BatchQueries log :=
  obsFnG_v7_log_all (fun _ _ _ _ _ _ _ hs => v7OracleRel_allV7Batch hs) h

theorem obsFnG_v7_log_length_le {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log) :
    log.length ≤
      (if v7IsOracle name then 1 else 0) + (calls.filter (fun c => v7IsOracle c.name)).length := by
  induction h using ObsFnG.rec
    (motive_1 := fun _ _ _ _ _ _ (cs : List (Call F)) (lg : List V7Entry) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => v7IsOracle c.name)).length)
    (motive_2 := fun _ _ _ _ _ _ (cs : List (Call F)) (lg : List V7Entry) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => v7IsOracle c.name)).length)
    (motive_4 := fun _ _ _ _ _ _ _ (cs : List (Call F)) (lg : List V7Entry) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => v7IsOracle c.name)).length)
    (motive_5 := fun _ _ _ _ _ _ _ (cs : List (Call F)) (lg : List V7Entry) _ =>
      lg.length ≤ (cs.filter (fun c : Call F => v7IsOracle c.name)).length) with
  | literal | var | nil => simp
  | oracle ho spec =>
    simp only [ho, ↓reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
    exact v7OracleRel_log_length_le_one spec
  | intro hno _ _ ih | returned hno _ _ ih =>
    simpa only [hno, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using ih
  | @call ts _ callee targs _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.length_append, List.filter_append, List.filter_cons]
    cases ho : v7IsOracle (instanceName ts callee targs) <;>
      simp only [ho, ↓reduceIte, Bool.false_eq_true, List.length_cons] at ih₂ ⊢ <;> omega
  | letValue _ _ _ ih₁ ih₂ | binary _ _ _ ih₁ ih₂ | matchValue _ _ _ ih₁ ih₂
  | cons _ _ ih₁ ih₂ | letBody _ _ _ ih₁ ih₂ | binaryRight _ _ ih₁ ih₂
  | matchBody _ _ _ ih₁ ih₂ | tail _ _ ih₁ ih₂ =>
    simp only [List.length_append, List.filter_append]
    omega
  | block _ ih | blockExit _ ih | global _ _ _ ih | tuple _ ih | array _ ih | «repeat» _ ih
  | index _ _ ih | slice _ _ ih | builtin _ _ ih | update _ _ ih | record _ ih | member _ _ ih
  | construct _ ih | constructAs _ ih | project _ _ ih | store _ ih | load _ _ ih | hint _ _ ih
  | neg _ _ ih | exit _ ih | exitPayload _ ih | fromBlock _ _ ih | fromGlobal _ _ _ ih
  | fromTuple _ ih | fromArray _ ih | fromRepeat _ ih | fromIndex _ ih | fromSlice _ ih
  | fromBuiltin _ ih | fromUpdate _ ih | fromRecord _ ih | fromMember _ ih | fromConstruct _ ih
  | fromConstructAs _ ih | fromProject _ ih | fromLetValue _ ih | fromStore _ ih | fromLoad _ ih
  | fromHint _ ih | fromNeg _ ih | binaryLeft _ ih | fromCall _ ih | fromMatchValue _ ih
  | head _ ih => exact ih

theorem obsFnG_v7_toObsFn_of_no_oracle {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log)
    (hroot : v7IsOracle name = false)
    (hcalls : ∀ c ∈ calls, v7IsOracle c.name = false) :
    ObsFn world name args before result after calls ∧ log = [] :=
  h.toObsFn_of_no_oracle hroot hcalls

theorem evalFn_of_obsFnG_v7_no_oracle {world : World F} {G : V7ByteOracleFn}
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)} {log : List V7Entry}
    (h : ObsFnV7 world G name args before result after calls log)
    (hroot : v7IsOracle name = false)
    (hcalls : ∀ c ∈ calls, v7IsOracle c.name = false) :
    EvalFn world name args before result after :=
  (obsFnG_v7_toObsFn_of_no_oracle h hroot hcalls).1.erase

/-- Primitive refinement for `TranscriptV7::ch_sample8`. -/
theorem ch_sample8_v7_refinesG {world : World F} {G : V7ByteOracleFn}
    {zk : Bool} {roundW ctr : UInt64} {state : Digest64}
    {zkV rV sV cV result : SourceValue F} {before after : Heap F}
    {calls : List (Call F)} {log : List V7Entry}
    (hst : RepV7SqueezeState before zk roundW state ctr zkV rV sV cV)
    (ev : ObsFnV7 world G "TranscriptV7::ch_sample8" [zkV, rV, sV, cV] before result after calls log) :
    let k : V7KeyedInput := (v7SqueezeBatchDomain zk, squeezeMsg roundW state ctr)
    Heap.Extends before after ∧ RepDigest64P after (G k) result ∧ calls = [] ∧ log = [(k, G k)] := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v7IsOracle_ch_sample8
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hdig, hlog⟩ := hpost zk roundW ctr state zkV rV sV cV rfl hst
  exact ⟨ext, hdig, hcs, hlog⟩

/-- Primitive refinement for `PcsV7::leaf_hash_at`. -/
theorem leaf_hash_at_v7_refinesG {world : World F} {G : V7ByteOracleFn}
    {zk : Bool} {salt payload : ByteArray}
    {zkV sp pp result : SourceValue F} {before after : Heap F}
    {calls : List (Call F)} {log : List V7Entry}
    (hzk : zkV = boolV7 zk)
    (hs : RepBytesV7 before salt sp) (hp : RepBytesV7 before payload pp)
    (ev : ObsFnV7 world G "PcsV7::leaf_hash_at" [zkV, sp, pp] before result after calls log) :
    Heap.Extends before after ∧
      v7LeafSaltOk zk salt = true ∧
      (∃ d, v7MerkleLeafG G zk salt payload = some d ∧ RepDigest64P after d result) ∧
      calls = [] ∧
      log = (v7MerkleLeafGWithLog G zk salt payload).2 := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v7IsOracle_leaf_hash_at
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hsalt, hdig, hlog⟩ := hpost zk salt payload zkV sp pp rfl hzk hs hp
  exact ⟨ext, hsalt, hdig, hcs, hlog⟩

/-- Primitive refinement for `MmcsV7::mmcs_compress`. -/
theorem mmcs_compress_v7_refinesG {world : World F} {G : V7ByteOracleFn}
    {zk : Bool} {a b : Digest64}
    {zkV ap bp result : SourceValue F} {before after : Heap F}
    {calls : List (Call F)} {log : List V7Entry}
    (hzk : zkV = boolV7 zk)
    (ha : RepDigest64P before a ap) (hb : RepDigest64P before b bp)
    (ev : ObsFnV7 world G "MmcsV7::mmcs_compress" [zkV, ap, bp] before result after calls log) :
    Heap.Extends before after ∧
      RepDigest64P after (v7MerkleCompressG G zk a b) result ∧
      calls = [] ∧
      log = (v7MerkleCompressGWithLog G zk a b).2 := by
  obtain ⟨hcs, hspec⟩ := ev.oracle_inv v7IsOracle_mmcs_compress
  obtain ⟨ext, -, -, -, hpost⟩ := hspec
  obtain ⟨hdig, hlog⟩ := hpost zk a b zkV ap bp rfl hzk ha hb
  exact ⟨ext, hdig, hcs, hlog⟩

/-- Concrete specialization: lift any `ObsFn` derivation in `w` into `ObsFnV7 w blake2b512KeyedDigest`
given `V7OracleRel blake2b512KeyedDigest` on the three oracle entry points. -/
theorem obsFn_to_obsFnG_v7_blake2b512 {w : World F}
    (horacle : ∀ n args b r a, v7IsOracle n = true →
      EvalFn w n args b r a → ∃ log, V7OracleRel blake2b512KeyedDigest n args b r a log)
    {name : String} {args : List (SourceValue F)} {before after : Heap F}
    {result : SourceValue F} {calls : List (Call F)}
    (h : ObsFn w name args before result after calls) :
    ∃ calls' log, calls'.Sublist calls ∧
      ObsFnV7 w blake2b512KeyedDigest name args before result after calls' log := by
  induction h using ObsFn.rec
    (motive_1 := fun ts ls e b r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧
        ObsExprG w v7IsOracle (V7OracleRel blake2b512KeyedDigest) ts ls e b r a cs' lg)
    (motive_2 := fun ts ls es b vs a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧
        ObsArgsG w v7IsOracle (V7OracleRel blake2b512KeyedDigest) ts ls es b vs a cs' lg)
    (motive_4 := fun ts ls e b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧
        ObsExitG w v7IsOracle (V7OracleRel blake2b512KeyedDigest) ts ls e b tgt r a cs' lg)
    (motive_5 := fun ts ls es b tgt r a cs _ =>
      ∃ cs' lg, cs'.Sublist cs ∧
        ObsArgsExitG w v7IsOracle (V7OracleRel blake2b512KeyedDigest) ts ls es b tgt r a cs' lg) with
  | block _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .block d⟩
  | blockExit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .blockExit d⟩
  | literal => exact ⟨[], [], .slnil, .literal⟩
  | var lookup => exact ⟨[], [], .slnil, .var lookup⟩
  | global lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .global lookup interp d⟩
  | tuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .tuple d⟩
  | array _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .array d⟩
  | «repeat» _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .«repeat» d⟩
  | index _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .index d p⟩
  | slice _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .slice d p⟩
  | builtin _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .builtin d p⟩
  | update _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .update d p⟩
  | record _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .record d⟩
  | member _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .member d p⟩
  | construct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .construct d⟩
  | constructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .constructAs d⟩
  | project _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .project d p⟩
  | letValue _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letValue d₁ matched d₂⟩
  | store _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .store d⟩
  | load _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .load d p⟩
  | hint _ typed ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .hint d typed⟩
  | neg _ p ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .neg d p⟩
  | binary _ _ p ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binary d₁ d₂ p⟩
  | call _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append (s₂.cons_cons _), .call d₁ d₂⟩
  | matchValue _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchValue d₁ selected d₂⟩
  | nil => exact ⟨[], [], .slnil, .nil⟩
  | cons _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .cons d₁ d₂⟩
  | @intro n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : v7IsOracle n with
    | false => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .intro ho prepared d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ ho (ObsFn.intro prepared body).erase
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | @returned n as _ _ _ _ _ _ _ prepared body ih =>
    cases ho : v7IsOracle n with
    | false => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .returned ho prepared d⟩
    | true =>
      obtain ⟨l, hspec⟩ := horacle n as _ _ _ ho (ObsFn.returned prepared body).erase
      exact ⟨[], l, List.nil_sublist _, .oracle ho hspec⟩
  | exit _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exit d⟩
  | exitPayload _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .exitPayload d⟩
  | fromBlock diff _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBlock diff d⟩
  | fromGlobal lookup interp _ ih =>
    obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromGlobal lookup interp d⟩
  | fromTuple _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromTuple d⟩
  | fromArray _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromArray d⟩
  | fromRepeat _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRepeat d⟩
  | fromIndex _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromIndex d⟩
  | fromSlice _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromSlice d⟩
  | fromBuiltin _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromBuiltin d⟩
  | fromUpdate _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromUpdate d⟩
  | fromRecord _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromRecord d⟩
  | fromMember _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMember d⟩
  | fromConstruct _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstruct d⟩
  | fromConstructAs _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromConstructAs d⟩
  | fromProject _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromProject d⟩
  | fromLetValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLetValue d⟩
  | letBody _ matched _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .letBody d₁ matched d₂⟩
  | fromStore _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromStore d⟩
  | fromLoad _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromLoad d⟩
  | fromHint _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromHint d⟩
  | fromNeg _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromNeg d⟩
  | binaryLeft _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .binaryLeft d⟩
  | binaryRight _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .binaryRight d₁ d₂⟩
  | fromCall _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromCall d⟩
  | fromMatchValue _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .fromMatchValue d⟩
  | matchBody _ selected _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .matchBody d₁ selected d₂⟩
  | head _ ih => obtain ⟨c, l, hs, d⟩ := ih; exact ⟨c, l, hs, .head d⟩
  | tail _ _ ih₁ ih₂ =>
    obtain ⟨c₁, l₁, s₁, d₁⟩ := ih₁; obtain ⟨c₂, l₂, s₂, d₂⟩ := ih₂
    exact ⟨_, _, s₁.append s₂, .tail d₁ d₂⟩

/-! ## Section 6: Unconditional Non-Vacuity Witness for Every Oracle `G` -/

private theorem loadValue_snoc_self (h : Heap F) (v : SourceValue F) :
    loadValue (h ++ [v]) (.ptr v.type h.length) = .ok v := by
  simp [loadValue]

/-- For **every** `G : V7ByteOracleFn`, `zk : Bool`, and every valid pair of digests/payloads,
all three Protocol `v7` oracle entry points are realized by `V7OracleRel G` (and hence `ObsFnV7`). -/
theorem v7OracleRel_nonvacuous (world : World F) (G : V7ByteOracleFn) (zk : Bool)
    (roundW ctr : UInt64) (a b : Digest64) (payload : ByteArray) :
    let salt := if zk then ByteArray.mk (Array.replicate zkLeafSaltBytes 0) else ByteArray.empty
    (∃ (before : Heap F) (sV result : SourceValue F) (after : Heap F) (log : V7OracleTrace),
      RepV7SqueezeState before zk roundW a ctr (boolV7 zk) (u64ToV7Val roundW) sV (u64ToV7Val ctr) ∧
      ObsFnV7 world G "TranscriptV7::ch_sample8"
        [boolV7 zk, u64ToV7Val roundW, sV, u64ToV7Val ctr] before result after [] log ∧
      TraceConsistent G log ∧
      log = [((v7SqueezeBatchDomain zk, squeezeMsg roundW a ctr),
              G (v7SqueezeBatchDomain zk, squeezeMsg roundW a ctr))]) ∧
    (∃ (before : Heap F) (sp pp result : SourceValue F) (after : Heap F) (log : V7OracleTrace),
      RepBytesV7 before salt sp ∧ RepBytesV7 before payload pp ∧
      ObsFnV7 world G "PcsV7::leaf_hash_at" [boolV7 zk, sp, pp] before result after [] log ∧
      TraceConsistent G log ∧
      log = [((v7LeafDomain zk, v7LeafInputBytes salt payload),
              G (v7LeafDomain zk, v7LeafInputBytes salt payload))]) ∧
    (∃ (before : Heap F) (ap bp result : SourceValue F) (after : Heap F) (log : V7OracleTrace),
      RepDigest64P before a ap ∧ RepDigest64P before b bp ∧
      ObsFnV7 world G "MmcsV7::mmcs_compress" [boolV7 zk, ap, bp] before result after [] log ∧
      TraceConsistent G log ∧
      log = [((v7NodeDomain zk, a.toBytes ++ b.toBytes),
              G (v7NodeDomain zk, a.toBytes ++ b.toBytes))]) := by
  intro salt
  refine ⟨?_, ?_, ?_⟩
  · -- TranscriptV7::ch_sample8
    let k : V7KeyedInput := (v7SqueezeBatchDomain zk, squeezeMsg roundW a ctr)
    let before : Heap F := [digest64V a]
    let sV : SourceValue F := .ptr (digest64V a).type 0
    let after : Heap F := before ++ [digest64V (G k)]
    let res : SourceValue F := .ptr (digest64V (G k)).type before.length
    have hrepA : RepDigest64P before a sV := loadValue_snoc_self [] (digest64V a)
    have hst : RepV7SqueezeState before zk roundW a ctr (boolV7 zk) (u64ToV7Val roundW) sV (u64ToV7Val ctr) :=
      ⟨rfl, rfl, hrepA, rfl⟩
    have hq : IsV7BatchQuery k := by
      cases zk
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    have hrel : V7OracleRel G "TranscriptV7::ch_sample8"
        [boolV7 zk, u64ToV7Val roundW, sV, u64ToV7Val ctr] before res after [(k, G k)] := by
      refine ⟨Heap.Extends.snoc before _, traceConsistent_singleton G k,
        allV7BatchQueries_singleton hq, Nat.le_refl 1, ?_⟩
      intro zk' r' c' s' zkV' rV' sV' cV' hargs hst'
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨h1, h2, h3, h4⟩ := hargs
      have hzkEq : zk' = zk := boolV7_inj (hst'.1.symm.trans h1.symm)
      have hrEq : r' = roundW := u64ToV7Val_inj (hst'.2.1.symm.trans h2.symm)
      have hsEq : s' = a := repDigest64P_inj (h3.symm ▸ hst'.2.2.1) hrepA
      have hcEq : c' = ctr := u64ToV7Val_inj (hst'.2.2.2.symm.trans h4.symm)
      subst hzkEq hrEq hsEq hcEq
      exact ⟨loadValue_snoc_self before (digest64V (G k)), rfl⟩
    exact ⟨before, sV, res, after, [(k, G k)], hst,
      .oracle v7IsOracle_ch_sample8 hrel, traceConsistent_singleton G k, rfl⟩
  · -- PcsV7::leaf_hash_at
    have hsaltOk : v7LeafSaltOk zk salt = true := by
      cases zk
      · simp [salt, v7LeafSaltOk]
      · simp [salt, v7LeafSaltOk, ByteArray.size, zkLeafSaltBytes]
    let k : V7KeyedInput := (v7LeafDomain zk, v7LeafInputBytes salt payload)
    let h1 : Heap F := [bytesV7 salt]
    let sp : SourceValue F := .ptr (bytesV7 salt).type 0
    let before : Heap F := h1 ++ [bytesV7 payload]
    let pp : SourceValue F := .ptr (bytesV7 payload).type h1.length
    let after : Heap F := before ++ [digest64V (G k)]
    let res : SourceValue F := .ptr (digest64V (G k)).type before.length
    have hrepS : RepBytesV7 before salt sp :=
      repBytesV7_mono (Heap.Extends.snoc h1 _) (loadValue_snoc_self [] (bytesV7 salt))
    have hrepP : RepBytesV7 before payload pp := loadValue_snoc_self h1 (bytesV7 payload)
    have hq : IsV7BatchQuery k := by
      cases zk
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have hrel : V7OracleRel G "PcsV7::leaf_hash_at" [boolV7 zk, sp, pp] before res after [(k, G k)] := by
      refine ⟨Heap.Extends.snoc before _, traceConsistent_singleton G k,
        allV7BatchQueries_singleton hq, Nat.le_refl 1, ?_⟩
      intro zk' s' p' zkV' sp' pp' hargs hzk' hs' hp'
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨h1, h2, h3⟩ := hargs
      have hzkEq : zk' = zk := boolV7_inj (hzk'.symm.trans h1.symm)
      have hsEq : s' = salt := repBytesV7_inj (h2.symm ▸ hs') hrepS
      have hpEq : p' = payload := repBytesV7_inj (h3.symm ▸ hp') hrepP
      subst hzkEq hsEq hpEq
      refine ⟨hsaltOk, ⟨G k, by simp [v7MerkleLeafG, hsaltOk, k], loadValue_snoc_self before _⟩, ?_⟩
      simp [v7MerkleLeafGWithLog, hsaltOk, logMap, v7QueryWithLog, k]
    exact ⟨before, sp, pp, res, after, [(k, G k)], hrepS, hrepP,
      .oracle v7IsOracle_leaf_hash_at hrel, traceConsistent_singleton G k, rfl⟩
  · -- MmcsV7::mmcs_compress
    let k : V7KeyedInput := (v7NodeDomain zk, a.toBytes ++ b.toBytes)
    let h1 : Heap F := [digest64V a]
    let ap : SourceValue F := .ptr (digest64V a).type 0
    let before : Heap F := h1 ++ [digest64V b]
    let bp : SourceValue F := .ptr (digest64V b).type h1.length
    let after : Heap F := before ++ [digest64V (G k)]
    let res : SourceValue F := .ptr (digest64V (G k)).type before.length
    have hrepA : RepDigest64P before a ap :=
      repDigest64P_mono (Heap.Extends.snoc h1 _) (loadValue_snoc_self [] (digest64V a))
    have hrepB : RepDigest64P before b bp := loadValue_snoc_self h1 (digest64V b)
    have hq : IsV7BatchQuery k := by
      cases zk
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hrel : V7OracleRel G "MmcsV7::mmcs_compress" [boolV7 zk, ap, bp] before res after [(k, G k)] := by
      refine ⟨Heap.Extends.snoc before _, traceConsistent_singleton G k,
        allV7BatchQueries_singleton hq, Nat.le_refl 1, ?_⟩
      intro zk' a' b' zkV' ap' bp' hargs hzk' ha' hb'
      simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨h1, h2, h3⟩ := hargs
      have hzkEq : zk' = zk := boolV7_inj (hzk'.symm.trans h1.symm)
      have haEq : a' = a := repDigest64P_inj (h2.symm ▸ ha') hrepA
      have hbEq : b' = b := repDigest64P_inj (h3.symm ▸ hb') hrepB
      subst hzkEq haEq hbEq
      exact ⟨loadValue_snoc_self before _, rfl⟩
    exact ⟨before, ap, bp, res, after, [(k, G k)], hrepA, hrepB,
      .oracle v7IsOracle_mmcs_compress hrel, traceConsistent_singleton G k, rfl⟩

/-! ## Axiom audit fences -/

/-- info: 'Oracle.V7.CompressWrapPureV7G.v7MerkleCompressG_blake2b512' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7MerkleCompressG_blake2b512

/-- info: 'Oracle.V7.CompressWrapPureV7G.v7VerifyBatchGWithLogWith_tracksV7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7VerifyBatchGWithLogWith_tracksV7

/-- info: 'Oracle.V7.CompressWrapPureV7G.obsFnG_v7_log_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms obsFnG_v7_log_length_le

/-- info: 'Oracle.V7.CompressWrapPureV7G.v7OracleRel_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7OracleRel_nonvacuous

end Oracle.V7.CompressWrapPureV7G
