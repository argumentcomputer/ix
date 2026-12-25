import Ix.Cert.Aggr.RecursionPinnedTight
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeakExtract
import CryptixProofs.CertiFRI.P3.ByteLinkPinnedMultiCost

set_option maxRecDepth 8000

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Prefix-conditioned and dependent-setup simultaneous extraction (`Ix.Cert.Aggr.PrefixSim`)

`Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim` proves simultaneous tight straight-line extraction for
a single fixed template `(P, k₀, sys)` and fixed trace `T`, starting from the empty byte-level
oracle log `[]`. In Ix's deployed pipelines, later verifying keys depend on oracle-generated
outputs of earlier key-generation stages:

1. **Dependent 2-stage `aggregation-c` (`MultiStark.FixedIxvmKey.aggregateSourceWithIxvmKeyFromDigest`):**
   `keygenRoot sysV TV` produces `dV`, the plain BLAKE3 digest `hV` of `encodeKey (keyWith kV dV)`
   is computed, `dV` populates the fixed table `prep_cap_values` (`TA`), and `hV` populates
   `DIGEST_0..7` (so `kA`, `sysA`, and `TA` all depend on `(dV, hV)`).
2. **Dependent `n`-stage compression ladder (`MultiStark.StarkShrinkNarrow.FixedHopKey.source`,
   4-hop `lean-tiling2-v1`):** each hop embeds the previous hop's encoded verifying key and its
   plain BLAKE3 digest in fixed tables (`key_values`, `key_digest_outputs`), so `Tᵢ` depends on
   `(d_{i-1}, h_{i-1})` while `(k₀, sys)` stays fixed (at fixed predecessor key byte length).

Both cases are proved in full directly from CertiFRI's exported API, with no `sorry`, no custom
axioms, and no modification to CertiFRI:

* **Two-phase transcript simulation (`simTwoPhase`, `prob_le_twoPhase_hybrid_cost`):**
  When a prefix computation `setup : OracleComp ByteAns K` is *transcript-free* for `sep`
  (`TranscriptFree sep setup`: zero queries of the form `(HashCall.transcript b).input sep`),
  `TranscriptSim.simStep` handles every query of `setup` through `merkleDigest` or `junkDigest`
  alone, independent of the transcript grammar `G`, using at most `1` coordinate query and `0`
  squeeze queries per byte-level query. Simulating `setup` with an arbitrary seed grammar `G₀` and
  then simulating `adv k` with `G k` from the resulting state therefore yields `Reach … (G k)` and
  matches the exact distribution of `afterSetup setup adv` from `[]` (`prob_simTwoPhase`). Merging
  into the ideal field-level oracle gives `hybridLossCost (NP + M) (NP + Q)`.
  Because `(v6BatchInit k).input` begins with the constant 38-byte header
  `"multi-stark/v6" ++ encU64 3 ++ encU64 2 ++ encU64 0`, its `prefixDigest` is independent of
  `k : Key` (`prefixDigest_v6BatchInit`), so `HybridBad` needs no union bound over `k`.
* **Two-phase field-level soundness (`prob_not_goodLogSponge_twoPhase_le_sq`):**
  The collision/freezing event `JointHit` is bounded once over the entire two-phase execution from
  `[]` (using monotonicity of `JointHit` in the step horizon `r`). For the round-by-round flip
  event `SpongeInterpFlips`, conditioning on the prefix outcome `(p, L₁)` via `prob_bind_le` fixes
  `k` and `doomedL k`; because `L₁` contains zero squeeze queries, `prob_hasBadFrom_le_on` charges
  only the continuation's squeeze queries. Thus `prefixSimBound NT SQ NP Q W` charges `NP` once to
  the collision/hybrid terms and zero times to the `2 ^ (-128)` squeeze term.
* **Adaptive fixed traces without `TranscriptFree` (`sim_allTraces_tightWith`,
  `sim_adaptiveTrace_tightWith`):**
  Neither `pinnedGrammarFam` / `pinnedGrammarFamM` nor `doomedAll (sdoomedPinnedFamWith …)`
  depends on `T`. Setting `setup = .pure ()` (`NP = 0`) and choosing the witnessing valid `T`
  (with `fixedTraceOk sys T = true` and `fixedRootQueries starkModel sys T ≤ NT`) inside the
  field-level continuation immediately bounds `∃ T, LogInvalidAcceptedWith … T` for *any*
  computation `E` — including computations whose prefix queries `.v6Batch` transcripts — at the
  exact unchanged `simBound NT SQ Q W`.

## Scope and remaining boundaries (not in this file)

* **Arbitrary transcript-querying prefix that changes `(k₀, sys)`:** `dependentPrefix` requires
  `TranscriptFree .v6Batch setup` when `k₀` or `sys` depends on `setup`'s output. Key generation
  in `aggregation-c` and `FixedHop` only queries `.merkleLeaf`, `.merkleCompress`, `.plain`, and
  `.verifyingKey`, all proved `TranscriptFree .v6Batch`. When only `T` varies (fixed `P, k₀, sys`),
  no `TranscriptFree` hypothesis is required.
* **Multi-arity weak verifier (`multiArity = true`, `qlog = fun _ => 0`):** CertiFRI exports
  `fixedSoundWith` and `extractedValidBytesField_of_goodValidFieldWith` for arbitrary `qlog` only
  for binary folding (`multiArity = false`); `fixedSoundM` and
  `extractedValidBytesFieldM_of_goodValidField` are exported for `qlog = Stark.quotientLog`.
  Accordingly, the `ep1Balanced` and `ep1UltraZk` theorems here are stated at `Stark.quotientLog`.
* **Compact single-proof terminal verifier (`.v6Single`, `verifyCompactSingleBytes`) and `v6-zk`
  hiding proofs:** `simTwoPhase` and `prob_le_twoPhase_hybrid_cost` are already parameterized by
  an arbitrary `sep : DomainSep` (including `.v6Single`), while instantiation against
  `VerifyBytesCompactSingleExtract` and `VerifyBytesZk*` is omitted here to keep imports narrow.

## Main results

* Generic prefix-conditioning & transcript-free helpers: `IsTranscriptQuery`, `TranscriptFree`,
  `transcriptFree_keygenRoot`, `transcriptFree_query_blake3Domain`, `transcriptFree_plainHashQuery`,
  `keygenRootAndPlainDigest`, `StagedHist`, `stagedSetup`, `prob_afterSetup_le_of_prefix`.
* Two-phase hybrid & field-level engines: `prefixSimBound`, `simTwoPhase`,
  `prob_le_twoPhase_hybrid_cost`, `prob_not_goodLogSponge_twoPhase_le_sq`,
  `goodValidFieldWith_of_goodLogSponge`.
* Binary `v6` (`θ = 569 / 1024`, arbitrary `qlog`, strict & weak):
  `verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_allTraces_tightWith`,
  `verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tight{With,}`,
  `verifyBytesPinnedWeak_knowledgeField_v6_569_sim_dependentPrefix_tight`,
  `verifyBytesPinned_knowledgeField_v6_569_sim_allTraces_tightWith`,
  `verifyBytesPinned_knowledgeField_v6_569_sim_adaptiveTrace_tight{With,}`,
  `verifyBytesPinnedWeak_knowledgeField_v6_569_sim_adaptiveTrace_tight`.
* Multi-arity EP1 (`ep1Balanced`, `ep1UltraZk`):
  `verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_sim_{dependentPrefix,adaptiveTrace}_tight`.
* 2-stage dependent keygen (`aggregation-c` / `TA(dV)`):
  `dependentTwoKey_sim_tightWith`, `dependentTwoKey_rootOnly_sim_tightWith`,
  `dependentTwoKey_rootAndPlainDigest_sim_tight`,
  `dependentTwoKey_rootAndPlainDigest_sim_tight_weak`.
* `n`-stage dependent keygen (`FixedHop` 4-hop & general `n`):
  `verifyBytesPinned_knowledgeField_v6_569_sim_staged_tightWith`,
  `verifyBytesPinned_knowledgeField_ep1Balanced_sim_staged_tight`,
  `verifyBytesPinned_knowledgeField_ep1UltraZk_sim_staged_tight`. -/

namespace Ix.Cert.Aggr.PrefixSim

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionPinnedTight
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.MerkleRO
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.PcsRbr Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink
  Cryptix.CertiFRI.P3.ByteLinkHybrid Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
  Cryptix.CertiFRI.P3.ByteTranscript Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.IdealCoords
  Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.PinnedWalkFamily Cryptix.CertiFRI.P3.PinnedWalkMulti
  Cryptix.CertiFRI.P3.ChainCoupling Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractMulti Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractField
  Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim
  Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Polynomial

/-! ## 1. Generic `OracleComp` prefix conditioning and simulation helpers -/

section Generic

variable {X : Type} {Y : X → Type} [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]

omit [∀ x, Nonempty (Y x)] in
/-- Conditioning `afterSetup setup adv` on the output and log of `setup`. -/
theorem prob_afterSetup_eq_expect {K A : Type} (setup : OracleComp Y K)
    (adv : K → OracleComp Y A) (E : K × A → Log Y → Prop) (l : Log Y) :
    prob E (afterSetup setup adv) l =
      expect (fun k s => prob (fun a l' => E (k, a) l') (adv k) s) setup l := by
  unfold afterSetup
  rw [prob_bind]
  refine expect_congr_of_outcome fun k s _ => ?_
  exact prob_bind_pure E (adv k) (fun a => (k, a)) s

/-- A uniform probability bound over every reachable outcome `(k, s)` of `setup` lifts to
`afterSetup setup adv`. -/
theorem prob_afterSetup_le_of_prefix {K A : Type} (setup : OracleComp Y K)
    (adv : K → OracleComp Y A) (E : K × A → Log Y → Prop) {l : Log Y} {r : ℝ}
    (h : ∀ k s, Outcome setup l k s → prob (fun a l' => E (k, a) l') (adv k) s ≤ r) :
    prob E (afterSetup setup adv) l ≤ r := by
  rw [prob_afterSetup_eq_expect]
  exact expect_le_of_outcome h

/-- Union bound over `Fin n`. -/
theorem prob_exists_fin_le {n : ℕ} {α : Type} (E : Fin n → α → Log Y → Prop)
    (c : OracleComp Y α) (l : Log Y) {r : Fin n → ℝ} (h : ∀ i, prob (E i) c l ≤ r i) :
    prob (fun a l' => ∃ i : Fin n, E i a l') c l ≤ ∑ i : Fin n, r i :=
  prob_exists_key_le E c l h

end Generic

/-- A computation with `QueryBoundOn P 0` never appends a query satisfying `P` to the log. -/
theorem noQuery_of_outcome_queryBoundOn_zero {X : Type} {Y : X → Type} [DecidableEq X]
    {P : X → Prop} {α : Type} :
    ∀ {c : OracleComp Y α} {l l' : Log Y} {a : α},
      c.QueryBoundOn P 0 → Outcome c l a l' → (∀ e ∈ l, ¬ P e.1) → ∀ e ∈ l', ¬ P e.1
  | .pure _, _, _, _, _, h, hl => by
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp h
    exact hl
  | .queryBind x k, l, l', a, hqb, h, hl => by
    cases hx : l.dlookup x with
    | some y =>
      have hnx : ¬ P x := fun hpx => by
        obtain ⟨m, hm, -⟩ := (hqb y).1 hpx
        omega
      exact noQuery_of_outcome_queryBoundOn_zero ((hqb y).2 hnx)
        ((outcome_queryBind_of_lookup hx k a l').mp h) hl
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l').mp h
      have hnx : ¬ P x := fun hpx => by
        obtain ⟨m, hm, -⟩ := (hqb y).1 hpx
        omega
      refine noQuery_of_outcome_queryBoundOn_zero ((hqb y).2 hnx) hy fun e he => ?_
      rcases List.mem_append.mp he with he | he
      · exact hl e he
      · rw [List.mem_singleton] at he
        exact he ▸ hnx

/-- `merge` distributes over `bind`. -/
theorem merge_bind {X' : Type} {Y' : X' → Type} {n : X' → ℕ} {B : (x : X') → Fin (n x) → Type}
    {α β : Type} (e : ∀ x, Y' x ≃ ∀ i, B x i) (c : OracleComp (SplitAns B) α)
    (g : α → OracleComp (SplitAns B) β) :
    merge e (c.bind g) = (merge e c).bind fun a => merge e (g a) := by
  induction c with
  | pure a => rfl
  | queryBind p k ih =>
    change OracleComp.queryBind p.1 (fun y => merge e ((k (e p.1 y p.2)).bind g)) =
      OracleComp.queryBind p.1 (fun y => (merge e (k (e p.1 y p.2))).bind fun a => merge e (g a))
    congr 1
    funext y
    exact ih (e p.1 y p.2)

/-- `QueryBound` for `simulate` when the simulated computation never makes a query in `P` and the
simulator spends at most `1` real query on every query outside `P`. -/
theorem queryBound_simulate_of_boundOn_zero {X X' : Type} {Y : X → Type} {Y' : X' → Type}
    [∀ x, Nonempty (Y x)] {σ α : Type} {P : X → Prop}
    {sim : σ → (x : X) → OracleComp Y' (Y x × σ)}
    (hsim : ∀ s x, ¬ P x → (sim s x).QueryBound 1) :
    ∀ {c : OracleComp Y α} {n : ℕ} (s : σ),
      c.QueryBound n → c.QueryBoundOn P 0 → (simulate sim c s).QueryBound n
  | .pure _, _, _, _, _ => trivial
  | .queryBind _ _, 0, _, hqb, _ => hqb.elim
  | .queryBind x k, n + 1, s, hqb, h0 => by
    have hnx : ¬ P x := fun hpx => by
      obtain ⟨m, hm, -⟩ := (h0 Classical.ofNonempty).1 hpx
      omega
    rw [simulate_queryBind]
    exact ((hsim s x hnx).bind fun p =>
      queryBound_simulate_of_boundOn_zero hsim p.2 (hqb p.1) ((h0 p.1).2 hnx)).mono (by omega)

/-- `QueryBoundOn P' 0` for `simulate` when the simulated computation never makes a query in `P`
and the simulator never makes a query in `P'` on queries outside `P`. -/
theorem queryBoundOn_simulate_of_boundOn_zero {X X' : Type} {Y : X → Type} {Y' : X' → Type}
    [∀ x, Nonempty (Y x)] {σ α : Type} {P : X → Prop} {P' : X' → Prop}
    {sim : σ → (x : X) → OracleComp Y' (Y x × σ)}
    (hsim : ∀ s x, ¬ P x → (sim s x).QueryBoundOn P' 0) :
    ∀ {c : OracleComp Y α} (s : σ),
      c.QueryBoundOn P 0 → (simulate sim c s).QueryBoundOn P' 0
  | .pure _, _, _ => trivial
  | .queryBind x k, s, h0 => by
    have hnx : ¬ P x := fun hpx => by
      obtain ⟨m, hm, -⟩ := (h0 Classical.ofNonempty).1 hpx
      omega
    rw [simulate_queryBind]
    exact (hsim s x hnx).bind fun p =>
      queryBoundOn_simulate_of_boundOn_zero hsim p.2 ((h0 p.1).2 hnx)

/-! ## 2. Transcript-free byte-level computations and staged dependent setups -/

/-- The keyed input `x` is a Fiat–Shamir transcript query under domain separation `sep`. -/
def IsTranscriptQuery (sep : DomainSep) (x : DomainSep.KeyedInput) : Prop :=
  ∃ b : ByteArray, x = (HashCall.transcript b).input sep

/-- A byte-level oracle computation is transcript-free for `sep` when it never invokes a
transcript hash under `sep`. -/
def TranscriptFree {α : Type} (sep : DomainSep) (c : OracleComp ByteAns α) : Prop :=
  c.QueryBoundOn (IsTranscriptQuery sep) 0

theorem not_isTranscriptQuery_of_contextKey_ne {sep : DomainSep} {x : DomainSep.KeyedInput}
    (h : x.contextKey ≠ sep.transcriptKey) : ¬ IsTranscriptQuery sep x := by
  rintro ⟨b, rfl⟩
  exact h rfl

theorem not_isTranscriptQuery_leaf (sep : DomainSep) (row : Array Goldilocks) :
    ¬ IsTranscriptQuery sep ((HashCall.leaf row).input sep) := by
  rintro ⟨b, hb⟩
  cases HashCall.input_injective sep hb

theorem not_isTranscriptQuery_node (sep : DomainSep) (a b : Digest) :
    ¬ IsTranscriptQuery sep ((HashCall.node a b).input sep) := by
  rintro ⟨bs, hbs⟩
  cases HashCall.input_injective sep hbs

theorem transcriptFree_pure {α : Type} (sep : DomainSep) (a : α) :
    TranscriptFree sep (.pure a : OracleComp ByteAns α) :=
  queryBoundOn_pure a 0

theorem transcriptFree_bind {α β : Type} {sep : DomainSep} {c : OracleComp ByteAns α}
    {g : α → OracleComp ByteAns β} (hc : TranscriptFree sep c)
    (hg : ∀ a, TranscriptFree sep (g a)) : TranscriptFree sep (c.bind g) :=
  hc.bind hg

theorem transcriptFree_afterSetup {K A : Type} {sep : DomainSep} {setup : OracleComp ByteAns K}
    {adv : K → OracleComp ByteAns A} (hS : TranscriptFree sep setup)
    (hA : ∀ k, TranscriptFree sep (adv k)) : TranscriptFree sep (afterSetup setup adv) :=
  hS.bind fun k => (hA k).bind fun _ => queryBoundOn_pure _ 0

theorem transcriptFree_pairSetup {K₁ K₂ : Type} {sep : DomainSep} {s₁ : OracleComp ByteAns K₁}
    {s₂ : OracleComp ByteAns K₂} (h₁ : TranscriptFree sep s₁) (h₂ : TranscriptFree sep s₂) :
    TranscriptFree sep (pairSetup s₁ s₂) :=
  h₁.bind fun _ => h₂.bind fun _ => queryBoundOn_pure _ 0

theorem transcriptFree_query_of_not {sep : DomainSep} {x : DomainSep.KeyedInput}
    (hx : ¬ IsTranscriptQuery sep x) : TranscriptFree sep (query x : OracleComp ByteAns Digest) :=
  queryBoundOn_query_of_not hx

theorem transcriptFree_query_of_contextKey_ne {sep : DomainSep} {x : DomainSep.KeyedInput}
    (hx : x.contextKey ≠ sep.transcriptKey) :
    TranscriptFree sep (query x : OracleComp ByteAns Digest) :=
  transcriptFree_query_of_not (not_isTranscriptQuery_of_contextKey_ne hx)

/-- Any query under a `Blake3Domain` other than `.transcriptBatch` is transcript-free for
`.v6Batch` (covering `.plain`, `.merkleLeaf`, `.merkleCompress`, `.transcriptSingle`,
`.verifyingKey`, and all five `v6-zk` domains). -/
theorem transcriptFree_query_blake3Domain (d : Blake3Domain) (hd : d ≠ .transcriptBatch)
    (payload : ByteArray) :
    TranscriptFree .v6Batch
      (query ⟨d.keyWords, d.domainFlags, payload⟩ : OracleComp ByteAns Digest) :=
  transcriptFree_query_of_contextKey_ne fun h =>
    hd (Blake3Domain.keyWords_injective h)

/-- Plain unkeyed BLAKE3 query in the byte-level oracle (modeling `Blake3.Pure.hash` on encoded
verifying keys in `MultiStark.FixedIxvmKey` and `FixedHopKey`). -/
def plainHashQuery (payload : ByteArray) : OracleComp ByteAns Digest :=
  query (DomainSep.plainInput payload)

theorem queryBound_plainHashQuery (payload : ByteArray) :
    (plainHashQuery payload).QueryBound 1 :=
  queryBound_query _

theorem transcriptFree_plainHashQuery (payload : ByteArray) :
    TranscriptFree .v6Batch (plainHashQuery payload) :=
  transcriptFree_query_blake3Domain .plain (by decide) payload

/-- Key-generation Merkle root computation is transcript-free for `sep`. -/
theorem transcriptFree_merkleRootComp (sep : DomainSep) (ms : List (Merkle.Matrix Goldilocks)) :
    TranscriptFree sep (merkleRootComp (byteIface sep) ms) :=
  queryBoundOn_nodeFromComp (byteIface sep) (not_isTranscriptQuery_leaf sep)
    (not_isTranscriptQuery_node sep) ms _ 0 0

/-- `keygenRoot sys T` is transcript-free for `.v6Batch`. -/
theorem transcriptFree_keygenRoot (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    TranscriptFree .v6Batch (keygenRoot sys T) :=
  transcriptFree_merkleRootComp .v6Batch (fixedMatsF starkModel sys T)

/-- Stage-1 key generation computing both the fixed-trace Merkle root `d` and the plain BLAKE3
digest of `encodeKey (keyWith k₀ d)`. -/
noncomputable def keygenRootAndPlainDigest (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) : OracleComp ByteAns (Digest × Digest) :=
  (keygenRoot sys T).bind fun d =>
    (plainHashQuery (encodeKey (keyWith k₀ d))).bind fun h => .pure (d, h)

theorem queryBound_keygenRootAndPlainDigest (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    (keygenRootAndPlainDigest k₀ sys T).QueryBound (fixedRootQueries starkModel sys T + 1) :=
  (queryBound_keygenRootComp .v6Batch sys T).bind fun d =>
    queryBound_bind_pure (queryBound_plainHashQuery (encodeKey (keyWith k₀ d))) _

theorem transcriptFree_keygenRootAndPlainDigest (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) :
    TranscriptFree .v6Batch (keygenRootAndPlainDigest k₀ sys T) :=
  (transcriptFree_keygenRoot sys T).bind fun d =>
    (transcriptFree_plainHashQuery (encodeKey (keyWith k₀ d))).bind fun _ => queryBoundOn_pure _ 0

/-- History tuple of the first `n` stages of a dependent setup with stage outputs `V i`. -/
def StagedHist (V : ℕ → Type) : ℕ → Type
  | 0 => Unit
  | i + 1 => StagedHist V i × V i

/-- Prefix of a staged history before stage `i` (`i ≤ n`). -/
def StagedHist.take {V : ℕ → Type} : ∀ (n i : ℕ), i ≤ n → StagedHist V n → StagedHist V i
  | 0, 0, _, h => h
  | 0, _ + 1, hi, _ => absurd hi (by omega)
  | n + 1, i, hi, p =>
    if he : i = n + 1 then he ▸ p
    else StagedHist.take n i (by omega) p.1

/-- Output of stage `i` inside an `n`-stage history. -/
def StagedHist.get {V : ℕ → Type} {n : ℕ} (p : StagedHist V n) (i : Fin n) : V i.val :=
  (StagedHist.take n (i.val + 1) i.isLt p).2

/-- Run `n` sequential dependent setup stages, where stage `i` receives the history of stages
`0, …, i - 1` and outputs `V i`. -/
def stagedSetup {V : ℕ → Type} (step : ∀ i : ℕ, StagedHist V i → OracleComp ByteAns (V i)) :
    (n : ℕ) → OracleComp ByteAns (StagedHist V n)
  | 0 => .pure ()
  | i + 1 => (stagedSetup step i).bind fun h => (step i h).bind fun v => .pure (h, v)

theorem queryBound_stagedSetup {V : ℕ → Type}
    {step : ∀ i : ℕ, StagedHist V i → OracleComp ByteAns (V i)} {ns : ℕ → ℕ}
    (hstep : ∀ i h, (step i h).QueryBound (ns i)) :
    ∀ n : ℕ, (stagedSetup step n).QueryBound (∑ i ∈ Finset.range n, ns i)
  | 0 => by simp only [stagedSetup, Finset.range_zero, Finset.sum_empty]; exact queryBound_pure _ 0
  | n + 1 => by
    rw [stagedSetup, Finset.sum_range_succ]
    exact (queryBound_stagedSetup hstep n).bind fun h => queryBound_bind_pure (hstep n h) _

theorem transcriptFree_stagedSetup {V : ℕ → Type} {sep : DomainSep}
    {step : ∀ i : ℕ, StagedHist V i → OracleComp ByteAns (V i)}
    (hstep : ∀ i h, TranscriptFree sep (step i h)) :
    ∀ n : ℕ, TranscriptFree sep (stagedSetup step n)
  | 0 => transcriptFree_pure sep ()
  | n + 1 =>
    (transcriptFree_stagedSetup hstep n).bind fun h =>
      (hstep n h).bind fun _ => queryBoundOn_pure _ 0

/-- Standard `n`-stage dependent keygen step: compute both the Merkle root `dᵢ` of `T i h` and
the plain BLAKE3 digest `hᵢ` of `encodeKey (keyWith (k₀ i h) dᵢ)`. -/
noncomputable def stagedKeygenStep
    (k₀ : ∀ i, StagedHist (fun _ => Digest × Digest) i → Key)
    (sys : ∀ i, StagedHist (fun _ => Digest × Digest) i → System Goldilocks Digest)
    (T : ∀ i, StagedHist (fun _ => Digest × Digest) i → FixedTrace Goldilocks)
    (i : ℕ) (h : StagedHist (fun _ => Digest × Digest) i) :
    OracleComp ByteAns (Digest × Digest) :=
  keygenRootAndPlainDigest (k₀ i h) (sys i h) (T i h)

/-! ## 3. Universal `v6BatchInit` prefix digest and `prefixSimBound` -/

/-- The constant 32-byte prefix digest of `(v6BatchInit k).input`, shared by every `k : Key`. -/
noncomputable def v6BatchInitPrefixDigest : Digest :=
  prefixDigest (v6BatchInit default).input

private theorem prefixDigest_eq_of_take_eq {b₁ b₂ : ByteArray}
    (h : b₁.data.toList.take 32 = b₂.data.toList.take 32) :
    prefixDigest b₁ = prefixDigest b₂ := by
  classical
  have hiff : ∀ d : Digest, (∃ rest, b₁ = d.toBytes ++ rest) ↔ (∃ rest, b₂ = d.toBytes ++ rest) := by
    intro d
    have hd : d.toBytes.data.toList.length = 32 := by
      have := digest_toBytes_size d
      simpa using this
    constructor <;> rintro ⟨rest, hr⟩
    · refine ⟨⟨(b₂.data.toList.drop 32).toArray⟩, ?_⟩
      apply ByteArray.ext
      apply Array.ext'
      rw [ByteArray.data_append, Array.toList_append]
      have htake : b₁.data.toList.take 32 = d.toBytes.data.toList := by
        rw [hr, ByteArray.data_append, Array.toList_append, List.take_left' hd]
      rw [← htake, h, List.take_append_drop]
    · refine ⟨⟨(b₁.data.toList.drop 32).toArray⟩, ?_⟩
      apply ByteArray.ext
      apply Array.ext'
      rw [ByteArray.data_append, Array.toList_append]
      have htake : b₂.data.toList.take 32 = d.toBytes.data.toList := by
        rw [hr, ByteArray.data_append, Array.toList_append, List.take_left' hd]
      rw [← htake, ← h, List.take_append_drop]
  have hspec : ∀ (b : ByteArray) (d : Digest) (rest : ByteArray),
      b = d.toBytes ++ rest → prefixDigest b = d := by
    intro b d rest hb
    unfold prefixDigest
    have hex : ∃ (d' : Digest) (r' : ByteArray), b = d'.toBytes ++ r' := ⟨d, rest, hb⟩
    simp only [hex, ↓reduceDIte]
    obtain ⟨r', hr'⟩ := Classical.choose_spec hex
    exact DomainSep.digest_toBytes_injective
      (byteArray_append_inj (hr'.symm.trans hb) (by rw [digest_toBytes_size, digest_toBytes_size])).1
  by_cases hx : ∃ (d : Digest) (rest : ByteArray), b₁ = d.toBytes ++ rest
  · obtain ⟨d, r1, hr1⟩ := hx
    obtain ⟨r2, hr2⟩ := (hiff d).mp ⟨r1, hr1⟩
    rw [hspec b₁ d r1 hr1, hspec b₂ d r2 hr2]
  · have hx2 : ¬ ∃ (d : Digest) (rest : ByteArray), b₂ = d.toBytes ++ rest := fun ⟨d, r2, hr2⟩ =>
      hx ⟨d, (hiff d).mpr ⟨r2, hr2⟩⟩
    unfold prefixDigest
    simp only [hx, hx2, ↓reduceDIte]

private theorem v6BatchInit_input_eq (k : Key) :
    ∃ rest : ByteArray, (v6BatchInit k).input =
      ("multi-stark/v6".toUTF8 ++
        ⟨(encU64 3 ++ encU64 2 ++ encU64 0).toArray⟩) ++ rest := by
  let r0 : List UInt8 :=
    encU64 1 ++ encU64 k.params.logBlowup ++
      encU64 k.params.capHeight ++ encU64 k.params.logFinalPolyLen ++
      encU64 k.params.maxLogArity ++ encU64 k.params.numQueries ++
      encU64 k.params.commitPowBits ++ encU64 k.params.queryPowBits ++
      (if k.params.stage1Pinning then encU64 1 else [])
  have hr0 :
      encU64 3 ++ encU64 2 ++ encU64 0 ++ encU64 1 ++ encU64 k.params.logBlowup ++
        encU64 k.params.capHeight ++ encU64 k.params.logFinalPolyLen ++
        encU64 k.params.maxLogArity ++ encU64 k.params.numQueries ++
        encU64 k.params.commitPowBits ++ encU64 k.params.queryPowBits ++
        (if k.params.stage1Pinning then encU64 1 else []) =
      (encU64 3 ++ encU64 2 ++ encU64 0) ++ r0 := by
    simp only [r0, List.append_assoc]
  have hobs : ∀ (s : ChallengerState) (os : List (Observation Goldilocks GoldilocksExt3 Digest)),
      ∃ r, (challenger3V6Batch.observeAll s os).input = s.input ++ r := by
    intro s os
    induction os generalizing s with
    | nil => exact ⟨ByteArray.empty, by simp [Challenger.observeAll]⟩
    | cons o os ih =>
      obtain ⟨r, hr⟩ := ih (challenger3V6Batch.observe s o)
      have ho : ∃ ro, (challenger3V6Batch.observe s o).input = s.input ++ ro := by
        cases o <;> exact ⟨_, rfl⟩
      obtain ⟨ro, hro⟩ := ho
      exact ⟨ro ++ r, by
        simpa [Challenger.observeAll, List.foldl_cons, hro, ByteArray.append_assoc] using hr⟩
  obtain ⟨r1, hr1⟩ := hobs (ChallengerState.new (v6Seed k.params))
    [observeNat 3, observeNat 2, .digest k.vkDigest]
  refine ⟨⟨(encU64 1 ++ encU64 k.params.logBlowup ++
        encU64 k.params.capHeight ++ encU64 k.params.logFinalPolyLen ++
        encU64 k.params.maxLogArity ++ encU64 k.params.numQueries ++
        encU64 k.params.commitPowBits ++ encU64 k.params.queryPowBits ++
        (if k.params.stage1Pinning then encU64 1 else [])).toArray⟩ ++ r1, ?_⟩
  unfold v6BatchInit
  rw [hr1]
  apply ByteArray.ext
  apply Array.ext'
  change (v6Seed k.params ++ r1).data.toList = _
  unfold v6Seed
  rw [hr0]
  simp only [r0, ByteArray.data_append, Array.toList_append, List.append_assoc]

/-- `prefixDigest (v6BatchInit k).input` does not depend on `k : Key`, because `v6Seed` begins
with the constant 38-byte header `"multi-stark/v6" ++ encU64 3 ++ encU64 2 ++ encU64 0`. -/
theorem prefixDigest_v6BatchInit (k : Key) :
    prefixDigest (v6BatchInit k).input = v6BatchInitPrefixDigest := by
  let hdr : ByteArray := "multi-stark/v6".toUTF8 ++ ⟨(encU64 3 ++ encU64 2 ++ encU64 0).toArray⟩
  have hhdr : hdr.data.toList.length = 38 := by decide
  have h32 : 32 ≤ hdr.data.toList.length := by rw [hhdr]; decide
  obtain ⟨rk, hrk⟩ := v6BatchInit_input_eq k
  obtain ⟨rd, hrd⟩ := v6BatchInit_input_eq default
  have htk : (v6BatchInit k).input.data.toList.take 32 = hdr.data.toList.take 32 := by
    rw [hrk, ByteArray.data_append, Array.toList_append, List.take_append_of_le_length h32]
  have htd : (v6BatchInit default).input.data.toList.take 32 = hdr.data.toList.take 32 := by
    rw [hrd, ByteArray.data_append, Array.toList_append, List.take_append_of_le_length h32]
  exact prefixDigest_eq_of_take_eq (htk.trans htd.symm)

/-- Simultaneous tight extraction error after a transcript-free prefix of at most `NP` queries,
followed by a continuation with at most `Q` queries and transcript load at most `W`. Because the
prefix makes zero transcript queries, `NP` enters only the collision and hybrid terms (not the
`2 ^ (-128)` squeeze term) and contributes `1` ideal query per prefix query. -/
noncomputable def prefixSimBound (NT SQ NP Q W : ℕ) : ℝ :=
  ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 +
    3 * ((NP + W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost (NP + W + Q * 9) (NP + Q)

theorem prefixSimBound_nonneg (NT SQ NP Q W : ℕ) : 0 ≤ prefixSimBound NT SQ NP Q W :=
  add_nonneg (add_nonneg (by positivity) (by positivity)) (hybridLossCost_nonneg _ _)

theorem prefixSimBound_zero_prefix (NT SQ Q W : ℕ) :
    prefixSimBound NT SQ 0 Q W = simBound NT SQ Q W := by
  simp [prefixSimBound, simBound]

theorem prefixSimBound_le_simBound (NT SQ NP Q W : ℕ) :
    prefixSimBound NT SQ NP Q W ≤ simBound NT SQ (NP + Q) W := by
  unfold prefixSimBound simBound
  have h1 : ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 ≤ ((5 * (NP + Q) + SQ : ℕ) : ℝ) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  have h2 : 3 * ((NP + W + Q * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 ≤
      3 * ((W + (NP + Q) * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
    have : ((NP + W + Q * 9 + SQ + NT : ℕ) : ℝ) ≤ ((W + (NP + Q) * 9 + SQ + NT : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    gcongr
  have h3 := Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost_mono
    (show NP + W + Q * 9 ≤ W + (NP + Q) * 9 by omega) (NP + Q)
  linarith

theorem transcriptLoad_mono_cap (sep : DomainSep) {B₁ B₂ : ℕ} (h : B₁ ≤ B₂)
    (x : DomainSep.KeyedInput) : transcriptLoad sep B₁ x ≤ transcriptLoad sep B₂ x := by
  unfold transcriptLoad
  split_ifs
  · exact min_le_min_left _ h
  · exact le_rfl

theorem prefixSimBound_mono {NT₁ NT₂ SQ₁ SQ₂ NP₁ NP₂ Q₁ Q₂ W₁ W₂ : ℕ}
    (hNT : NT₁ ≤ NT₂) (hSQ : SQ₁ ≤ SQ₂) (hNP : NP₁ ≤ NP₂) (hQ : Q₁ ≤ Q₂) (hW : W₁ ≤ W₂) :
    prefixSimBound NT₁ SQ₁ NP₁ Q₁ W₁ ≤ prefixSimBound NT₂ SQ₂ NP₂ Q₂ W₂ := by
  unfold prefixSimBound
  have h1 : ((5 * Q₁ + SQ₁ : ℕ) : ℝ) / 2 ^ 128 ≤ ((5 * Q₂ + SQ₂ : ℕ) : ℝ) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  have h2 : 3 * ((NP₁ + W₁ + Q₁ * 9 + SQ₁ + NT₁ : ℕ) : ℝ) ^ 2 / 2 ^ 257 ≤
      3 * ((NP₂ + W₂ + Q₂ * 9 + SQ₂ + NT₂ : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
    have : ((NP₁ + W₁ + Q₁ * 9 + SQ₁ + NT₁ : ℕ) : ℝ) ≤
        ((NP₂ + W₂ + Q₂ * 9 + SQ₂ + NT₂ : ℕ) : ℝ) := by exact_mod_cast (by omega)
    gcongr
  have h3 := (Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost_mono
    (show NP₁ + W₁ + Q₁ * 9 ≤ NP₂ + W₂ + Q₂ * 9 by omega) (NP₁ + Q₁)).trans
    (hybridLossCost_mono_right (NP₂ + W₂ + Q₂ * 9) (show NP₁ + Q₁ ≤ NP₂ + Q₂ by omega))
  linarith

/-! ## 4. Two-phase transcript simulation and ideal `GoodLogSponge` bound -/

section TwoPhaseSim

variable {fslots slots : ℕ} [NeZero fslots] [NeZero slots]

theorem transcriptP_eq_none_of_not {sep : DomainSep} {x : DomainSep.KeyedInput}
    (hx : ¬ IsTranscriptQuery sep x) : transcriptP sep x = none := by
  unfold IsTranscriptQuery at hx
  unfold transcriptP
  simp only [hx, ↓reduceDIte]

theorem simStep_eq_of_not_transcript (W : Digest ≃ (Fin 4 → UInt64)) {sep : DomainSep}
    (G₁ G₂ : Grammar) (s₀ : Digest) (st : St fslots slots) {x : DomainSep.KeyedInput}
    (hx : ¬ IsTranscriptQuery sep x) :
    simStep W sep G₁ s₀ st x = simStep W sep G₂ s₀ st x := by
  unfold simStep
  rw [transcriptP_eq_none_of_not hx]

theorem queryBound_simStep_of_not_transcript (W : Digest ≃ (Fin 4 → UInt64)) {sep : DomainSep}
    (G : Grammar) (s₀ : Digest) (st : St fslots slots) {x : DomainSep.KeyedInput}
    (hx : ¬ IsTranscriptQuery sep x) : (simStep W sep G s₀ st x).QueryBound 1 := by
  unfold simStep
  cases h : merkleQ sep x with
  | some q => exact queryBound_merkle q st
  | none =>
    rw [transcriptP_eq_none_of_not hx]
    exact queryBound_junk st

theorem queryBoundOn_simStep_of_not_transcript (W : Digest ≃ (Fin 4 → UInt64)) {sep : DomainSep}
    (G : Grammar) (s₀ : Digest) (st : St fslots slots) {x : DomainSep.KeyedInput}
    (hx : ¬ IsTranscriptQuery sep x) :
    (simStep W sep G s₀ st x).QueryBoundOn (SqCoord (fslots := fslots) (slots := slots)) 0 := by
  unfold simStep
  cases h : merkleQ sep x with
  | some q => exact queryBoundOn_merkle q st
  | none =>
    rw [transcriptP_eq_none_of_not hx]
    exact queryBoundOn_junk st

/-- Simulating a transcript-free computation under grammar `G₀` preserves `Reach` under *any*
grammar `G`, because `simStep` never inspects the grammar on non-transcript queries. -/
theorem reach_of_simulate_transcriptFree {W : Digest ≃ (Fin 4 → UInt64)} {sep : DomainSep}
    {G₀ G : Grammar} {s₀ : Digest} {α : Type} :
    ∀ {c : OracleComp ByteAns α} {l₀ l₁ : Log ByteAns} {st₀ st₁ : St fslots slots}
      {l'₀ l'₁ : CLog fslots slots} {a : α},
      TranscriptFree sep c → Reach W sep G s₀ l₀ st₀ l'₀ →
      Outcome (simulate (memo fun st _ x => simStep W sep G₀ s₀ st x) c (st₀, l₀)) l'₀
        (a, (st₁, l₁)) l'₁ →
      Outcome c l₀ a l₁ ∧ Reach W sep G s₀ l₁ st₁ l'₁
  | .pure _, _, _, _, _, _, _, _, _, hreach, h => by
    obtain ⟨hp, rfl⟩ := outcome_pure.mp h
    obtain ⟨rfl, hs⟩ := Prod.mk.inj hp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    exact ⟨⟨rfl, rfl⟩, hreach⟩
  | .queryBind x k, l₀, l₁, st₀, st₁, l'₀, l'₁, a, hfree, hreach, h => by
    have hnx : ¬ IsTranscriptQuery sep x := fun hpx => by
      obtain ⟨m, hm, -⟩ := (hfree (default : Digest)).1 hpx
      omega
    rw [simulate_queryBind] at h
    obtain ⟨p, l'₂, hp, hk⟩ := outcome_bind.mp h
    cases hx : l₀.dlookup x with
    | some y =>
      rw [memo_of_lookup _ hx] at hp
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp hp
      obtain ⟨hout, hr⟩ := reach_of_simulate_transcriptFree ((hfree y).2 hnx) hreach hk
      exact ⟨(outcome_queryBind_of_lookup hx k a l₁).mpr hout, hr⟩
    | none =>
      rw [memo_of_fresh _ hx] at hp
      obtain ⟨q, l'm, hq, hp'⟩ := outcome_bind.mp hp
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp hp'
      rw [simStep_eq_of_not_transcript W G₀ G s₀ st₀ hnx] at hq
      obtain ⟨hout, hr⟩ := reach_of_simulate_transcriptFree ((hfree q.1).2 hnx)
        (Reach.step hreach hx hq) hk
      exact ⟨(outcome_queryBind_of_fresh hx k a l₁).mpr ⟨q.1, hout⟩, hr⟩

/-- `SimInv` for the memoized `TranscriptSim` step of any grammar `G`. -/
theorem simInv_of_grammar (W : Digest ≃ (Fin 4 → UInt64)) (sep : DomainSep) (G : Grammar)
    (s₀ : Digest) :
    SimInv (memo fun (st : St fslots slots) _ x => simStep W sep G s₀ st x)
      fun l p l' => p.2 = l ∧ Reach W sep G s₀ l p.1 l' :=
  simInv_memo (fun _ _ _ _ hr hx _ _ hq => .step hr hx hq) fun _ _ _ _ hr _ h => by
    rw [← hr.clog]
    exact unifFrom_simStep W sep G s₀ _ _ h

/-- Prefix phase of the two-phase coordinate-oracle simulation. -/
noncomputable def simPrefix {K : Type} (sep : DomainSep) (G₀ : Grammar) (s₀ : Digest)
    (setup : OracleComp ByteAns K) :
    OracleComp (CA fslots slots) (K × (St fslots slots × Log ByteAns)) :=
  simulate (memo fun st _ x => simStep DigestWords.digestWords sep G₀ s₀ st x) setup (St.init, [])

/-- Continuation phase of the two-phase coordinate-oracle simulation, switching to `G k`. -/
noncomputable def simCont {A : Type} (sep : DomainSep) (G : Grammar) (s₀ : Digest)
    (adv : OracleComp ByteAns A) (p : St fslots slots × Log ByteAns) :
    OracleComp (CA fslots slots) (A × (St fslots slots × Log ByteAns)) :=
  simulate (memo fun st _ x => simStep DigestWords.digestWords sep G s₀ st x) adv p

/-- Two-phase coordinate-oracle simulation of `afterSetup setup adv`: `setup` is simulated with
`G₀` and `adv k` continues from the same state and byte-level log with `G k`. -/
noncomputable def simTwoPhase {K A : Type} (sep : DomainSep) (G₀ : Grammar) (G : K → Grammar)
    (s₀ : Digest) (setup : OracleComp ByteAns K) (adv : K → OracleComp ByteAns A) :
    OracleComp (CA fslots slots) ((K × A) × (St fslots slots × Log ByteAns)) :=
  (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup).bind fun p =>
    (simCont (fslots := fslots) (slots := slots) sep (G p.1) s₀ (adv p.1) p.2).bind fun q =>
      .pure ((p.1, q.1), q.2)

theorem queryBound_simPrefix {K : Type} {sep : DomainSep} {G₀ : Grammar} {s₀ : Digest}
    {setup : OracleComp ByteAns K} {NP : ℕ}
    (hfree : TranscriptFree sep setup) (hNP : setup.QueryBound NP) :
    (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup).QueryBound NP := by
  refine queryBound_simulate_of_boundOn_zero (P := IsTranscriptQuery sep)
    (fun s x hnx => ?_) (St.init, []) hNP hfree
  obtain ⟨st, l⟩ := s
  cases hx : l.dlookup x with
  | some y => rw [memo_of_lookup _ hx]; trivial
  | none =>
    rw [memo_of_fresh _ hx]
    exact ((queryBound_simStep_of_not_transcript DigestWords.digestWords G₀ s₀ st hnx).bind
      fun _ => queryBound_pure _ 0).mono le_rfl

theorem queryBoundOn_simPrefix {K : Type} {sep : DomainSep} {G₀ : Grammar} {s₀ : Digest}
    {setup : OracleComp ByteAns K} (hfree : TranscriptFree sep setup) :
    (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup).QueryBoundOn
      (SqCoord (fslots := fslots) (slots := slots)) 0 := by
  refine queryBoundOn_simulate_of_boundOn_zero (P := IsTranscriptQuery sep)
    (fun s x hnx => ?_) (St.init, []) hfree
  obtain ⟨st, l⟩ := s
  cases hx : l.dlookup x with
  | some y => rw [memo_of_lookup _ hx]; trivial
  | none =>
    rw [memo_of_fresh _ hx]
    exact (queryBoundOn_simStep_of_not_transcript DigestWords.digestWords G₀ s₀ st hnx).bind
      fun _ => queryBoundOn_pure _ 0

/-- **Exactness of the two-phase simulation** for any transcript-free `setup`. -/
theorem prob_simTwoPhase {K A : Type} {sep : DomainSep} (G₀ : Grammar) (G : K → Grammar)
    (s₀ : Digest) {setup : OracleComp ByteAns K} (hfree : TranscriptFree sep setup)
    (adv : K → OracleComp ByteAns A) (E : K → A → Log ByteAns → Prop) :
    prob (fun r _ => E r.1.1 r.1.2 r.2.2)
        (simTwoPhase (fslots := fslots) (slots := slots) sep G₀ G s₀ setup adv) [] =
      prob (fun p l => E p.1 p.2 l) (afterSetup setup adv) [] := by
  have hS₀ := simInv_of_grammar (fslots := fslots) (slots := slots)
    DigestWords.digestWords sep G₀ s₀
  unfold simTwoPhase
  rw [prob_bind, prob_afterSetup_eq_expect]
  have hcongr :
      expect (fun p l'₁ => prob (fun r _ => E r.1.1 r.1.2 r.2.2)
        ((simCont (fslots := fslots) (slots := slots) sep (G p.1) s₀ (adv p.1) p.2).bind
          fun q => .pure ((p.1, q.1), q.2)) l'₁)
        (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup) [] =
      expect (fun p _ => prob (fun a l => E p.1 a l) (adv p.1) p.2.2)
        (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup) [] := by
    refine expect_congr_of_outcome fun p l'₁ hp => ?_
    obtain ⟨k, st₁, l₁⟩ := p
    obtain ⟨_, hreach⟩ := reach_of_simulate_transcriptFree (G := G k) hfree .init hp
    rw [prob_bind_pure]
    exact prob_simulate (simInv_of_grammar DigestWords.digestWords sep (G k) s₀)
      (fun a l => E k a l) (fun q _ => E k q.1 q.2.2) (fun _ _ _ _ h => by rw [h.1])
      (adv k) l₁ (st₁, l₁) l'₁ ⟨rfl, hreach⟩
  rw [hcongr]
  exact expect_simulate hS₀ (fun k l => prob (fun a l' => E k a l') (adv k) l)
    (fun p _ => prob (fun a l' => E p.1 a l') (adv p.1) p.2.2)
    (fun _ _ _ _ h => by rw [h.1]) setup [] (St.init, []) [] ⟨rfl, .init⟩

/-- **Two-phase transcript hybrid with a weighted cost bound.** For a transcript-free `setup`
making at most `NP` queries and `adv k` making at most `Q` queries with `κ k`-cost at most `M`
(where `simStep` under `G k` spends at most `κ k x` coordinate queries on `x`), any event `Ev`
of `(k, a, l)` under `afterSetup setup adv` transfers to the two-phase merged ideal computation
followed by `cont`, with loss `hybridLossCost (NP + M) (NP + Q)`. -/
theorem prob_le_twoPhase_hybrid_cost {K A : Type} (sep : DomainSep) (G₀ : Grammar)
    (G : K → Grammar) (s₀ z₀ : Digest)
    {κ : K → DomainSep.KeyedInput → ℕ}
    (hcost : ∀ k (st : St fslots slots) x,
      (simStep DigestWords.digestWords sep (G k) s₀ st x).QueryBound (κ k x))
    {setup : OracleComp ByteAns K} {NP : ℕ}
    (hfree : TranscriptFree sep setup) (hNP : setup.QueryBound NP)
    (adv : K → OracleComp ByteAns A) {Q M : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (hM : ∀ k, (adv k).QueryCost (κ k) M)
    (Ev : K → A → Log ByteAns → Prop)
    (cont : K → A → Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns fslots slots 64) (((K × A) × Log ByteAns) × Bool))
    (hcont : ∀ k a l L out L'', Outcome (cont k a l) L out L'' → out.1 = ((k, a), l)) :
    let e := idealCoords fslots slots 64
    let mergedFull :=
      (merge e (simPrefix (fslots := fslots) (slots := slots) sep G₀ s₀ setup)).bind fun p =>
        (merge e (simCont (fslots := fslots) (slots := slots) sep (G p.1) s₀ (adv p.1) p.2)).bind
          fun q => cont p.1 q.1 q.2.2
    prob (fun p l => Ev p.1 p.2 l) (afterSetup setup adv) [] ≤
      prob (fun out L'' =>
          ∃ (st : St fslots slots) (l2 : CLog fslots slots)
            (L : Log (ByteLinkHybrid.IdealAns fslots slots 64)),
            Reach DigestWords.digestWords sep (G out.1.1.1) s₀ out.1.2 st l2 ∧
              CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧
              L <+: L'' ∧ Ev out.1.1.1 out.1.1.2 out.1.2)
        mergedFull [] +
        hybridLossCost (NP + M) (NP + Q) := by
  classical
  intro e mergedFull
  set simAll := simTwoPhase (fslots := fslots) (slots := slots) sep G₀ G s₀ setup adv
  have hbyteQ : (afterSetup setup adv).QueryBound (NP + Q) := queryBound_afterSetup hNP hQ
  have hsimQ : simAll.QueryBound (NP + M) := by
    refine ((queryBound_simPrefix hfree hNP).bind fun p => ?_)
    have h1 := queryBound_simulate_of_cost
      (queryBound_memo_of_cost fun st _ x => hcost p.1 st x) (adv p.1) M p.2 (hM p.1)
    exact queryBound_bind_pure h1 _
  have hMQ : (merge e simAll).QueryBound (NP + M) := queryBound_merge e _ _ hsimQ
  have h1 := prob_le_prob_and_not_add (fun (p : K × A) (l : Log ByteAns) => Ev p.1 p.2 l)
    (fun _ l => HybridBad z₀ l) (afterSetup setup adv) []
  have h2 : prob (fun p l => Ev p.1 p.2 l ∧ ¬ HybridBad z₀ l) (afterSetup setup adv) [] =
      prob (fun r _ => Ev r.1.1 r.1.2 r.2.2 ∧ ¬ HybridBad z₀ r.2.2) simAll [] :=
    (prob_simTwoPhase G₀ G s₀ hfree adv fun k a l => Ev k a l ∧ ¬ HybridBad z₀ l).symm
  have h3 := prob_merge e (fun r => Ev r.1.1 r.1.2 r.2.2 ∧ ¬ HybridBad z₀ r.2.2) simAll
  have h4 := prob_le_prob_and_not_add
    (fun r (_ : Log (ByteLinkHybrid.IdealAns fslots slots 64)) => Ev r.1.1 r.1.2 r.2.2 ∧ ¬ HybridBad z₀ r.2.2)
    (fun _ L => SpongeBad s₀ L) (merge e simAll) []
  have hexp : mergedFull = (merge e simAll).bind fun r => cont r.1.1 r.1.2 r.2.2 := by
    simp only [mergedFull, simAll, simTwoPhase, merge_bind, bind_assoc]
    rfl
  have h5 : prob (fun r L => (Ev r.1.1 r.1.2 r.2.2 ∧ ¬ HybridBad z₀ r.2.2) ∧ ¬ SpongeBad s₀ L)
        (merge e simAll) [] ≤
      prob (fun out L'' =>
          ∃ (st : St fslots slots) (l2 : CLog fslots slots)
            (L : Log (ByteLinkHybrid.IdealAns fslots slots 64)),
            Reach DigestWords.digestWords sep (G out.1.1.1) s₀ out.1.2 st l2 ∧
              CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧
              L <+: L'' ∧ Ev out.1.1.1 out.1.1.2 out.1.2)
        mergedFull [] := by
    rw [hexp, prob_bind]
    refine expect_mono_of_outcome fun r L hr => ?_
    split_ifs with hG
    · obtain ⟨⟨hEv, hbB⟩, hbI⟩ := hG
      obtain ⟨l2, hl2, hco, hkeys⟩ :=
        Outcome.of_merge_keys e simAll [] [] r L (coordsOf_nil e) keysIn_nil hr
      obtain ⟨p, l'₁, hp, hrest⟩ := outcome_bind.mp hl2
      obtain ⟨k, st₁, l₁⟩ := p
      obtain ⟨q, l'₂, hq, hpure⟩ := outcome_bind.mp hrest
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp hpure
      obtain ⟨_, hreach₁⟩ := reach_of_simulate_transcriptFree (G := G k) hfree .init hp
      obtain ⟨l₂, _, hl₂eq, hreach₂⟩ := Outcome.of_simulate
        (simInv_of_grammar DigestWords.digestWords sep (G k) s₀) (adv k) l₁ (st₁, l₁) l'₁
        q.1 q.2 l2 ⟨rfl, hreach₁⟩ hq
      subst hl₂eq
      refine (prob_eq_one_of_outcome fun out L'' hout => ?_).ge
      rw [hcont _ _ _ _ _ _ hout]
      exact ⟨q.2.1, l2, L, hreach₂, hco, hkeys, hbB, hbI, hout.prefix, hEv⟩
    · exact prob_nonneg _ _ _
  have h6 := prob_spongeBad_le_digest32 s₀ (merge e simAll) (NP + M) hMQ
  have h7 := prob_hybridBad_le z₀ hbyteQ
  rw [h2, ← h3] at h1
  unfold hybridLossCost
  linarith

end TwoPhaseSim

/-! ## 5. Two-phase field-level `GoodLogSponge` bound -/

theorem jointHit_mono_r {Msg T D : Type} {Chal : ℕ → Type} {s₀ : D}
    {stepDigestsOf : ℕ → Msg → List D} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {l : Log (SpongeMerkleAnswer Msg Chal T D)}
    {x : SpongeQuery Msg D (HashQuery T D)} {y : SpongeMerkleAnswer Msg Chal T D x}
    (h : JointHit s₀ stepDigestsOf r₁ l x y) : JointHit s₀ stepDigestsOf r₂ l x y := by
  cases x with
  | chal i prev m => exact h
  | other q =>
    obtain ⟨e, he, hd⟩ := h
    refine ⟨e, he, ?_⟩
    unfold spongeEntryDigests at hd ⊢
    rcases List.mem_append.mp hd with hd | hd
    · refine List.mem_append.mpr (.inl ?_)
      cases ex : e.1 with
      | chal j p' m' =>
        rw [ex] at hd
        rcases Nat.lt_or_ge j r₁ with hj | hj
        · simpa [spongeChalDigests, hj, Nat.lt_of_lt_of_le hj hr] using hd
        · simp [spongeChalDigests, Nat.not_lt.mpr hj] at hd; cases hd
      | other q' =>
        rw [ex] at hd
        exact hd
    · exact List.mem_append.mpr (.inr hd)

/-- **Two-phase `GoodLogSponge` bound**: if `pre` makes at most `N₁` queries and `0` squeeze
queries, and `rest p` makes at most `N₂` queries and at most `Ns₂` squeeze queries while returning
outputs linked to `kOf p`, then failing `GoodLogSponge (doomedL (kOf p)) s₀ (r (kOf p))` on the
final log has probability at most `Ns₂ * εmax + 3 * (N₁ + N₂) ^ 2 / (2 * |D|)`. -/
theorem prob_not_goodLogSponge_twoPhase_le_sq {F EF D K : Type}
    [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field K] [DecidableEq K] [Fintype K] [Inhabited D] [DecidableEq D] [Fintype D] [Nonempty D]
    [DecidableEq F] [DecidableEq EF] {fslots slots width : ℕ}
    {I P β : Type} (kOf : P → I) (outK : β → I)
    (doomedL : I → List (IMsg F EF D K) → List (UTensorAns K fslots slots width) → Prop)
    (s₀ : D) (r : I → ℕ) (rMax : ℕ) (hr : ∀ i, r i ≤ rMax)
    {εmax : ℝ} (h0 : 0 ≤ εmax)
    (hstep : ∀ i msgs chals, chals.length = msgs.length → doomedL i msgs chals →
      ∀ m : IMsg F EF D K,
        FractionLE (fun u : UTensorAns K fslots slots width =>
          ¬ doomedL i (msgs ++ [m]) (chals ++ [u])) εmax)
    {pre : OracleComp (STAnsSponge F EF D K fslots slots width) P} {N₁ : ℕ}
    (hpre : pre.QueryBound N₁) (hpreS : pre.QueryBoundOn IsSqueezeQ 0)
    {rest : P → OracleComp (STAnsSponge F EF D K fslots slots width) β} {N₂ Ns₂ : ℕ}
    (hrest : ∀ p, (rest p).QueryBound N₂) (hrestS : ∀ p, (rest p).QueryBoundOn IsSqueezeQ Ns₂)
    (hkOf : ∀ p L out L', Outcome (rest p) L out L' → outK out = kOf p) :
    prob (fun out l => ¬ GoodLogSponge (doomedL (outK out)) s₀ (r (outK out)) l)
        (pre.bind rest) [] ≤
      Ns₂ * εmax + 3 * ((N₁ + N₂ : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) := by
  have : ∀ x : SpongeQuery (SpongeStarkMsg F EF D) D (HashQuery K D),
      Nonempty (STAnsSponge F EF D K fslots slots width x) := fun x => by
    cases x with
    | chal i prev m => exact ⟨(Classical.ofNonempty, fun _ => 0, fun _ => ⟨0, Nat.two_pow_pos _⟩)⟩
    | other q => exact inferInstanceAs (Nonempty D)
  have hflip : prob (fun out l =>
        HasBad (SpongeInterpFlips s₀ (r (outK out)) (collapseDoomed (doomedL (outK out)))
          (interpTensorSponge (r (outK out)))) l) (pre.bind rest) [] ≤ Ns₂ * εmax := by
    refine prob_bind_le fun p L₁ hp => ?_
    have hnoSq : ∀ e ∈ L₁, ¬ IsSqueezeQ e.1 :=
      noQuery_of_outcome_queryBoundOn_zero hpreS hp (fun _ h => by simp at h)
    have hnoBad₁ : ¬ HasBad (SpongeInterpFlips s₀ (r (kOf p)) (collapseDoomed (doomedL (kOf p)))
        (interpTensorSponge (r (kOf p)))) L₁ := by
      intro hb
      obtain ⟨l₁, e, l₂, hl, he⟩ := hasBad_iff.mp hb
      exact not_spongeInterpFlips_of_not_isSqueezeQ l₁ e.1 e.2
        (hnoSq e (hl ▸ by simp)) he
    have hmono : prob (fun out L'' =>
          HasBad (SpongeInterpFlips s₀ (r (outK out)) (collapseDoomed (doomedL (outK out)))
            (interpTensorSponge (r (outK out)))) L'') (rest p) L₁ ≤
        prob (fun _ L'' =>
          HasBadFrom (SpongeInterpFlips s₀ (r (kOf p)) (collapseDoomed (doomedL (kOf p)))
            (interpTensorSponge (r (kOf p)))) L₁.length L'') (rest p) L₁ := by
      refine prob_mono_of_outcome fun out L'' hout hb => ?_
      rw [hkOf p L₁ out L'' hout] at hb
      obtain ⟨t, rfl⟩ := hout.prefix
      exact (hasBadFrom_append hb).resolve_left hnoBad₁
    refine hmono.trans (prob_hasBadFrom_le_on (P := IsSqueezeQ) h0
      (fun l x y hx => not_spongeInterpFlips_of_not_isSqueezeQ l x y hx)
      (fun l x _ _ => fractionLE_spongeInterpFlips
        (rbrSound_collapseDoomed h0 (hstep (kOf p)) (r (kOf p)))
        (fun _ _ => le_rfl) h0 l x)
      (hrestS p) L₁)
  have hhit : prob (fun _ l => HasBad (JointHit s₀ (spongeStepDigests (F := F) (EF := EF)) rMax) l)
        (pre.bind rest) [] ≤
      3 * ((N₁ + N₂ : ℕ) : ℝ) ^ 2 / (2 * Fintype.card D) :=
    prob_hasBad_jointHit_le (s₀ := s₀) (stepDigestsOf := spongeStepDigests (F := F) (EF := EF))
      (r := rMax) (M := 1) (by decide : 1 ≤ 3)
      (fun i _ m => length_spongeStepDigests_le_one i m) (hpre.bind hrest)
  refine (prob_le_add_of_outcome fun out l _ hbad => ?_).trans (add_le_add hflip hhit)
  by_contra hno
  refine hbad ⟨fun h => hno (.inl h), fun h => hno (.inr ?_)⟩
  exact HasBadFrom.imp h fun _ _ _ hj => jointHit_mono_r (hr (outK out)) hj

/-! ## 6. Deterministic extraction core and master dependent-prefix theorem -/

/-- Deterministic extraction step extracted from `Exec/Stark/ExtractPinnedField.lean`: once a
field-level log `l` is `GoodLogSponge` for `doomedAll (sdoomedPinnedFamWith …)` and contains a
root computation of `T` followed by `shardsCompPinnedSponge` on `a`, `GoodValidFieldWith` holds
for `T` and `a` — regardless of how `T` was chosen before the continuation ran. -/
theorem goodValidFieldWith_of_goodLogSponge {qlog : Circuit Goldilocks → ℕ}
    {fslots slots width : ℕ} (s₀ : Digest) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) (B : BatchBounds) (multiArity : Bool)
    (hplain : ∀ c ∈ sys.circuits.toList, c.LookupsPlain)
    (hmainW : ∀ c ∈ sys.circuits.toList, 0 < c.mainWidth)
    (hfixed : sys.FixedOk) (hheightOk : sys.HeightOk) {N : ℕ}
    (hN : BoundsLE sys B.toBounds N)
    (hcast : ∀ a b : ℕ, a ≤ N → b ≤ N → (a : Fp3Model) = (b : Fp3Model) → a = b)
    (hθρ : (1 / 2 : ℝ) ^ sys.fri.logBlowup < θ) (hθ1 : θ ≤ 1)
    (hθ : 1 < θ * 2 ^ sys.fri.logBlowup) (hT : fixedTraceOk sys T = true)
    (hcap : ∀ d, multiArity = true → 0 < (sys.withFixedCommit d).fri.maxLogArity)
    {a : Digest × PAttemptPruned Goldilocks GoldilocksExt3 Digest}
    {L₀ L₁ l : Log (STAnsSponge Goldilocks GoldilocksExt3 Digest Fp3Model fslots slots width)}
    {rroot : Digest} {b : Bool}
    (hroot : Outcome (merkleRootComp spongeIface (fixedMats starkModel sys T)) L₀ rroot L₁)
    (hcomp : Outcome (shardsCompPinnedSponge s₀ starkModel (sys.withFixedCommit a.1) B.toBounds
      multiArity (batchFirstMessage (sys.withFixedCommit a.1) a.2.batch.preamble)
      (pinnedMessage a.2.pinned) a.2.pinned (a.2.batch.proofs.toList.take B.toBounds.shards) 0)
      L₁ b l)
    (hcov : BatchCoveredPinned (sys.withFixedCommit a.1) B.toBounds a.2)
    (hgood : GoodLogSponge
      (doomedAll (sdoomedPinnedFamWith qlog starkModel sys θ B.toBounds N
        (fun d => pinPcs multiArity starkModel (sys.withFixedCommit d) θ))) s₀
      (pinnedSpongeMaxSteps B.toBounds (TwoAdicOps.twoAdicity (F := Goldilocks))) l) :
    GoodValidFieldWith qlog s₀ starkModel sys T θ B multiArity l a := by
  have hkeyed := keyedFamily_sdoomedPinnedLWith (qlog := qlog) (EF := GoldilocksExt3)
    (fslots := fslots) (slots := slots) (width := width)
    starkModel sys θ B.toBounds N
    (fun d => pinPcs (fslots := fslots) (slots := slots) (width := width)
      multiArity starkModel (sys.withFixedCommit d) θ)
  set d := a.1
  set pa := a.2
  set sys' := sys.withFixedCommit d
  have hgood' := goodLogSponge_of_doomedAll hkeyed hgood d
  have hl : ¬ LogCollision spongeHashObs l := not_logCollision_sponge_of_not_jointHit hgood.2
  have hknown₁ : TreeKnown L₁ rroot (fixedMats starkModel sys T) := outcome_spongeMerkleRoot hroot
  refine ⟨hgood.2, fun f hf hacc => ?_⟩
  simp only [pinnedFixedAcceptsWith, Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨hrootEq, hacc⟩ := hacc
  have hrf : Merkle.root (funHasher spongeIface f) (fixedMats starkModel sys T) = rroot :=
    outcome_merkleRootComp_fun hroot fun x y hxy => hf x y (dlookup_of_prefix hxy hcomp.prefix)
  have hrd : rroot = d := by
    rw [← hrf, ← root_inputHasher_fixedMatsF s₀ starkModel sys T f]
    exact hrootEq
  have hknown : TreeKnown l d (fixedMats starkModel sys' T) := hrd ▸ hknown₁.mono hcomp.prefix
  have hfacts := pinnedBatchFacts_of_goodWith (qlog := qlog) s₀ starkModel sys' θ B.toBounds
    multiArity (hcap d) hfixed hheightOk
    ⟨hN.circuits, hN.logDegree, hN.shards, hN.claims, hN.messages, hN.len⟩ hcast hmainW hθρ hθ1
    hgood' hf pa hcomp hacc hcov
  refine ⟨hfacts.size, fun i hdr proof hh hp => (hfacts.shards i hdr proof hh hp).2.2.1,
    exists_pinnedCandWith (qlog := qlog) hfacts.size hfacts.shards, fun w hwc => ⟨?_,
      stageOneUnique_of_pinnedCand hfacts.doomed.1 hwc⟩⟩
  have hbal := balanced_of_pinnedCandWith (qlog := qlog) (sys := sys') Fp3Model.two_ne_zero
    hplain hfacts w hwc
  have hpre' : PreOk sys' B.toBounds pa.batch.preamble :=
    preOk_of_acceptsWith (qlog := qlog) hacc hcov
  have hpre : PreOk sys B.toBounds pa.batch.preamble :=
    ⟨hpre'.shards, fun h hh => ⟨(hpre'.header h hh).active, (hpre'.header h hh).logDegrees,
      (hpre'.header h hh).logDegree_le, (hpre'.header h hh).claims,
      (hpre'.header h hh).claim_len⟩, hpre'.messages, hpre'.message_len⟩
  refine ⟨fun q hq i => ?_, fun q hq hfix i hi => ?_,
    ⟨_, _, _, _, fun q hq => (hwc q hq).2.1⟩,
    senderBound_of_not_circCFail (sys := sys) hpre ⟨hcov.rows.rows, hcov.rows.lookupRows⟩
      (fun q hq => (hwc q hq).2.1), hbal⟩
  · exact natDegree_le_iff_degree_le.mpr
      (Order.le_of_lt_succ (by exact_mod_cast (hwc q hq).1.1 i))
  · obtain ⟨hhdr, hp⟩ := header_mem_of_mem_shardPairs hq
    exact inBall_fixed_eq_fixedInterp (sys := sys') rfl hT hknown hl
      (heights_of_acceptsWith (qlog := qlog) hacc hhdr) hθ hp hfix (hwc q hq).1 i hi

/-- The log `l` contains an accepted verification with invalid extracted witness for *some* valid
fixed trace `T` of `sys` whose root computation takes at most `NT` queries. -/
def AnyTraceInvalidWith (qlog : Circuit Goldilocks → ℕ) (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (NT : ℕ)
    (verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : FixedTrace Goldilocks → Log ByteAns → Digest → PinnedBatch → Prop)
    (l : Log ByteAns) : Prop :=
  ∃ T : FixedTrace Goldilocks, fixedTraceOk sys T = true ∧
    fixedRootQueries starkModel sys T ≤ NT ∧
    LogInvalidAcceptedWith qlog P k₀ (verifyM T) (Valid T) l

private noncomputable def pickTraceAttempt {qlog : Circuit Goldilocks → ℕ}
    (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (NT : ℕ)
    (verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (Valid : FixedTrace Goldilocks → Log ByteAns → Digest → PinnedBatch → Prop)
    (l : Log ByteAns) : Option (FixedTrace Goldilocks × Digest × PinnedBatch) :=
  @dite _ (AnyTraceInvalidWith qlog P k₀ sys NT verifyM Valid l) (Classical.propDecidable _)
    (fun h => some (h.choose, pickAttemptWith qlog P k₀ (verifyM h.choose) (Valid h.choose) l))
    fun _ => none

private theorem pickTraceAttempt_spec {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {NT : ℕ}
    {verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool}
    {Valid : FixedTrace Goldilocks → Log ByteAns → Digest → PinnedBatch → Prop} {l : Log ByteAns}
    (h : AnyTraceInvalidWith qlog P k₀ sys NT verifyM Valid l) :
    ∃ T att, pickTraceAttempt (qlog := qlog) P k₀ sys NT verifyM Valid l = some (T, att) ∧
      fixedTraceOk sys T = true ∧ fixedRootQueries starkModel sys T ≤ NT ∧
      LogInvalidAcceptedWith qlog P k₀ (verifyM T) (Valid T) l ∧
      Outcome (verifyM T att) l true l ∧ ¬ Valid T l att.1 att.2 := by
  unfold pickTraceAttempt
  simp only [h, ↓reduceDIte]
  obtain ⟨hT, hNT, hlog⟩ := h.choose_spec
  obtain ⟨hout, hnot⟩ := pickAttempt_specWith (qlog := qlog) hlog
  exact ⟨h.choose, _, rfl, hT, hNT, hlog, hout, hnot⟩

private noncomputable def idealCheckCont {slots : ℕ} (s₀ : Digest) (sys : System Goldilocks Digest)
    (B : Bounds) (multiArity : Bool) {α : Type} (tag : α)
    (opt : Option (FixedTrace Goldilocks × Digest × PinnedBatch)) :
    OracleComp (ByteLinkHybrid.IdealAns 32 slots 64) (α × Bool) :=
  match opt with
  | none => .pure (tag, false)
  | some (T, att) =>
    (merkleRootComp spongeIface (fixedMats starkModel sys T)).bind fun _ =>
      (shardsCompPinnedSponge s₀ starkModel (sys.withFixedCommit att.1) B multiArity
        (batchFirstMessage (sys.withFixedCommit att.1) att.2.batch.preamble)
        (pinnedMessage att.2.pinned) att.2.pinned (att.2.batch.proofs.toList.take B.shards) 0).bind
        fun b => .pure (tag, b)

private theorem idealCheckCont_fst {slots : ℕ} {s₀ : Digest} {sys : System Goldilocks Digest}
    {B : Bounds} {multiArity : Bool} {α : Type} {tag : α}
    {opt : Option (FixedTrace Goldilocks × Digest × PinnedBatch)}
    {L L' : Log (ByteLinkHybrid.IdealAns 32 slots 64)} {out : α × Bool}
    (h : Outcome (idealCheckCont s₀ sys B multiArity tag opt) L out L') : out.1 = tag := by
  cases opt with
  | none => exact congrArg Prod.fst (outcome_pure.mp h).1
  | some p =>
    obtain ⟨_, _, -, h₁⟩ := outcome_bind.mp h
    obtain ⟨_, _, -, h₂⟩ := outcome_bind.mp h₁
    exact congrArg Prod.fst (outcome_pure.mp h₂).1

private theorem queryBound_idealCheckCont {slots : ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool) {α : Type} (tag : α)
    {opt : Option (FixedTrace Goldilocks × Digest × PinnedBatch)} {SQ NT : ℕ}
    (hSQ : B.shards * shardQueriesPinnedSponge sys B 32 ≤ SQ)
    (hopt : ∀ T att, opt = some (T, att) → fixedRootQueries starkModel sys T ≤ NT) :
    (idealCheckCont (slots := slots) s₀ sys B multiArity tag opt).QueryBound (SQ + NT) := by
  cases opt with
  | none => trivial
  | some p =>
    have hsh := (queryBound_shardsCompPinnedSponge_sq (fslots := 32) (slots := slots) (width := 64)
      s₀ starkModel (sys.withFixedCommit p.2.1) B multiArity
      (batchFirstMessage (sys.withFixedCommit p.2.1) p.2.2.batch.preamble)
      (pinnedMessage p.2.2.pinned) p.2.2.pinned
      (p.2.2.batch.proofs.toList.take B.shards) 0).mono
      ((Nat.mul_le_mul_right _ (List.length_take_le _ _)).trans hSQ)
    have hrt : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg Goldilocks GoldilocksExt3 Digest)
        (Chal := UTensorChal Fp3Model 32 slots 64) (D := Digest))
        (fixedMats starkModel sys p.1)).QueryBound NT :=
      (queryBound_merkleRootComp
        (spongeIface (Msg := SpongeStarkMsg Goldilocks GoldilocksExt3 Digest)
          (Chal := UTensorChal Fp3Model 32 slots 64) (D := Digest))
        (fixedMats starkModel sys p.1)).mono (hopt p.1 p.2 rfl)
    exact (hrt.bind fun _ => queryBound_bind_pure hsh _).mono (by omega)

private theorem queryBoundOn_idealCheckCont {slots : ℕ} (s₀ : Digest)
    (sys : System Goldilocks Digest) (B : Bounds) (multiArity : Bool) {α : Type} (tag : α)
    {opt : Option (FixedTrace Goldilocks × Digest × PinnedBatch)} {SQ : ℕ}
    (hSQ : B.shards * shardQueriesPinnedSponge sys B 32 ≤ SQ) :
    (idealCheckCont (slots := slots) s₀ sys B multiArity tag opt).QueryBoundOn IsSqueezeQ SQ := by
  cases opt with
  | none => trivial
  | some p =>
    have hsh := ((queryBound_shardsCompPinnedSponge_sq (fslots := 32) (slots := slots) (width := 64)
      s₀ starkModel (sys.withFixedCommit p.2.1) B multiArity
      (batchFirstMessage (sys.withFixedCommit p.2.1) p.2.2.batch.preamble)
      (pinnedMessage p.2.2.pinned) p.2.2.pinned
      (p.2.2.batch.proofs.toList.take B.shards) 0).mono
      ((Nat.mul_le_mul_right _ (List.length_take_le _ _)).trans hSQ)).queryBoundOn (P := IsSqueezeQ)
    have hrt : (merkleRootComp (spongeIface (Msg := SpongeStarkMsg Goldilocks GoldilocksExt3 Digest)
        (Chal := UTensorChal Fp3Model 32 slots 64) (D := Digest))
        (fixedMats starkModel sys p.1)).QueryBoundOn
        IsSqueezeQ 0 :=
      queryBoundOn_nodeFromComp _ (fun _ h => h) (fun _ _ h => h) _ _ 0 0
    exact (hrt.bind fun _ => hsh.bind fun _ => queryBoundOn_pure _ 0).mono (by omega)

private theorem prob_anyTraceInvalid_dependentPrefix_core
    {qlog : Circuit Goldilocks → ℕ} {multiArity : Bool} {L₀ : ℕ} {θ : ℝ}
    {fri₀ : FriParams}
    (hfri_cpow : fri₀.commitPowBits ≤ 64) (hfri_qpow : fri₀.queryPowBits ≤ 64)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ fri₀.logBlowup < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ fri₀.logBlowup) / (θ ^ 2 - (1 / 2 : ℝ) ^ fri₀.logBlowup) < L₀ + 1)
    {K : Type} (setup : OracleComp ByteAns K) {NP : ℕ}
    (hfree : TranscriptFree .v6Batch setup) (hNP : setup.QueryBound NP)
    (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (G : K → Grammar) (G₀ : Grammar)
    (hG_init : ∀ k, (G k).initBytes = (v6BatchInit (k₀ k)).input)
    (hG_parse : ∀ k, ParsesBytes (G k))
    (hG_max : ∀ k, (G k).maxDigests = (P k).bounds.shards + 1)
    {S SQ NT rMax : ℕ}
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 L₀ (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (s₀ : Digest) {εpcs : ℝ} (hεpcs : 0 ≤ εpcs)
    (hpcs : ∀ k, (sys k).fri = fri₀ → ∀ d,
      PinnedPcsRbr multiArity starkModel ((sys k).withFixedCommit d) θ εpcs)
    (hε : ∀ k, (sys k).fri = fri₀ → ∀ d i,
      roundErrP starkModel ((sys k).withFixedCommit d) (P k).bounds.toBounds L₀ εpcs i ≤
        (3 / 4 : ℝ) / 2 ^ 128)
    (hsound : ∀ k T lb (st : St 32 (fri₀.numQueries + 1)) (l2 : CLog 32 (fri₀.numQueries + 1))
      (L : Log (ByteLinkHybrid.IdealAns 32 (fri₀.numQueries + 1) 64)) a,
      (sys k).fri = fri₀ →
      Reach DigestWords.digestWords .v6Batch (G k) s₀ lb st l2 →
      CoordsOf (idealCoords 32 (fri₀.numQueries + 1) 64) L l2 →
      ¬ HybridBad (prefixDigest (G k).initBytes) lb → ¬ SpongeBad s₀ L →
      FixedAcceptsWith qlog (P k) (k₀ k) (sys k) T lb a →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns 32 (fri₀.numQueries + 1) 64 x,
        (∀ x y, L.dlookup x = some y → f x = y) →
        pinnedFixedAcceptsWith qlog s₀ starkModel (sys k) T multiArity f a = true)
    (hext : ∀ k T lb (st : St 32 (fri₀.numQueries + 1)) (l2 : CLog 32 (fri₀.numQueries + 1))
      (L L'' : Log (ByteLinkHybrid.IdealAns 32 (fri₀.numQueries + 1) 64)) d pb,
      (sys k).fri = fri₀ →
      Reach DigestWords.digestWords .v6Batch (G k) s₀ lb st l2 →
      CoordsOf (idealCoords 32 (fri₀.numQueries + 1) 64) L l2 → KeysIn L l2 →
      ¬ HybridBad (prefixDigest (G k).initBytes) lb → ¬ SpongeBad s₀ L → L <+: L'' →
      FixedAcceptsWith qlog (P k) (k₀ k) (sys k) T lb (d, pb) →
      ∀ f : ∀ x, ByteLinkHybrid.IdealAns 32 (fri₀.numQueries + 1) 64 x,
        (∀ x y, L''.dlookup x = some y → f x = y) →
        pinnedFixedAcceptsWith qlog s₀ starkModel (sys k) T multiArity f (d, pb) = true →
        GoodValidFieldWith qlog s₀ starkModel (sys k) T θ (P k).bounds multiArity L'' (d, pb) →
        ExtractedValidBytesField (k₀ k) (sys k) T (P k).bounds θ lb d pb)
    {Nv : K → FixedTrace Goldilocks → ℕ}
    (verifyM : K → FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hv : ∀ k T, ComputesByteVerifier (fixedCheckOfWith qlog (P k) (k₀ k) (sys k) T) (Nv k T)
      (verifyM k T))
    (hfaith : ∀ k T a l, Outcome (verifyM k T a) l true l →
      FixedAcceptsWith qlog (P k) (k₀ k) (sys k) T l a)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q W : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q)
    (hW : ∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) :
    prob (fun p l => AnyTraceInvalidWith qlog (P p.1) (k₀ p.1) (sys p.1) NT (verifyM p.1)
        (fun T l d pb => ExtractedValidBytesField (k₀ p.1) (sys p.1) T (P p.1).bounds θ l d pb) l)
      (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  set slots := fri₀.numQueries + 1
  set e := idealCoords 32 slots 64
  set z₀ := v6BatchInitPrefixDigest
  set Valid : ∀ k, FixedTrace Goldilocks → Log ByteAns → Digest → PinnedBatch → Prop :=
    fun k T l d pb => ExtractedValidBytesField (k₀ k) (sys k) T (P k).bounds θ l d pb
  set Ev : K → A → Log ByteAns → Prop := fun k _ l =>
    AnyTraceInvalidWith qlog (P k) (k₀ k) (sys k) NT (verifyM k) (Valid k) l
  let cont : K → A → Log ByteAns →
      OracleComp (ByteLinkHybrid.IdealAns 32 slots 64) (((K × A) × Log ByteAns) × Bool) := fun k a lb =>
    idealCheckCont s₀ (sys k) (P k).bounds.toBounds multiArity ((k, a), lb)
      (pickTraceAttempt (qlog := qlog) (P k) (k₀ k) (sys k) NT (verifyM k) (Valid k) lb)
  have hcost : ∀ k (st : St 32 slots) x,
      (simStep DigestWords.digestWords .v6Batch (G k) s₀ st x).QueryBound
        (transcriptLoad .v6Batch (S + 1) x + 9) := fun k st x => by
    have h := queryBound_simStep_load (fslots := 32) (slots := slots)
      DigestWords.digestWords .v6Batch (G k) (hG_parse k) s₀ st x
    rw [hG_max k] at h
    exact h.mono (Nat.add_le_add_right
      (transcriptLoad_mono_cap .v6Batch (Nat.add_le_add_right (hS k) 1) x) 9)
  have hM : ∀ k, (adv k).QueryCost (fun x => transcriptLoad .v6Batch (S + 1) x + 9) (W + Q * 9) :=
    fun k => (hW k).add ((hQ k).queryCost (wt := fun _ => 9) (k := 9) fun _ => le_rfl)
  have hhyb := prob_le_twoPhase_hybrid_cost (fslots := 32) (slots := slots)
    .v6Batch G₀ G s₀ z₀ hcost hfree hNP adv hQ hM Ev cont
    (fun _ _ _ _ _ _ h => idealCheckCont_fst h)
  -- Per-`k` `doomedL` predicate (trivial when `(sys k).fri ≠ fri₀`, where no verification accepts).
  let NOf : K → ℕ := fun k => Admissible.boundsMax (sys k) (P k).bounds
  let doomedK : K → List (IMsg Goldilocks GoldilocksExt3 Digest Fp3Model) →
      List (UTensorAns Fp3Model 32 slots 64) → Prop := fun k =>
    if hf : (sys k).fri = fri₀ then
      doomedAll (sdoomedPinnedFamWith qlog starkModel (sys k) θ (P k).bounds.toBounds (NOf k)
        (fun d => pinPcs multiArity starkModel ((sys k).withFixedCommit d) θ))
    else fun _ _ => True
  let pre := merge e (simPrefix (fslots := 32) (slots := slots) .v6Batch G₀ s₀ setup)
  let rest : K × (St 32 slots × Log ByteAns) →
      OracleComp (ByteLinkHybrid.IdealAns 32 slots 64) (((K × A) × Log ByteAns) × Bool) := fun p =>
    (merge e (simCont (fslots := 32) (slots := slots) .v6Batch (G p.1) s₀ (adv p.1) p.2)).bind
      fun q => cont p.1 q.1 q.2.2
  have hpreQ : pre.QueryBound NP := queryBound_merge e _ _ (queryBound_simPrefix hfree hNP)
  have hpreS : pre.QueryBoundOn IsSqueezeQ 0 :=
    queryBoundOn_merge e _ _ (queryBoundOn_simPrefix hfree)
  have hrestQ : ∀ p, (rest p).QueryBound ((W + Q * 9) + (SQ + NT)) := fun p => by
    refine (queryBound_merge e _ _ (queryBound_simulate_of_cost
      (queryBound_memo_of_cost fun st _ x => hcost p.1 st x) (adv p.1) (W + Q * 9) p.2
      (hM p.1))).bind fun q => ?_
    refine queryBound_idealCheckCont s₀ (sys p.1) (P p.1).bounds.toBounds multiArity _ (hSQ p.1) ?_
    intro T att hopt
    unfold pickTraceAttempt at hopt
    split at hopt
    · next h =>
      cases hopt
      exact h.choose_spec.2.1
    · cases hopt
  have hrestS : ∀ p, (rest p).QueryBoundOn IsSqueezeQ (5 * Q + SQ) := fun p => by
    have haS := queryBoundOn_simulate (P := SqCoord (fslots := 32) (slots := slots))
      (queryBoundOn_memo fun st _ x =>
        queryBoundOn_simStep DigestWords.digestWords .v6Batch (G p.1) s₀ st x)
      (adv p.1) Q p.2 (hQ p.1)
    rw [Nat.mul_comm] at haS
    exact (queryBoundOn_merge e _ _ haS).bind fun q =>
      queryBoundOn_idealCheckCont s₀ (sys p.1) (P p.1).bounds.toBounds multiArity _ (hSQ p.1)
  have hε0 : (0 : ℝ) ≤ (3 / 4 : ℝ) / 2 ^ 128 := by positivity
  have hstep : ∀ k msgs chals, chals.length = msgs.length → doomedK k msgs chals →
      ∀ m, FractionLE (fun u : UTensorAns Fp3Model 32 slots 64 =>
        ¬ doomedK k (msgs ++ [m]) (chals ++ [u])) ((3 / 4 : ℝ) / 2 ^ 128) := by
    intro k msgs chals hlen hd m
    dsimp only [doomedK] at hd ⊢
    split_ifs at hd ⊢ with hf
    · have hkeyed := keyedFamily_sdoomedPinnedLWith (qlog := qlog) (EF := GoldilocksExt3)
        (fslots := 32) (slots := slots) (width := 64)
        starkModel (sys k) θ (P k).bounds.toBounds (NOf k)
        (fun d => pinPcs (fslots := 32) (slots := slots) (width := 64)
          multiArity starkModel ((sys k).withFixedCommit d) θ)
      refine hstep_doomedAll hkeyed hε0 (fun d msgs' _ hlen' hd' m' => ?_) msgs chals hlen hd m
      have hbl : (sys k).fri.logBlowup = fri₀.logBlowup := congrArg FriParams.logBlowup hf
      have hnq : (sys k).fri.numQueries = fri₀.numQueries := congrArg FriParams.numQueries hf
      have hcp : (sys k).fri.commitPowBits ≤ 64 := hf.symm ▸ hfri_cpow
      have hqp : (sys k).fri.queryPowBits ≤ 64 := hf.symm ▸ hfri_qpow
      exact (fractionLE_sdoomedPinnedLWith (qlog := qlog)
        (Pd := pinPcs multiArity starkModel ((sys k).withFixedCommit d) θ)
        hεpcs hθ0 hθ1 (hbl.symm ▸ hgap) (hbl.symm ▸ hL) le_rfl
        (pinPcsStep (fslots := 32) (slots := slots) (width := 64) hεpcs le_rfl
          (by change (sys k).fri.numQueries + 1 ≤ fri₀.numQueries + 1; omega)
          (by decide) hcp hqp (hpcs k hf d)) hlen' m' hd').mono_right
        (hε k hf d msgs'.length)
    · exact FractionLE.false.mono_left (fun _ hu => hu trivial) |>.mono_right hε0
  have hgoodBound := prob_not_goodLogSponge_twoPhase_le_sq
    (kOf := fun p : K × (St 32 slots × Log ByteAns) => p.1)
    (outK := fun out : ((K × A) × Log ByteAns) × Bool => out.1.1.1)
    doomedK s₀ (fun k => pinnedSpongeMaxSteps (P k).bounds.toBounds 32) rMax hrMax hε0 hstep
    hpreQ hpreS hrestQ hrestS fun p L out L' hout => by
      obtain ⟨q, _, -, hc⟩ := outcome_bind.mp hout
      rw [idealCheckCont_fst hc]
  rw [card_digest, Nat.cast_pow, Nat.cast_ofNat,
    show (2 : ℝ) * 2 ^ 256 = 2 ^ 257 from (mul_comm _ _).trans (pow_succ 2 256).symm] at hgoodBound
  have hdet : prob (fun out L'' =>
        ∃ (st : St 32 slots) (l2 : CLog 32 slots) (L : Log (ByteLinkHybrid.IdealAns 32 slots 64)),
          Reach DigestWords.digestWords .v6Batch (G out.1.1.1) s₀ out.1.2 st l2 ∧
            CoordsOf e L l2 ∧ KeysIn L l2 ∧ ¬ HybridBad z₀ out.1.2 ∧ ¬ SpongeBad s₀ L ∧
            L <+: L'' ∧ Ev out.1.1.1 out.1.1.2 out.1.2)
        (pre.bind rest) [] ≤
      prob (fun out L'' => ¬ GoodLogSponge (doomedK out.1.1.1) s₀
        (pinnedSpongeMaxSteps (P out.1.1.1).bounds.toBounds 32) L'') (pre.bind rest) [] := by
    refine prob_mono_of_outcome fun out L'' hout hE hgood => ?_
    obtain ⟨st, l2, L, hreach, hco, hkeys, hbB, hbI, hpreL, hEv⟩ := hE
    obtain ⟨⟨k, st₁, l₁⟩, L₁, -, hrest_out⟩ := outcome_bind.mp hout
    obtain ⟨q, L₂, -, hcont_out⟩ := outcome_bind.mp hrest_out
    have htag : out.1 = ((k, q.1), q.2.2) := idealCheckCont_fst hcont_out
    rcases out with ⟨⟨⟨k', a'⟩, lb'⟩, bout⟩
    simp only [Prod.mk.injEq] at htag
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := htag
    obtain ⟨T, att, hpick, hT, -, hlog, hver, hnot⟩ := pickTraceAttempt_spec (qlog := qlog) hEv
    have hf : (sys k').fri = fri₀ := by
      obtain ⟨d', st', hout', ⟨G', hG', hacc'⟩, -⟩ := hlog
      have hf' := (fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := qlog) (P k') (k₀ k') (sys k') T
        (decodeKey_keyWith (Key.wireOk_spec (hw k')) (hck k')) (keyWith_toPinnedSystem (hks k'))
        ((hfaith k' T _ _ hout').1 G' hG') hacc').2.1
      exact hf'.trans (hP_fri k')
    have hAcc := hfaith k' T att q.2.2 hver
    have hzb : prefixDigest (G k').initBytes = z₀ := by
      rw [hG_init k', prefixDigest_v6BatchInit]
    have hbBk : ¬ HybridBad (prefixDigest (G k').initBytes) q.2.2 := hzb.symm ▸ hbB
    let f : ∀ x, ByteLinkHybrid.IdealAns 32 slots 64 x := L''.toFun fun _ => Classical.ofNonempty
    have hf'' : ∀ x y, L''.dlookup x = some y → f x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
    have hfacc := hsound k' T q.2.2 st l2 L att hf hreach hco hbBk hbI hAcc f fun x y hxy =>
      hf'' x y (dlookup_of_prefix hxy hpreL)
    have hcov : BatchCoveredPinned ((sys k').withFixedCommit att.1) (P k').bounds.toBounds att.2 := by
      let G0 : DomainSep.KeyedInput → Digest := q.2.2.toFun fun _ => default
      have hG0 : ∀ x y, q.2.2.dlookup x = some y → G0 x = y :=
        fun _ _ hxy => Log.toFun_of_dlookup _ hxy
      have h := verifierAccepts_of_outcome (hv k' T) _ _ hver G0 hG0
      simp only [fixedCheckOfWith, Bool.and_eq_true] at h
      exact batchCoveredPinned_of_pinnedBatchCheckOfWith (qlog := qlog) h.2
    change Outcome (idealCheckCont s₀ (sys k') (P k').bounds.toBounds multiArity _ _) L₂
      (((k', q.1), q.2.2), bout) L'' at hcont_out
    rw [hpick] at hcont_out
    obtain ⟨rroot, L₃, hroot_out, hsh_out'⟩ := outcome_bind.mp hcont_out
    obtain ⟨b, L₄, hcomp_out, hpure⟩ := outcome_bind.mp hsh_out'
    obtain ⟨-, rfl⟩ := outcome_pure.mp hpure
    have hgood_k : GoodLogSponge
        (doomedAll (sdoomedPinnedFamWith qlog starkModel (sys k') θ (P k').bounds.toBounds (NOf k')
          (fun d => pinPcs multiArity starkModel ((sys k').withFixedCommit d) θ))) s₀
        (pinnedSpongeMaxSteps (P k').bounds.toBounds 32) L'' := by
      simpa only [doomedK, hf, ↓reduceDIte] using hgood
    obtain ⟨hfixed, hheightOk, hplain⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound (hadm k')
    obtain ⟨-, -, -, -, -, hN, hNp⟩ := Admissible.pinningOk_sound (hpinOk k')
    have hbl : (sys k').fri.logBlowup = fri₀.logBlowup := congrArg FriParams.logBlowup hf
    have hθρ : (1 / 2 : ℝ) ^ (sys k').fri.logBlowup < θ :=
      (hbl.symm ▸ hgap).trans_le (pow_le_of_le_one hθ0.le hθ1 two_ne_zero)
    have hθ' : 1 < θ * 2 ^ (sys k').fri.logBlowup := by
      have h1 : (1 / 2 : ℝ) ^ (sys k').fri.logBlowup * 2 ^ (sys k').fri.logBlowup = 1 := by
        rw [← mul_pow]; norm_num
      have h2pos : (0 : ℝ) < 2 ^ (sys k').fri.logBlowup := by positivity
      nlinarith
    have hcap : ∀ d, multiArity = true →
        0 < ((sys k').withFixedCommit d).fri.maxLogArity := fun d hma => by
      have hp' := hpcs k' hf d
      rw [hma] at hp'
      exact hp'.1
    have hgv := goodValidFieldWith_of_goodLogSponge s₀ (sys k') T θ (P k').bounds multiArity
      (fun c hc => hplain c (Array.mem_toList_iff.mp hc))
      (Admissible.mainWidthOk_sound (hmainOk k')) hfixed hheightOk hN (Fp3Model.natCast_inj_le hNp)
      hθρ hθ1 hθ' hT hcap hroot_out hcomp_out hcov hgood_k
    exact hnot (hext k' T q.2.2 st l2 L L'' att.1 att.2 hf hreach hco hkeys hbBk hbI hpreL hAcc f
      hf'' hfacc hgv)
  have hbound : ((5 * Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
        3 * ((NP + (W + Q * 9 + (SQ + NT)) : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
        hybridLossCost (NP + (W + Q * 9)) (NP + Q) ≤ prefixSimBound NT SQ NP Q W := by
    unfold prefixSimBound
    have hx : (0 : ℝ) ≤ ((5 * Q + SQ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : ((5 * Q + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) ≤
        ((5 * Q + SQ : ℕ) : ℝ) / 2 ^ 128 := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
      linarith
    have h2 : (NP + (W + Q * 9 + (SQ + NT)) : ℕ) = NP + W + Q * 9 + SQ + NT := by omega
    have h3 : (NP + (W + Q * 9) : ℕ) = NP + W + Q * 9 := by omega
    rw [h2, h3]
    linarith
  exact hhyb.trans ((add_le_add (hdet.trans hgoodBound) le_rfl).trans hbound)

private theorem extractedValidBytesField_cast_v6 {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {numQ : ℕ} (hnumQ : sys.fri.numQueries = numQ)
    (hma : P.multiArity = false) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < numQ) (s₀ : Digest)
    {lb : Log ByteAns} {st : St 32 (numQ + 1)} {l2 : CLog 32 (numQ + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (numQ + 1) 64)} {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFam P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (numQ + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFam P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'')
    (hacc : FixedAcceptsWith qlog P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (numQ + 1) 64 x) (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAcceptsWith qlog s₀ starkModel sys T false f (d, pb) = true)
    (hgood : GoodValidFieldWith qlog s₀ starkModel sys T (569 / 1024) P.bounds false L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds (569 / 1024) lb d pb := by
  subst hnumQ
  exact extractedValidBytesField_of_goodValidFieldWith (qlog := qlog) hma hadm hpinOk hmainOk
    hqn s₀ hr hco hkeys hb hb' hpre hacc f hf (hma.symm ▸ hfacc) (hma.symm ▸ hgood)

private theorem extractedValidBytesField_cast_multi
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {L₀ numQ : ℕ} {θ : ℝ} (hnumQ : sys.fri.numQueries = numQ)
    (hma : P.multiArity = true) (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 L₀ P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true) (hqn : 0 < numQ) (s₀ : Digest)
    {lb : Log ByteAns} {st : St 32 (numQ + 1)} {l2 : CLog 32 (numQ + 1)}
    {L L'' : Log (ByteLinkHybrid.IdealAns 32 (numQ + 1) 64)} {d : Digest} {pb : PinnedBatch}
    (hr : Reach DigestWords.digestWords .v6Batch (pinnedGrammarFamM P k₀ sys) s₀ lb st l2)
    (hco : CoordsOf (idealCoords 32 (numQ + 1) 64) L l2) (hkeys : KeysIn L l2)
    (hb : ¬ HybridBad (prefixDigest (pinnedGrammarFamM P k₀ sys).initBytes) lb)
    (hb' : ¬ SpongeBad s₀ L) (hpre : L <+: L'')
    (hacc : FixedAccepts P k₀ sys T lb (d, pb))
    (f : ∀ x, ByteLinkHybrid.IdealAns 32 (numQ + 1) 64 x) (hf : ∀ x y, L''.dlookup x = some y → f x = y)
    (hfacc : pinnedFixedAccepts s₀ starkModel sys T true f (d, pb) = true)
    (hgood : GoodValidField s₀ starkModel sys T θ P.bounds true L'' (d, pb)) :
    ExtractedValidBytesField k₀ sys T P.bounds θ lb d pb := by
  subst hnumQ
  exact extractedValidBytesFieldM_of_goodValidField hma hadm hpinOk hmainOk
    hqn s₀ hr hco hkeys hb hb' hpre hacc f hf (hma.symm ▸ hfacc) (hma.symm ▸ hgood)

/-! ## 7. Binary `v6` (`θ = 569 / 1024`) dependent-prefix and adaptive-trace headlines -/

private noncomputable def dummyGrammar : Grammar where
  initBytes := (v6BatchInit default).input
  parse _ _ := none
  sched _ := []
  maxDigests := 1

private theorem prob_v6_569_dependentPrefix_allTraces
    {qlog : Circuit Goldilocks → ℕ} {fri₀ : FriParams}
    (hbl : fri₀.logBlowup = 2) (hqn : 128 ≤ fri₀.numQueries)
    (hqpow : fri₀.queryPowBits = 20) (hcpow : fri₀.commitPowBits ≤ 64)
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    {S SQ NT rMax : ℕ}
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = false)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest)
    {Nv : K → FixedTrace Goldilocks → ℕ}
    (verifyM : K → FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hv : ∀ k T, ComputesByteVerifier (fixedCheckOfWith qlog (P k) (k₀ k) (sys k) T) (Nv k T)
      (verifyM k T))
    (hfaith : ∀ k T a l, Outcome (verifyM k T a) l true l →
      FixedAcceptsWith qlog (P k) (k₀ k) (sys k) T l a)
    {setup : OracleComp ByteAns K} {NP : ℕ}
    (hfree : TranscriptFree .v6Batch setup) (hNP : setup.QueryBound NP)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q W : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q)
    (hW : ∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) :
    prob (fun p l => AnyTraceInvalidWith qlog (P p.1) (k₀ p.1) (sys p.1) NT (verifyM p.1)
        (fun T l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) T
          (P p.1).bounds (569 / 1024) l d pb) l)
      (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  have hcore := prob_anyTraceInvalid_dependentPrefix_core (qlog := qlog) (multiArity := false)
    (L₀ := 5) (θ := 569 / 1024) (fri₀ := fri₀) (NT := NT) hcpow (by omega)
    (by norm_num) (by norm_num) (by rw [hbl]; norm_num) (by rw [hbl]; norm_num)
    setup hfree hNP P k₀ sys (fun k => pinnedGrammarFam (P k) (k₀ k) (sys k)) dummyGrammar
    (fun _ => rfl) (fun k => pinnedGrammarFam_parsesBytes (P k) (k₀ k) (sys k))
    (fun k => pinnedGrammarFam_maxDigests (P k) (k₀ k) (sys k))
    hS hSQ hrMax hP_fri hw hck hks hadm hpinOk hmainOk s₀ (εpcs := _) (by positivity)
    (fun k hf d => rbrSound_pcsTensorP_v6_569 ((sys k).withFixedCommit d)
      (hf.symm ▸ hbl) (hf.symm ▸ hqn) (hf.symm ▸ hqpow))
    (fun k _ d => by
      obtain ⟨hC, hZ, hpin, hβ, hγ, -⟩ := Admissible.pinningOk_sound (hpinOk k)
      exact roundErrP_le_128 ((sys k).withFixedCommit d) (P k).bounds.toBounds 5 hC hZ hβ hγ hpin)
    (fun k T lb st l2 L a hf hr hco hb hb' hacc f hf' => by
      have h := fixedSoundWith (qlog := qlog) (P k) (k₀ k) (sys k) T (hP_ma k) (hadm k)
        (hpinOk k) (hmainOk k) le_rfl (by have := congrArg FriParams.numQueries hf; omega) s₀
        lb st l2 L a hr hco hb hb' hacc f hf'
      rwa [hP_ma k] at h)
    (fun k T lb st l2 L L'' d pb hf hr hco hkeys hb hb' hpre hacc f hf' hfacc hgv =>
      extractedValidBytesField_cast_v6 (congrArg FriParams.numQueries hf) (hP_ma k) (hadm k)
        (hpinOk k) (hmainOk k) (by omega) s₀ hr hco hkeys hb hb' hpre hacc f hf' hfacc hgv)
    verifyM hv hfaith adv hQ hW
  refine (prob_mono (fun p _ h => ?_) (afterSetup setup adv) []).trans hcore
  obtain ⟨T, hT, hNT, hlog⟩ := h
  exact ⟨T, hT, hNT, logInvalidAccepted_field_of_plain_field_baseWith (qlog := qlog)
    (hw p.1) (hck p.1) (hks p.1) hT ((congrArg FriParams.logBlowup (hP_fri p.1)).trans hbl)
    (hadm p.1) (hplainC p.1) hlog⟩

/-- **Dependent-prefix simultaneous extraction (all valid fixed traces, arbitrary `qlog`, binary
`v6`, tight bound).** For any transcript-free prefix `setup` (`≤ NP` queries), the template
`(P k, k₀ k, sys k)` may depend arbitrarily on `setup`'s output `k : K` (subject to shared FRI
parameters `fri₀` and uniform caps `S, SQ, NT, rMax`). For any continuation `adv k` with at most
`Q` queries and transcript load at most `W`, the probability that the final log contains an
accepted verification whose extracted witness fails `ExtractedFieldPlainBaseValidBytes` for *any*
valid fixed trace `T` of `sys k` with `fixedRootQueries ≤ NT` is at most
`prefixSimBound NT SQ NP Q W`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_allTraces_tightWith
    {qlog : Circuit Goldilocks → ℕ} {fri₀ : FriParams}
    (hbl : fri₀.logBlowup = 2) (hqn : 128 ≤ fri₀.numQueries)
    (hqpow : fri₀.queryPowBits = 20) (hcpow : fri₀.commitPowBits ≤ 64)
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = false)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k T, ComputesByteVerifier (fixedCheckOfWith qlog (P k) (k₀ k) (sys k) T)
        (fixedRootQueries starkModel (sys k) T +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards)
        (verifyM k T)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => AnyTraceInvalidWith qlog (P p.1) (k₀ p.1) (sys p.1) NT (verifyM p.1)
              (fun T l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) T
                (P p.1).bounds (569 / 1024) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  choose verifyM hv hfaith using fun k T =>
    exists_fixedFaithfulWith (qlog := qlog) (P k) (k₀ k) (sys k) T
  exact ⟨verifyM, hv, fun _ _ hfree hNP _ adv _ _ hQ hW =>
    prob_v6_569_dependentPrefix_allTraces hbl hqn hqpow hcpow P k₀ sys hS hSQ hrMax hP_fri hP_ma
      hw hck hks hadm hpinOk hmainOk hplainC s₀ verifyM hv hfaith hfree hNP adv hQ hW⟩

/-- **Dependent-prefix simultaneous extraction (explicit `T : K → FixedTrace Goldilocks`, arbitrary
`qlog`, binary `v6`, tight bound).** Covers both `TA(dV)` and fully dependent `(P, k₀, sys, T)`
as in `MultiStark.FixedIxvmKey`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tightWith
    {qlog : Circuit Goldilocks → ℕ} {fri₀ : FriParams}
    (hbl : fri₀.logBlowup = 2) (hqn : 128 ≤ fri₀.numQueries)
    (hqpow : fri₀.queryPowBits = 20) (hcpow : fri₀.commitPowBits ≤ 64)
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (T : K → FixedTrace Goldilocks) (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hNT : ∀ k, fixedRootQueries starkModel (sys k) (T k) ≤ NT)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = false)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hT : ∀ k, fixedTraceOk (sys k) (T k) = true)
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k, ComputesByteVerifier (fixedCheckOfWith qlog (P k) (k₀ k) (sys k) (T k))
        (fixedRootQueries starkModel (sys k) (T k) +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards) (verifyM k)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => LogInvalidAcceptedWith qlog (P p.1) (k₀ p.1) (verifyM p.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) (T p.1)
                (P p.1).bounds (569 / 1024) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_allTraces_tightWith (qlog := qlog)
      hbl hqn hqpow hcpow P k₀ sys S SQ NT rMax hS hSQ hrMax hP_fri hP_ma hw hck hks hadm
      hpinOk hmainOk hplainC s₀
  exact ⟨fun k => vM k (T k), fun k => hv k (T k), fun setup NP hfree hNP A adv Q W hQ hW =>
    (prob_mono (fun p _ hl => ⟨T p.1, hT p.1, hNT p.1, hl⟩) _ _).trans
      (h setup NP hfree hNP A adv Q W hQ hW)⟩

/-- Strict-verifier (`Stark.quotientLog`, `LogInvalidAccepted`) instance of
`verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tightWith`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tight
    {fri₀ : FriParams} (hbl : fri₀.logBlowup = 2) (hqn : 128 ≤ fri₀.numQueries)
    (hqpow : fri₀.queryPowBits = 20) (hcpow : fri₀.commitPowBits ≤ 64)
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (T : K → FixedTrace Goldilocks) (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hNT : ∀ k, fixedRootQueries starkModel (sys k) (T k) ≤ NT)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = false)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hT : ∀ k, fixedTraceOk (sys k) (T k) = true)
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k, ComputesByteVerifier (fixedCheckOf (P k) (k₀ k) (sys k) (T k))
        (fixedRootQueries starkModel (sys k) (T k) +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards) (verifyM k)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => LogInvalidAccepted (P p.1) (k₀ p.1) (verifyM p.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) (T p.1)
                (P p.1).bounds (569 / 1024) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with]
  exact verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tightWith
    (qlog := Stark.quotientLog) hbl hqn hqpow hcpow P k₀ sys T S SQ NT rMax hS hSQ hNT hrMax
    hP_fri hP_ma hw hck hks hT hadm hpinOk hmainOk hplainC s₀

/-- Weak-verifier (`qlog = fun _ => 0`, `fixedCheckWeakOf`) instance of
`verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tightWith`. -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_dependentPrefix_tight
    {fri₀ : FriParams} (hbl : fri₀.logBlowup = 2) (hqn : 128 ≤ fri₀.numQueries)
    (hqpow : fri₀.queryPowBits = 20) (hcpow : fri₀.commitPowBits ≤ 64)
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (T : K → FixedTrace Goldilocks) (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hNT : ∀ k, fixedRootQueries starkModel (sys k) (T k) ≤ NT)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = false)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hT : ∀ k, fixedTraceOk (sys k) (T k) = true)
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k, ComputesByteVerifier (fixedCheckWeakOf (P k) (k₀ k) (sys k) (T k))
        (fixedRootQueries starkModel (sys k) (T k) +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards) (verifyM k)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => LogInvalidAcceptedWith (fun _ => 0) (P p.1) (k₀ p.1) (verifyM p.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) (T p.1)
                (P p.1).bounds (569 / 1024) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W :=
  verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_tightWith (qlog := fun _ => 0)
    hbl hqn hqpow hcpow P k₀ sys T S SQ NT rMax hS hSQ hNT hrMax hP_fri hP_ma hw hck hks hT
    hadm hpinOk hmainOk hplainC s₀

/-- **Simultaneous extraction over all valid fixed traces for a fixed template `(P, k₀, sys)`**
(binary `v6`, arbitrary `qlog`, **no `TranscriptFree` hypothesis**): any byte-level computation `E`
with at most `Q` queries and transcript load at most `W` — including one with an arbitrary
transcript-querying prefix — satisfies `simBound NT SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_allTraces_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (Q W : ℕ),
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun _ l => AnyTraceInvalidWith qlog P k₀ sys NT verifyM
            (fun T l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb)
            l) E [] ≤ simBound NT SQ Q W := by
  intro SQ
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_sim_dependentPrefix_allTraces_tightWith (qlog := qlog)
      (K := Unit) (fri₀ := P.fri) hbl hqn hqpow hcpow (fun _ => P) (fun _ => k₀) (fun _ => sys)
      P.bounds.shards SQ NT (pinnedSpongeMaxSteps P.bounds.toBounds 32)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl) (fun _ => hma)
      (fun _ => hw) (fun _ => hck) (fun _ => hks) (fun _ => hadm) (fun _ => hpinOk)
      (fun _ => hmainOk) (fun _ => hplainC) s₀
  refine ⟨vM (), hv (), fun A E Q W hQ hW => ?_⟩
  have heq : afterSetup (.pure () : OracleComp ByteAns Unit) (fun _ => E) =
      E.bind fun a => .pure ((), a) := rfl
  have hrun := h (.pure ()) 0 (transcriptFree_pure _ ()) (queryBound_pure _ 0)
    A (fun _ => E) Q W (fun _ => hQ) (fun _ => hW)
  rwa [heq, prob_bind_pure, prefixSimBound_zero_prefix] at hrun

/-- **Adaptive fixed-trace simultaneous extraction** (binary `v6`, arbitrary `qlog`, no
`TranscriptFree` hypothesis): `TOf a` may depend arbitrarily on the outcome of `E` (in particular
on `dV` from a prefix `keygenRoot sysV TV` in `E = afterSetup setupV adv`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_adaptiveTrace_tightWith
    {qlog : Circuit Goldilocks → ℕ} {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (TOf : A → FixedTrace Goldilocks) (Q W : ℕ),
        (∀ a, fixedTraceOk sys (TOf a) = true) →
        (∀ a, fixedRootQueries starkModel sys (TOf a) ≤ NT) →
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun a l => LogInvalidAcceptedWith qlog P k₀ (verifyM (TOf a))
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys (TOf a) P.bounds (569 / 1024)
              l d pb) l) E [] ≤ simBound NT SQ Q W := by
  intro SQ
  obtain ⟨vM, hv, h⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_allTraces_tightWith
    (qlog := qlog) NT hw hck hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨vM, hv, fun A E TOf Q W hT hNT hQ hW =>
    (prob_mono (fun a _ hl => ⟨TOf a, hT a, hNT a, hl⟩) E []).trans (h A E Q W hQ hW)⟩

/-- Strict-verifier adaptive-trace simultaneous extraction (binary `v6`). -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_adaptiveTrace_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (TOf : A → FixedTrace Goldilocks) (Q W : ℕ),
        (∀ a, fixedTraceOk sys (TOf a) = true) →
        (∀ a, fixedRootQueries starkModel sys (TOf a) ≤ NT) →
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun a l => LogInvalidAccepted P k₀ (verifyM (TOf a))
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys (TOf a) P.bounds (569 / 1024)
              l d pb) l) E [] ≤ simBound NT SQ Q W := by
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with]
  exact verifyBytesPinned_knowledgeField_v6_569_sim_adaptiveTrace_tightWith
    (qlog := Stark.quotientLog) NT hw hck hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk
    hplainC s₀

/-- Weak-verifier adaptive-trace simultaneous extraction (binary `v6`). -/
theorem verifyBytesPinnedWeak_knowledgeField_v6_569_sim_adaptiveTrace_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (TOf : A → FixedTrace Goldilocks) (Q W : ℕ),
        (∀ a, fixedTraceOk sys (TOf a) = true) →
        (∀ a, fixedRootQueries starkModel sys (TOf a) ≤ NT) →
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun a l => LogInvalidAcceptedWith (fun _ => 0) P k₀ (verifyM (TOf a))
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys (TOf a) P.bounds (569 / 1024)
              l d pb) l) E [] ≤ simBound NT SQ Q W :=
  verifyBytesPinned_knowledgeField_v6_569_sim_adaptiveTrace_tightWith (qlog := fun _ => 0)
    NT hw hck hks hma hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀

/-! ## 8. Multi-arity EP1 (`ep1Balanced`, `ep1UltraZk`) dependent-prefix and adaptive-trace headlines -/

private theorem prob_multi_dependentPrefix_allTraces
    {fri₀ : FriParams} {L₀ : ℕ} {θ : ℝ}
    (hbl : fri₀.logBlowup = 4)
    (hqn : 0 < fri₀.numQueries) (hcpow : fri₀.commitPowBits ≤ 64) (hqpow : fri₀.queryPowBits ≤ 64)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ 4 < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ 4) / (θ ^ 2 - (1 / 2 : ℝ) ^ 4) < L₀ + 1)
    (hθ2 : 1 < θ * 2 ^ 4)
    (hpcs : ∀ (sys : System Goldilocks Digest), sys.fri = fri₀ →
      PinnedPcsRbr true starkModel sys θ ((3 / 4 : ℝ) / 2 ^ 128))
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    {S SQ NT rMax : ℕ}
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = true)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 L₀ (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest)
    {Nv : K → FixedTrace Goldilocks → ℕ}
    (verifyM : K → FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hv : ∀ k T, ComputesByteVerifier (fixedCheckOf (P k) (k₀ k) (sys k) T) (Nv k T) (verifyM k T))
    (hfaith : ∀ k T a l, Outcome (verifyM k T a) l true l →
      FixedAccepts (P k) (k₀ k) (sys k) T l a)
    {setup : OracleComp ByteAns K} {NP : ℕ}
    (hfree : TranscriptFree .v6Batch setup) (hNP : setup.QueryBound NP)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q W : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q)
    (hW : ∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) :
    prob (fun p l => ∃ T : FixedTrace Goldilocks, fixedTraceOk (sys p.1) T = true ∧
        fixedRootQueries starkModel (sys p.1) T ≤ NT ∧
        LogInvalidAccepted (P p.1) (k₀ p.1) (verifyM p.1 T)
          (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) T
            (P p.1).bounds θ l d pb) l)
      (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  have hcore := prob_anyTraceInvalid_dependentPrefix_core (qlog := Stark.quotientLog)
    (multiArity := true) (L₀ := L₀) (θ := θ) (fri₀ := fri₀) (NT := NT) hcpow hqpow hθ0 hθ1
    (by rwa [hbl]) (by rwa [hbl]) setup hfree hNP P k₀ sys
    (fun k => pinnedGrammarFamM (P k) (k₀ k) (sys k)) dummyGrammar
    (fun _ => rfl) (fun k => pinnedGrammarFamM_parsesBytes (P k) (k₀ k) (sys k))
    (fun k => pinnedGrammarFamM_maxDigests (P k) (k₀ k) (sys k))
    hS hSQ hrMax hP_fri hw hck hks hadm hpinOk hmainOk s₀ (by positivity)
    (fun k hf d => hpcs ((sys k).withFixedCommit d) hf)
    (fun k _ d => by
      obtain ⟨hC, hZ, hpin, hβ, hγ, -⟩ := Admissible.pinningOk_sound (hpinOk k)
      exact roundErrP_le_128 ((sys k).withFixedCommit d) (P k).bounds.toBounds L₀ hC hZ hβ hγ hpin)
    (fun k T lb st l2 L a hf hr hco hb hb' hacc f hf' => by
      have h := fixedSoundM (P k) (k₀ k) (sys k) T (hP_ma k) (hadm k)
        (hpinOk k) (hmainOk k) le_rfl (by have := congrArg FriParams.numQueries hf; omega) s₀
        lb st l2 L a hr hco hb hb' hacc f hf'
      rwa [hP_ma k] at h)
    (fun k T lb st l2 L L'' d pb hf hr hco hkeys hb hb' hpre hacc f hf' hfacc hgv =>
      extractedValidBytesField_cast_multi (congrArg FriParams.numQueries hf) (hP_ma k) (hadm k)
        (hpinOk k) (hmainOk k) hqn s₀ hr hco hkeys hb hb' hpre hacc f hf' hfacc hgv)
    verifyM (fun k T => by rw [← fixedCheckOf_eq_with]; exact hv k T) hfaith adv hQ hW
  refine (prob_mono (fun p _ h => ?_) (afterSetup setup adv) []).trans hcore
  obtain ⟨T, hT, hNT, hlog⟩ := h
  have hdec := decodeKey_keyWith (Key.wireOk_spec (hw p.1)) (hck p.1)
  have hsys := keyWith_toPinnedSystem (hks p.1)
  obtain ⟨hfixed, -, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound (hadm p.1)
  have hθ' : 1 < θ * 2 ^ (P p.1).fri.logBlowup := by
    rwa [(congrArg FriParams.logBlowup (hP_fri p.1)).trans hbl]
  refine ⟨T, hT, hNT, ?_⟩
  rw [← LogInvalidAccepted_eq_with]
  exact hlog.mono fun _ _ _ _ hacc hv' =>
    extractedFieldPlainBaseValidBytes_of_valid hdec hsys hfixed (hplainC p.1) hT hθ' hacc hv'

private theorem verifyBytesPinned_knowledgeField_multi_sim_dependentPrefix_allTraces_tight
    {fri₀ : FriParams} {L₀ : ℕ} {θ : ℝ}
    (hbl : fri₀.logBlowup = 4)
    (hqn : 0 < fri₀.numQueries) (hcpow : fri₀.commitPowBits ≤ 64) (hqpow : fri₀.queryPowBits ≤ 64)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hgap : (1 / 2 : ℝ) ^ 4 < θ ^ 2)
    (hL : (θ - (1 / 2 : ℝ) ^ 4) / (θ ^ 2 - (1 / 2 : ℝ) ^ 4) < L₀ + 1)
    (hθ2 : 1 < θ * 2 ^ 4)
    (hpcs : ∀ (sys : System Goldilocks Digest), sys.fri = fri₀ →
      PinnedPcsRbr true starkModel sys θ ((3 / 4 : ℝ) / 2 ^ 128))
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = fri₀)
    (hP_ma : ∀ k, (P k).multiArity = true)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 L₀ (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k T, ComputesByteVerifier (fixedCheckOf (P k) (k₀ k) (sys k) T)
        (fixedRootQueries starkModel (sys k) T +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards)
        (verifyM k T)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => ∃ T : FixedTrace Goldilocks, fixedTraceOk (sys p.1) T = true ∧
              fixedRootQueries starkModel (sys p.1) T ≤ NT ∧
              LogInvalidAccepted (P p.1) (k₀ p.1) (verifyM p.1 T)
                (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) T
                  (P p.1).bounds θ l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  choose verifyM hv hfaith using fun k T => exists_fixedFaithful (P k) (k₀ k) (sys k) T
  exact ⟨verifyM, hv, fun _ _ hfree hNP _ adv _ _ hQ hW =>
    prob_multi_dependentPrefix_allTraces hbl hqn hcpow hqpow hθ0 hθ1 hgap hL hθ2 hpcs
      P k₀ sys hS hSQ hrMax hP_fri hP_ma hw hck hks hadm hpinOk hmainOk hplainC s₀
      verifyM hv hfaith hfree hNP adv hQ hW⟩

/-- **Dependent-prefix simultaneous extraction (`ep1Balanced`, `FriParams.compact400KBBalanced`,
`θ = 77 / 256`, `L = 8`, variable arity, tight bound).** -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_sim_dependentPrefix_tight
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (T : K → FixedTrace Goldilocks) (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hNT : ∀ k, fixedRootQueries starkModel (sys k) (T k) ≤ NT)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = FriParams.compact400KBBalanced)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hT : ∀ k, fixedTraceOk (sys k) (T k) = true)
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 8 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k, ComputesByteVerifier (fixedCheckOf (P k) (k₀ k) (sys k) (T k))
        (fixedRootQueries starkModel (sys k) (T k) +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards) (verifyM k)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => LogInvalidAccepted (P p.1) (k₀ p.1) (verifyM p.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) (T p.1)
                (P p.1).bounds (77 / 256) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_dependentPrefix_allTraces_tight
      (fri₀ := FriParams.compact400KBBalanced) (L₀ := 8) (θ := 77 / 256)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hf => ⟨by rw [hf]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBBalanced sys' hf (by rw [hf]; decide) v hs⟩)
      P k₀ sys S SQ NT rMax hS hSQ hrMax hP_fri
      (fun k => VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced (hP_fri k))
      hw hck hks hadm hpinOk hmainOk hplainC s₀
  exact ⟨fun k => vM k (T k), fun k => hv k (T k), fun setup NP hfree hNP A adv Q W hQ hW =>
    (prob_mono (fun p _ hl => ⟨T p.1, hT p.1, hNT p.1, hl⟩) _ _).trans
      (h setup NP hfree hNP A adv Q W hQ hW)⟩

/-- **Dependent-prefix simultaneous extraction (`ep1UltraZk`, `FriParams.ultraCompact400KBZk`,
`θ = 37 / 128`, `L = 10`, variable arity, non-hiding proof shape, tight bound).** -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_sim_dependentPrefix_tight
    {K : Type} (P : K → Profile) (k₀ : K → Key) (sys : K → System Goldilocks Digest)
    (T : K → FixedTrace Goldilocks) (S SQ NT rMax : ℕ)
    (hS : ∀ k, (P k).bounds.shards ≤ S)
    (hSQ : ∀ k, (P k).bounds.shards * shardQueriesPinnedSponge (sys k) (P k).bounds.toBounds 32 ≤ SQ)
    (hNT : ∀ k, fixedRootQueries starkModel (sys k) (T k) ≤ NT)
    (hrMax : ∀ k, pinnedSpongeMaxSteps (P k).bounds.toBounds 32 ≤ rMax)
    (hP_fri : ∀ k, (P k).fri = FriParams.ultraCompact400KBZk)
    (hw : ∀ k, (k₀ k).wireOk = true)
    (hck : ∀ k, (keyWith (k₀ k) default).check = true)
    (hks : ∀ k, (keyWith (k₀ k) default).toPinnedSystem = some (sys k))
    (hT : ∀ k, fixedTraceOk (sys k) (T k) = true)
    (hadm : ∀ k, (sys k).admissible = true)
    (hpinOk : ∀ k, Admissible.pinningOk Goldilocks.order 3 10 (P k).bounds (sys k) = true)
    (hmainOk : ∀ k, Admissible.mainWidthOk (sys k) = true)
    (hplainC : ∀ k, Admissible.constraintsPlainOk (sys k) = true) (s₀ : Digest) :
    ∃ verifyM : K → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ k, ComputesByteVerifier (fixedCheckOf (P k) (k₀ k) (sys k) (T k))
        (fixedRootQueries starkModel (sys k) (T k) +
          ByteQueries.pinnedBatchQueries (sys k).fri.numQueries (P k).bounds.shards) (verifyM k)) ∧
      ∀ (setup : OracleComp ByteAns K) (NP : ℕ),
        TranscriptFree .v6Batch setup → setup.QueryBound NP →
        ∀ (A : Type) (adv : K → OracleComp ByteAns A) (Q W : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          (∀ k, (adv k).QueryCost (transcriptLoad .v6Batch (S + 1)) W) →
          prob (fun p l => LogInvalidAccepted (P p.1) (k₀ p.1) (verifyM p.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ p.1) (sys p.1) (T p.1)
                (P p.1).bounds (37 / 128) l d pb) l)
            (afterSetup setup adv) [] ≤ prefixSimBound NT SQ NP Q W := by
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_dependentPrefix_allTraces_tight
      (fri₀ := FriParams.ultraCompact400KBZk) (L₀ := 10) (θ := 37 / 128)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hf => ⟨by rw [hf]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys' hf (by rw [hf]; decide) v hs⟩)
      P k₀ sys S SQ NT rMax hS hSQ hrMax hP_fri
      (fun k => VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk (hP_fri k))
      hw hck hks hadm hpinOk hmainOk hplainC s₀
  exact ⟨fun k => vM k (T k), fun k => hv k (T k), fun setup NP hfree hNP A adv Q W hQ hW =>
    (prob_mono (fun p _ hl => ⟨T p.1, hT p.1, hNT p.1, hl⟩) _ _).trans
      (h setup NP hfree hNP A adv Q W hQ hW)⟩

/-- **Adaptive fixed-trace simultaneous extraction (`ep1Balanced`, no `TranscriptFree` hypothesis):**
for a fixed template `(P, k₀, sys)` (as in `FixedHopKey` at fixed predecessor key length), `TOf a`
may depend arbitrarily on the outcome of any byte-level computation `E` at exact
`simBound NT SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_sim_adaptiveTrace_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hfri : P.fri = FriParams.compact400KBBalanced)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 8 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (TOf : A → FixedTrace Goldilocks) (Q W : ℕ),
        (∀ a, fixedTraceOk sys (TOf a) = true) →
        (∀ a, fixedRootQueries starkModel sys (TOf a) ≤ NT) →
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun a l => LogInvalidAccepted P k₀ (verifyM (TOf a))
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys (TOf a) P.bounds (77 / 256)
              l d pb) l) E [] ≤ simBound NT SQ Q W := by
  intro SQ
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_dependentPrefix_allTraces_tight
      (fri₀ := FriParams.compact400KBBalanced) (L₀ := 8) (θ := 77 / 256) (K := Unit)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hf => ⟨by rw [hf]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBBalanced sys' hf (by rw [hf]; decide) v hs⟩)
      (fun _ => P) (fun _ => k₀) (fun _ => sys)
      P.bounds.shards SQ NT (pinnedSpongeMaxSteps P.bounds.toBounds 32)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => hfri)
      (fun _ => VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced hfri)
      (fun _ => hw) (fun _ => hck) (fun _ => hks) (fun _ => hadm) (fun _ => hpinOk)
      (fun _ => hmainOk) (fun _ => hplainC) s₀
  refine ⟨vM (), hv (), fun A E TOf Q W hT hNT hQ hW => ?_⟩
  have heq : afterSetup (.pure () : OracleComp ByteAns Unit) (fun _ => E) =
      E.bind fun a => .pure ((), a) := rfl
  have hrun := h (.pure ()) 0 (transcriptFree_pure _ ()) (queryBound_pure _ 0)
    A (fun _ => E) Q W (fun _ => hQ) (fun _ => hW)
  rw [heq, prob_bind_pure, prefixSimBound_zero_prefix] at hrun
  exact (prob_mono (fun a _ hl => ⟨TOf a, hT a, hNT a, hl⟩) E []).trans hrun

/-- **Adaptive fixed-trace simultaneous extraction (`ep1UltraZk`, no `TranscriptFree` hypothesis):**
non-hiding proof shape, exact `simBound NT SQ Q W`. -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_sim_adaptiveTrace_tight
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    (NT : ℕ) (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys)
    (hfri : P.fri = FriParams.ultraCompact400KBZk)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 10 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM : FixedTrace Goldilocks → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ T, ComputesByteVerifier (fixedCheckOf P k₀ sys T)
        (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) (verifyM T)) ∧
      ∀ (A : Type) (E : OracleComp ByteAns A) (TOf : A → FixedTrace Goldilocks) (Q W : ℕ),
        (∀ a, fixedTraceOk sys (TOf a) = true) →
        (∀ a, fixedRootQueries starkModel sys (TOf a) ≤ NT) →
        E.QueryBound Q → E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W →
        prob (fun a l => LogInvalidAccepted P k₀ (verifyM (TOf a))
            (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys (TOf a) P.bounds (37 / 128)
              l d pb) l) E [] ≤ simBound NT SQ Q W := by
  intro SQ
  obtain ⟨vM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_dependentPrefix_allTraces_tight
      (fri₀ := FriParams.ultraCompact400KBZk) (L₀ := 10) (θ := 37 / 128) (K := Unit)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hf => ⟨by rw [hf]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys' hf (by rw [hf]; decide) v hs⟩)
      (fun _ => P) (fun _ => k₀) (fun _ => sys)
      P.bounds.shards SQ NT (pinnedSpongeMaxSteps P.bounds.toBounds 32)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => hfri)
      (fun _ => VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk hfri)
      (fun _ => hw) (fun _ => hck) (fun _ => hks) (fun _ => hadm) (fun _ => hpinOk)
      (fun _ => hmainOk) (fun _ => hplainC) s₀
  refine ⟨vM (), hv (), fun A E TOf Q W hT hNT hQ hW => ?_⟩
  have heq : afterSetup (.pure () : OracleComp ByteAns Unit) (fun _ => E) =
      E.bind fun a => .pure ((), a) := rfl
  have hrun := h (.pure ()) 0 (transcriptFree_pure _ ()) (queryBound_pure _ 0)
    A (fun _ => E) Q W (fun _ => hQ) (fun _ => hW)
  rw [heq, prob_bind_pure, prefixSimBound_zero_prefix] at hrun
  exact (prob_mono (fun a _ hl => ⟨TOf a, hT a, hNT a, hl⟩) E []).trans hrun

/-! ## 9. Concrete 2-stage (`aggregation-c`) and `n`-stage (`FixedHop`) theorems -/

/-- **Two-stage dependent key generation (`setupV → k → keygenRoot (sysA k) (TA k) → dA → adv`),**
simultaneous tight extraction for both the fixed stage-1 key `(PV, kV, sysV, TV)` and the
dependent stage-2 key `(PA k, kA k, sysA k, TA k)` (binary `v6`, arbitrary `qlog`). -/
theorem dependentTwoKey_sim_tightWith
    {qlog : Circuit Goldilocks → ℕ}
    {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainV : Admissible.mainWidthOk sysV = true)
    (hplainV : Admissible.constraintsPlainOk sysV = true)
    {K : Type} {friA : FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : K → Profile) (kA : K → Key) (sysA : K → System Goldilocks Digest)
    (TA : K → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ k, (PA k).bounds.shards ≤ SA)
    (hSQA : ∀ k, (PA k).bounds.shards *
      shardQueriesPinnedSponge (sysA k) (PA k).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ k, fixedRootQueries starkModel (sysA k) (TA k) ≤ NTA)
    (hrMaxA : ∀ k, pinnedSpongeMaxSteps (PA k).bounds.toBounds 32 ≤ rMaxA)
    (hPA_fri : ∀ k, (PA k).fri = friA)
    (hPA_ma : ∀ k, (PA k).multiArity = false)
    (hwA : ∀ k, (kA k).wireOk = true)
    (hckA : ∀ k, (keyWith (kA k) default).check = true)
    (hksA : ∀ k, (keyWith (kA k) default).toPinnedSystem = some (sysA k))
    (hTA : ∀ k, fixedTraceOk (sysA k) (TA k) = true)
    (hadmA : ∀ k, (sysA k).admissible = true)
    (hpinA : ∀ k, Admissible.pinningOk Goldilocks.order 3 5 (PA k).bounds (sysA k) = true)
    (hmainA : ∀ k, Admissible.mainWidthOk (sysA k) = true)
    (hplainA : ∀ k, Admissible.constraintsPlainOk (sysA k) = true)
    (s₀ : Digest) :
    let NTV := fixedRootQueries starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (vA : K → Digest × PinnedBatch → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedCheckOfWith qlog PV kV sysV TV)
        (NTV + ByteQueries.pinnedBatchQueries sysV.fri.numQueries PV.bounds.shards) vV ∧
      (∀ k, ComputesByteVerifier (fixedCheckOfWith qlog (PA k) (kA k) (sysA k) (TA k))
        (fixedRootQueries starkModel (sysA k) (TA k) +
          ByteQueries.pinnedBatchQueries (sysA k).fri.numQueries (PA k).bounds.shards) (vA k)) ∧
      ∀ (setupV : OracleComp ByteAns K) (NSV : ℕ),
        TranscriptFree .v6Batch setupV → setupV.QueryBound NSV →
        ∀ (A : Type) (adv : K × Digest → OracleComp ByteAns A) (Q WV WA : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
          prob (fun r l =>
              LogInvalidAcceptedWith qlog PV kV vV
                (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024)
                  l d pb) l ∨
              LogInvalidAcceptedWith qlog (PA r.1.1) (kA r.1.1) (vA r.1.1)
                (fun l d pb => ExtractedFieldPlainBaseValidBytes (kA r.1.1) (sysA r.1.1) (TA r.1.1)
                  (PA r.1.1).bounds (569 / 1024) l d pb) l)
            (afterSetup (afterSetup setupV fun k => keygenRoot (sysA k) (TA k)) adv) [] ≤
            prefixSimBound NTV SQV (NSV + NTA) Q WV +
              prefixSimBound NTA SQA (NSV + NTA) Q WA := by
  intro NTV SQV
  choose vV hvV hfV using fun T => exists_fixedFaithfulWith (qlog := qlog) PV kV sysV T
  choose vA hvA hfA using fun k T =>
    exists_fixedFaithfulWith (qlog := qlog) (PA k) (kA k) (sysA k) T
  refine ⟨vV TV, fun k => vA k (TA k), hvV TV, fun k => hvA k (TA k), ?_⟩
  intro setupV NSV hfreeV hNSV A adv Q WV WA hQ hWV hWA
  let fullSetup := afterSetup setupV fun k => keygenRoot (sysA k) (TA k)
  have hfreeFull : TranscriptFree .v6Batch fullSetup :=
    transcriptFree_afterSetup hfreeV fun k => transcriptFree_keygenRoot (sysA k) (TA k)
  have hNFull : fullSetup.QueryBound (NSV + NTA) :=
    queryBound_afterSetup hNSV fun k =>
      (queryBound_keygenRootComp .v6Batch (sysA k) (TA k)).mono (hNTA k)
  have hbV := (prob_mono (fun _ _ hl => ⟨TV, hTV, le_rfl, hl⟩) (afterSetup fullSetup adv) []).trans
    (prob_v6_569_dependentPrefix_allTraces (K := K × Digest) hblV hqnV hqpowV hcpowV
      (fun _ => PV) (fun _ => kV) (fun _ => sysV)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => rfl)
      (fun _ => hmaV) (fun _ => hwV) (fun _ => hckV) (fun _ => hksV)
      (fun _ => hadmV) (fun _ => hpinV) (fun _ => hmainV) (fun _ => hplainV) s₀
      (fun _ => vV) (fun _ => hvV) (fun _ => hfV) hfreeFull hNFull adv hQ hWV)
  have hbA := (prob_mono (fun r _ hl => ⟨TA r.1.1, hTA r.1.1, hNTA r.1.1, hl⟩)
      (afterSetup fullSetup adv) []).trans
    (prob_v6_569_dependentPrefix_allTraces (K := K × Digest) hblA hqnA hqpowA hcpowA
      (fun p => PA p.1) (fun p => kA p.1) (fun p => sysA p.1)
      (fun p => hSA p.1) (fun p => hSQA p.1) (fun p => hrMaxA p.1) (fun p => hPA_fri p.1)
      (fun p => hPA_ma p.1) (fun p => hwA p.1) (fun p => hckA p.1) (fun p => hksA p.1)
      (fun p => hadmA p.1) (fun p => hpinA p.1) (fun p => hmainA p.1) (fun p => hplainA p.1) s₀
      (fun p => vA p.1) (fun p => hvA p.1) (fun p => hfA p.1) hfreeFull hNFull adv hQ hWA)
  exact (prob_or_le _ _ (afterSetup fullSetup adv) []).trans (add_le_add hbV hbA)

/-- **Root-only 2-stage dependent keygen (`keygenRoot sysV TV → dV → keygenRoot (sysA dV) (TA dV) → adv`).** -/
theorem dependentTwoKey_rootOnly_sim_tightWith
    {qlog : Circuit Goldilocks → ℕ}
    {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainV : Admissible.mainWidthOk sysV = true)
    (hplainV : Admissible.constraintsPlainOk sysV = true)
    {friA : FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : Digest → Profile) (kA : Digest → Key) (sysA : Digest → System Goldilocks Digest)
    (TA : Digest → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ d, (PA d).bounds.shards ≤ SA)
    (hSQA : ∀ d, (PA d).bounds.shards *
      shardQueriesPinnedSponge (sysA d) (PA d).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ d, fixedRootQueries starkModel (sysA d) (TA d) ≤ NTA)
    (hrMaxA : ∀ d, pinnedSpongeMaxSteps (PA d).bounds.toBounds 32 ≤ rMaxA)
    (hPA_fri : ∀ d, (PA d).fri = friA)
    (hPA_ma : ∀ d, (PA d).multiArity = false)
    (hwA : ∀ d, (kA d).wireOk = true)
    (hckA : ∀ d, (keyWith (kA d) default).check = true)
    (hksA : ∀ d, (keyWith (kA d) default).toPinnedSystem = some (sysA d))
    (hTA : ∀ d, fixedTraceOk (sysA d) (TA d) = true)
    (hadmA : ∀ d, (sysA d).admissible = true)
    (hpinA : ∀ d, Admissible.pinningOk Goldilocks.order 3 5 (PA d).bounds (sysA d) = true)
    (hmainA : ∀ d, Admissible.mainWidthOk (sysA d) = true)
    (hplainA : ∀ d, Admissible.constraintsPlainOk (sysA d) = true)
    (s₀ : Digest) :
    let NTV := fixedRootQueries starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (vA : Digest → Digest × PinnedBatch → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedCheckOfWith qlog PV kV sysV TV)
        (NTV + ByteQueries.pinnedBatchQueries sysV.fri.numQueries PV.bounds.shards) vV ∧
      (∀ d, ComputesByteVerifier (fixedCheckOfWith qlog (PA d) (kA d) (sysA d) (TA d))
        (fixedRootQueries starkModel (sysA d) (TA d) +
          ByteQueries.pinnedBatchQueries (sysA d).fri.numQueries (PA d).bounds.shards) (vA d)) ∧
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q WV WA : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
        prob (fun r l =>
            LogInvalidAcceptedWith qlog PV kV vV
              (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024)
                l d pb) l ∨
            LogInvalidAcceptedWith qlog (PA r.1.1) (kA r.1.1) (vA r.1.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (kA r.1.1) (sysA r.1.1) (TA r.1.1)
                (PA r.1.1).bounds (569 / 1024) l d pb) l)
          (afterSetup (afterSetup (keygenRoot sysV TV) fun d => keygenRoot (sysA d) (TA d)) adv) [] ≤
          prefixSimBound NTV SQV (NTV + NTA) Q WV +
            prefixSimBound NTA SQA (NTV + NTA) Q WA := by
  intro NTV SQV
  obtain ⟨vV, vA, hvV, hvA, h⟩ := dependentTwoKey_sim_tightWith (qlog := qlog)
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinV hmainV hplainV
    hblA hqnA hqpowA hcpowA PA kA sysA TA SA SQA NTA rMaxA
    hSA hSQA hNTA hrMaxA hPA_fri hPA_ma hwA hckA hksA hTA hadmA hpinA hmainA hplainA s₀
  exact ⟨vV, vA, hvV, hvA, h (keygenRoot sysV TV) NTV (transcriptFree_keygenRoot sysV TV)
    (queryBound_keygenRootComp .v6Batch sysV TV)⟩

/-- **2-stage `aggregation-c` dependent keygen (strict verifier, `LogInvalidAccepted`):**
`keygenRootAndPlainDigest kV sysV TV` outputs `(dV, hV)` (the fixed-trace root `dV` and plain
BLAKE3 digest `hV` of `encodeKey (keyWith kV dV)`), matching
`MultiStark.FixedIxvmKey.aggregateSourceWithIxvmKeyFromDigest`, where `kA`, `sysA`, and `TA` all
depend on `(dV, hV)`. -/
theorem dependentTwoKey_rootAndPlainDigest_sim_tight
    {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainV : Admissible.mainWidthOk sysV = true)
    (hplainV : Admissible.constraintsPlainOk sysV = true)
    {friA : FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : Digest × Digest → Profile) (kA : Digest × Digest → Key)
    (sysA : Digest × Digest → System Goldilocks Digest)
    (TA : Digest × Digest → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ p, (PA p).bounds.shards ≤ SA)
    (hSQA : ∀ p, (PA p).bounds.shards *
      shardQueriesPinnedSponge (sysA p) (PA p).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ p, fixedRootQueries starkModel (sysA p) (TA p) ≤ NTA)
    (hrMaxA : ∀ p, pinnedSpongeMaxSteps (PA p).bounds.toBounds 32 ≤ rMaxA)
    (hPA_fri : ∀ p, (PA p).fri = friA)
    (hPA_ma : ∀ p, (PA p).multiArity = false)
    (hwA : ∀ p, (kA p).wireOk = true)
    (hckA : ∀ p, (keyWith (kA p) default).check = true)
    (hksA : ∀ p, (keyWith (kA p) default).toPinnedSystem = some (sysA p))
    (hTA : ∀ p, fixedTraceOk (sysA p) (TA p) = true)
    (hadmA : ∀ p, (sysA p).admissible = true)
    (hpinA : ∀ p, Admissible.pinningOk Goldilocks.order 3 5 (PA p).bounds (sysA p) = true)
    (hmainA : ∀ p, Admissible.mainWidthOk (sysA p) = true)
    (hplainA : ∀ p, Admissible.constraintsPlainOk (sysA p) = true)
    (s₀ : Digest) :
    let NTV := fixedRootQueries starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (vA : Digest × Digest → Digest × PinnedBatch → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedCheckOf PV kV sysV TV)
        (NTV + ByteQueries.pinnedBatchQueries sysV.fri.numQueries PV.bounds.shards) vV ∧
      (∀ p, ComputesByteVerifier (fixedCheckOf (PA p) (kA p) (sysA p) (TA p))
        (fixedRootQueries starkModel (sysA p) (TA p) +
          ByteQueries.pinnedBatchQueries (sysA p).fri.numQueries (PA p).bounds.shards) (vA p)) ∧
      ∀ (A : Type) (adv : (Digest × Digest) × Digest → OracleComp ByteAns A) (Q WV WA : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
        prob (fun r l =>
            LogInvalidAccepted PV kV vV
              (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024)
                l d pb) l ∨
            LogInvalidAccepted (PA r.1.1) (kA r.1.1) (vA r.1.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (kA r.1.1) (sysA r.1.1) (TA r.1.1)
                (PA r.1.1).bounds (569 / 1024) l d pb) l)
          (afterSetup (afterSetup (keygenRootAndPlainDigest kV sysV TV)
            fun p => keygenRoot (sysA p) (TA p)) adv) [] ≤
          prefixSimBound NTV SQV (NTV + 1 + NTA) Q WV +
            prefixSimBound NTA SQA (NTV + 1 + NTA) Q WA := by
  intro NTV SQV
  simp only [LogInvalidAccepted_eq_with, fixedCheckOf_eq_with]
  obtain ⟨vV, vA, hvV, hvA, h⟩ := dependentTwoKey_sim_tightWith (qlog := Stark.quotientLog)
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinV hmainV hplainV
    hblA hqnA hqpowA hcpowA PA kA sysA TA SA SQA NTA rMaxA
    hSA hSQA hNTA hrMaxA hPA_fri hPA_ma hwA hckA hksA hTA hadmA hpinA hmainA hplainA s₀
  exact ⟨vV, vA, hvV, hvA, h (keygenRootAndPlainDigest kV sysV TV) (NTV + 1)
    (transcriptFree_keygenRootAndPlainDigest kV sysV TV)
    (queryBound_keygenRootAndPlainDigest kV sysV TV)⟩

/-- **2-stage `aggregation-c` dependent keygen (weak verifier, `qlog = fun _ => 0`,
`fixedCheckWeakOf`).** -/
theorem dependentTwoKey_rootAndPlainDigest_sim_tight_weak
    {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainV : Admissible.mainWidthOk sysV = true)
    (hplainV : Admissible.constraintsPlainOk sysV = true)
    {friA : FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : Digest × Digest → Profile) (kA : Digest × Digest → Key)
    (sysA : Digest × Digest → System Goldilocks Digest)
    (TA : Digest × Digest → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ p, (PA p).bounds.shards ≤ SA)
    (hSQA : ∀ p, (PA p).bounds.shards *
      shardQueriesPinnedSponge (sysA p) (PA p).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ p, fixedRootQueries starkModel (sysA p) (TA p) ≤ NTA)
    (hrMaxA : ∀ p, pinnedSpongeMaxSteps (PA p).bounds.toBounds 32 ≤ rMaxA)
    (hPA_fri : ∀ p, (PA p).fri = friA)
    (hPA_ma : ∀ p, (PA p).multiArity = false)
    (hwA : ∀ p, (kA p).wireOk = true)
    (hckA : ∀ p, (keyWith (kA p) default).check = true)
    (hksA : ∀ p, (keyWith (kA p) default).toPinnedSystem = some (sysA p))
    (hTA : ∀ p, fixedTraceOk (sysA p) (TA p) = true)
    (hadmA : ∀ p, (sysA p).admissible = true)
    (hpinA : ∀ p, Admissible.pinningOk Goldilocks.order 3 5 (PA p).bounds (sysA p) = true)
    (hmainA : ∀ p, Admissible.mainWidthOk (sysA p) = true)
    (hplainA : ∀ p, Admissible.constraintsPlainOk (sysA p) = true)
    (s₀ : Digest) :
    let NTV := fixedRootQueries starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (vA : Digest × Digest → Digest × PinnedBatch → OracleComp ByteAns Bool),
      ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV)
        (NTV + ByteQueries.pinnedBatchQueries sysV.fri.numQueries PV.bounds.shards) vV ∧
      (∀ p, ComputesByteVerifier (fixedCheckWeakOf (PA p) (kA p) (sysA p) (TA p))
        (fixedRootQueries starkModel (sysA p) (TA p) +
          ByteQueries.pinnedBatchQueries (sysA p).fri.numQueries (PA p).bounds.shards) (vA p)) ∧
      ∀ (A : Type) (adv : (Digest × Digest) × Digest → OracleComp ByteAns A) (Q WV WA : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
        prob (fun r l =>
            LogInvalidAcceptedWith (fun _ => 0) PV kV vV
              (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024)
                l d pb) l ∨
            LogInvalidAcceptedWith (fun _ => 0) (PA r.1.1) (kA r.1.1) (vA r.1.1)
              (fun l d pb => ExtractedFieldPlainBaseValidBytes (kA r.1.1) (sysA r.1.1) (TA r.1.1)
                (PA r.1.1).bounds (569 / 1024) l d pb) l)
          (afterSetup (afterSetup (keygenRootAndPlainDigest kV sysV TV)
            fun p => keygenRoot (sysA p) (TA p)) adv) [] ≤
          prefixSimBound NTV SQV (NTV + 1 + NTA) Q WV +
            prefixSimBound NTA SQA (NTV + 1 + NTA) Q WA := by
  intro NTV SQV
  obtain ⟨vV, vA, hvV, hvA, h⟩ := dependentTwoKey_sim_tightWith (qlog := fun _ => 0)
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinV hmainV hplainV
    hblA hqnA hqpowA hcpowA PA kA sysA TA SA SQA NTA rMaxA
    hSA hSQA hNTA hrMaxA hPA_fri hPA_ma hwA hckA hksA hTA hadmA hpinA hmainA hplainA s₀
  exact ⟨vV, vA, hvV, hvA, h (keygenRootAndPlainDigest kV sysV TV) (NTV + 1)
    (transcriptFree_keygenRootAndPlainDigest kV sysV TV)
    (queryBound_keygenRootAndPlainDigest kV sysV TV)⟩

/-- **`n`-stage dependent setup simultaneous extraction (binary `v6`, arbitrary `qlog`).**
Stage `i : Fin n` may choose `(P i h, k₀ i h, sys i h, T i h)` depending arbitrarily on the full
history `h : StagedHist V i.val` of stages `0, …, i - 1`. Because the entire `n`-stage setup
`stagedSetup step n` is transcript-free with total query bound `totalSetup`, no later keygen stage
is charged to the `2 ^ (-128)` squeeze term. -/
theorem verifyBytesPinned_knowledgeField_v6_569_sim_staged_tightWith
    {qlog : Circuit Goldilocks → ℕ} {n : ℕ} {V : ℕ → Type}
    (fri : Fin n → FriParams)
    (hbl : ∀ i, (fri i).logBlowup = 2) (hqn : ∀ i, 128 ≤ (fri i).numQueries)
    (hqpow : ∀ i, (fri i).queryPowBits = 20) (hcpow : ∀ i, (fri i).commitPowBits ≤ 64)
    (P : ∀ i : Fin n, StagedHist V i.val → Profile)
    (k₀ : ∀ i : Fin n, StagedHist V i.val → Key)
    (sys : ∀ i : Fin n, StagedHist V i.val → System Goldilocks Digest)
    (T : ∀ i : Fin n, StagedHist V i.val → FixedTrace Goldilocks)
    (S SQ NT rMax : Fin n → ℕ)
    (hS : ∀ i h, (P i h).bounds.shards ≤ S i)
    (hSQ : ∀ i h, (P i h).bounds.shards *
      shardQueriesPinnedSponge (sys i h) (P i h).bounds.toBounds 32 ≤ SQ i)
    (hNT : ∀ i h, fixedRootQueries starkModel (sys i h) (T i h) ≤ NT i)
    (hrMax : ∀ i h, pinnedSpongeMaxSteps (P i h).bounds.toBounds 32 ≤ rMax i)
    (hP_fri : ∀ i h, (P i h).fri = fri i)
    (hP_ma : ∀ i h, (P i h).multiArity = false)
    (hw : ∀ i h, (k₀ i h).wireOk = true)
    (hck : ∀ i h, (keyWith (k₀ i h) default).check = true)
    (hks : ∀ i h, (keyWith (k₀ i h) default).toPinnedSystem = some (sys i h))
    (hT : ∀ i h, fixedTraceOk (sys i h) (T i h) = true)
    (hadm : ∀ i h, (sys i h).admissible = true)
    (hpinOk : ∀ i h, Admissible.pinningOk Goldilocks.order 3 5 (P i h).bounds (sys i h) = true)
    (hmainOk : ∀ i h, Admissible.mainWidthOk (sys i h) = true)
    (hplainC : ∀ i h, Admissible.constraintsPlainOk (sys i h) = true) (s₀ : Digest) :
    ∃ verifyM : ∀ i : Fin n, StagedHist V i.val → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ i h, ComputesByteVerifier (fixedCheckOfWith qlog (P i h) (k₀ i h) (sys i h) (T i h))
        (fixedRootQueries starkModel (sys i h) (T i h) +
          ByteQueries.pinnedBatchQueries (sys i h).fri.numQueries (P i h).bounds.shards)
        (verifyM i h)) ∧
      ∀ (step : ∀ j : ℕ, StagedHist V j → OracleComp ByteAns (V j)) (ns : ℕ → ℕ),
        (∀ j h, TranscriptFree .v6Batch (step j h)) →
        (∀ j h, (step j h).QueryBound (ns j)) →
        ∀ (A : Type) (adv : StagedHist V n → OracleComp ByteAns A) (Q : ℕ) (W : Fin n → ℕ),
          (∀ h, (adv h).QueryBound Q) →
          (∀ i h, (adv h).QueryCost (transcriptLoad .v6Batch (S i + 1)) (W i)) →
          prob (fun p l => ∃ i : Fin n,
              let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
              LogInvalidAcceptedWith qlog (P i hi) (k₀ i hi) (verifyM i hi)
                (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ i hi) (sys i hi) (T i hi)
                  (P i hi).bounds (569 / 1024) l d pb) l)
            (afterSetup (stagedSetup step n) adv) [] ≤
            ∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, ns j) Q (W i) := by
  choose vM hv hf using fun (i : Fin n) (h : StagedHist V i.val) T' =>
    exists_fixedFaithfulWith (qlog := qlog) (P i h) (k₀ i h) (sys i h) T'
  refine ⟨fun i h => vM i h (T i h), fun i h => hv i h (T i h), ?_⟩
  intro step ns hfreeS hns A adv Q W hQ hW
  have hfree := transcriptFree_stagedSetup hfreeS n
  have hNP := queryBound_stagedSetup hns n
  refine prob_exists_fin_le _ (afterSetup (stagedSetup step n) adv) [] fun i => ?_
  let proj : StagedHist V n → StagedHist V i.val := StagedHist.take n i.val (Nat.le_of_lt i.isLt)
  exact (prob_mono (fun p _ hl => ⟨T i (proj p.1), hT i (proj p.1), hNT i (proj p.1), hl⟩)
      (afterSetup (stagedSetup step n) adv) []).trans
    (prob_v6_569_dependentPrefix_allTraces (K := StagedHist V n)
      (hbl i) (hqn i) (hqpow i) (hcpow i)
      (fun h => P i (proj h)) (fun h => k₀ i (proj h)) (fun h => sys i (proj h))
      (fun h => hS i (proj h)) (fun h => hSQ i (proj h)) (fun h => hrMax i (proj h))
      (fun h => hP_fri i (proj h)) (fun h => hP_ma i (proj h))
      (fun h => hw i (proj h)) (fun h => hck i (proj h)) (fun h => hks i (proj h))
      (fun h => hadm i (proj h)) (fun h => hpinOk i (proj h))
      (fun h => hmainOk i (proj h)) (fun h => hplainC i (proj h)) s₀
      (fun h => vM i (proj h)) (fun h => hv i (proj h)) (fun h => hf i (proj h))
      hfree hNP adv hQ (hW i))

/-- **`n`-stage dependent setup simultaneous extraction (`ep1Balanced`,
`FriParams.compact400KBBalanced`, `θ = 77 / 256`, `L = 8`).** Covers arbitrary-depth `FixedHop`
ladders (in particular 4-hop `lean-tiling2-v1` at `n = 4`). -/
theorem verifyBytesPinned_knowledgeField_ep1Balanced_sim_staged_tight
    {n : ℕ} {V : ℕ → Type}
    (P : ∀ i : Fin n, StagedHist V i.val → Profile)
    (k₀ : ∀ i : Fin n, StagedHist V i.val → Key)
    (sys : ∀ i : Fin n, StagedHist V i.val → System Goldilocks Digest)
    (T : ∀ i : Fin n, StagedHist V i.val → FixedTrace Goldilocks)
    (S SQ NT rMax : Fin n → ℕ)
    (hS : ∀ i h, (P i h).bounds.shards ≤ S i)
    (hSQ : ∀ i h, (P i h).bounds.shards *
      shardQueriesPinnedSponge (sys i h) (P i h).bounds.toBounds 32 ≤ SQ i)
    (hNT : ∀ i h, fixedRootQueries starkModel (sys i h) (T i h) ≤ NT i)
    (hrMax : ∀ i h, pinnedSpongeMaxSteps (P i h).bounds.toBounds 32 ≤ rMax i)
    (hP_fri : ∀ i h, (P i h).fri = FriParams.compact400KBBalanced)
    (hw : ∀ i h, (k₀ i h).wireOk = true)
    (hck : ∀ i h, (keyWith (k₀ i h) default).check = true)
    (hks : ∀ i h, (keyWith (k₀ i h) default).toPinnedSystem = some (sys i h))
    (hT : ∀ i h, fixedTraceOk (sys i h) (T i h) = true)
    (hadm : ∀ i h, (sys i h).admissible = true)
    (hpinOk : ∀ i h, Admissible.pinningOk Goldilocks.order 3 8 (P i h).bounds (sys i h) = true)
    (hmainOk : ∀ i h, Admissible.mainWidthOk (sys i h) = true)
    (hplainC : ∀ i h, Admissible.constraintsPlainOk (sys i h) = true) (s₀ : Digest) :
    ∃ verifyM : ∀ i : Fin n, StagedHist V i.val → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ i h, ComputesByteVerifier (fixedCheckOf (P i h) (k₀ i h) (sys i h) (T i h))
        (fixedRootQueries starkModel (sys i h) (T i h) +
          ByteQueries.pinnedBatchQueries (sys i h).fri.numQueries (P i h).bounds.shards)
        (verifyM i h)) ∧
      ∀ (step : ∀ j : ℕ, StagedHist V j → OracleComp ByteAns (V j)) (ns : ℕ → ℕ),
        (∀ j h, TranscriptFree .v6Batch (step j h)) →
        (∀ j h, (step j h).QueryBound (ns j)) →
        ∀ (A : Type) (adv : StagedHist V n → OracleComp ByteAns A) (Q : ℕ) (W : Fin n → ℕ),
          (∀ h, (adv h).QueryBound Q) →
          (∀ i h, (adv h).QueryCost (transcriptLoad .v6Batch (S i + 1)) (W i)) →
          prob (fun p l => ∃ i : Fin n,
              let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
              LogInvalidAccepted (P i hi) (k₀ i hi) (verifyM i hi)
                (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ i hi) (sys i hi) (T i hi)
                  (P i hi).bounds (77 / 256) l d pb) l)
            (afterSetup (stagedSetup step n) adv) [] ≤
            ∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, ns j) Q (W i) := by
  choose vM hv hf using fun (i : Fin n) (h : StagedHist V i.val) T' =>
    exists_fixedFaithful (P i h) (k₀ i h) (sys i h) T'
  refine ⟨fun i h => vM i h (T i h), fun i h => hv i h (T i h), ?_⟩
  intro step ns hfreeS hns A adv Q W hQ hW
  have hfree := transcriptFree_stagedSetup hfreeS n
  have hNP := queryBound_stagedSetup hns n
  refine prob_exists_fin_le _ (afterSetup (stagedSetup step n) adv) [] fun i => ?_
  let proj : StagedHist V n → StagedHist V i.val := StagedHist.take n i.val (Nat.le_of_lt i.isLt)
  exact (prob_mono (fun p _ hl => ⟨T i (proj p.1), hT i (proj p.1), hNT i (proj p.1), hl⟩)
      (afterSetup (stagedSetup step n) adv) []).trans
    (prob_multi_dependentPrefix_allTraces (K := StagedHist V n)
      (fri₀ := FriParams.compact400KBBalanced) (L₀ := 8) (θ := 77 / 256)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hfr => ⟨by rw [hfr]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_compact400KBBalanced sys' hfr (by rw [hfr]; decide) v hs⟩)
      (fun h => P i (proj h)) (fun h => k₀ i (proj h)) (fun h => sys i (proj h))
      (fun h => hS i (proj h)) (fun h => hSQ i (proj h)) (fun h => hrMax i (proj h))
      (fun h => hP_fri i (proj h))
      (fun h => VerifyBytesPinnedMultiKeyed.multiArity_compact400KBBalanced (hP_fri i (proj h)))
      (fun h => hw i (proj h)) (fun h => hck i (proj h)) (fun h => hks i (proj h))
      (fun h => hadm i (proj h)) (fun h => hpinOk i (proj h))
      (fun h => hmainOk i (proj h)) (fun h => hplainC i (proj h)) s₀
      (fun h => vM i (proj h)) (fun h => hv i (proj h)) (fun h => hf i (proj h))
      hfree hNP adv hQ (hW i))

/-- **`n`-stage dependent setup simultaneous extraction (`ep1UltraZk`,
`FriParams.ultraCompact400KBZk`, `θ = 37 / 128`, `L = 10`, non-hiding proof shape).** -/
theorem verifyBytesPinned_knowledgeField_ep1UltraZk_sim_staged_tight
    {n : ℕ} {V : ℕ → Type}
    (P : ∀ i : Fin n, StagedHist V i.val → Profile)
    (k₀ : ∀ i : Fin n, StagedHist V i.val → Key)
    (sys : ∀ i : Fin n, StagedHist V i.val → System Goldilocks Digest)
    (T : ∀ i : Fin n, StagedHist V i.val → FixedTrace Goldilocks)
    (S SQ NT rMax : Fin n → ℕ)
    (hS : ∀ i h, (P i h).bounds.shards ≤ S i)
    (hSQ : ∀ i h, (P i h).bounds.shards *
      shardQueriesPinnedSponge (sys i h) (P i h).bounds.toBounds 32 ≤ SQ i)
    (hNT : ∀ i h, fixedRootQueries starkModel (sys i h) (T i h) ≤ NT i)
    (hrMax : ∀ i h, pinnedSpongeMaxSteps (P i h).bounds.toBounds 32 ≤ rMax i)
    (hP_fri : ∀ i h, (P i h).fri = FriParams.ultraCompact400KBZk)
    (hw : ∀ i h, (k₀ i h).wireOk = true)
    (hck : ∀ i h, (keyWith (k₀ i h) default).check = true)
    (hks : ∀ i h, (keyWith (k₀ i h) default).toPinnedSystem = some (sys i h))
    (hT : ∀ i h, fixedTraceOk (sys i h) (T i h) = true)
    (hadm : ∀ i h, (sys i h).admissible = true)
    (hpinOk : ∀ i h, Admissible.pinningOk Goldilocks.order 3 10 (P i h).bounds (sys i h) = true)
    (hmainOk : ∀ i h, Admissible.mainWidthOk (sys i h) = true)
    (hplainC : ∀ i h, Admissible.constraintsPlainOk (sys i h) = true) (s₀ : Digest) :
    ∃ verifyM : ∀ i : Fin n, StagedHist V i.val → Digest × PinnedBatch → OracleComp ByteAns Bool,
      (∀ i h, ComputesByteVerifier (fixedCheckOf (P i h) (k₀ i h) (sys i h) (T i h))
        (fixedRootQueries starkModel (sys i h) (T i h) +
          ByteQueries.pinnedBatchQueries (sys i h).fri.numQueries (P i h).bounds.shards)
        (verifyM i h)) ∧
      ∀ (step : ∀ j : ℕ, StagedHist V j → OracleComp ByteAns (V j)) (ns : ℕ → ℕ),
        (∀ j h, TranscriptFree .v6Batch (step j h)) →
        (∀ j h, (step j h).QueryBound (ns j)) →
        ∀ (A : Type) (adv : StagedHist V n → OracleComp ByteAns A) (Q : ℕ) (W : Fin n → ℕ),
          (∀ h, (adv h).QueryBound Q) →
          (∀ i h, (adv h).QueryCost (transcriptLoad .v6Batch (S i + 1)) (W i)) →
          prob (fun p l => ∃ i : Fin n,
              let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
              LogInvalidAccepted (P i hi) (k₀ i hi) (verifyM i hi)
                (fun l d pb => ExtractedFieldPlainBaseValidBytes (k₀ i hi) (sys i hi) (T i hi)
                  (P i hi).bounds (37 / 128) l d pb) l)
            (afterSetup (stagedSetup step n) adv) [] ≤
            ∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, ns j) Q (W i) := by
  choose vM hv hf using fun (i : Fin n) (h : StagedHist V i.val) T' =>
    exists_fixedFaithful (P i h) (k₀ i h) (sys i h) T'
  refine ⟨fun i h => vM i h (T i h), fun i h => hv i h (T i h), ?_⟩
  intro step ns hfreeS hns A adv Q W hQ hW
  have hfree := transcriptFree_stagedSetup hfreeS n
  have hNP := queryBound_stagedSetup hns n
  refine prob_exists_fin_le _ (afterSetup (stagedSetup step n) adv) [] fun i => ?_
  let proj : StagedHist V n → StagedHist V i.val := StagedHist.take n i.val (Nat.le_of_lt i.isLt)
  exact (prob_mono (fun p _ hl => ⟨T i (proj p.1), hT i (proj p.1), hNT i (proj p.1), hl⟩)
      (afterSetup (stagedSetup step n) adv) []).trans
    (prob_multi_dependentPrefix_allTraces (K := StagedHist V n)
      (fri₀ := FriParams.ultraCompact400KBZk) (L₀ := 10) (θ := 37 / 128)
      rfl (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
      (fun sys' hfr => ⟨by rw [hfr]; decide, fun v hs =>
        rbrSound_pcsTensorPMulti_ultraCompact400KBZk sys' hfr (by rw [hfr]; decide) v hs⟩)
      (fun h => P i (proj h)) (fun h => k₀ i (proj h)) (fun h => sys i (proj h))
      (fun h => hS i (proj h)) (fun h => hSQ i (proj h)) (fun h => hrMax i (proj h))
      (fun h => hP_fri i (proj h))
      (fun h => VerifyBytesPinnedMultiKeyed.multiArity_ultraCompact400KBZk (hP_fri i (proj h)))
      (fun h => hw i (proj h)) (fun h => hck i (proj h)) (fun h => hks i (proj h))
      (fun h => hadm i (proj h)) (fun h => hpinOk i (proj h))
      (fun h => hmainOk i (proj h)) (fun h => hplainC i (proj h)) s₀
      (fun h => vM i (proj h)) (fun h => hv i (proj h)) (fun h => hf i (proj h))
      hfree hNP adv hQ (hW i))

theorem transcriptFree_stagedKeygenStep
    (k₀ : ∀ i, StagedHist (fun _ => Digest × Digest) i → Key)
    (sys : ∀ i, StagedHist (fun _ => Digest × Digest) i → System Goldilocks Digest)
    (T : ∀ i, StagedHist (fun _ => Digest × Digest) i → FixedTrace Goldilocks)
    (i : ℕ) (h : StagedHist (fun _ => Digest × Digest) i) :
    TranscriptFree .v6Batch (stagedKeygenStep k₀ sys T i h) :=
  transcriptFree_keygenRootAndPlainDigest (k₀ i h) (sys i h) (T i h)

theorem queryBound_stagedKeygenStep
    (k₀ : ∀ i, StagedHist (fun _ => Digest × Digest) i → Key)
    (sys : ∀ i, StagedHist (fun _ => Digest × Digest) i → System Goldilocks Digest)
    (T : ∀ i, StagedHist (fun _ => Digest × Digest) i → FixedTrace Goldilocks)
    (i : ℕ) (h : StagedHist (fun _ => Digest × Digest) i) :
    (stagedKeygenStep k₀ sys T i h).QueryBound
      (fixedRootQueries starkModel (sys i h) (T i h) + 1) :=
  queryBound_keygenRootAndPlainDigest (k₀ i h) (sys i h) (T i h)

end Ix.Cert.Aggr.PrefixSim
