import Ix.Cert.Aggr.RecursionPinned
import Ix.Cert.Aggr.RecursionPcd
import CryptixProofs.CertiFRI.P3.SetupKeyedSim
import CryptixProofs.CertiFRI.P3.TightBoundDefs

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # The root's knowledge error at CertiFRI's tight bound (`Ix.Cert.Aggr.RecursionPinnedTight`)

CertiFRI's tight knowledge theorems charge an adversary for its transcript load: the number of
32-byte words its transcript hashes carry, each capped at `S + 1`
(`QueryCost (transcriptLoad .v6Batch (S + 1)) W`), in place of `S + 11` field-level queries for
every query. This file states the root's knowledge error of the two-key tree for adversaries with
a load bound and proves it from CertiFRI's simultaneous tight theorem.

CertiFRI declarations used, beyond those of `Ix.Cert.Aggr.RecursionPinned`:

* `Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`
  (`P3/VerifyBytesPinnedExtractSim.lean`): for every byte-level computation `E` with at most `Qc`
  queries and transcript load at most `Wc`, the probability that the final log holds an accepted
  verification (`LogInvalidAccepted`) of an attempt of the key family whose extracted family is not
  `ExtractedFieldPlainBaseValidBytes` is at most
  `(5 Qc + SQ) / 2^128 + 3 (Wc + 9 Qc + SQ + N_T)^2 / 2^257 + hybridLossCost (Wc + 9 Qc) Qc`;
* `Cryptix.CertiFRI.P3.TightBound.tightBound`, `tightBound_le_c`, `tightBound_le_of_le_pow`
  (`P3/TightBoundDefs.lean`); `Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad`;
  `Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost`.

## Statements

* `LoadBounded wt W`: the adversary class whose runs cost at most `W i` under the weight `wt i`,
  for every index `i`. `loadBounded_of_queryBound`: every adversary with at most `Q` queries is in
  it at `W i = Q · B i` when `wt i ≤ B i`.
* `RootKnowledgeAfterLoad setup R wt κ₀`: `RootKnowledgeAfter` for the adversaries of
  `LoadBounded wt W`, with error `κ₀ Q W`. `rootKnowledgeAfter_of_load` recovers
  `RootKnowledgeAfter` at `W i = Q · B i`; `prob_children_not_holds_le_load` is the depth-one
  composition with the soundness form of the recursive-composition assumption.
* `twoKey_rootKnowledge_tight`: for the two-key tree, there are computations of the node checks
  such that, whatever the children and hash tables, the root's knowledge error at `Q` queries and
  loads `W true` (cap `S_A + 1`), `W false` (cap `S_V + 1`) is
  `∑ i, twoKeyTightErr … NS N_D Q W i`, the error of each key being CertiFRI's simultaneous bound
  at `Qc = (NS + Q) + N_D` queries and load `Wc = NS (S + 1) + W + N_D (S + 1)`.

The root event is one event of the final log of the root experiment: the verifier ran on the
root, so when it accepts a root of key `i` whose extracted witness is invalid, the log holds an
accepted verification of an invalid attempt of key `i` (`logInvalidAccepted_of_fixedNode`). The
experiment itself is the computation the simultaneous theorem bounds; no reduction runs the key
generation twice.

## Comparison with the loose bound

`keyTightErr_le_tightBound`: each key's error is at most `tightBound S N_T N SQ X W'` whenever
`Qc ≤ (N_T + X) + (N_T + N)` and `Wc + 9 Qc ≤ tightQueries S N_T N X W'`. With
`tightBound_le_c` this gives `keyTightErr_le_keyedBound`: at a load at most `Qc (S + 1)`, each
key's error is at most `keyedBound P sys T X` for every `X` with `Qc ≤ (N_T + X) + (N_T + N)`.
-/

namespace Ix.Cert.Aggr.Recursion

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type} [∀ x, Fintype (Y x)]
  [∀ x, Nonempty (Y x)]

/-! ## Adversaries with a load bound -/

/-- **The adversaries with a load bound**: on every setup result, the adversary's runs cost at most
`W i` under the weight `wt i`, for every index `i`. -/
def LoadBounded {ι K : Type} (wt : ι → X → ℕ) (W : ι → ℕ) : AdversaryClass Y K Node :=
  fun _ adv _ => ∀ i k, (adv k).QueryCost (wt i) (W i)

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- **Every adversary with a query bound has a load bound**: if every weight `wt i` is at most
`B i`, an adversary with at most `Q` queries is in `LoadBounded wt W` at `W i = Q · B i`. -/
theorem loadBounded_of_queryBound {ι K A : Type} {wt : ι → X → ℕ} {B : ι → ℕ}
    (hB : ∀ i x, wt i x ≤ B i) {adv : K → OracleComp Y A} {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : K × A → Node) :
    LoadBounded (Y := Y) wt (fun i => Q * B i) A adv root :=
  fun i k => (hQ k).queryCost (hB i)

/-- **The root's knowledge error for adversaries with a load bound**: for every adversary that
runs after `setup`, reads its result, makes at most `Q` queries and has loads at most `W`, the
probability that the verifier accepts the root while its extracted witness is not valid is at
most `κ₀ Q W`. -/
def RootKnowledgeAfterLoad {K ι : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (wt : ι → X → ℕ) (κ₀ : ℕ → (ι → ℕ) → ℝ) : Prop :=
  ∀ (A : Type) (adv : K → OracleComp Y A) (Q : ℕ) (W : ι → ℕ), (∀ k, (adv k).QueryBound Q) →
    ∀ root : K × A → Node, LoadBounded wt W A adv root →
      prob (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q W

omit [∀ x, Nonempty (Y x)] in
/-- **The load form gives the unrestricted form** at the load every adversary with at most `Q`
queries has, when every weight `wt i` is at most `B i`. -/
theorem rootKnowledgeAfter_of_load {K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {wt : ι → X → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} (h : RootKnowledgeAfterLoad setup R wt κ₀)
    {B : ι → ℕ} (hB : ∀ i x, wt i x ≤ B i) :
    RootKnowledgeAfter setup R fun Q => κ₀ Q fun i => Q * B i :=
  fun A adv Q hQ root => h A adv Q _ hQ root (loadBounded_of_queryBound hB hQ root)

omit [∀ x, Nonempty (Y x)] in
/-- **The root's knowledge error for adversaries with a load bound is unchanged by one more check
on the node** (`RecSystem.gate`): the runs the gated verifier accepts are runs `R`'s accepts. -/
theorem RootKnowledgeAfterLoad.gate {K ι : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {wt : ι → X → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} (g : Node → Bool)
    (h : RootKnowledgeAfterLoad setup R wt κ₀) :
    RootKnowledgeAfterLoad setup (R.gate g) wt κ₀ :=
  fun A adv Q W hQ root hW =>
    (prob_accepted_gate_le R.verifier g (afterSetup setup adv) root
      (fun a l => ¬ R.Good l (root a)) []).trans (h A adv Q W hQ root hW)

omit [∀ x, Nonempty (Y x)] in
/-- **Depth one with a load bound.** Under the root's knowledge error for adversaries with a load
bound and the soundness form of the recursive-composition assumption with error `κ`, for an
adversary of the class with at most `Q` queries and loads at most `W`, the probability that the
root is accepted while some child of its extracted witness has a false statement is at most
`κ₀ Q W + κ Q`. -/
theorem prob_children_not_holds_le_load {K ι : Type} {setup : OracleComp Y K}
    {R : RecSystem Y Node} {Class : AdversaryClass Y K Node} {Holds : Node → Prop}
    {wt : ι → X → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℝ}
    (h₀ : RootKnowledgeAfterLoad setup R wt κ₀) (hC : ChildSoundAfter setup R Class Holds κ)
    {A : Type} (adv : K → OracleComp Y A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q) {W : ι → ℕ}
    (root : K × A → Node) (hcl : Class A adv root) (hW : LoadBounded wt W A adv root) :
    prob (fun r l => r.2 = true ∧ ∃ c ∈ R.children l (root r.1), ¬ Holds c)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q W + κ Q := by
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ Holds c) fun r l _ ⟨hacc, hc⟩ => ?_).trans
    (add_le_add (h₀ A adv Q W hQ root hW) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · exact Or.inr ⟨hacc, hG, hc⟩
  · exact Or.inl ⟨hacc, hG⟩

omit [DecidableEq X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] in
/-- **The load of the root experiment**: a setup with at most `NS` queries, an adversary of cost
at most `W`, and the verifier, under a weight at most `B`, cost at most `NS B + W + N B`, `N` the
verifier's query bound. -/
theorem queryCost_experiment_afterSetup (V : RomVerifier Y Node) {K A : Type}
    {setup : OracleComp Y K} {NS : ℕ} (hS : setup.QueryBound NS) {adv : K → OracleComp Y A}
    {wt : X → ℕ} {B W : ℕ} (hwt : ∀ x, wt x ≤ B) (hW : ∀ k, (adv k).QueryCost wt W)
    (out : K × A → Node) :
    (experiment V (afterSetup setup adv) out).QueryCost wt (NS * B + W + V.queries * B) := by
  have h₁ : (afterSetup setup adv).QueryCost wt (NS * B + (W + 0)) :=
    (hS.queryCost hwt).bind fun k => (hW k).bind fun _ => queryCost_pure _ 0
  have h₂ : (experiment V (afterSetup setup adv) out).QueryCost wt
      (NS * B + (W + 0) + (V.queries * B + 0)) :=
    h₁.bind fun a => ((V.queryBound (out a)).queryCost hwt).bind fun _ => queryCost_pure _ 0
  exact h₂.mono (by omega)

end Ix.Cert.Aggr.Recursion

namespace Ix.Cert.Aggr.RecursionPinnedTight

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAccepted
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight)
open Cryptix.CertiFRI.P3.TightBound (tightBound tightQueries tightBound_le_c tightBound_le_of_le_pow)
open Cryptix.CertiFRI.P3.TranscriptSim (transcriptLoad)
open Cryptix.CertiFRI.P3.ByteLinkHybrid (hybridLossCost hybridLossCost_mono)

/-! ## The bound -/

/-- **CertiFRI's simultaneous tight bound** for a computation with at most `Qc` queries and
transcript load at most `Wc`, with `N_T` root queries of the fixed traces and `SQ` field-level
verifier queries: `(5 Qc + SQ) / 2^128 + 3 (Wc + 9 Qc + SQ + N_T)^2 / 2^257
+ hybridLossCost (Wc + 9 Qc) Qc`. -/
noncomputable def simBound (NT SQ Qc Wc : ℕ) : ℝ :=
  ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 + 3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    hybridLossCost (Wc + Qc * 9) Qc

/-- The error of one key at `Qc` queries and transcript load `Wc`: `simBound` at the key's root
queries and field-level verifier queries. -/
noncomputable def keyTightErr (P : Profile) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Qc Wc : ℕ) : ℝ :=
  simBound (fixedRootQueries starkModel sys T)
    (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Qc Wc

/-- The transcript-load weights of the two keys: `true` capped at `S_A + 1`, `false` at
`S_V + 1`. -/
def twoKeyLoad (PA PV : Profile) : Bool → DomainSep.KeyedInput → ℕ := fun b =>
  transcriptLoad .v6Batch ((bif b then PA else PV).bounds.shards + 1)

/-- **The tight errors of the two keys** for the root experiment: a key generation with at most
`NS` queries, an adversary with at most `Q` queries and loads `W`, and the dispatching verifier
with at most `ND` queries. Each key is charged `Qc = (NS + Q) + ND` queries and the load
`NS (S + 1) + W b + ND (S + 1)` at its own cap `S + 1`. -/
noncomputable def twoKeyTightErr (PA PV : Profile) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (NS ND Q : ℕ) (W : Bool → ℕ) : Bool → ℝ := fun b =>
  let P := bif b then PA else PV
  keyTightErr P (bif b then sysA else sysV) (bif b then TA else TV) ((NS + Q) + ND)
    (NS * (P.bounds.shards + 1) + W b + ND * (P.bounds.shards + 1))

/-- **Every adversary with at most `Q` queries is load-bounded for the two keys**, at
`W b = Q (S_b + 1)`. -/
theorem loadBounded_twoKeyLoad (PA PV : Profile) {K A : Type} {adv : K → OracleComp ByteAns A}
    {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q) (root : K × A → ByteNode) :
    LoadBounded (twoKeyLoad PA PV) (fun b => Q * ((bif b then PA else PV).bounds.shards + 1)) A
      adv root :=
  loadBounded_of_queryBound (wt := twoKeyLoad PA PV)
    (B := fun b => (bif b then PA else PV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) hQ root

/-! ## Comparison with `tightBound` and `keyedBound` -/

/-- `hybridLossCost M n` is monotone in `n`. -/
theorem hybridLossCost_mono_right (M : ℕ) {a b : ℕ} (h : a ≤ b) :
    hybridLossCost M a ≤ hybridLossCost M b := by
  unfold hybridLossCost
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h1 : (a : ℝ) * ((a : ℝ) - 1) + a ≤ (b : ℝ) * ((b : ℝ) - 1) + b := by nlinarith
  have h2 : ((a : ℝ) * ((a : ℝ) - 1) + a) / 2 ^ 256 ≤ ((b : ℝ) * ((b : ℝ) - 1) + b) / 2 ^ 256 :=
    div_le_div_of_nonneg_right h1 (by positivity)
  linarith

/-- **`simBound` is monotone** in the queries and in the field-level count `Wc + 9 Qc`. -/
theorem simBound_le_tightBound {S NT N SQ Qc Wc X W' : ℕ} (hQ : Qc ≤ (NT + X) + (NT + N))
    (hM : Wc + Qc * 9 ≤ tightQueries S NT N X W') :
    simBound NT SQ Qc Wc ≤ tightBound S NT N SQ X W' := by
  unfold simBound tightBound
  have h1 : ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 ≤
      ((5 * ((NT + X) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
  have h2 : 3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 ≤
      3 * ((tightQueries S NT N X W' + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by
    have : ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ≤ ((tightQueries S NT N X W' + SQ + NT : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    gcongr
  have h3 := (hybridLossCost_mono hM Qc).trans
    (hybridLossCost_mono_right (tightQueries S NT N X W') hQ)
  linarith

/-- **Each key's error is at most CertiFRI's `tightBound`** at `Qc` adversary queries and load
`Wc`. -/
theorem keyTightErr_le_tightBound (P : Profile) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Qc Wc : ℕ) :
    keyTightErr P sys T Qc Wc ≤
      tightBound P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
        (P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32) Qc Wc :=
  simBound_le_tightBound (by omega) (by unfold tightQueries; exact Nat.le_add_left _ _)

/-- **Each key's error below a power of two**: when `x = tightQueries S N_T N Qc Wc + SQ + N_T`
is at most `2^k`, the error is at most `(5 ((N_T + Qc) + (N_T + N)) + SQ) / 2^128
+ 7 · 2^k · x / 2^257`. -/
theorem keyTightErr_le_of_le_pow (P : Profile) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Qc Wc k : ℕ)
    (hx : tightQueries P.bounds.shards (fixedRootQueries starkModel sys T)
        (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
      P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
      fixedRootQueries starkModel sys T ≤ 2 ^ k) :
    keyTightErr P sys T Qc Wc ≤
      ((5 * ((fixedRootQueries starkModel sys T + Qc) + (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)) +
        P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 : ℕ) : ℝ) / 2 ^ 128 +
        7 * 2 ^ k * ((tightQueries P.bounds.shards (fixedRootQueries starkModel sys T)
          (ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards) Qc Wc +
          P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32 +
          fixedRootQueries starkModel sys T : ℕ) : ℝ) / 2 ^ 257 :=
  (keyTightErr_le_tightBound P sys T Qc Wc).trans (tightBound_le_of_le_pow _ _ _ _ _ _ k hx)

/-- **At the load of a query bound, each key's error is at most CertiFRI's loose keyed bound**
`keyedBound P sys T X` (`c = S + 11`), for every `X` with `Qc ≤ (N_T + X) + (N_T + N)`. -/
theorem keyTightErr_le_keyedBound {P : Profile} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {Qc Wc X : ℕ}
    (hQ : Qc ≤ (fixedRootQueries starkModel sys T + X) + (fixedRootQueries starkModel sys T +
      ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards))
    (hW : Wc ≤ Qc * (P.bounds.shards + 1)) :
    keyTightErr P sys T Qc Wc ≤ keyedBound P sys T X := by
  refine (simBound_le_tightBound (S := P.bounds.shards) (X := X)
    (W' := X * (P.bounds.shards + 1)) hQ ?_).trans (tightBound_le_c _ _ _ _ _)
  rw [Cryptix.CertiFRI.P3.TightBound.tightQueries_max]
  calc Wc + Qc * 9 ≤ Qc * (P.bounds.shards + 1) + Qc * 9 := Nat.add_le_add_right hW _
    _ = Qc * (P.bounds.shards + 10) := by ring
    _ ≤ ((fixedRootQueries starkModel sys T + X) + (fixedRootQueries starkModel sys T +
          ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards)) *
          (P.bounds.shards + 10) := Nat.mul_le_mul_right _ hQ
    _ = _ := Nat.mul_comm _ _

/-! ## The root -/

/-- **An accepting run of `fixedNodeVerifier` on a node with an invalid extracted witness is an
event of the log**: the log holds an accepted verification by `verifyM` of the node's attempt,
the pinned byte-level verifier accepts the node's statement on the key of its commitment against
an oracle agreeing with the log, and the extracted family is not
`ExtractedFieldPlainBaseValidBytes`. -/
theorem logInvalidAccepted_of_fixedNode {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome ((fixedNodeVerifier P k₀ msgsOf hv).verifyM n) l true l)
    (hbad : ¬ keyGood P k₀ sys T l n) :
    LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩, -⟩ := familyGate_eq_true_iff.mp hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  refine ⟨familyDigest k₀ n.1, byteStmt msgsOf n, hb, ⟨G₀, hG₀, ?_⟩, hbad⟩
  have h := (hv.run_eq _ G₀).symm.trans (hb.run_eq hG₀)
  simp only [fixedCheckOf, familyAttempt, Bool.and_eq_true] at h
  show P.verifyBytesPinnedOf G₀ (encodeKey (keyWith k₀ (familyDigest k₀ n.1))) n.2.1
    (msgsOf n.2.2) n.2.2 = true
  rw [← hvk]
  exact verifyBytesPinnedOf_of_pinnedBatchCheckOf ((congrArg decodeKey hvk).trans (hdec _))
    (hsys _) hG' h.2

/-- **The root's knowledge error of the two-key tree at CertiFRI's tight bound.** Under the
hypotheses of CertiFRI's keyed knowledge theorem for both templates, there are computations of
the two node checks such that, for every choice of the children and hash tables, the root's
knowledge error after the key generation, for adversaries with at most `Q` queries and loads
`W true` at cap `S_A + 1` and `W false` at cap `S_V + 1`, is
`∑ i, twoKeyTightErr … NS N_D Q W i`, `NS` the query bound of the key generation and `N_D` that of
the dispatching verifier. -/
theorem twoKey_rootKnowledge_tight {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : Admissible.mainWidthOk sysA = true)
    (hplainCA : Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : Admissible.mainWidthOk sysV = true)
    (hplainCV : Admissible.constraintsPlainOk sysV = true) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) (nodeQueries PA sysA TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        RootKnowledgeAfterLoad (twoKeySetup sysA TA sysV TV)
          (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls) (twoKeyLoad PA PV)
          fun Q W => ∑ i, twoKeyTightErr PA PV sysA sysV TA TV
            (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)
            (twoKeyVerifier PA PV kA kV msgsOf hvA hvV).queries Q W i := by
  obtain ⟨vA, hvA, hA⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, fun children calls A adv Q W hQ root hW => ?_⟩
  set R := twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls
  set NS := fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV
  have hS : (twoKeySetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch sysA TA)
      (queryBound_keygenRootComp .v6Batch sysV TV)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup sysA TA sysV TV) adv) root).QueryCost
      (twoKeyLoad PA PV i)
      (NS * ((bif i then PA else PV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then PA else PV).bounds.shards + 1)) := fun i =>
    queryCost_experiment_afterSetup R.verifier hS
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAccepted PA kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l d pb) l
    else LogInvalidAccepted PV kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l d pb) l
  refine (prob_mono_of_outcome (E' := fun _ l => ∃ i, bad i l)
    fun r l hr ⟨hacc, hbad⟩ => ?_).trans (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => ?_)
  · cases i
    · exact hV _ _ _ _ hE (hL false)
    · exact hA _ _ _ _ hE (hL true)
  · have hst := root_stays_after hr hacc
    obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM (V := twoKeyVerifiers PA PV kA kV msgsOf hvA hvV)
      (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiers PA PV kA kV msgsOf hvA hvV)).verifyM (root r.1)) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAccepted_of_fixedNode hvV
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAccepted_of_fixedNode hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hg

end Ix.Cert.Aggr.RecursionPinnedTight
