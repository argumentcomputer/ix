import Ix.Common
import Ix.Cert.Aggr.UnloggedPairs
import Ix.Cert.V7.Params
import Ix.Cert.V7.Envelope
import Ix.Cert.V7.Transcript
import CryptixProofs.CertiFRI.Qrom.BcsLiftInterface
import CryptixProofs.CertiFRI.Qrom.CompressedOracle
import CryptixProofs.CertiFRI.P3.DigestCard
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinned
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedMulti
import CryptixProofs.CertiFRI.P3.GoldilocksExt5JohnsonPinnedInnerMulti

set_option autoImplicit false
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! # Compressed-Oracle QROM-Q1 Multi-Hop Lifting Engine (`Ix.Cert.Aggr.RelativizedQrom`)

Connects Protocol `v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`) / `OuterV7` contractive multi-arity
(`mla ∈ {3, 4}, lfp = 8`) RBR soundness to `CryptixProofs.CertiFRI.Qrom.CompressedOracle`
(`compressed_oracle_bcs_lift`, `C1 = 16, C2 = 16`):

1. **Protocol `v7` keyed oracle domain & polymorphic `CDHZ25` query-floor lemmas:**
   - `V7KeyedInput` pairing `Ix.Cert.V7.V7Domain` (15 pairwise-distinct 16-byte RFC 7693
     `personal` tags) with `msg : ByteArray`, plus exact `Digest64` equivalence
     `v7Digest64Equiv : Ix.Crypto.Blake2b512.Digest64 ≃ Cryptix.CertiFRI.P3.Digest64` and
     `card_v7Digest64 : Fintype.card Ix.Crypto.Blake2b512.Digest64 = 2 ^ 512`.
   - Polymorphic `CDHZ25` bounds (`cdhz25_query_floor_cases`, `cdhz25_inner_lb3_query_floor`,
     `cdhz25_lb4_query_floor`, `validBatchShards_pos_le`) derived strictly from
     `meetsCdhz25Floor` / `validBatchShards`, enforcing contractive `mla ∈ {3, 4}, lfp = 8`
     and rejecting retired binary `mla = 1`.
2. **Straight-line witness extraction over Zhandry's compressed database (`extract_from_db`):**
   - `TreePreimagesInDb D n₀ d` asserts every hash query along the extracted tree up to depth `d`
     is recorded in Zhandry's compressed database register `D : V7KeyedInput → Option Digest64`
     (and `TreePreimagesInDbGen` for any finite domain `X`).
   - `extract_from_db` recursively reconstructs the full `ExtractedTree Witness` straight-line
     from `D` with zero quantum rewinding (`extract_from_db_some_of_treePreimagesInDb`).
3. **Unrecorded-preimage bounds (quantum & post-measurement classical):**
   - `compressed_oracle_target_hit_bound`: unconditionally from
     `compressedOracle_transition_bound` + `qrom_rbr_hitting_bound`, for any finite target set
     `targets : Finset D_dig`,
     `measProb (DbHasTargetHit targets obs ·.2) (runAlg alg N) ≤ 16 * targets.card * N ^ 2 / |D_dig|`.
   - `v7_unrecorded_preimage_bound_qrom`: over `Digest64` (`|Digest64| = 2 ^ 512`) with
     `targets.card ≤ m_hops`, yields `16 * m_hops * (Q + Nv) ^ 2 / 2 ^ 512`.
   - `prob_unrecorded_preimages_v7_le`: post-measurement classical bound via
     `RelativizedRom.prob_unlogged_pairs_le_inv_card` (`≤ 1 / 2 ^ 512`).
4. **Conditional multi-hop 128-bit QROM-Q1 lifting theorems (honest scope):**
   - `v7_inner_multihop_qrom_128` (`lb = 3`) & `v7_inner_lb4_multihop_qrom_128` (`lb = 4`):
     explicitly bind `sys.fri.{logBlowup, numQueries, commitPowBits, queryPowBits, maxLogArity,
     logFinalPolyLen}` to `hdr.params` (`mla ∈ {3, 4}, lfp = 8`) and instantiate contractive
     `rbrSound_sdoomedPinnedMulti_v7_inner_lb3` / `rbrSound_sdoomedPinnedMulti_v7_inner_lb4`,
     parameterized by `hForge`.
   - `v7_ep1_multihop_qrom_128`: instantiates locked `q = 136`
     `rbrSound_sdoomedPinnedMulti_v7_ep1_q136`, parameterized by `hForge`.
   - **`v7_adaptive_multihop_qrom_128`** (and `_decay`, `_with_unrecorded_post_le`): **abstract
     conditional QROM tree-lifting lemma** parameterized by explicit
     `DynamicTreeResolveAccounted` (Zhandry DB preimage accounting) and per-node soundness
     reduction `hval` (`Accepts s → extractNode s.2 n = some w → ¬ ValidW w → ∃ i t, ... ∧ ¬ doomed i t`),
     using strictly `compressed_oracle_rbr_bound` with zero dead/unused collision/target
     hypotheses. It is **NOT** an unconditional concrete `v7` verifier soundness theorem.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Ix.Cert.Aggr.RelativizedQrom

open Ix.Cert.V7
open Ix.Cert.Aggr.RelativizedRom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Qrom Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.GoldilocksExt5 Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Stark.Model Cryptix.CertiFRI.Exec.Stark

/-! ## 1. Protocol `v7` Keyed Input Domain, `Digest64` Equivalence & Polymorphic `CDHZ25` Bounds -/

/-- Domain-separated oracle input for Protocol `v7-128` / `v7-128-zk` (`BLAKE2b-512` keyed by a
16-byte `V7Domain` personalization tag). -/
structure V7KeyedInput where
  domain : V7Domain
  msg : ByteArray
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Zhandry compressed database register over `V7KeyedInput` and 64-byte `BLAKE2b-512` digests. -/
abbrev V7Db : Type := V7KeyedInput → Option Ix.Crypto.Blake2b512.Digest64

/-- All 15 `V7Domain` variants map to pairwise-distinct 16-byte RFC 7693 `personal` lists. -/
theorem v7Domain_personalList_injective : Function.Injective V7Domain.personalList := by
  intro d₁ d₂ h
  cases d₁ <;> cases d₂
  all_goals first | rfl | (simp [V7Domain.personalList] at h)

/-- Every `V7Domain` personalization tag has exact length 16 bytes (zero silent truncation). -/
theorem v7Domain_personalList_length (d : V7Domain) : d.personalList.length = 16 := by
  cases d <;> rfl

/-- Exact bijection between `Ix.Crypto.Blake2b512.Digest64` and `Cryptix.CertiFRI.P3.Digest64`. -/
def v7Digest64Equiv : Ix.Crypto.Blake2b512.Digest64 ≃ Cryptix.CertiFRI.P3.Digest64 where
  toFun d := ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩
  invFun d := ⟨d.w0, d.w1, d.w2, d.w3, d.w4, d.w5, d.w6, d.w7⟩
  left_inv d := by cases d; rfl
  right_inv d := by cases d; rfl

noncomputable instance : Fintype Ix.Crypto.Blake2b512.Digest64 :=
  Fintype.ofEquiv Cryptix.CertiFRI.P3.Digest64 v7Digest64Equiv.symm

/-- Exact cardinality of `Ix.Crypto.Blake2b512.Digest64`: `2 ^ 512`. -/
theorem card_v7Digest64 : Fintype.card Ix.Crypto.Blake2b512.Digest64 = 2 ^ 512 := by
  rw [Fintype.card_congr v7Digest64Equiv, Cryptix.CertiFRI.P3.card_digest64]

/-- Polymorphic decomposition of `meetsCdhz25Floor p = true` — covers Pure `v7` contractive
`mla ∈ {3, 4}, lfp = 8` inner presets (`lb = 3, q ≥ 187`; `lb = 4, q ≥ 142`) and Endpoint 1
(`lb = 4, mla = 3, lfp = 8, q = 136`), rejecting retired binary `mla = 1` fail-closed. -/
theorem cdhz25_query_floor_cases {p : V7Params} (h : meetsCdhz25Floor p = true) :
    p.capHeight = 0 ∧ p.commitPowBits = 0 ∧ p.queryPowBits = 28 ∧
    ((p.logBlowup = 3 ∧ (p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ p.logFinalPolyLen = 8 ∧ 174 ≤ p.numQueries) ∨
     (p.logBlowup = 4 ∧ (p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ p.logFinalPolyLen = 8 ∧ 136 ≤ p.numQueries)) := by
  unfold meetsCdhz25Floor at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hcap, hcpow⟩, hqpow⟩, hbranch⟩
  refine ⟨hcap, hcpow, hqpow, ?_⟩
  rcases hbranch with (⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩ | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩) | ⟨⟨⟨hlb, hmla⟩, hlfp⟩, hq⟩
  · exact Or.inl ⟨hlb, hmla, hlfp, by omega⟩
  · exact Or.inr ⟨hlb, hmla, hlfp, by omega⟩
  · exact Or.inr ⟨hlb, Or.inl hmla, hlfp, by omega⟩

/-- Polymorphic `lb = 3` inner query floor derived solely from `meetsCdhz25Floor`. -/
theorem cdhz25_inner_lb3_query_floor {p : V7Params}
    (h : meetsCdhz25Floor p = true) (hlb : p.logBlowup = 3) :
    174 ≤ p.numQueries ∧ p.queryPowBits = 28 ∧ p.commitPowBits = 0 ∧ p.capHeight = 0 ∧
      ((p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ p.logFinalPolyLen = 8) := by
  rcases cdhz25_query_floor_cases h with ⟨hcap, hcpow, hqpow, hc⟩
  rcases hc with ⟨_, hmla, hlfp, hq⟩ | ⟨h4, _⟩
  · exact ⟨hq, hqpow, hcpow, hcap, ⟨hmla, hlfp⟩⟩
  · omega

/-- Polymorphic `lb = 4` query floor derived solely from `meetsCdhz25Floor`. -/
theorem cdhz25_lb4_query_floor {p : V7Params}
    (h : meetsCdhz25Floor p = true) (hlb : p.logBlowup = 4) :
    136 ≤ p.numQueries ∧ p.queryPowBits = 28 ∧ p.commitPowBits = 0 ∧ p.capHeight = 0 ∧
      ((p.maxLogArity = 3 ∨ p.maxLogArity = 4) ∧ p.logFinalPolyLen = 8) := by
  rcases cdhz25_query_floor_cases h with ⟨hcap, hcpow, hqpow, hc⟩
  rcases hc with ⟨h3, _⟩ | ⟨_, hmla, hlfp, hq⟩
  · omega
  · exact ⟨hq, hqpow, hcpow, hcap, ⟨hmla, hlfp⟩⟩

/-- Polymorphic batch-shard cap derived solely from `validBatchShards`. -/
theorem validBatchShards_pos_le {ext : ExtDegree} {shards : Nat}
    (h : validBatchShards ext shards = true) :
    0 < shards ∧ shards ≤ maxBatchShards ext := by
  unfold validBatchShards at h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

/-! ## 2. Straight-Line Extraction from Zhandry's Compressed Database (`extract_from_db`) -/

/-- Rose tree of witnesses extracted straight-line from Zhandry's compressed database register. -/
inductive ExtractedTree (Witness : Type) where
  | node (witness : Witness) (children : List (ExtractedTree Witness))
  deriving Repr, Inhabited

/-- Root witness stored at the top of an `ExtractedTree`. -/
def ExtractedTree.rootWitness {Witness : Type} : ExtractedTree Witness → Witness
  | .node w _ => w

/-- Generic predicate: every hash query justifying node `n₀` and all descendants up to depth `d`
is recorded in Zhandry's compressed database `D : X → Option Y`. -/
def TreePreimagesInDbGen {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (D : X → Option Y) : Node → ℕ → Prop
  | n, 0 => ∀ p ∈ queriesOf n, D p.1 = some p.2
  | n, d + 1 =>
      (∀ p ∈ queriesOf n, D p.1 = some p.2) ∧
      ∀ c ∈ childrenOf D n, TreePreimagesInDbGen childrenOf queriesOf D c d

/-- Protocol `v7` specialization of `TreePreimagesInDbGen` over `V7Db`
(`V7KeyedInput → Option Digest64`). -/
abbrev TreePreimagesInDb {Node : Type}
    (childrenOf : V7Db → Node → List Node)
    (queriesOf : Node → List (V7KeyedInput × Ix.Crypto.Blake2b512.Digest64))
    (D : V7Db) (n₀ : Node) (d : ℕ) : Prop :=
  TreePreimagesInDbGen childrenOf queriesOf D n₀ d

/-- Traverse a list with a partial extractor, returning `none` if any child fails. -/
def mapMOption {α β : Type*} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest =>
      match f a, mapMOption f rest with
      | some b, some bs => some (b :: bs)
      | _, _ => none

theorem mapMOption_some_iff {α β : Type*} {f : α → Option β} {xs : List α} :
    (∀ x ∈ xs, (f x).isSome = true) →
      ∃ ys : List β, mapMOption f xs = some ys ∧ ys.length = xs.length := by
  induction xs with
  | nil => intro _; exact ⟨[], rfl, rfl⟩
  | cons a rest ih =>
    intro hall
    have ha := hall a List.mem_cons_self
    cases hfa : f a with
    | none => simp [hfa] at ha
    | some b =>
      obtain ⟨bs, hbs, hlen⟩ := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
      exact ⟨b :: bs, by simp [mapMOption, hfa, hbs], by simp [hlen]⟩

/-- Straight-line witness extractor over any compressed database `D : X → Option Y` (zero quantum
rewinding, zero adversary invocation, pure total recursion on depth `d`). -/
def extractFromDbGen {X Y : Type*} {Node Witness : Type}
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (D : X → Option Y) : Node → ℕ → Option (ExtractedTree Witness)
  | n, 0 => (extractNode D n).map fun w => .node w []
  | n, d + 1 =>
      match extractNode D n, mapMOption (fun c => extractFromDbGen extractNode childrenOf D c d)
          (childrenOf D n) with
      | some w, some ts => some (.node w ts)
      | _, _ => none

/-- **Straight-line `extract_from_db` over Zhandry's `V7KeyedInput → Option Digest64` register.**
Pure total function of `(D, n₀, d)` with zero quantum rewinding. -/
def extract_from_db {Node Witness : Type}
    (extractNode : V7Db → Node → Option Witness)
    (childrenOf : V7Db → Node → List Node)
    (D : V7Db) (n₀ : Node) (d : ℕ) : Option (ExtractedTree Witness) :=
  extractFromDbGen extractNode childrenOf D n₀ d

/-- Straight-line completeness of `extractFromDbGen`: whenever `TreePreimagesInDbGen D n₀ d` holds
and `extractNode D n` succeeds whenever `queriesOf n` is recorded in `D`, extraction succeeds
straight-line with zero rewinding and preserves child branching at every level. -/
theorem extractFromDbGen_some_of_treePreimagesInDbGen
    {X Y : Type*} {Node Witness : Type}
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (D : X → Option Y) :
    ∀ (d : ℕ) (n₀ : Node), TreePreimagesInDbGen childrenOf queriesOf D n₀ d →
      ∃ t : ExtractedTree Witness, extractFromDbGen extractNode childrenOf D n₀ d = some t
  | 0, n₀, hpre => by
    have hs := hex D n₀ hpre
    cases he : extractNode D n₀ with
    | none => simp [he] at hs
    | some w => exact ⟨.node w [], by simp [extractFromDbGen, he]⟩
  | d + 1, n₀, ⟨hq, hch⟩ => by
    have hs := hex D n₀ hq
    cases he : extractNode D n₀ with
    | none => simp [he] at hs
    | some w =>
      obtain ⟨ts, hts, -⟩ := mapMOption_some_iff
        (f := fun c => extractFromDbGen extractNode childrenOf D c d)
        (xs := childrenOf D n₀) fun c hc => by
          obtain ⟨tc, htc⟩ :=
            extractFromDbGen_some_of_treePreimagesInDbGen extractNode childrenOf queriesOf hex
              D d c (hch c hc)
          simp [htc]
      exact ⟨.node w ts, by simp [extractFromDbGen, he, hts]⟩

/-- Straight-line completeness of `extract_from_db` on Zhandry's `V7Db` register. -/
theorem extract_from_db_some_of_treePreimagesInDb
    {Node Witness : Type}
    (extractNode : V7Db → Node → Option Witness)
    (childrenOf : V7Db → Node → List Node)
    (queriesOf : Node → List (V7KeyedInput × Ix.Crypto.Blake2b512.Digest64))
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (D : V7Db) (n₀ : Node) (d : ℕ)
    (hpre : TreePreimagesInDb childrenOf queriesOf D n₀ d) :
    ∃ t : ExtractedTree Witness, extract_from_db extractNode childrenOf D n₀ d = some t :=
  extractFromDbGen_some_of_treePreimagesInDbGen extractNode childrenOf queriesOf hex D d n₀ hpre

/-- Predicate that every witness inside an `ExtractedTree` satisfies `ValidW`. -/
def ExtractedTree.AllValid {Witness : Type} (ValidW : Witness → Prop) : ExtractedTree Witness → Prop
  | .node w ts => ValidW w ∧ ∀ t ∈ ts, t.AllValid ValidW

/-- Flatten all `(query, answer)` pairs required to resolve adaptive node `n₀` and all its
descendants up to depth `d` under database `D`. -/
def treeQueryList {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (D : X → Option Y) : Node → ℕ → List (X × Y)
  | n, 0 => queriesOf n
  | n, d + 1 =>
      queriesOf n ++ (childrenOf D n).flatMap fun c =>
        treeQueryList childrenOf queriesOf D c d

/-- Exact dynamic number of oracle queries needed to resolve the adaptive multi-hop tree
rooted at `n₀` up to depth `d` under `D`. -/
def treeQueryCount {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (D : X → Option Y) (n₀ : Node) (d : ℕ) : ℕ :=
  (treeQueryList childrenOf queriesOf D n₀ d).length

/-- `TreePreimagesInDbGen` holds iff every pair in `treeQueryList` is recorded in `D`. -/
theorem treePreimagesInDbGen_iff_forall_mem_treeQueryList
    {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (D : X → Option Y) :
    ∀ (d : ℕ) (n₀ : Node),
      TreePreimagesInDbGen childrenOf queriesOf D n₀ d ↔
        ∀ p ∈ treeQueryList childrenOf queriesOf D n₀ d, D p.1 = some p.2
  | 0, _ => Iff.rfl
  | d + 1, n₀ => by
      simp only [TreePreimagesInDbGen, treeQueryList, List.mem_append, List.mem_flatMap]
      constructor
      · rintro ⟨hq, hch⟩ p (hp | ⟨c, hc, hpc⟩)
        · exact hq p hp
        · exact (treePreimagesInDbGen_iff_forall_mem_treeQueryList
            childrenOf queriesOf D d c).mp (hch c hc) p hpc
      · intro hall
        refine ⟨fun p hp => hall p (Or.inl hp), fun c hc => ?_⟩
        exact (treePreimagesInDbGen_iff_forall_mem_treeQueryList
          childrenOf queriesOf D d c).mpr fun p hpc => hall p (Or.inr ⟨c, hc, hpc⟩)

/-- Explicit split of verifier oracle queries `Nv = nvVerify + nvTreeResolve`, ensuring that
dynamic tree-resolution queries across adaptive multi-hop trees (whose intermediate child
digests are chosen by the adversary rather than fixed in static `targets`) are explicitly
charged to the QROM collision/extraction query budget `Q + Nv`. -/
structure V7VerifierQueryBudget where
  /-- Oracle queries performed by the outer / root STARK verifier itself. -/
  nvVerify : ℕ
  /-- Dynamic tree-resolution oracle queries charged for walking all adaptive multi-hop
  descendants up to depth `d` (`treeQueryCount ... ≤ nvTreeResolve`). -/
  nvTreeResolve : ℕ
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Total verifier oracle query budget `nvVerify + nvTreeResolve`. -/
def V7VerifierQueryBudget.total (b : V7VerifierQueryBudget) : ℕ :=
  b.nvVerify + b.nvTreeResolve

/-- Sound dynamic tree-resolution accounting at database `D`: the adaptive multi-hop tree
rooted at `n₀` up to depth `d` uses at most `b.nvTreeResolve` oracle queries AND every query
along that resolved tree is recorded in Zhandry's compressed database `D`. -/
def DynamicTreeResolveAccounted {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (b : V7VerifierQueryBudget) (D : X → Option Y) (n₀ : Node) (d : ℕ) : Prop :=
  treeQueryCount childrenOf queriesOf D n₀ d ≤ b.nvTreeResolve ∧
  TreePreimagesInDbGen childrenOf queriesOf D n₀ d

/-- Straight-line extraction delivers `AllValid` whenever `D` has no RBR flip (`¬ DbHasFlip`)
and every invalid extracted node witness (`¬ ValidW w`) produces a DB-supported transcript `t`
that escaped the `RbrSound` invariant (`¬ doomed i t`, matching `FiatShamir.prob_accept_le`:
under `Cryptix.CertiFRI.Oracle.RbrSound`, `doomed 0 .nil` holds initially, `DbFlip` transitions
`doomed → ¬ doomed`, and `¬ doomed i t` marks a cheating escape). -/
theorem extractFromDbGen_allValid_of_no_flip
    {Msg : Type*} {Chal : ℕ → Type*} {X Y : Type*} {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg)}
    {extractChal : ∀ i, Y → Chal i}
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (ValidW : Witness → Prop)
    (D : X → Option Y)
    (hno : ¬ DbHasFlip r doomed decodeChal extractChal D)
    (hnil : doomed 0 .nil)
    (hval : ∀ n w, extractNode D n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal D t ∧
        ¬ doomed i t) :
    ∀ (d : ℕ) (n₀ : Node) (t : ExtractedTree Witness),
      extractFromDbGen extractNode childrenOf D n₀ d = some t → t.AllValid ValidW
  | 0, n₀, t, ht => by
    cases he : extractNode D n₀ with
    | none => simp [extractFromDbGen, he] at ht
    | some w =>
      simp [extractFromDbGen, he] at ht
      subst ht
      rw [ExtractedTree.AllValid]
      refine ⟨?_, fun _ h => by cases h⟩
      by_contra hnv
      obtain ⟨i, tr, hir, hts, hnd⟩ := hval n₀ w he hnv
      exact hnd (doomed_of_dbSupports hno hnil tr hir hts)
  | d + 1, n₀, t, ht => by
    cases he : extractNode D n₀ with
    | none => simp [extractFromDbGen, he] at ht
    | some w =>
      cases hm : mapMOption (fun c => extractFromDbGen extractNode childrenOf D c d)
          (childrenOf D n₀) with
      | none => simp [extractFromDbGen, he, hm] at ht
      | some ts =>
        simp [extractFromDbGen, he, hm] at ht
        subst ht
        rw [ExtractedTree.AllValid]
        refine ⟨?_, ?_⟩
        · by_contra hnv
          obtain ⟨i, tr, hir, hts, hnd⟩ := hval n₀ w he hnv
          exact hnd (doomed_of_dbSupports hno hnil tr hir hts)
        · have hmem : ∀ (cs : List Node) (res : List (ExtractedTree Witness)),
              mapMOption (fun c => extractFromDbGen extractNode childrenOf D c d) cs = some res →
              ∀ tc ∈ res, tc.AllValid ValidW := by
            intro cs
            induction cs with
            | nil =>
              intro res hmr tc htc
              simp [mapMOption] at hmr
              subst hmr
              cases htc
            | cons c rest ih =>
              intro res hmr tc htc
              cases hc : extractFromDbGen extractNode childrenOf D c d with
              | none => simp [mapMOption, hc] at hmr
              | some tc0 =>
                cases hr : mapMOption (fun c => extractFromDbGen extractNode childrenOf D c d) rest with
                | none => simp [mapMOption, hc, hr] at hmr
                | some tcs =>
                  simp [mapMOption, hc, hr] at hmr
                  subst hmr
                  rcases List.mem_cons.mp htc with rfl | hrest
                  · exact extractFromDbGen_allValid_of_no_flip extractNode childrenOf ValidW
                      D hno hnil hval d c tc hc
                  · exact ih tcs hr tc hrest
          exact hmem (childrenOf D n₀) ts hm

/-- Combined straight-line extraction completeness + validity under `DynamicTreeResolveAccounted`:
whenever `D` is flip-free, records all `≤ b.nvTreeResolve` queries of the adaptive tree rooted
at `n₀` up to depth `d`, and any invalid extracted witness (`¬ ValidW w`) yields a DB-supported
non-doomed transcript (`¬ doomed i t`), `extractFromDbGen` succeeds straight-line and every
extracted node witness satisfies `ValidW`. -/
theorem extractFromDbGen_allValid_of_dynamicTreeResolve
    {Msg : Type*} {Chal : ℕ → Type*} {X Y : Type*} {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg)}
    {extractChal : ∀ i, Y → Chal i}
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (b : V7VerifierQueryBudget) (D : X → Option Y) (n₀ : Node) (d : ℕ)
    (hacc : DynamicTreeResolveAccounted childrenOf queriesOf b D n₀ d)
    (hex : ∀ D' n, (∀ p ∈ queriesOf n, D' p.1 = some p.2) → (extractNode D' n).isSome = true)
    (hno : ¬ DbHasFlip r doomed decodeChal extractChal D)
    (hnil : doomed 0 .nil)
    (hval : ∀ n w, extractNode D n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal D t ∧
        ¬ doomed i t) :
    ∃ t : ExtractedTree Witness,
      extractFromDbGen extractNode childrenOf D n₀ d = some t ∧ t.AllValid ValidW := by
  obtain ⟨t, ht⟩ := extractFromDbGen_some_of_treePreimagesInDbGen
    extractNode childrenOf queriesOf hex D d n₀ hacc.2
  exact ⟨t, ht, extractFromDbGen_allValid_of_no_flip extractNode childrenOf ValidW
    D hno hnil hval d n₀ t ht⟩

/-! ## 3. Unrecorded-Preimage Bounds (Quantum Compressed Oracle & Classical Post-Measurement) -/

/-- A compressed database `D` contains a recorded preimage of some target digest in `targets`. -/
def DbHasTargetHit {X Y D_dig : Type*} [DecidableEq D_dig]
    (targets : Finset D_dig) (obs : X → Y → Option D_dig) (D : X → Option Y) : Prop :=
  ∃ x : X, ∃ y : Y, D x = some y ∧ ∃ z ∈ targets, obs x y = some z

theorem not_dbHasTargetHit_emptyDB {X Y D_dig : Type*} [DecidableEq D_dig]
    (targets : Finset D_dig) (obs : X → Y → Option D_dig) :
    ¬ DbHasTargetHit targets obs (emptyDB (X := X) (Y := Y)) := by
  rintro ⟨x, y, h, _⟩
  simp [emptyDB] at h

/-- Finite union bound for `Cryptix.CertiFRI.Oracle.FractionLE` over a `Finset` of target digests. -/
theorem fractionLE_exists_mem_finset {Y D_dig : Type*} [Fintype Y]
    [DecidableEq D_dig] (targets : Finset D_dig) (P : D_dig → Y → Prop) {e : ℝ}
    (hP : ∀ z ∈ targets, FractionLE (P z) e) :
    FractionLE (fun y => ∃ z ∈ targets, P z y) ((targets.card : ℝ) * e) := by
  classical
  induction targets using Finset.induction with
  | empty =>
    exact ⟨∅, by simp, fun _ ⟨_, hz, _⟩ => by simp at hz⟩
  | @insert a s ha ih =>
    obtain ⟨Ba, hBa, hmemA⟩ := hP a (Finset.mem_insert_self a s)
    obtain ⟨Bs, hBs, hmemS⟩ := ih fun z hz => hP z (Finset.mem_insert_of_mem hz)
    refine ⟨Ba ∪ Bs, ?_, ?_⟩
    · calc ((Ba ∪ Bs).card : ℝ)
          ≤ ((Ba.card + Bs.card : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.card_union_le Ba Bs)
        _ = (Ba.card : ℝ) + (Bs.card : ℝ) := Nat.cast_add _ _
        _ ≤ e * (Fintype.card Y : ℝ) + ((s.card : ℝ) * e) * (Fintype.card Y : ℝ) :=
            add_le_add hBa hBs
        _ = ((insert a s).card : ℝ) * e * (Fintype.card Y : ℝ) := by
            rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]; ring
    · rintro y ⟨z, hz, hp⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · exact Finset.mem_union_left _ (hmemA y hp)
      · exact Finset.mem_union_right _ (hmemS y ⟨z, hzs, hp⟩)

/-- **Unconditional Quantum Multi-Target Preimage Hitting Bound** over Zhandry's compressed oracle:
after `N` queries, the probability that `D` records a preimage of any digest in `targets` is at
most `16 * targets.card * N ^ 2 / |D_dig|`. -/
theorem compressed_oracle_target_hit_bound
    {X W Y D_dig : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    [Fintype D_dig] [Nonempty D_dig] [DecidableEq D_dig]
    (targets : Finset D_dig)
    (obs : X → Y → Option D_dig)
    (hObs : ∀ (x : X) (z : D_dig),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card D_dig : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasTargetHit targets obs)]
    (N : ℕ) :
    measProb (fun s => DbHasTargetHit targets obs s.2) (runAlg alg N) ≤
      16 * (targets.card : ℝ) * (N : ℝ) ^ 2 / (Fintype.card D_dig : ℝ) := by
  have hMono : ∀ D x u,
      DbHasTargetHit targets obs (Function.update D x none) →
      DbHasTargetHit targets obs (Function.update D x (some u)) := by
    rintro D x u ⟨x', y', hDx', hz⟩
    have hne : x' ≠ x := by rintro rfl; simp at hDx'
    exact ⟨x', y', by simpa [Function.update_of_ne hne] using hDx', hz⟩
  set ε : ℝ := (targets.card : ℝ) / (Fintype.card D_dig : ℝ)
  have hε0 : 0 ≤ ε := by positivity
  have h4 : 4 * Real.sqrt ε = Real.sqrt (16 * ε) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
      show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hStep : ∀ k < N,
      normQ (proj (fun s => DbHasTargetHit targets obs s.2)
        (alg.oracleU k (proj (fun s => ¬ DbHasTargetHit targets obs s.2)
          (liftAdv (alg.advU k) (runAlg alg k))))) ≤
        Real.sqrt (16 * ε) * normQ (liftAdv (alg.advU k) (runAlg alg k)) := by
    intro k _
    rw [hO k]
    have htr := compressedOracle_transition_bound hV (DbHasTargetHit targets obs)
      (k := k) hε0 hMono
      (fun D x _ _ hno => by
        have hfu := fractionLE_exists_mem_finset targets (fun z y => obs x y = some z)
          (fun z _ => hObs x z)
        have hε_eq : (targets.card : ℝ) * (1 / (Fintype.card D_dig : ℝ)) = ε := by
          simp [ε, div_eq_mul_inv]
        rw [hε_eq] at hfu
        refine hfu.mono_left fun u hu => ?_
        rcases hu with ⟨x', y', hDx', hz⟩
        by_cases hxx' : x' = x
        · subst hxx'
          rw [Function.update_self, Option.some.injEq] at hDx'
          rwa [hDx']
        · rw [Function.update_of_ne hxx'] at hDx'
          exact (hno ⟨x', y', hDx', hz⟩).elim)
      (liftAdv_preserves_db_support (Inv := fun D => dbSize D ≤ k) (alg.hAdvU k)
        (runAlg_compressedOracle_dbSize hV alg hO k))
    rwa [h4] at htr
  have hbound := qrom_rbr_hitting_bound alg (DbHasTargetHit targets obs)
    (not_dbHasTargetHit_emptyDB targets obs) (by norm_num : (0 : ℝ) ≤ 16) hε0 N hStep
  exact hbound.trans_eq (by dsimp only [ε]; ring)

/-- **Protocol `v7` multi-hop unrecorded-preimage bound over `Digest64`** (`|Digest64| = 2 ^ 512`):
`≤ 16 * m_hops * (Q + Nv) ^ 2 / 2 ^ 512` (zero quantum rewinding). -/
theorem v7_unrecorded_preimage_bound_qrom
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ} (hm : targets.card ≤ m_hops)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasTargetHit targets obs)]
    (Q Nv : ℕ) :
    measProb (fun s => DbHasTargetHit targets obs s.2) (runAlg alg (Q + Nv)) ≤
      16 * (m_hops : ℝ) * (Q + Nv : ℝ) ^ 2 / (2 : ℝ) ^ 512 := by
  have hb := compressed_oracle_target_hit_bound targets obs hObs hV alg hO (Q + Nv)
  rw [Cryptix.CertiFRI.P3.card_digest64, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] at hb
  refine hb.trans ?_
  have hden : (0 : ℝ) ≤ (2 : ℝ) ^ 512 := by positivity
  refine div_le_div_of_nonneg_right ?_ hden
  have hmc : (targets.card : ℝ) ≤ (m_hops : ℝ) := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmc (by norm_num : (0 : ℝ) ≤ 16))
    (sq_nonneg (Q + Nv : ℝ))

/-- Corollary: when `16 * m_hops * (Q + Nv) ^ 2 ≤ 2 ^ 256`, the quantum multi-hop unrecorded
preimage probability is at most `1 / 2 ^ 256`. -/
theorem v7_unrecorded_preimage_le_inv_256
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ} (hm : targets.card ≤ m_hops)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    [DecidablePred (DbHasTargetHit targets obs)]
    {Q Nv : ℕ} (hbudget : 16 * m_hops * (Q + Nv) ^ 2 ≤ 2 ^ 256) :
    measProb (fun s => DbHasTargetHit targets obs s.2) (runAlg alg (Q + Nv)) ≤
      1 / (2 : ℝ) ^ 256 := by
  refine (v7_unrecorded_preimage_bound_qrom targets hm obs hObs hV alg hO Q Nv).trans ?_
  have hcast : 16 * (m_hops : ℝ) * (Q + Nv : ℝ) ^ 2 ≤ (2 : ℝ) ^ 256 := by
    exact_mod_cast hbudget
  have h256_pos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  rw [show (2 : ℝ) ^ 512 = (2 : ℝ) ^ 256 * (2 : ℝ) ^ 256 by rw [← pow_add]]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hcast h256_pos.le]

/-- Corollary: for `m_hops ≤ 2 ^ 250` and any `N = Q + Nv ≤ 2 ^ 128`,
`16 * m_hops * N ^ 2 / 2 ^ 512 ≤ (1 / 4) * (N / 2 ^ 128) ^ 2`. -/
theorem v7_unrecorded_preimage_quarter_scale {m_hops N : ℕ} (hm : m_hops ≤ 2 ^ 250) :
    16 * (m_hops : ℝ) * (N : ℝ) ^ 2 / (2 : ℝ) ^ 512 ≤
      (1 / 4 : ℝ) * ((N : ℝ) / 2 ^ 128) ^ 2 := by
  have hmc : (m_hops : ℝ) ≤ (2 : ℝ) ^ 250 := by exact_mod_cast hm
  have h512 : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by
    rw [← pow_mul, ← pow_add]
  have h16 : (16 : ℝ) * (2 : ℝ) ^ 250 = (1 / 4 : ℝ) * (2 : ℝ) ^ 256 := by
    have h256 : (2 : ℝ) ^ 256 = 64 * (2 : ℝ) ^ 250 := by
      rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, ← pow_add]
    rw [h256]; ring
  have h128_pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have h256_pos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by positivity
  rw [h512, div_pow]
  have hstep : 16 * (m_hops : ℝ) * (N : ℝ) ^ 2 ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ 256 * (N : ℝ) ^ 2 := by
    rw [← h16]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmc (by norm_num : (0 : ℝ) ≤ 16))
      (sq_nonneg (N : ℝ))
  have h256_ne : ((2 : ℝ) ^ 256) ≠ 0 := h256_pos.ne'
  calc 16 * (m_hops : ℝ) * (N : ℝ) ^ 2 / ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2)
      ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ 256 * (N : ℝ) ^ 2) / ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2) :=
        div_le_div_of_nonneg_right hstep hden_pos.le
    _ = (1 / 4 : ℝ) * ((N : ℝ) ^ 2 / ((2 : ℝ) ^ 128) ^ 2) := by
        field_simp [h256_ne]

/-- Post-measurement classical unrecorded-preimage bound on `Digest64` via
`RelativizedRom.prob_unlogged_pairs_le_inv_card`: any claimed pair `(x, y)` not logged in `l`
matches the lazy oracle with probability `≤ 1 / 2 ^ 512 ≤ 1 / 2 ^ 256`. -/
theorem prob_unrecorded_preimages_v7_le
    {X α β : Type} [DecidableEq X]
    (E₀ : Cryptix.CertiFRI.Oracle.OracleComp (fun _ : X => Cryptix.CertiFRI.P3.Digest64) α)
    (post : α → Cryptix.CertiFRI.Oracle.Log (fun _ : X => Cryptix.CertiFRI.P3.Digest64) →
      Cryptix.CertiFRI.Oracle.OracleComp (fun _ : X => Cryptix.CertiFRI.P3.Digest64) β)
    (P : α → Cryptix.CertiFRI.Oracle.Log (fun _ : X => Cryptix.CertiFRI.P3.Digest64) →
      Sigma (fun _ : X => Cryptix.CertiFRI.P3.Digest64) → Prop) :
    Cryptix.CertiFRI.Oracle.OracleComp.prob (fun al l' =>
        PairResolved P al.1 al.2 l' ∧ ¬ PairLogged P al.1 al.2)
      (resolveWith E₀ post) [] ≤ 1 / (2 : ℝ) ^ 512 := by
  have h := prob_unlogged_pairs_le_inv_card E₀ post P (M := 2 ^ 512)
    (Nat.pow_pos (by norm_num : 0 < 2))
    (fun _ => Cryptix.CertiFRI.P3.card_digest64.ge)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

/-! ## 4. `OuterV7` Acceptance, Discharging `hForge` & Multi-Hop 128-Bit QROM-Q1 Soundness -/

/-- Structural acceptance predicate for `Protocol v7-128` (`F9 00`) / `v7-128-zk` (`F9 02`)
`OuterV7` headers — strictly polymorphic in `meetsCdhz25Floor` and `validBatchShards`. -/
def OuterV7Accepts (hdr : V7Header) (numShards : Nat) : Prop :=
  meetsCdhz25Floor hdr.params = true ∧
  validBatchShards hdr.extDegree numShards = true ∧
  ((hdr.zk = false ∧ hdr.saltBytes = 0) ∨
   (hdr.zk = true ∧ hdr.fixedOuterShape = true ∧ hdr.saltBytes = zkLeafSaltBytes.toUInt8))

/-- Derive `OuterV7Accepts` directly from `V7Header.decode bs = .ok hdr` and a valid shard count. -/
theorem outerV7Accepts_of_header_decode {bs : ByteArray} {hdr : V7Header} {numShards : Nat}
    (hok : V7Header.decode bs = .ok hdr)
    (hsh : validBatchShards hdr.extDegree numShards = true) :
    OuterV7Accepts hdr numShards := by
  unfold V7Header.decode at hok
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
  split at hok; · cases hok
  split at hok; · cases hok
  split at hok
  · repeat (first | cases hok | split at hok)
    all_goals exact ⟨by simp_all, hsh, by simp_all⟩
  · repeat (first | cases hok | split at hok)
    all_goals exact ⟨by simp_all, hsh, by simp_all⟩
  · cases hok

/-- Combined compressed-oracle multi-hop forgery predicate: either a transcript-supported node
is witness-invalid (contradicting `doomed`), two distinct database entries collide under `obs`,
or the database contains a preimage of a target digest in `targets`. -/
def V7MultiHopBad {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    (r : ℕ) (doomed : ∀ i, Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (targets : Finset Cryptix.CertiFRI.P3.Digest64)
    (s : COState (X × W) X Y) : Prop :=
  DbHasFlip r doomed decodeChal extractChal s.2 ∨
  DbHasCollision obs s.2 ∨
  DbHasTargetHit targets obs s.2

/-- Exact BCS forgery predicate (flip or `Digest64` collision) for `compressed_oracle_bcs_lift`. -/
def V7BcsBad {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    (r : ℕ) (doomed : ∀ i, Transcript Msg Chal i → Prop)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (s : COState (X × W) X Y) : Prop :=
  DbHasFlip r doomed decodeChal extractChal s.2 ∨ DbHasCollision obs s.2

/-- **Discharging `hForge` from straight-line DB extraction:** if every state satisfying `Forge`
either exhibits a `Digest64` collision or supports an accepting (non-`doomed`) transcript of
length `≤ r` while `doomed 0 .nil` holds, then `doomed_of_dbSupports` discharges `hForge`
unconditionally (zero quantum rewinding). -/
theorem discharge_hForge_of_dbSupports
    {Msg : Type*} {Chal : ℕ → Type*} {X W Y : Type*}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg)}
    {extractChal : ∀ i, Y → Chal i}
    {obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64}
    (hnil : doomed 0 .nil)
    (Forge : COState (X × W) X Y → Prop)
    (hAccNotDoomed : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t) :
    ∀ s, Forge s → V7BcsBad r doomed decodeChal extractChal obs s := by
  intro s hF
  rcases hAccNotDoomed s hF with hcol | ⟨i, t, hir, hsup, hnd⟩
  · exact Or.inr hcol
  · refine Or.inl ?_
    by_contra hno
    exact hnd (doomed_of_dbSupports hno hnil t hir hsup)

/-- **Unconditional `QromBcsLiftingModel Digest64` (`C1 = 16, C2 = 16`)** constructed directly from
`Cryptix.CertiFRI.Qrom.compressed_oracle_bcs_lift` with `hForge` discharged via `discharge_hForge_of_dbSupports`. -/
noncomputable def v7_compressed_oracle_bcs_model
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hAccNotDoomed : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t) :
    QromBcsLiftingModel Cryptix.CertiFRI.P3.Digest64 :=
  compressed_oracle_bcs_lift hsound hε hε0 decodeChal extractChal hExtract obs hObs hV alg hO
    Q Nv Forge (discharge_hForge_of_dbSupports hnil Forge hAccNotDoomed)

/-- **Constants certificate:** `v7_compressed_oracle_bcs_model` has exact Zhandry constants
`C1 = 16` and `C2 = 16`. -/
theorem v7_compressed_oracle_bcs_model_constants
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    (Q Nv : ℕ)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hAccNotDoomed : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t) :
    let m := v7_compressed_oracle_bcs_model hsound hε hε0 hnil decodeChal extractChal hExtract
      obs hObs hV alg hO Q Nv Forge hAccNotDoomed
    m.C1 = 16 ∧ m.C2 = 16 :=
  ⟨rfl, rfl⟩

/-- Direct compressed-oracle bound on `V7MultiHopBad` itself (RBR flip, `Digest64` collision, or
multi-hop target-preimage hit): at `Q + Nv ≤ 2 ^ 128` and `m_hops ≤ 2 ^ 250`, both
`≤ ((Q + Nv) / 2 ^ 128) ^ 2` and `< 1`. -/
theorem v7_multiHopBad_bound_and_sub_one
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    [DecidablePred (V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets)] :
    measProb (V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets)
        (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ∧
      measProb (V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets)
        (runAlg alg (Q + Nv)) < 1 := by
  let _ : DecidablePred (DbHasFlip r doomed decodeChal extractChal) := Classical.decPred _
  let _ : DecidablePred (DbHasCollision obs) := Classical.decPred _
  let _ : DecidablePred (DbHasTargetHit targets obs) := Classical.decPred _
  let _ : DecidablePred (V7BcsBad (W := W) r doomed decodeChal extractChal obs) :=
    Classical.decPred _
  have hbcs : measProb (V7BcsBad (W := W) r doomed decodeChal extractChal obs)
      (runAlg alg (Q + Nv)) ≤
      16 * (Q + Nv : ℝ) ^ 2 * ε_rbr +
      16 * (Q + Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) :=
    compressed_oracle_bcs_lift_bound hsound hε hε0 decodeChal extractChal hExtract obs hObs
      hV alg hO Q Nv _ (fun _ h => h)
  have hhit : measProb (fun s => DbHasTargetHit targets obs s.2) (runAlg alg (Q + Nv)) ≤
      (1 / 4 : ℝ) * ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
    have h1 := v7_unrecorded_preimage_bound_qrom targets htarg obs hObs hV alg hO Q Nv
    have h2 := v7_unrecorded_preimage_quarter_scale (N := Q + Nv) hm_cap
    rw [Nat.cast_add] at h2
    exact h1.trans h2
  have himp : ∀ s, V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets s →
      V7BcsBad r doomed decodeChal extractChal obs s ∨ DbHasTargetHit targets obs s.2 := by
    rintro s (hf | hc | ht)
    · exact Or.inl (Or.inl hf)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr ht
  have htot := (measProb_le_add_of_imp himp (runAlg alg (Q + Nv))).trans (add_le_add hbcs hhit)
  have hNreal : (Q + Nv : ℝ) ≤ (2 : ℝ) ^ 128 := by exact_mod_cast hN
  have hRbr : 16 * (Q + Nv : ℝ) ^ 2 * ε_rbr ≤ (3 / 8 : ℝ) * ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
    have h1 : 16 * (Q + Nv : ℝ) ^ 2 * ε_rbr ≤
        16 * (Q + Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) :=
      mul_le_mul_of_nonneg_left hε_v7 (by positivity)
    have h261 : (2 : ℝ) ^ 261 = 32 * ((2 : ℝ) ^ 128) ^ 2 := by
      rw [← pow_mul, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]
    have h2 : 16 * (Q + Nv : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) =
        (3 / 8 : ℝ) * ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
      rw [h261, div_pow]; field_simp; ring
    exact h1.trans_eq h2
  have hCol : 16 * (Q + Nv : ℝ) ^ 3 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ) ≤
      (1 / 4 : ℝ) * ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
    rw [Cryptix.CertiFRI.P3.card_digest64, Nat.cast_pow, Nat.cast_ofNat]
    have h512 : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by
      rw [← pow_mul, ← pow_add]
    have h256_pos : (0 : ℝ) < (2 : ℝ) ^ 256 := by positivity
    have h128_pos : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2 := by positivity
    rw [h512, div_pow]
    have hcub : 16 * (Q + Nv : ℝ) ^ 3 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 256 * (Q + Nv : ℝ) ^ 2 := by
      have h128le : 16 * (2 : ℝ) ^ 128 ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 256 := by
        have hpow : (2 : ℝ) ^ 256 = (2 : ℝ) ^ 128 * (2 : ℝ) ^ 128 := by rw [← pow_add]
        have hbig : (64 : ℝ) ≤ (2 : ℝ) ^ 128 := by
          calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
            _ ≤ (2 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        rw [hpow]
        have hm := mul_le_mul_of_nonneg_right hbig h128_pos.le
        linarith
      have h16N : 16 * (Q + Nv : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ 256 := by
        linarith [mul_le_mul_of_nonneg_left hNreal (by norm_num : (0 : ℝ) ≤ 16)]
      have hmul : (Q + Nv : ℝ) ^ 3 = (Q + Nv : ℝ) * (Q + Nv : ℝ) ^ 2 := by ring
      rw [hmul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h16N (sq_nonneg (Q + Nv : ℝ))
    calc 16 * (Q + Nv : ℝ) ^ 3 / ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2)
        ≤ ((1 / 4 : ℝ) * (2 : ℝ) ^ 256 * (Q + Nv : ℝ) ^ 2) /
            ((2 : ℝ) ^ 256 * ((2 : ℝ) ^ 128) ^ 2) :=
          div_le_div_of_nonneg_right hcub hden_pos.le
      _ = (1 / 4 : ℝ) * ((Q + Nv : ℝ) ^ 2 / ((2 : ℝ) ^ 128) ^ 2) := by
          field_simp [h256_pos.ne']
  have hsq_nonneg : (0 : ℝ) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := sq_nonneg _
  have hdiv_nonneg : (0 : ℝ) ≤ (Q + Nv : ℝ) / 2 ^ 128 := by positivity
  have hdiv_le_one : (Q + Nv : ℝ) / 2 ^ 128 ≤ 1 :=
    (div_le_one (by positivity)).mpr hNreal
  have hsq1 : ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 ≤ 1 := by
    rw [sq]
    simpa using mul_le_mul hdiv_le_one hdiv_le_one hdiv_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  exact ⟨by linarith, by linarith⟩

/-- **Generic Multi-Hop 128-Bit QROM-Q1 Soundness over Zhandry's Compressed Oracle.**
Combines:
- RBR state-flip bound: `16 * N ^ 2 * ε_rbr ≤ (3 / 8) * (N / 2 ^ 128) ^ 2` (at `ε_rbr ≤ (3/4)/2^261`)
- `Digest64` collision bound: `16 * N ^ 3 / 2 ^ 512 ≤ (1 / 4) * (N / 2 ^ 128) ^ 2`
- Multi-hop unrecorded preimage bound: `16 * m_hops * N ^ 2 / 2 ^ 512 ≤ (1 / 4) * (N / 2 ^ 128) ^ 2`
  (for all `m_hops ≤ 2 ^ 250`)

Total: `measProb Forge (runAlg alg (Q + Nv)) ≤ (7 / 8) * ((Q + Nv) / 2 ^ 128) ^ 2
≤ ((Q + Nv) / 2 ^ 128) ^ 2`, strictly `< 1` at `Q + Nv ≤ 2 ^ 128`, with zero quantum rewinding. -/
theorem v7_multihop_qrom_128_generic
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      DbHasTargetHit targets obs s.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  let _ : DecidablePred (V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets) :=
    Classical.decPred _
  refine (measProb_mono (fun s hF => ?_) (runAlg alg (Q + Nv))).trans
    (v7_multiHopBad_bound_and_sub_one hsound hε hε0 hε_v7 decodeChal extractChal hExtract obs hObs
      targets htarg hm_cap hV alg hO hN).1
  rcases hForge s hF with hcol | hth | ⟨i, t, hir, hsup, hnd⟩
  · exact Or.inr (Or.inl hcol)
  · exact Or.inr (Or.inr hth)
  · refine Or.inl ?_
    by_contra hno
    exact hnd (doomed_of_dbSupports hno hnil t hir hsup)

/-- **Multi-hop sub-unit corollary** at `Q + Nv ≤ 2 ^ 128`: `measProb Forge < 1`. -/
theorem v7_multihop_qrom_128_generic_sub_one
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      DbHasTargetHit targets obs s.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t) :
    measProb Forge (runAlg alg (Q + Nv)) < 1 := by
  let _ : DecidablePred (V7MultiHopBad (W := W) r doomed decodeChal extractChal obs targets) :=
    Classical.decPred _
  refine lt_of_le_of_lt (measProb_mono (fun s hF => ?_) (runAlg alg (Q + Nv)))
    (v7_multiHopBad_bound_and_sub_one hsound hε hε0 hε_v7 decodeChal extractChal hExtract obs hObs
      targets htarg hm_cap hV alg hO hN).2
  rcases hForge s hF with hcol | hth | ⟨i, t, hir, hsup, hnd⟩
  · exact Or.inr (Or.inl hcol)
  · exact Or.inr (Or.inr hth)
  · refine Or.inl ?_
    by_contra hno
    exact hnd (doomed_of_dbSupports hno hnil t hir hsup)

/-- **Quadratic advantage decay** for `v7_multihop_qrom_128_generic`: for `s ≤ 128` and
`Q + Nv ≤ 2 ^ (128 - s)`, `measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / 2 ^ (2 * s)`. -/
theorem v7_multihop_qrom_128_generic_decay
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q Nv : ℕ} (hs : s ≤ 128) (hN : Q + Nv ≤ 2 ^ (128 - s))
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s', Forge s' →
      DbHasCollision obs s'.2 ∨
      DbHasTargetHit targets obs s'.2 ∨
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s'.2 t ∧
        ¬ doomed i t) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + Nv ≤ 2 ^ 128 := hN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hbase := v7_multihop_qrom_128_generic hsound hε hε0 hε_v7 hnil decodeChal extractChal
    hExtract obs hObs targets htarg hm_cap hV alg hO hN128 Forge hForge
  refine hbase.trans ?_
  have hNr : (Q + Nv : ℝ) ≤ (2 : ℝ) ^ (128 - s) := by exact_mod_cast hN
  calc ((Q + Nv : ℝ) / 2 ^ 128) ^ 2
      ≤ ((2 : ℝ) ^ (128 - s) / 2 ^ 128) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hNr (by positivity)) 2
    _ = 1 / (2 : ℝ) ^ (2 * s) := by
        have hsplit : (2 : ℝ) ^ 128 = (2 : ℝ) ^ (128 - s) * (2 : ℝ) ^ s := by
          rw [← pow_add, Nat.sub_add_cancel hs]
        rw [hsplit, div_mul_eq_div_div, div_self (by positivity), one_div_pow, ← pow_mul, mul_comm s 2]

/-- **Protocol `v7` contractive inner `lb = 3` / `OuterV7` multi-hop 128-bit QROM-Q1 lifting
theorem.** Explicitly binds ALL FRI parameters of `sys.fri` (`logBlowup = 3`, `numQueries ≥ 187`,
`commitPowBits = 0`, `queryPowBits = 28`, `maxLogArity ∈ {3, 4}`, `logFinalPolyLen = 8`) directly
from `OuterV7Accepts hdr numShards` (via `cdhz25_inner_lb3_query_floor` — never discarding
`maxLogArity` or `logFinalPolyLen`!), instantiates contractive
`rbrSound_sdoomedPinnedMulti_v7_inner_lb3` (instead of retired binary `rbrSound_v7_inner_261`),
and proves `measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv) / 2 ^ 128) ^ 2` conditional on
`hForge`. -/
theorem v7_inner_multihop_qrom_128
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (hdr : V7Header) (numShards : Nat)
    (houter : OuterV7Accepts hdr numShards) (hlb3 : hdr.params.logBlowup = 3)
    (sys : System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
    (V_var : Variant Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
    (B : Bounds) (r : ℕ)
    (hsys_bl : sys.fri.logBlowup = hdr.params.logBlowup)
    (hsys_qn : hdr.params.numQueries ≤ sys.fri.numQueries)
    (hsys_cpow : sys.fri.commitPowBits = hdr.params.commitPowBits)
    (hsys_qpow : sys.fri.queryPowBits = hdr.params.queryPowBits)
    (hsys_mla : sys.fri.maxLogArity = hdr.params.maxLogArity)
    (hsys_lfp : sys.fri.logFinalPolyLen = hdr.params.logFinalPolyLen)
    (hdeg : sys.maxLogDegree ≤ 25)
    (hC : 4 * 2 ^ 261 * (10 * (constraintBound sys 5 - 1)) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (10 * zetaBound sys + cosetBound sys) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (45 * B.rows) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      DbHasTargetHit targets obs s.2 ∨
      ∃ i, ∃ t : Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i,
        i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ sdoomedPinnedMultiV7InnerLb3 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B i t) :
    (sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4) ∧
    sys.fri.logFinalPolyLen = 8 ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hq174, hqpow28, hcpow0, -, ⟨hmla, hlfp⟩⟩ := cdhz25_inner_lb3_query_floor houter.1 hlb3
  have hsys_mla34 : sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4 := by
    rw [hsys_mla]; exact hmla
  have hsys_lfp8 : sys.fri.logFinalPolyLen = 8 := hsys_lfp.trans hlfp
  have hcap : 0 < sys.fri.maxLogArity := by rcases hsys_mla34 with h3 | h4 <;> omega
  have hcommit : sys.fri.commitPowBits ≤ width := by rw [hsys_cpow, hcpow0]; omega
  have hquery : sys.fri.queryPowBits ≤ width := by rw [hsys_qpow, hqpow28]; omega
  have hrbr := rbrSound_sdoomedPinnedMulti_v7_inner_lb3 sys V_var B
    (hsys_bl.trans hlb3) (hq174.trans hsys_qn) (hsys_qpow.trans hqpow28) hdeg hcap
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth r
  exact ⟨hsys_mla34, hsys_lfp8,
    v7_multihop_qrom_128_generic hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
      (sdoomedPinnedMultiV7InnerLb3_nil sys V_var B) decodeChal extractChal hExtract obs hObs
      targets htarg hm_cap hV alg hO hN Forge hForge⟩

/-- **Protocol `v7` contractive inner `lb = 4` / `OuterV7` multi-hop 128-bit QROM-Q1 lifting
theorem.** Explicitly binds ALL FRI parameters of `sys.fri` (`logBlowup = 4`, `numQueries ≥ 136`,
`commitPowBits = 0`, `queryPowBits = 28`, `maxLogArity ∈ {3, 4}`, `logFinalPolyLen = 8`) directly
from `OuterV7Accepts hdr numShards` (via `cdhz25_lb4_query_floor`) and instantiates contractive
`rbrSound_sdoomedPinnedMulti_v7_inner_lb4`, conditional on `hForge`. -/
theorem v7_inner_lb4_multihop_qrom_128
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (hdr : V7Header) (numShards : Nat)
    (houter : OuterV7Accepts hdr numShards) (hlb4 : hdr.params.logBlowup = 4)
    (sys : System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
    (V_var : Variant Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
    (B : Bounds) (r : ℕ)
    (hsys_bl : sys.fri.logBlowup = hdr.params.logBlowup)
    (hsys_qn : hdr.params.numQueries ≤ sys.fri.numQueries)
    (hsys_cpow : sys.fri.commitPowBits = hdr.params.commitPowBits)
    (hsys_qpow : sys.fri.queryPowBits = hdr.params.queryPowBits)
    (hsys_mla : sys.fri.maxLogArity = hdr.params.maxLogArity)
    (hsys_lfp : sys.fri.logFinalPolyLen = hdr.params.logFinalPolyLen)
    (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : sys.fri.numQueries + 1 ≤ slots)
    (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      DbHasTargetHit targets obs s.2 ∨
      ∃ i, ∃ t : Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i,
        i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ sdoomedPinnedMultiV7Lb4 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B i t) :
    (sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4) ∧
    sys.fri.logFinalPolyLen = 8 ∧
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  obtain ⟨hq136, hqpow28, hcpow0, -, ⟨hmla, hlfp⟩⟩ := cdhz25_lb4_query_floor houter.1 hlb4
  have hsys_mla34 : sys.fri.maxLogArity = 3 ∨ sys.fri.maxLogArity = 4 := by
    rw [hsys_mla]; exact hmla
  have hsys_lfp8 : sys.fri.logFinalPolyLen = 8 := hsys_lfp.trans hlfp
  have hcap : 0 < sys.fri.maxLogArity := by rcases hsys_mla34 with h3 | h4 <;> omega
  have hcommit : sys.fri.commitPowBits ≤ width := by rw [hsys_cpow, hcpow0]; omega
  have hquery : sys.fri.queryPowBits ≤ width := by rw [hsys_qpow, hqpow28]; omega
  have hrbr := rbrSound_sdoomedPinnedMulti_v7_inner_lb4 sys V_var B
    (hsys_bl.trans hlb4) (by rw [hsys_lfp8]) (by have := hsys_qn; omega)
    (hsys_qpow.trans hqpow28) hdeg hcap
    hC hZ hβ hγ hpin hfslots hslots hcommit hquery hwidth r
  exact ⟨hsys_mla34, hsys_lfp8,
    v7_multihop_qrom_128_generic hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
      (sdoomedPinnedMultiV7Lb4_nil sys V_var B) decodeChal extractChal hExtract obs hObs
      targets htarg hm_cap hV alg hO hN Forge hForge⟩

/-- **Protocol `v7` Endpoint 1 (`q = 136`) multi-hop 128-bit QROM-Q1 lifting theorem** over
`rbrSound_sdoomedPinnedMulti_v7_ep1_q136` (`v7Ep1Q136MultiFriParams`: `lb = 4, lfp = 8, mla = 3,
q = 136, cpow = 0, qpow = 28`) and Zhandry's compressed oracle (`C1 = 16, C2 = 16`), conditional
on `hForge`. -/
theorem v7_ep1_multihop_qrom_128
    {fslots slots width : ℕ}
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    (sys : System Cryptix.CertiFRI.P3.Goldilocks Cryptix.CertiFRI.P3.Digest64)
    (V_var : Variant Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64)
    (B : Bounds) (r : ℕ)
    (hfri : sys.fri = v7Ep1Q136MultiFriParams) (hdeg : sys.maxLogDegree ≤ 23)
    (hC : 4 * 2 ^ 261 * (14 * (constraintBound sys 5 - 1)) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hZ : 4 * 2 ^ 261 * (14 * zetaBound sys + cosetBound sys) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hβ : 4 * 2 ^ 261 * (2 * rowItemBound B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hγ : 4 * 2 ^ 261 * (2 * rowItemBound B * lenBound sys B) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hpin : 4 * 2 ^ 261 * (91 * B.rows) ≤ 3 * Cryptix.CertiFRI.P3.Goldilocks.order ^ 5)
    (hfslots : 32 ≤ fslots) (hslots : 137 ≤ slots) (hwidth : 32 ≤ width)
    (decodeChal : X → Option (Σ i,
      Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i ×
      IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model))
    (extractChal : ∀ _ : ℕ, Y → UTensorAns Fp5Model fslots slots width)
    (hExtract : ∀ i (p : UTensorAns Fp5Model fslots slots width → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    (obs : X → Y → Option Cryptix.CertiFRI.P3.Digest64)
    (hObs : ∀ (x : X) (z : Cryptix.CertiFRI.P3.Digest64),
      FractionLE (fun y : Y => obs x y = some z) (1 / (Fintype.card Cryptix.CertiFRI.P3.Digest64 : ℝ)))
    (targets : Finset Cryptix.CertiFRI.P3.Digest64) {m_hops : ℕ}
    (htarg : targets.card ≤ m_hops) (hm_cap : m_hops ≤ 2 ^ 250)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q Nv : ℕ} (hN : Q + Nv ≤ 2 ^ 128)
    (Forge : COState (X × W) X Y → Prop) [DecidablePred Forge]
    (hForge : ∀ s, Forge s →
      DbHasCollision obs s.2 ∨
      DbHasTargetHit targets obs s.2 ∨
      ∃ i, ∃ t : Transcript (IMsg Cryptix.CertiFRI.P3.Goldilocks GoldilocksExt5 Cryptix.CertiFRI.P3.Digest64 Fp5Model)
        (fun _ => UTensorAns Fp5Model fslots slots width) i,
        i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ sdoomedPinnedMultiV7Ep1 (fslots := fslots) (slots := slots) (width := width)
          sys V_var B i t) :
    measProb Forge (runAlg alg (Q + Nv)) ≤ ((Q + Nv : ℝ) / 2 ^ 128) ^ 2 := by
  have hrbr := rbrSound_sdoomedPinnedMulti_v7_ep1_q136 sys V_var B hfri hdeg hC hZ hβ hγ hpin
    hfslots hslots hwidth r
  exact v7_multihop_qrom_128_generic hrbr (fun _ _ => le_rfl) (by positivity) le_rfl
    sdoomedPinnedL_nil decodeChal extractChal hExtract obs hObs
    targets htarg hm_cap hV alg hO hN Forge hForge

/-- **Abstract Conditional QROM Tree-Lifting Lemma (`v7_adaptive_multihop_qrom_128`):**
Parameterized by:
- an abstract round-by-round sound state function `doomed` (`RbrSound r doomed ε`, `ε i ≤ ε_rbr ≤ (3/4)/2^261`, `doomed 0 .nil`),
- explicit Zhandry DB preimage & query-budget accounting `hTreeAcc` (`DynamicTreeResolveAccounted`),
- straight-line node extraction completeness `hex`, and
- per-node soundness reduction `hval`: whenever `Accepts s` and node `n` extracts an invalid
  witness (`¬ ValidW w`), there exists a DB-supported transcript `t` (`i ≤ r ∧ DbSupports ... s.2 t`)
  that escaped the RBR invariant (`¬ doomed i t`, following `Cryptix.CertiFRI.Oracle.RbrSound`
  where `doomed 0 .nil` holds initially and `DbFlip` transitions `doomed → ¬ doomed`).

Uses `compressed_oracle_rbr_bound` directly (`≤ (3 / 8) * ((Q + bq.total) / 2 ^ 128) ^ 2 ≤ ((Q + bq.total) / 2 ^ 128) ^ 2`
and `< 1`), with **zero dead/unused collision or target-hit hypotheses**.

**Honest scope:** this is an abstract conditional QROM tree-lifting lemma, NOT an unconditional
concrete Protocol `v7` byte-verifier soundness theorem. -/
theorem v7_adaptive_multihop_qrom_128
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q : ℕ} (bq : V7VerifierQueryBudget) (hN : Q + bq.total ≤ 2 ^ 128)
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : COState (X × W) X Y → Node) (d : ℕ)
    (Accepts : COState (X × W) X Y → Prop)
    (hTreeAcc : ∀ s, Accepts s →
      DynamicTreeResolveAccounted childrenOf queriesOf bq s.2 (rootOf s) d)
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (hval : ∀ s, Accepts s → ∀ n w, extractNode s.2 n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal s.2 t ∧
        ¬ doomed i t)
    [DecidablePred (fun s : COState (X × W) X Y =>
      Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ t.AllValid ValidW)] :
    measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ∧
      measProb (fun s : COState (X × W) X Y =>
        Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) < 1 := by
  let _ : DecidablePred (DbHasFlip r doomed decodeChal extractChal) := Classical.decPred _
  have himp : ∀ s : COState (X × W) X Y,
      (Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ t.AllValid ValidW) →
      DbHasFlip r doomed decodeChal extractChal s.2 := by
    rintro s ⟨hAcc, hFail⟩
    by_contra hNoFlip
    exact hFail (extractFromDbGen_allValid_of_dynamicTreeResolve
      extractNode childrenOf queriesOf ValidW bq s.2 (rootOf s) d
      (hTreeAcc s hAcc) hex hNoFlip hnil (hval s hAcc))
  have hmono := measProb_mono himp (runAlg alg (Q + bq.total))
  have hrbr := compressed_oracle_rbr_bound hsound hε hε0 decodeChal extractChal hExtract
    hV alg hO (Q + bq.total)
  rw [Nat.cast_add] at hrbr
  have hRbr : 16 * (Q + bq.total : ℝ) ^ 2 * ε_rbr ≤
      (3 / 8 : ℝ) * ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 := by
    have h1 : 16 * (Q + bq.total : ℝ) ^ 2 * ε_rbr ≤
        16 * (Q + bq.total : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) :=
      mul_le_mul_of_nonneg_left hε_v7 (by positivity)
    have h261 : (2 : ℝ) ^ 261 = 32 * ((2 : ℝ) ^ 128) ^ 2 := by
      rw [← pow_mul, show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, ← pow_add]
    have h2 : 16 * (Q + bq.total : ℝ) ^ 2 * ((3 / 4 : ℝ) / 2 ^ 261) =
        (3 / 8 : ℝ) * ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 := by
      rw [h261, div_pow]; field_simp; ring
    exact h1.trans_eq h2
  have hNreal : (Q + bq.total : ℝ) ≤ (2 : ℝ) ^ 128 := by exact_mod_cast hN
  have hdiv_nonneg : (0 : ℝ) ≤ (Q + bq.total : ℝ) / 2 ^ 128 := by positivity
  have hdiv_le_one : (Q + bq.total : ℝ) / 2 ^ 128 ≤ 1 :=
    (div_le_one (by positivity)).mpr hNreal
  have hsq_nonneg : (0 : ℝ) ≤ ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 := sq_nonneg _
  have hsq1 : ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 ≤ 1 := by
    rw [sq]
    simpa using mul_le_mul hdiv_le_one hdiv_le_one hdiv_nonneg (by norm_num : (0 : ℝ) ≤ 1)
  have htot : measProb (fun s : COState (X × W) X Y =>
      Accepts s ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf s.2 (rootOf s) d = some t ∧ t.AllValid ValidW)
      (runAlg alg (Q + bq.total)) ≤ (3 / 8 : ℝ) * ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 :=
    hmono.trans (hrbr.trans hRbr)
  exact ⟨by linarith, by linarith⟩

/-- **Quadratic decay for the abstract conditional QROM tree-lifting lemma**
`v7_adaptive_multihop_qrom_128` (`Q + (nvVerify + nvTreeResolve) ≤ 2 ^ (128 - s)`),
with zero dead collision/target hypotheses. -/
theorem v7_adaptive_multihop_qrom_128_decay
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {s Q : ℕ} (bq : V7VerifierQueryBudget) (hs : s ≤ 128) (hN : Q + bq.total ≤ 2 ^ (128 - s))
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : COState (X × W) X Y → Node) (d : ℕ)
    (Accepts : COState (X × W) X Y → Prop)
    (hTreeAcc : ∀ st, Accepts st →
      DynamicTreeResolveAccounted childrenOf queriesOf bq st.2 (rootOf st) d)
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (hval : ∀ st, Accepts st → ∀ n w, extractNode st.2 n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal st.2 t ∧
        ¬ doomed i t)
    [DecidablePred (fun st : COState (X × W) X Y =>
      Accepts st ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf st.2 (rootOf st) d = some t ∧ t.AllValid ValidW)] :
    measProb (fun st : COState (X × W) X Y =>
        Accepts st ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf st.2 (rootOf st) d = some t ∧ t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) ≤ 1 / (2 : ℝ) ^ (2 * s) := by
  have hN128 : Q + bq.total ≤ 2 ^ 128 :=
    hN.trans (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))
  have hbase := (v7_adaptive_multihop_qrom_128 hsound hε hε0 hε_v7 hnil decodeChal extractChal
    hExtract hV alg hO bq hN128 extractNode childrenOf queriesOf
    ValidW rootOf d Accepts hTreeAcc hex hval).1
  refine hbase.trans ?_
  have hNr : (Q + bq.total : ℝ) ≤ (2 : ℝ) ^ (128 - s) := by exact_mod_cast hN
  calc ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2
      ≤ ((2 : ℝ) ^ (128 - s) / 2 ^ 128) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hNr (by positivity)) 2
    _ = 1 / (2 : ℝ) ^ (2 * s) := by
        have hsplit : (2 : ℝ) ^ 128 = (2 : ℝ) ^ (128 - s) * (2 : ℝ) ^ s := by
          rw [← pow_add, Nat.sub_add_cancel hs]
        rw [hsplit, div_mul_eq_div_div, div_self (by positivity), one_div_pow, ← pow_mul, mul_comm s 2]

/-- Combined abstract conditional QROM tree-lifting + post-measurement classical unrecorded-preimage
bound (`≤ ((Q + bq.total) / 2^128)^2 + 1 / 2^512`), with zero dead collision/target hypotheses. -/
theorem v7_adaptive_multihop_with_unrecorded_post_le
    {Msg : Type*} {Chal : ℕ → Type*} [∀ i, Fintype (Chal i)]
    {X W Y : Type*} [Fintype X] [DecidableEq X] [Fintype W] [Fintype Y] [Nonempty Y]
    {X_post α β : Type} [DecidableEq X_post]
    {Node Witness : Type}
    {r : ℕ} {doomed : ∀ i, Transcript Msg Chal i → Prop}
    {ε : ℕ → ℝ} {ε_rbr : ℝ}
    (hsound : RbrSound r doomed ε) (hε : ∀ i < r, ε i ≤ ε_rbr) (hε0 : 0 ≤ ε_rbr)
    (hε_v7 : ε_rbr ≤ (3 / 4 : ℝ) / 2 ^ 261)
    (hnil : doomed 0 .nil)
    (decodeChal : X → Option (Σ i, Transcript Msg Chal i × Msg))
    (extractChal : ∀ i, Y → Chal i)
    (hExtract : ∀ i (p : Chal i → Prop) (e : ℝ),
      FractionLE p e → FractionLE (fun y => p (extractChal i y)) e)
    {V : X → Y → QState W → QState W} (hV : ∀ x u, IsUnitary (V x u))
    (alg : QQueryAlgorithm (X × W) X Y)
    (hO : ∀ k, alg.oracleU k = compressedOracle V)
    {Q : ℕ} (bq : V7VerifierQueryBudget) (hN : Q + bq.total ≤ 2 ^ 128)
    (extractNode : (X → Option Y) → Node → Option Witness)
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (ValidW : Witness → Prop)
    (rootOf : COState (X × W) X Y → Node) (d : ℕ)
    (Accepts : COState (X × W) X Y → Prop)
    (hTreeAcc : ∀ st, Accepts st →
      DynamicTreeResolveAccounted childrenOf queriesOf bq st.2 (rootOf st) d)
    (hex : ∀ D n, (∀ p ∈ queriesOf n, D p.1 = some p.2) → (extractNode D n).isSome = true)
    (hval : ∀ st, Accepts st → ∀ n w, extractNode st.2 n = some w → ¬ ValidW w →
      ∃ i, ∃ t : Transcript Msg Chal i, i ≤ r ∧ DbSupports decodeChal extractChal st.2 t ∧
        ¬ doomed i t)
    [DecidablePred (fun st : COState (X × W) X Y =>
      Accepts st ∧ ¬ ∃ t : ExtractedTree Witness,
        extractFromDbGen extractNode childrenOf st.2 (rootOf st) d = some t ∧ t.AllValid ValidW)]
    (E₀ : Cryptix.CertiFRI.Oracle.OracleComp (fun _ : X_post => Cryptix.CertiFRI.P3.Digest64) α)
    (post : α → Cryptix.CertiFRI.Oracle.Log (fun _ : X_post => Cryptix.CertiFRI.P3.Digest64) →
      Cryptix.CertiFRI.Oracle.OracleComp (fun _ : X_post => Cryptix.CertiFRI.P3.Digest64) β)
    (P : α → Cryptix.CertiFRI.Oracle.Log (fun _ : X_post => Cryptix.CertiFRI.P3.Digest64) →
      Sigma (fun _ : X_post => Cryptix.CertiFRI.P3.Digest64) → Prop) :
    measProb (fun st : COState (X × W) X Y =>
        Accepts st ∧ ¬ ∃ t : ExtractedTree Witness,
          extractFromDbGen extractNode childrenOf st.2 (rootOf st) d = some t ∧ t.AllValid ValidW)
        (runAlg alg (Q + bq.total)) +
      Cryptix.CertiFRI.Oracle.OracleComp.prob (fun al l' =>
        PairResolved P al.1 al.2 l' ∧ ¬ PairLogged P al.1 al.2)
        (resolveWith E₀ post) [] ≤
      ((Q + bq.total : ℝ) / 2 ^ 128) ^ 2 + 1 / (2 : ℝ) ^ 512 :=
  add_le_add
    (v7_adaptive_multihop_qrom_128 hsound hε hε0 hε_v7 hnil decodeChal extractChal hExtract
      hV alg hO bq hN extractNode childrenOf queriesOf ValidW
      rootOf d Accepts hTreeAcc hex hval).1
    (prob_unrecorded_preimages_v7_le E₀ post P)

/-! ## 5. Non-Vacuity & Negative Controls -/

/-- Negative control: an adaptive multi-hop tree whose dynamic query count exceeds
`b.nvTreeResolve` fails `DynamicTreeResolveAccounted` (fail-closed budget accounting). -/
theorem not_dynamicTreeResolveAccounted_of_underbudget
    {X Y : Type*} {Node : Type}
    (childrenOf : (X → Option Y) → Node → List Node)
    (queriesOf : Node → List (X × Y))
    (b : V7VerifierQueryBudget) (D : X → Option Y) (n₀ : Node) (d : ℕ)
    (hunder : b.nvTreeResolve < treeQueryCount childrenOf queriesOf D n₀ d) :
    ¬ DynamicTreeResolveAccounted childrenOf queriesOf b D n₀ d :=
  fun h => Nat.not_le_of_gt hunder h.1

/-- Polymorphic sanity check: `cdhz25_inner_lb3_query_floor` accepts contractive `lb = 3` presets
with `numQueries ≥ 187`, `mla ∈ {3, 4}`, `lfp = 8`, and rejects `numQueries = 174` as well as
retired binary `maxLogArity = 1, logFinalPolyLen = 0`. -/
theorem outerV7_cdhz25_polymorphic_check :
    (∀ q, 187 ≤ q → 174 ≤ ({ innerLb3Params with numQueries := q } : V7Params).numQueries) ∧
    (meetsCdhz25Floor { innerLb3Params with numQueries := 174 } = false) ∧
    (meetsCdhz25Floor { innerLb3Params with maxLogArity := 1, logFinalPolyLen := 0 } = false) ∧
    (∀ hdr : V7Header, ∀ n : Nat,
      OuterV7Accepts hdr n → hdr.params.logBlowup = 3 →
        174 ≤ hdr.params.numQueries ∧
        (hdr.params.maxLogArity = 3 ∨ hdr.params.maxLogArity = 4) ∧
        hdr.params.logFinalPolyLen = 8) :=
  ⟨fun _ hq => by dsimp only; omega, rfl, rfl, fun _ _ ho hlb =>
    let ⟨hq, _, _, _, hml⟩ := cdhz25_inner_lb3_query_floor ho.1 hlb
    ⟨hq, hml.1, hml.2⟩⟩

/-- Negative control: an unrecorded preimage query cannot pass `TreePreimagesInDb` on `emptyDB`. -/
theorem not_treePreimagesInDb_emptyDB_of_nonempty {Node : Type}
    (childrenOf : V7Db → Node → List Node)
    (queriesOf : Node → List (V7KeyedInput × Ix.Crypto.Blake2b512.Digest64))
    (n₀ : Node) (d : ℕ) (hne : queriesOf n₀ ≠ []) :
    ¬ TreePreimagesInDb childrenOf queriesOf (fun _ => none) n₀ d := by
  cases hq : queriesOf n₀ with
  | nil => exact absurd hq hne
  | cons p rest =>
    cases d with
    | zero =>
      intro h
      have hp := h p (by simp [hq])
      simp at hp
    | succ d' =>
      intro ⟨h, _⟩
      have hp := h p (by simp [hq])
      simp at hp

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7Domain_personalList_injective' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7Domain_personalList_injective

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7Domain_personalList_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7Domain_personalList_length

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_inner_multihop_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_inner_multihop_qrom_128

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_inner_lb4_multihop_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_inner_lb4_multihop_qrom_128

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_ep1_multihop_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_ep1_multihop_qrom_128

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_qrom_128_decay

/-- info: 'Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_with_unrecorded_post_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RelativizedQrom.v7_adaptive_multihop_with_unrecorded_post_le

end Ix.Cert.Aggr.RelativizedQrom
