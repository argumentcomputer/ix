import Ix.Cert.Aggr.RelativizedRom
import CryptixProofs.CertiFRI.P3.ByteFaithful

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Concrete Sequential Oracle Verifier for Pinned Fixed-Trace Batches (`Ix.Cert.Aggr.FixedCheckM`)

`Cryptix.CertiFRI.P3.ByteLink.ComputesByteVerifier V N verifyM` exposes only total-oracle functional
equivalence (`run_eq`) and a query-count upper bound (`queryBound`), so an existentially chosen
`verifyM` can issue arbitrary unlogged dummy queries and cannot be proved complete from a log
recording only the verifier's actual hash evaluations.

This module defines explicit, sequential `OracleComp ByteAns Bool` implementations of CertiFRI's
pinned byte-level verifier (`pinnedBatchCheckWithM`, `pinnedBatchCheckM`, `pinnedBatchCheckWeakM`)
and fixed-trace keyed verifier (`fixedCheckWithM`, `fixedCheckM`, `fixedCheckWeakM`), reusing
`Cryptix.CertiFRI.Exec.Stark.merkleRootComp`, `Cryptix.CertiFRI.Exec.Stark.restorePathsM`,
`Cryptix.CertiFRI.Oracle.verifyOpeningsM`, `Cryptix.CertiFRI.Oracle.MerkleRO.allM`, and
`Cryptix.CertiFRI.Oracle.OracleComp.mapQueries` directly from `CryptixProofs.CertiFRI`.

## Main definitions and results

1. **Deterministic query traces & log replay:**
   - `runQueries G c` and `runTrace G c`: the exact queries and `(query, answer)` trace executed by
     `c : OracleComp Y α` against oracle `G`.
   - `outcome_of_runQueries_logged`, `runQueries_logged_of_outcome`, `outcome_of_callsLogged`,
     `outcome_of_callsLogged_agrees`, `outcome_of_runTrace_logged`,
     `outcome_replay_of_callsLogged`, `not_outcome_of_unlogged_query`.
2. **Concrete sequential verifier computations:**
   - `pinnedBatchCheckWithM` (and `pinnedBatchCheckM` at `Stark.quotientLog`,
     `pinnedBatchCheckWeakM` at `fun _ => 0`) mirrors `Cryptix.CertiFRI.P3.ByteFaithful` without
     existential `Classical.choose` quantification, supporting both binary and multi-arity FRI.
   - `fixedCheckWithM` (and `fixedCheckM`, `fixedCheckWeakM`) executes `merkleRootComp` on
     `fixedMatsF starkModel sys T`, compares the computed root with `a.1`, and executes
     `pinnedBatchCheckWithM` on `a.2`.
   - `computesByteVerifier_pinnedBatchCheckWithM`, `computesByteVerifier_pinnedBatchCheckWeakM`,
     `computesByteVerifier_fixedCheckWithM`, `computesByteVerifier_fixedCheckWeakM` (at
     `nodeQueries P sys T`).
   - `pinnedBatchCheckWithM_faithful`, `fixedCheckWithM_faithful`, `fixedCheckWeakM_faithful`
     (matching `Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.FixedAcceptsWith`).
   - `pinnedBatchCheckWeakQueries`, `pinnedBatchCheckWeakCalls`, `fixedCheckWeakQueries`,
     `fixedCheckWeakCalls`, plus decomposition and query-length lemmas.
3. **Log-completeness & negative controls:**
   - `pinnedBatchCheckWeakM_complete_of_logged`, `fixedCheckWeakM_complete_of_batchCheck_logged`,
     `fixedCheckWeakM_complete_of_logged`: given a setup prefix `l₀ <+: l` witnessing
     `Outcome (merkleRootComp ...) l₀ d l₀` with `a.1 = d`, a logged child call table
     `CallsLogged T_child l` covering every query of `pinnedBatchCheckWeakM` on `a.2`, and
     acceptance by `Profile.verifyBytesPinnedWeakOf G` for `G` agreeing with `l`, proves
     `Outcome (fixedCheckWeakM P k₀ sys T a) l true l`.
   - `fixedCheckWeakM_not_outcome_of_root_mismatch`,
     `pinnedBatchCheckWeakM_not_outcome_of_unlogged_query`,
     `fixedCheckWeakM_not_outcome_of_unlogged_query`.
4. **Concrete two-key weak verifier and simultaneous knowledge soundness:**
   - `fixedNodeVerifierWeakM`, `twoKeyVerifiersWeakM`, `twoKeyVerifierWeakM`,
     `twoKeyRecSystemWeakM`, `twoKeyEntryRecSystemWeakM`, backed by
     `computesByteVerifier_fixedCheckWeakM` with no existential verifier witness.
   - `fixedCheckWeakM_sim_tight` and `twoKeyWeakM_simKnowledgeSoundLoad`, proved directly from
     `prob_logInvalidAccepted_field_leWith` and `logInvalidAccepted_field_of_plain_field_baseWith`
     without modifying `certifri-proofs`.
   - `outcome_twoKeySetup_roots`, `familyDigest_encodeKey_keyWith`,
     `fixedNodeVerifierWeakM_complete_of_logged`, `twoKeyVerifierWeakM_complete_of_aggr_logged`,
     `twoKeyVerifierWeakM_complete_of_vm_logged`,
     `twoKeyEntryRecSystemWeakM_complete_of_aggr_logged`,
     `twoKeyEntryRecSystemWeakM_complete_of_vm_logged`.

All declarations carry explicit binders (no section `variable`s).
-/

namespace Ix.Cert.Aggr.FixedCheckM

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionPinnedTight
open Ix.Cert.Aggr.RecursionIx Ix.Cert.Aggr.RecursionPcdIx Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.Aggr.MultiStarkAggrPcd Ix.Cert.Aggr.RelativizedRom
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.MerkleRO
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Merkle
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteQueries
open Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkHybrid Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteFaithful Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.P3.TranscriptSim
open Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

/-! ## 1. Deterministic Query Traces and `CallsLogged` Replay -/

/-- `CallsLogged` is reflexive. -/
theorem callsLogged_refl {X : Type} {Y : X → Type} [DecidableEq X] (l : Log Y) :
    CallsLogged l l := fun _ _ h => h

/-- `CallsLogged` is transitive. -/
theorem callsLogged_trans {X : Type} {Y : X → Type} [DecidableEq X] {l₁ l₂ l₃ : Log Y}
    (h₁₂ : CallsLogged l₁ l₂) (h₂₃ : CallsLogged l₂ l₃) : CallsLogged l₁ l₃ :=
  fun x y h => h₂₃ x y (h₁₂ x y h)

/-- Any prefix `l₀ <+: l` has all of its resolved entries logged in `l`. -/
theorem callsLogged_of_prefix {X : Type} {Y : X → Type} [DecidableEq X] {l₀ l : Log Y}
    (h : l₀ <+: l) : CallsLogged l₀ l :=
  fun _ _ hx => dlookup_of_prefix hx h

/-- Any run of `c` from `l₀` to `l₁` replays from any log `l'` containing all resolved entries of
`l₁` (`CallsLogged l₁ l'`), returning the same value without appending any entry. -/
theorem outcome_replay_of_callsLogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    {c : OracleComp Y α} {l₀ l₁ l' : Log Y} {a : α}
    (h : Outcome c l₀ a l₁) (hlog : CallsLogged l₁ l') : Outcome c l' a l' := by
  induction c generalizing l₀ with
  | pure _ => exact ⟨h.1, rfl⟩
  | queryBind x k ih =>
    cases hx : l₀.dlookup x with
    | some y =>
      have h' := (outcome_queryBind_of_lookup hx k a l₁).mp h
      exact (outcome_queryBind_of_lookup (hlog x y (dlookup_of_prefix hx h'.prefix)) k a l').mpr
        (ih y h')
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k a l₁).mp h
      have hy' : (l₀ ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
        rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
      exact (outcome_queryBind_of_lookup (hlog x y (dlookup_of_prefix hy' hy.prefix)) k a l').mpr
        (ih y hy)

/-- The exact list of queries made by `c` when executed against total oracle `G`, in execution
order (with duplicates preserved). -/
def runQueries {X : Type*} {Y : X → Type*} {α : Type*} (G : ∀ x, Y x) :
    OracleComp Y α → List X
  | .pure _ => []
  | .queryBind x k => x :: runQueries G (k (G x))

/-- The exact list of `(query, answer)` pairs produced by `c` when executed against total oracle
`G`, in execution order. -/
def runTrace {X : Type*} {Y : X → Type*} {α : Type*} (G : ∀ x, Y x) :
    OracleComp Y α → Log Y
  | .pure _ => []
  | .queryBind x k => ⟨x, G x⟩ :: runTrace G (k (G x))

@[simp] theorem runQueries_pure {X : Type*} {Y : X → Type*} {α : Type*} (G : ∀ x, Y x) (a : α) :
    runQueries G (.pure a : OracleComp Y α) = [] := rfl

@[simp] theorem runQueries_query {X : Type*} {Y : X → Type*} (G : ∀ x, Y x) (x : X) :
    runQueries G (OracleComp.query x) = [x] := rfl

@[simp] theorem runQueries_queryBind {X : Type*} {Y : X → Type*} {α : Type*} (G : ∀ x, Y x)
    (x : X) (k : Y x → OracleComp Y α) :
    runQueries G (.queryBind x k) = x :: runQueries G (k (G x)) := rfl

/-- `runQueries` distributes over `OracleComp.bind`. -/
@[simp] theorem runQueries_bind {X : Type*} {Y : X → Type*} {α β : Type*} (G : ∀ x, Y x)
    (c : OracleComp Y α) (g : α → OracleComp Y β) :
    runQueries G (c.bind g) = runQueries G c ++ runQueries G (g (c.run G)) := by
  induction c with
  | pure _ => rfl
  | queryBind x k ih =>
    simp only [queryBind_bind, runQueries_queryBind, run_queryBind, List.cons_append, ih]

/-- `runQueries` commutes with `OracleComp.mapQueries`. -/
theorem runQueries_mapQueries {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α : Type}
    (φ : X → X') (ψ : ∀ x, Y' (φ x) → Y x) (G : ∀ x', Y' x') (c : OracleComp Y α) :
    runQueries G (mapQueries φ ψ c) = (runQueries (fun x => ψ x (G (φ x))) c).map φ := by
  induction c with
  | pure _ => rfl
  | queryBind x k ih =>
    simp only [mapQueries, runQueries_queryBind, List.map_cons, ih]

/-- Every query of `MerkleRO.allM cs` against `G` is a query of some element of `cs`. -/
theorem runQueries_allM_subset {X : Type*} {Y : X → Type*} (G : ∀ x, Y x) :
    ∀ (cs : List (OracleComp Y Bool)) (q : X),
      q ∈ runQueries G (allM cs) → ∃ c ∈ cs, q ∈ runQueries G c
  | [], _, hq => by cases hq
  | c :: cs, q, hq => by
    simp only [allM, runQueries_bind, List.mem_append] at hq
    rcases hq with hc | hrest
    · exact ⟨c, List.mem_cons_self, hc⟩
    · cases hrun : c.run G
      · rw [hrun] at hrest; cases hrest
      · rw [hrun] at hrest
        obtain ⟨c', hc', hqc'⟩ := runQueries_allM_subset G cs q hrest
        exact ⟨c', List.mem_cons_of_mem c hc', hqc'⟩

/-- The number of queries recorded by `runQueries` is bounded by `QueryBound`. -/
theorem length_runQueries_le {X : Type*} {Y : X → Type*} {α : Type*} {c : OracleComp Y α}
    {n : ℕ} (hc : c.QueryBound n) (G : ∀ x, Y x) : (runQueries G c).length ≤ n := by
  induction c generalizing n with
  | pure _ => exact Nat.zero_le n
  | queryBind x k ih =>
    cases n with
    | zero => exact absurd hc (queryBound_queryBind_zero x k)
    | succ m =>
      simp only [runQueries_queryBind, List.length_cons]
      exact Nat.succ_le_succ (ih (G x) (hc (G x)))

/-- `runTrace G c` resolves `x` to `some y` if and only if `x ∈ runQueries G c` and `y = G x`. -/
theorem dlookup_runTrace_eq_some_iff {X : Type*} {Y : X → Type*} [DecidableEq X] {α : Type*}
    (G : ∀ x, Y x) (c : OracleComp Y α) (x : X) (y : Y x) :
    (runTrace G c).dlookup x = some y ↔ x ∈ runQueries G c ∧ y = G x := by
  induction c with
  | pure _ => simp [runTrace]
  | queryBind q k ih =>
    by_cases hxq : x = q
    · subst hxq
      simp only [runTrace, List.dlookup_cons_eq, Option.some.injEq, runQueries_queryBind,
        List.mem_cons, true_or, true_and, eq_comm]
    · rw [runTrace, List.dlookup_cons_ne _ ⟨q, G q⟩ hxq]
      simp only [runQueries_queryBind, List.mem_cons, hxq, false_or, ih]

/-- `CallsLogged (runTrace G c) l` holds iff every query of `c` against `G` is answered by `l`
with `G x`. -/
theorem callsLogged_runTrace_iff {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    (G : ∀ x, Y x) (c : OracleComp Y α) (l : Log Y) :
    CallsLogged (runTrace G c) l ↔ ∀ x ∈ runQueries G c, l.dlookup x = some (G x) := by
  constructor
  · intro h x hx
    exact h x (G x) ((dlookup_runTrace_eq_some_iff G c x (G x)).mpr ⟨hx, rfl⟩)
  · intro h x y hxy
    obtain ⟨hx, rfl⟩ := (dlookup_runTrace_eq_some_iff G c x y).mp hxy
    exact h x hx

/-- If every query of `c` against `G` is recorded in `l` with answer `G x`, then `c` runs from `l`
to `c.run G` without adding any entry to `l`. -/
theorem outcome_of_runQueries_logged {X : Type*} {Y : X → Type*} [DecidableEq X] {α : Type*}
    {c : OracleComp Y α} {G : ∀ x, Y x} {l : Log Y}
    (h : ∀ x ∈ runQueries G c, l.dlookup x = some (G x)) :
    Outcome c l (c.run G) l := by
  induction c with
  | pure _ => exact ⟨rfl, rfl⟩
  | queryBind x k ih =>
    have hx : l.dlookup x = some (G x) := h x List.mem_cons_self
    rw [outcome_queryBind_of_lookup hx, run_queryBind]
    exact ih (G x) fun q hq => h q (List.mem_cons_of_mem x hq)

/-- Converse of `outcome_of_runQueries_logged`: if `c` runs from `l` back to `l`, then for every
oracle `G` agreeing with `l`, every query in `runQueries G c` is recorded in `l` as `G x`. -/
theorem runQueries_logged_of_outcome {X : Type*} {Y : X → Type*} [DecidableEq X] {α : Type*}
    {c : OracleComp Y α} {l : Log Y} {a : α} (h : Outcome c l a l)
    {G : ∀ x, Y x} (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    ∀ x ∈ runQueries G c, l.dlookup x = some (G x) := by
  induction c with
  | pure _ => intro _ hx; cases hx
  | queryBind x k ih =>
    cases hx : l.dlookup x with
    | none =>
      obtain ⟨_, hy⟩ := (outcome_queryBind_of_fresh hx k a l).mp h
      have hlen := hy.prefix.length_le
      simp at hlen
    | some y =>
      have hGx : G x = y := hG x y hx
      intro q hq
      simp only [runQueries_queryBind, List.mem_cons] at hq
      rcases hq with rfl | hrest
      · exact hGx ▸ hx
      · have hk := (outcome_queryBind_of_lookup hx k a l).mp h
        exact ih y hk q (hGx ▸ hrest)

/-- Equivalent statement in terms of `CallsLogged (runTrace G c) l`. -/
theorem outcome_of_runTrace_logged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    {c : OracleComp Y α} {G : ∀ x, Y x} {l : Log Y}
    (h : CallsLogged (runTrace G c) l) : Outcome c l (c.run G) l :=
  outcome_of_runQueries_logged ((callsLogged_runTrace_iff G c l).mp h)

/-- If a table `T` is logged in `l` (`CallsLogged T l`), answers every query of `c` against `G`,
and `G` agrees with `T`, then `c` runs from `l` to `c.run G` without fresh queries. -/
theorem outcome_of_callsLogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    {c : OracleComp Y α} {G : ∀ x, Y x} {T l : Log Y}
    (hlogged : CallsLogged T l)
    (hcov : ∀ x ∈ runQueries G c, ∃ y : Y x, T.dlookup x = some y)
    (hG : ∀ x y, T.dlookup x = some y → G x = y) :
    Outcome c l (c.run G) l := by
  refine outcome_of_runQueries_logged fun x hx => ?_
  obtain ⟨y, hy⟩ := hcov x hx
  have hGx : G x = y := hG x y hy
  exact hGx ▸ hlogged x y hy

/-- Variant of `outcome_of_callsLogged` where `G` agrees with the ambient log `l`. -/
theorem outcome_of_callsLogged_agrees {X : Type} {Y : X → Type} [DecidableEq X] {α : Type}
    {c : OracleComp Y α} {G : ∀ x, Y x} {T l : Log Y}
    (hlogged : CallsLogged T l)
    (hcov : ∀ x ∈ runQueries G c, ∃ y : Y x, T.dlookup x = some y)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    Outcome c l (c.run G) l :=
  outcome_of_callsLogged hlogged hcov fun x y hxy => hG x y (hlogged x y hxy)

/-- If any query made by `c` against an oracle `G` agreeing with `l` is absent from `l`, then `c`
cannot complete from `l` back to `l`. -/
theorem not_outcome_of_unlogged_query {X : Type*} {Y : X → Type*} [DecidableEq X] {α : Type*}
    {c : OracleComp Y α} {G : ∀ x, Y x} {l : Log Y} {x : X} {a : α}
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hx : x ∈ runQueries G c) (hmiss : l.dlookup x = none) :
    ¬ Outcome c l a l := fun h => by
  have hsome := runQueries_logged_of_outcome h hG x hx
  rw [hmiss] at hsome
  cases hsome

/-! ## 2. Non-Existential Faithfulness Bundle -/

/-- Functional equivalence, query bound, and zero-fresh-query faithfulness for an explicit oracle
computation `c` (non-existential counterpart of `Cryptix.CertiFRI.P3.ByteFaithful.FQC`). -/
private structure FComp {α : Type} (c : OracleComp ByteAns α)
    (V : (DomainSep.KeyedInput → Digest) → α) (n : ℕ) (P : Log ByteAns → α → Prop) : Prop where
  run_eq : ∀ G, c.run G = V G
  queryBound : c.QueryBound n
  faithful : ∀ l v, Outcome c l v l → P l v

private theorem FComp.pure {α : Type} (a : α) :
    FComp (.pure a) (fun _ => a) 0 (fun _ v => a = v) :=
  ⟨fun _ => rfl, trivial, fun _ _ h => h.1.symm⟩

private theorem FComp.query (x : DomainSep.KeyedInput) :
    FComp (OracleComp.query x) (fun G => G x) 1 (fun l v => l.dlookup x = some v) :=
  ⟨fun _ => rfl, queryBound_query x, fun _ _ h => outcome_query_self h⟩

private theorem FComp.imp {α : Type} {c : OracleComp ByteAns α}
    {V : (DomainSep.KeyedInput → Digest) → α} {n : ℕ} {P Q : Log ByteAns → α → Prop}
    (h : FComp c V n P) (hPQ : ∀ l v, P l v → Q l v) : FComp c V n Q :=
  ⟨h.run_eq, h.queryBound, fun l v ho => hPQ l v (h.faithful l v ho)⟩

private theorem FComp.mono {α : Type} {c : OracleComp ByteAns α}
    {V : (DomainSep.KeyedInput → Digest) → α} {n m : ℕ} {P : Log ByteAns → α → Prop}
    (h : FComp c V n P) (hnm : n ≤ m) : FComp c V m P :=
  ⟨h.run_eq, h.queryBound.mono hnm, h.faithful⟩

private theorem FComp.congr {α : Type} {c : OracleComp ByteAns α}
    {V V' : (DomainSep.KeyedInput → Digest) → α} {n : ℕ} {P : Log ByteAns → α → Prop}
    (h : FComp c V n P) (e : ∀ G, V G = V' G) : FComp c V' n P :=
  ⟨fun G => (h.run_eq G).trans (e G), h.queryBound, h.faithful⟩

private theorem FComp.ofRun {α : Type} {c : OracleComp ByteAns α}
    {V : (DomainSep.KeyedInput → Digest) → α} {n : ℕ}
    (hrun : ∀ G, c.run G = V G) (hb : c.QueryBound n) :
    FComp c V n (fun l v => ∀ G, Agrees l G → V G = v) :=
  ⟨hrun, hb, fun _ _ ho G hG => (hrun G).symm.trans (ho.run_eq hG)⟩

private theorem FComp.bind {α β : Type} {c : OracleComp ByteAns β} {k : β → OracleComp ByteAns α}
    {U : (DomainSep.KeyedInput → Digest) → β} {W : β → (DomainSep.KeyedInput → Digest) → α}
    {n m : ℕ} {PU : Log ByteAns → β → Prop} {PW : β → Log ByteAns → α → Prop}
    (hU : FComp c U n PU) (hW : ∀ b, FComp (k b) (W b) m (PW b)) :
    FComp (c.bind k) (fun G => W (U G) G) (n + m) (fun l v => ∃ b, PU l b ∧ PW b l v) :=
  ⟨fun G => by rw [run_bind, hU.run_eq, (hW _).run_eq],
   hU.queryBound.bind fun b => (hW b).queryBound,
   fun l v ho => by
     obtain ⟨b, h₁, h₂⟩ := outcome_bind_self ho
     exact ⟨b, hU.faithful l b h₁, (hW b).faithful l v h₂⟩⟩

private theorem FComp.allM {γ : Type} {f : γ → OracleComp ByteAns Bool}
    {p : (DomainSep.KeyedInput → Digest) → γ → Bool}
    {q : Log ByteAns → (DomainSep.KeyedInput → Digest) → γ → Bool} {m : ℕ} :
    ∀ (xs : List γ),
      (∀ a ∈ xs, FComp (f a) (fun G => p G a) m (fun l b => ∀ G, Agrees l G → q l G a = b)) →
      FComp (MerkleRO.allM (xs.map f)) (fun G => xs.all (p G)) (xs.length * m)
        (fun l v => ∀ G, Agrees l G → xs.all (q l G) = v)
  | [], _ => ⟨fun _ => rfl, trivial, fun _ _ h _ _ => by cases h.1; rfl⟩
  | a :: xs, h => by
    have h₁ := h a List.mem_cons_self
    have h₂ := FComp.allM xs fun b hb => h b (List.mem_cons_of_mem a hb)
    refine ⟨fun G => ?_, ?_, fun l v ho G hG => ?_⟩
    · simp only [List.map_cons, MerkleRO.allM, run_bind, h₁.run_eq, List.all_cons]
      cases p G a <;> simp [h₂.run_eq]
    · have hb : (MerkleRO.allM ((a :: xs).map f)).QueryBound (m + xs.length * m) :=
        h₁.queryBound.bind fun b => by
          cases b
          · trivial
          · exact h₂.queryBound
      exact hb.mono (by rw [List.length_cons, Nat.succ_mul]; omega)
    · simp only [List.map_cons, MerkleRO.allM] at ho
      obtain ⟨b, hb, hrest⟩ := outcome_bind_self ho
      rw [List.all_cons, h₁.faithful l b hb G hG]
      cases b
      · cases hrest.1; rfl
      · simp only [↓reduceIte] at hrest
        exact Bool.true_and _ |>.trans (h₂.faithful l v hrest G hG)

private theorem FComp.map {α β : Type} {c : OracleComp ByteAns β}
    {U : (DomainSep.KeyedInput → Digest) → β} {n : ℕ} {PU : Log ByteAns → β → Prop}
    (hU : FComp c U n PU) (g : β → α) :
    FComp (c.bind fun b => .pure (g b)) (fun G => g (U G)) n
      (fun l v => ∃ b, PU l b ∧ g b = v) :=
  (hU.bind (m := 0) (W := fun b _ => g b) (PW := fun b _ v => g b = v)
    fun b => FComp.pure (g b)).mono (Nat.add_zero n).le

private theorem FComp.iteTrueFalse {c : OracleComp ByteAns Bool}
    {V : (DomainSep.KeyedInput → Digest) → Bool} {n : ℕ} {P : Log ByteAns → Bool → Prop}
    {g : Bool} (ht : g = true → FComp c V n P)
    (hfV : g = false → ∀ G, V G = false) (hfP : g = false → ∀ l, P l false) :
    FComp (if g then c else .pure false) V n P := by
  cases hg : g with
  | true => simpa [hg] using ht hg
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun G => (hfV hg G).symm, trivial, fun l v h => by rw [h.1]; exact hfP hg l⟩

/-! ## 3. Concrete Sequential Transcript Operations -/

/-- Sequential `OracleComp` implementing `ChallengerState.sampleBytes`. -/
def sampleBytesM (sep : DomainSep) :
    ℕ → UInt64 → UInt64 → ChallengerState → OracleComp ByteAns (UInt64 × ChallengerState)
  | 0, _, acc, s => .pure (acc, s)
  | count + 1, shift, acc, s =>
    match s.output with
    | [] =>
      (OracleComp.query ((HashCall.transcript s.input).input sep)).bind fun d =>
        let ah := afterHash d.toBytes
        sampleBytesM sep count (shift + 8) (acc ||| (ah.1.toUInt64 <<< shift)) ah.2
    | b :: rest =>
      sampleBytesM sep count (shift + 8) (acc ||| (b.toUInt64 <<< shift))
        { s with output := rest }

/-- Sequential `OracleComp` implementing `ChallengerState.sampleWord`. -/
def sampleWordM (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (UInt64 × ChallengerState) :=
  sampleBytesM sep 8 0 0 s

/-- Sequential `OracleComp` implementing `ChallengerState.sampleBaseWith`. -/
def sampleBaseWithM (sep : DomainSep) :
    ℕ → ChallengerState → OracleComp ByteAns (Option (Goldilocks × ChallengerState))
  | 0, _ => .pure none
  | n + 1, s =>
    if s.exhausted then .pure none
    else
      (sampleWordM sep s).bind fun p =>
        match Goldilocks.ofCanonical? p.1 with
        | some a => .pure (some (a, p.2))
        | none => sampleBaseWithM sep n p.2

/-- Sequential `OracleComp` implementing `ChallengerState.sampleExt3?`. -/
def sampleExt3M (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (Option (GoldilocksExt3 × ChallengerState)) :=
  (sampleBaseWithM sep ChallengerState.rejectionFuel s).bind fun
    | none => .pure none
    | some p =>
      (sampleBaseWithM sep ChallengerState.rejectionFuel p.2).bind fun
        | none => .pure none
        | some q =>
          (sampleBaseWithM sep ChallengerState.rejectionFuel q.2).bind fun
            | none => .pure none
            | some r => .pure (some (⟨p.1, q.1, r.1⟩, r.2))

/-- Sequential `OracleComp` implementing `(challengerOf sep G).sampleExt`. -/
def sampleExtM (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × ChallengerState) :=
  (sampleExt3M sep s).bind fun o =>
    .pure (match o with
      | some res => res
      | none => (0, { s with output := [], exhausted := true }))

/-- Sequential `OracleComp` implementing `(challengerOf sep G).sampleBits`. -/
def sampleBitsM (sep : DomainSep) (s : ChallengerState) (bits : ℕ) :
    OracleComp ByteAns (ℕ × ChallengerState) :=
  (sampleWordM sep s).bind fun p => .pure (p.1.toNat % 2 ^ bits, p.2)

/-- Sequential `OracleComp` implementing `(challengerOf sep G).checkWitness`. -/
def checkWitnessM (sep : DomainSep) (s : ChallengerState) (bits : ℕ) (w : Goldilocks) :
    OracleComp ByteAns (Bool × ChallengerState) :=
  if s.exhausted then .pure (false, s)
  else if bits = 0 then .pure (true, s)
  else
    (sampleBitsM sep (s.observe3 (.base w)) bits).bind fun p =>
      .pure ((!p.2.exhausted) && (p.1 == 0), p.2)

/-- Sequential `OracleComp` implementing `(challengerOf sep G).sampleIndices`. -/
def sampleIndicesM (sep : DomainSep) (bits : ℕ) :
    ℕ → ChallengerState → OracleComp ByteAns (List ℕ)
  | 0, _ => .pure []
  | count + 1, s =>
    (sampleBitsM sep s bits).bind fun p =>
      (sampleIndicesM sep bits count p.2).bind fun rest => .pure (p.1 :: rest)

/-- Sequential `OracleComp` implementing `Fri.sampleExtMany`. -/
def sampleExtManyM (sep : DomainSep) :
    ℕ → ChallengerState → OracleComp ByteAns (List GoldilocksExt3 × ChallengerState)
  | 0, s => .pure ([], s)
  | k + 1, s =>
    (sampleExtM sep s).bind fun p =>
      (sampleExtManyM sep k p.2).bind fun q => .pure (p.1 :: q.1, q.2)

/-- Sequential `OracleComp` implementing `Fri.commitPhase`. -/
def commitPhaseM (sep : DomainSep) (bits : ℕ) (commits : Array Digest) (wits : Array Goldilocks) :
    ℕ → ChallengerState → OracleComp ByteAns (Array GoldilocksExt3 × Bool × ChallengerState)
  | 0, s => .pure (#[], true, s)
  | i + 1, s =>
    (commitPhaseM sep bits commits wits i s).bind fun prev =>
      (checkWitnessM sep (prev.2.2.observe3 (.digest (commits.getD i default))) bits
        (wits.getD i 0)).bind fun pow =>
        (sampleExtM sep pow.2).bind fun beta =>
          .pure (prev.1.push beta.1, prev.2.1 && pow.1, beta.2)

/-- Sequential `OracleComp` implementing `Fri.TensorSchedule.sample`. -/
def tensorScheduleSampleM (sep : DomainSep) (s : ChallengerState) (mw mo : ℕ) :
    OracleComp ByteAns (TensorSchedule GoldilocksExt3 × ChallengerState) :=
  (sampleExtManyM sep (tensorNumChallenges mw) s).bind fun p =>
    (sampleExtManyM sep (tensorNumChallenges mo) p.2).bind fun q =>
      .pure
        ({ colChallenges := p.1.toArray
           openChallenges := q.1.toArray
           colWeights := tensorWeights p.1.toArray mw
           openWeights := tensorWeights q.1.toArray mo },
         q.2)

/-- Sequential `OracleComp` implementing `ByteQueries.tailAfterSchedule`. -/
def tailAfterScheduleM {InputProof CommitProof : Type} (sep : DomainSep) (params : FriParams)
    (shape : ClaimShape) (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof)
    (rounds : ℕ) (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × ChallengerState) :
    OracleComp ByteAns (TensorChallenges GoldilocksExt3) :=
  (commitPhaseM sep params.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses rounds
    sched.2).bind fun commit =>
    (checkWitnessM sep (finalMsg.foldl ChallengerState.observe3 commit.2.2) params.queryPowBits
      proof.queryPowWitness).bind fun pow =>
      (sampleIndicesM sep (logMaxHeight params.logBlowup shape) params.numQueries pow.2).bind
        fun idx =>
          .pure
            { schedule := sched.1
              betas := commit.1
              powOk := commit.2.1 && pow.1
              indices := idx.toArray }

/-- Sequential `OracleComp` implementing `Fri.transcriptTailTensor`. -/
def transcriptTailTensorM {InputProof CommitProof : Type} (sep : DomainSep) (s : ChallengerState)
    (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    OracleComp ByteAns (TensorChallenges GoldilocksExt3) :=
  (tensorScheduleSampleM sep s (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape)).bind fun sched =>
    tailAfterScheduleM sep params shape proof (numRounds params shape)
      (finalMessage (numRounds params shape) proof.finalPoly) sched

/-- Sequential `OracleComp` implementing `Fri.transcriptTailTensorMulti`. -/
def transcriptTailTensorMultiM {InputProof CommitProof : Type} (sep : DomainSep)
    (s : ChallengerState) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    OracleComp ByteAns (TensorChallenges GoldilocksExt3) :=
  (tensorScheduleSampleM sep s (maxWidth shape)
    (maxOpeningsPerHeight params.logBlowup shape)).bind fun sched =>
    tailAfterScheduleM sep params shape proof arities.length
      (finalMessageMulti arities proof.finalPoly) sched

private theorem fcomp_sampleBytesM (sep : DomainSep) :
    ∀ (count : ℕ) (shift acc : UInt64) (s : ChallengerState), count ≤ 32 →
      FComp (sampleBytesM sep count shift acc s)
        (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count shift acc s)
        (if count ≤ s.output.length then 0 else 1)
        (fun l v => sampleBytesL sep l count shift acc s = some v)
  | 0, _, acc, s, _ =>
    ((FComp.pure (acc, s)).imp fun _ _ h => by rw [← h]; rfl).mono (Nat.zero_le _)
  | count + 1, shift, acc, s, hc => by
    unfold sampleBytesM
    rcases ho : s.output with _ | ⟨b, rest⟩
    · dsimp only
      have hW : ∀ d : Digest, FComp
          (sampleBytesM sep count (shift + 8)
            (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2)
          (fun G => ChallengerState.sampleBytes (transcriptOf sep G) count (shift + 8)
            (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2) 0
          (fun l v => sampleBytesL sep l count (shift + 8)
            (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2 =
              some v) := fun d => by
        have h := fcomp_sampleBytesM sep count (shift + 8)
          (acc ||| ((afterHash d.toBytes).1.toUInt64 <<< shift)) (afterHash d.toBytes).2 (by omega)
        rw [afterHash_output_length] at h
        simpa [show count ≤ 31 by omega] using h
      refine (((FComp.query ((HashCall.transcript s.input).input sep)).bind hW).congr
        fun G => ?_).imp (fun l v ⟨d, hd, h⟩ => ?_) |>.mono (by simp)
      · show _ = ChallengerState.sampleBytes _ (count + 1) shift acc s
        rw [ChallengerState.sampleBytes, sampleByte_of_output_nil sep G ho]
      · rw [sampleBytesL, sampleByteL_of_output_nil ho hd]
        exact h
    · dsimp only
      have h := fcomp_sampleBytesM sep count (shift + 8) (acc ||| (b.toUInt64 <<< shift))
        { s with output := rest } (by omega)
      refine ((h.congr fun G => ?_).imp fun l v hv => ?_).mono ?_
      · rw [ChallengerState.sampleBytes]
        unfold ChallengerState.sampleByte
        rw [ho]
      · rw [sampleBytesL, sampleByteL_of_output_cons ho]
        exact hv
      · simp only [List.length_cons]
        split_ifs <;> omega

private theorem fcomp_sampleWordM (sep : DomainSep) (s : ChallengerState) :
    FComp (sampleWordM sep s) (fun G => ChallengerState.sampleWord (transcriptOf sep G) s) 1
      (fun l v => sampleWordL sep l s = some v) :=
  (fcomp_sampleBytesM sep 8 0 0 s (by omega)).mono (by split_ifs <;> omega)

private theorem fcomp_sampleBaseWithM (sep : DomainSep) :
    ∀ (n : ℕ) (s : ChallengerState),
      FComp (sampleBaseWithM sep n s)
        (fun G => ChallengerState.sampleBaseWith (transcriptOf sep G) n s) n
        (fun l v => sampleBaseWithL sep l n s = v)
  | 0, s => (FComp.pure none).imp fun _ _ h => h
  | n + 1, s => by
    unfold sampleBaseWithM
    by_cases hs : s.exhausted = true
    · simp only [hs, ↓reduceIte]
      refine ((FComp.pure none).congr fun G => ?_).imp (fun l v h => ?_) |>.mono (Nat.zero_le _)
      · rw [ChallengerState.sampleBaseWith]; simp [hs]
      · rw [sampleBaseWithL]; simp [hs]; exact h
    · have hsf : s.exhausted = false := by simpa using hs
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      refine (((fcomp_sampleWordM sep s).bind (m := n)
        (W := fun p G => match Goldilocks.ofCanonical? p.1 with
          | some a => some (a, p.2)
          | none => ChallengerState.sampleBaseWith (transcriptOf sep G) n p.2)
        (PW := fun p l v => (match Goldilocks.ofCanonical? p.1 with
          | some a => some (a, p.2)
          | none => sampleBaseWithL sep l n p.2) = v)
        fun p => by
          rcases Goldilocks.ofCanonical? p.1 with _ | a
          · exact fcomp_sampleBaseWithM sep n p.2
          · exact (FComp.pure _).mono (Nat.zero_le _)).congr fun G => ?_).imp ?_ |>.mono (by omega)
      · rw [ChallengerState.sampleBaseWith]; simp only [hsf, Bool.false_eq_true, ↓reduceIte]; rfl
      · rintro l v ⟨p, hp, h⟩
        rw [sampleBaseWithL]; simp only [hsf, Bool.false_eq_true, ↓reduceIte, hp]; exact h

private theorem fcomp_sampleExt3M (sep : DomainSep) (s : ChallengerState) :
    FComp (sampleExt3M sep s)
      (fun G => ChallengerState.sampleExt3? (transcriptOf sep G) s) extSampleQueries
      (fun l v => sampleExt3L sep l s = v) := by
  have hb := fun st => fcomp_sampleBaseWithM sep ChallengerState.rejectionFuel st
  refine ⟨fun G => ?_, ?_, fun l v ho => ?_⟩
  · unfold sampleExt3M ChallengerState.sampleExt3? ChallengerState.sampleBase
    rw [run_bind, (hb s).run_eq]
    rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s with
      _ | ⟨c0, s1⟩
    · rfl
    · dsimp only
      rw [run_bind, (hb s1).run_eq]
      rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s1
        with _ | ⟨c1, s2⟩
      · rfl
      · dsimp only
        rw [run_bind, (hb s2).run_eq]
        rcases ChallengerState.sampleBaseWith (transcriptOf sep G) ChallengerState.rejectionFuel s2
          with _ | ⟨c2, s3⟩ <;> rfl
  · unfold sampleExt3M
    refine ((hb s).queryBound.bind
      (m := ChallengerState.rejectionFuel + ChallengerState.rejectionFuel) fun o1 => ?_).mono
      (by unfold extSampleQueries; omega)
    rcases o1 with _ | p
    · trivial
    · refine (hb p.2).queryBound.bind (m := ChallengerState.rejectionFuel) fun o2 => ?_
      rcases o2 with _ | q
      · trivial
      · refine ((hb q.2).queryBound.bind (m := 0) fun o3 => ?_).mono (by omega)
        rcases o3 with _ | r <;> trivial
  · unfold sampleExt3L
    obtain ⟨o1, h1, ho1⟩ := outcome_bind_self ho
    rw [(hb s).faithful l o1 h1]
    rcases o1 with _ | ⟨c0, s1⟩
    · exact ho1.1.symm
    · obtain ⟨o2, h2, ho2⟩ := outcome_bind_self ho1
      dsimp only; rw [(hb s1).faithful l o2 h2]
      rcases o2 with _ | ⟨c1, s2⟩
      · exact ho2.1.symm
      · obtain ⟨o3, h3, ho3⟩ := outcome_bind_self ho2
        dsimp only; rw [(hb s2).faithful l o3 h3]
        rcases o3 with _ | ⟨c2, s3⟩ <;> exact ho3.1.symm

private theorem fcomp_sampleExtM (sep : DomainSep) (s : ChallengerState) :
    FComp (sampleExtM sep s) (fun G => (challengerOf sep G).sampleExt s) extSampleQueries
      (fun l v => (strictLog sep l).sampleExt (toStrict s) = (v.1, toStrict v.2)) := by
  refine (((fcomp_sampleExt3M sep s).map fun o => match o with
    | some res => res
    | none => (0, { s with output := [], exhausted := true })).congr fun G => ?_).imp ?_
  · show _ = ChallengerState.sampleExt3 _ s
    unfold ChallengerState.sampleExt3
    rcases ChallengerState.sampleExt3? (transcriptOf sep G) s with _ | _ <;> rfl
  · rintro l v ⟨o, ho, hv⟩
    cases hs : s.exhausted
    · rw [toStrict_of_not_exhausted hs]
      rcases o with _ | ⟨e, s'⟩
      · rw [strictLog_sampleExt_of_none sep l ho]
        cases hv; simp [toStrict]
      · rw [strictLog_sampleExt_of_some sep l ho]
        cases hv; rw [toStrict_of_not_exhausted (sampleExt3L_exhausted ho)]
    · rw [sampleExt3L_of_exhausted hs] at ho
      cases ho
      cases hv
      rw [toStrict_of_exhausted hs]
      rfl

private theorem fcomp_sampleBitsM (sep : DomainSep) (s : ChallengerState) (bits : ℕ) :
    FComp (sampleBitsM sep s bits) (fun G => (challengerOf sep G).sampleBits s bits) 1
      (fun l v => s.exhausted = false → v.2.exhausted = false ∧
        (strictLog sep l).sampleBits (some s) bits = (v.1, some v.2)) := by
  unfold sampleBitsM
  refine (((fcomp_sampleWordM sep s).bind (m := 0) fun p =>
    FComp.pure (p.1.toNat % 2 ^ bits, p.2)).imp fun l v ⟨p, hp, hv⟩ hs => ?_).mono (by omega)
  cases hv
  exact ⟨sampleWordL_exhausted hp hs, strictLog_sampleBits_of_some sep l hp bits⟩

private theorem fcomp_checkWitnessM (sep : DomainSep) (s : ChallengerState) (bits : ℕ)
    (w : Goldilocks) :
    FComp (checkWitnessM sep s bits w) (fun G => (challengerOf sep G).checkWitness s bits w) 1
      (fun l v => (strictLog sep l).checkWitness (toStrict s) bits w = (v.1, toStrict v.2)) := by
  unfold checkWitnessM
  by_cases h₁ : s.exhausted = true
  · simp only [h₁, ↓reduceIte]
    refine ((FComp.pure (false, s)).congr fun G => ?_).imp (fun l v hv => ?_) |>.mono (Nat.zero_le _)
    · simp [Challenger.checkWitness, challengerOf, challenger3With, h₁]
    · cases hv; rw [toStrict_of_exhausted h₁]; rfl
  · have h₁' : s.exhausted = false := by simpa using h₁
    simp only [h₁', Bool.false_eq_true, ↓reduceIte]
    by_cases h₂ : bits = 0
    · simp only [h₂, ↓reduceIte]
      refine ((FComp.pure (true, s)).congr fun G => ?_).imp (fun l v hv => ?_) |>.mono (Nat.zero_le _)
      · simp [Challenger.checkWitness, challengerOf, challenger3With, h₁']
      · cases hv; rw [toStrict_of_not_exhausted h₁']; simp [Challenger.checkWitness, strictLog_ok]
    · simp only [h₂, ↓reduceIte]
      refine ((((fcomp_sampleBitsM sep (s.observe3 (.base w)) bits).bind (m := 0) fun p =>
        FComp.pure ((!p.2.exhausted) && (p.1 == 0), p.2)).congr fun G => ?_).imp ?_).mono (by omega)
      · simp only [Challenger.checkWitness, challengerOf, challenger3With, h₁', h₂,
          Bool.not_false, ↓reduceIte]
        rfl
      · rintro l v ⟨p, hp, hv⟩
        cases hv
        obtain ⟨hp₁, hp₂⟩ := hp ((observe3_exhausted s _).trans h₁')
        rw [toStrict_of_not_exhausted h₁']
        simp only [Challenger.checkWitness, strictLog_ok, Option.isSome_some, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, h₂, strictLog_observe_some, hp₂, hp₁,
          toStrict_of_not_exhausted hp₁, Bool.not_false, Bool.true_and]

private theorem fcomp_sampleIndicesM (sep : DomainSep) (bits : ℕ) :
    ∀ (count : ℕ) (s : ChallengerState),
      FComp (sampleIndicesM sep bits count s)
        (fun G => (challengerOf sep G).sampleIndices bits count s) count
        (fun l v => s.exhausted = false →
          (strictLog sep l).sampleIndices bits count (some s) = v)
  | 0, _ => (FComp.pure []).imp fun _ _ h _ => h
  | count + 1, s => by
    unfold sampleIndicesM
    refine (((fcomp_sampleBitsM sep s bits).bind fun p =>
      (fcomp_sampleIndicesM sep bits count p.2).bind (m := 0) fun rest =>
        FComp.pure (p.1 :: rest)).imp fun l v ⟨p, hp, rest, hrest, hv⟩ hs => ?_).mono (by omega)
    cases hv
    obtain ⟨hp₁, hp₂⟩ := hp hs
    rw [Challenger.sampleIndices, hp₂]
    exact congrArg (List.cons p.1) (hrest hp₁)

private theorem fcomp_sampleExtManyM (sep : DomainSep) :
    ∀ (k : ℕ) (s : ChallengerState),
      FComp (sampleExtManyM sep k s)
        (fun G => Fri.sampleExtMany (challengerOf sep G) k s) (k * extSampleQueries)
        (fun l v => Fri.sampleExtMany (strictLog sep l) k (toStrict s) = (v.1, toStrict v.2))
  | 0, _ => (FComp.pure ([], _)).imp fun _ _ h => by cases h; rfl
  | k + 1, s => by
    unfold sampleExtManyM
    refine (((fcomp_sampleExtM sep s).bind fun p =>
      (fcomp_sampleExtManyM sep k p.2).bind (m := 0) fun q =>
        FComp.pure (p.1 :: q.1, q.2)).imp fun l v ⟨p, hp, q, hq, hv⟩ => ?_).mono
      (by rw [Nat.succ_mul]; omega)
    cases hv
    simp only [FailClosed.sampleExtMany_succ, hp, hq]

private theorem fcomp_commitPhaseM (sep : DomainSep) (bits : ℕ) (commits : Array Digest)
    (wits : Array Goldilocks) :
    ∀ (rounds : ℕ) (s : ChallengerState),
      FComp (commitPhaseM sep bits commits wits rounds s)
        (fun G => Fri.commitPhase (challengerOf sep G) bits commits wits rounds s)
        (rounds * (1 + extSampleQueries))
        (fun l v => Fri.commitPhase (strictLog sep l) bits commits wits rounds (toStrict s) =
          (v.1, v.2.1, toStrict v.2.2))
  | 0, s => ((FComp.pure (#[], true, s)).imp fun _ _ h => by cases h; rfl).mono (by simp)
  | i + 1, s => by
    unfold commitPhaseM
    refine ((((fcomp_commitPhaseM sep bits commits wits i s).bind fun prev =>
      (fcomp_checkWitnessM sep (prev.2.2.observe3 (.digest (commits.getD i default))) bits
        (wits.getD i 0)).bind fun pow =>
        (fcomp_sampleExtM sep pow.2).bind (m := 0) fun beta =>
          FComp.pure (prev.1.push beta.1, prev.2.1 && pow.1, beta.2)).congr fun _ => rfl).imp
      fun l v ⟨prev, hprev, pow, hpow, beta, hbeta, hv⟩ => ?_).mono (by rw [Nat.succ_mul]; omega)
    cases hv
    rw [Fri.commitPhase]
    simp only [hprev, strictLog_observe_toStrict, hpow, hbeta]

private theorem fcomp_tensorScheduleSampleM (sep : DomainSep) (s : ChallengerState) (mw mo : ℕ) :
    FComp (tensorScheduleSampleM sep s mw mo)
      (fun G => TensorSchedule.sample (challengerOf sep G) s mw mo)
      ((tensorNumChallenges mw + tensorNumChallenges mo) * extSampleQueries)
      (fun l v => TensorSchedule.sample (strictLog sep l) (toStrict s) mw mo =
        (v.1, toStrict v.2)) := by
  unfold tensorScheduleSampleM
  refine ((((fcomp_sampleExtManyM sep (tensorNumChallenges mw) s).bind fun p =>
    (fcomp_sampleExtManyM sep (tensorNumChallenges mo) p.2).bind (m := 0) fun q =>
      FComp.pure (({ colChallenges := p.1.toArray
                     openChallenges := q.1.toArray
                     colWeights := tensorWeights p.1.toArray mw
                     openWeights := tensorWeights q.1.toArray mo } :
          TensorSchedule GoldilocksExt3), q.2)).congr fun _ => rfl).imp
    fun l v ⟨p, hp, q, hq, hv⟩ => ?_).mono (by rw [Nat.add_mul]; omega)
  cases hv
  simp only [FailClosed.tensorScheduleSample_eq, hp, hq]

private theorem fcomp_tailAfterScheduleM {InputProof CommitProof : Type} (sep : DomainSep)
    (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) (rounds : ℕ)
    (finalMsg : List (Observation Goldilocks GoldilocksExt3 Digest))
    (sched : TensorSchedule GoldilocksExt3 × ChallengerState) :
    FComp (tailAfterScheduleM sep params shape proof rounds finalMsg sched)
      (fun G => tailAfterSchedule (challengerOf sep G) params shape proof rounds finalMsg sched)
      (rounds * (1 + extSampleQueries) + 1 + params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (tailAfterSchedule (strictLog sep l) params shape proof rounds finalMsg
          (sched.1, toStrict sched.2))) := by
  unfold tailAfterScheduleM
  refine ((((fcomp_commitPhaseM sep params.commitPowBits proof.commitPhaseCommits
    proof.commitPowWitnesses rounds sched.2).bind fun commit =>
      (fcomp_checkWitnessM sep (finalMsg.foldl ChallengerState.observe3 commit.2.2)
        params.queryPowBits proof.queryPowWitness).bind fun pow =>
        (fcomp_sampleIndicesM sep (logMaxHeight params.logBlowup shape) params.numQueries
          pow.2).bind (m := 0) fun idx =>
            FComp.pure ({ schedule := sched.1
                          betas := commit.1
                          powOk := commit.2.1 && pow.1
                          indices := idx.toArray } : TensorChallenges GoldilocksExt3)).congr
    fun _ => rfl).imp fun l v ⟨commit, hc, pow, hp, idx, hidx, hv⟩ => ?_).mono (by omega)
  cases hv
  have ht : tailAfterSchedule (strictLog sep l) params shape proof rounds finalMsg
      (sched.1, toStrict sched.2) =
      { schedule := sched.1
        betas := commit.1
        powOk := commit.2.1 && pow.1
        indices := ((strictLog sep l).sampleIndices (logMaxHeight params.logBlowup shape)
          params.numQueries (toStrict pow.2)).toArray } := by
    simp only [tailAfterSchedule, hc, strictLog_observeAll_toStrict, hp]
  rw [ht]
  refine ⟨rfl, fun hok => ?_⟩
  have hpow : pow.1 = true := (Bool.and_eq_true_iff.mp hok).2
  have h₁ := strictLog_checkWitness_isSome sep l
    (s := toStrict (finalMsg.foldl ChallengerState.observe3 commit.2.2))
    (bits := params.queryPowBits) (w := proof.queryPowWitness) (by rw [hp]; exact hpow)
  rw [hp, isSome_toStrict] at h₁
  have hx : pow.2.exhausted = false := by simpa using h₁
  rw [toStrict_of_not_exhausted hx, hidx hx]

private theorem fcomp_transcriptTailTensorM {InputProof CommitProof : Type} (sep : DomainSep)
    (s : ChallengerState) (params : FriParams) (shape : ClaimShape)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    FComp (transcriptTailTensorM sep s params shape proof)
      (fun G => transcriptTailTensor (challengerOf sep G) s params shape proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        (numRounds params shape) params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (transcriptTailTensor (strictLog sep l) (toStrict s) params shape proof)) :=
  (((fcomp_tensorScheduleSampleM sep s _ _).bind fun sched =>
    fcomp_tailAfterScheduleM sep params shape proof _ _ sched).congr fun _ => rfl).imp
      fun _ _ ⟨_, hs, hv⟩ => by rw [transcriptTailTensor_eq, hs]; exact hv

private theorem fcomp_transcriptTailTensorMultiM {InputProof CommitProof : Type} (sep : DomainSep)
    (s : ChallengerState) (params : FriParams) (shape : ClaimShape) (arities : List ℕ)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest InputProof CommitProof) :
    FComp (transcriptTailTensorMultiM sep s params shape arities proof)
      (fun G => transcriptTailTensorMulti (challengerOf sep G) s params shape arities proof)
      (tailQueries (tensorNumChallenges (maxWidth shape) +
          tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape))
        arities.length params.numQueries)
      (fun l v => FailClosed.ChalAgree v
        (transcriptTailTensorMulti (strictLog sep l) (toStrict s) params shape arities proof)) :=
  (((fcomp_tensorScheduleSampleM sep s _ _).bind fun sched =>
    fcomp_tailAfterScheduleM sep params shape proof _ _ sched).congr fun _ => rfl).imp
      fun _ _ ⟨_, hs, hv⟩ => by rw [transcriptTailTensorMulti_eq, hs]; exact hv

/-! ## 4. Concrete Sequential Merkle and Pinned Batch Verifier -/

/-- Sequential `OracleComp` implementing `(prunedMmcs (hasherFrom sep enc G)).verifyMultiBatch`,
reusing `Cryptix.CertiFRI.Exec.Stark.restorePathsM` and `Cryptix.CertiFRI.Oracle.verifyOpeningsM`. -/
def prunedVerifyM (sep : DomainSep) {T : Type} (enc : Array T → Array Goldilocks)
    (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) : OracleComp ByteAns Bool :=
  (mapQueries (merkleQuery sep enc) (merkleAnswer sep enc)
    (restorePathsM (Msg := PUnit) (Chal := fun _ => PUnit) dims indices rows proof)).bind fun
      | some paths =>
        mapQueries (merkleQuery sep enc) (merkleAnswer sep enc)
          (verifyOpeningsM (Msg := PUnit) (Chal := fun _ => PUnit) root dims indices rows paths)
      | none => .pure false

/-- Sequential `OracleComp` implementing `Fri.inputChecks` over `prunedMmcs (baseHasherOf sep G)`. -/
def inputChecksM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest)))
    (indices : Array ℕ) : OracleComp ByteAns Bool :=
  MerkleRO.allM ((List.range shape.length).map fun b =>
    match commitments[b]?, inputOpenings[b]? with
    | some root, some opening =>
      prunedVerifyM sep id root (batchDims params.logBlowup (shape.getD b []))
        (Array.ofFn (n := params.numQueries) fun t =>
          indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
            Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList))
        opening.openedValues opening.openingProof
    | _, _ => .pure false)

/-- Sequential `OracleComp` implementing `Fri.commitChecks` over
`prunedMmcs (ext3HasherOf sep G)`. -/
def commitChecksM (sep : DomainSep) (numQueries n rounds : ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) : OracleComp ByteAns Bool :=
  MerkleRO.allM ((List.range rounds).map fun i =>
    match commits[i]?, openings[i]? with
    | some root, some opening =>
      prunedVerifyM sep flatten3 root #[⟨2, n - i - 1⟩]
        (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> (i + 1))
        (Array.ofFn (n := numQueries) fun t =>
          #[#[((rows.getD t.val []).getD i (0, 0)).1, ((rows.getD t.val []).getD i (0, 0)).2]])
        opening.openingProof
    | _, _ => .pure false)

/-- Sequential `OracleComp` implementing `Fri.commitChecksMulti` over
`prunedMmcs (ext3HasherOf sep G)`. -/
def commitChecksMultiM (sep : DomainSep) (numQueries n : ℕ) (arities : List ℕ)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) : OracleComp ByteAns Bool :=
  MerkleRO.allM ((List.range arities.length).map fun i =>
    match commits[i]?, openings[i]? with
    | some root, some opening =>
      prunedVerifyM sep flatten3 root
        #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
        (Array.ofFn (n := numQueries) fun t =>
          indices.getD t.val 0 >>> cumLogArity arities (i + 1))
        (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
        opening.openingProof
    | _, _ => .pure false)

/-- Sequential `OracleComp` implementing `Fri.verifyWithTensor`, short-circuiting pure checks. -/
def verifyWithTensorM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) : OracleComp ByteAns Bool :=
  let n := logMaxHeight params.logBlowup shape
  let rounds := numRounds params shape
  let levelArr := Array.ofFn (n := rounds + 1) fun j => levelOpenings params.logBlowup shape n j.val
  let results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensor (F := Goldilocks) params shape (fun j => levelArr.getD j []) points values
      proof ch t.val (ch.indices.getD t.val 0)
  if ch.powOk && ch.indices.size == params.numQueries &&
      (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ n)) &&
      results.all (·.ok) then
    (inputChecksM sep params shape commitments proof.inputOpenings ch.indices).bind fun b1 =>
      if b1 then
        commitChecksM sep params.numQueries n rounds proof.commitPhaseCommits
          proof.commitPhaseOpenings ch.indices (results.map (·.rows))
      else .pure false
  else .pure false

/-- Sequential `OracleComp` implementing `Fri.verifyWithTensorMulti`, short-circuiting pure
checks. -/
def verifyWithTensorMultiM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (arities : List ℕ) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) : OracleComp ByteAns Bool :=
  let n := logMaxHeight params.logBlowup shape
  let rounds := arities.length
  let levelArr := Array.ofFn (n := rounds + 1) fun r =>
    levelOpenings params.logBlowup shape n (cumLogArity arities r.val)
  let results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params shape arities (fun r => levelArr.getD r [])
      points values proof ch t.val (ch.indices.getD t.val 0)
  if ch.powOk && ch.indices.size == params.numQueries &&
      (List.range params.numQueries).all (fun t => decide (ch.indices.getD t 0 < 2 ^ n)) &&
      results.all (·.ok) then
    (inputChecksM sep params shape commitments proof.inputOpenings ch.indices).bind fun b1 =>
      if b1 then
        commitChecksMultiM sep params.numQueries n arities proof.commitPhaseCommits
          proof.commitPhaseOpenings ch.indices (results.map (·.rows))
      else .pure false
  else .pure false

/-- Sequential `OracleComp` implementing `Fri.verifyFromTensor`. -/
def verifyFromTensorM (sep : DomainSep) (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    OracleComp ByteAns Bool :=
  if shapeOk (F := Goldilocks) params shape commitments points values proof then
    (transcriptTailTensorM sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape
      proof).bind fun ch =>
      verifyWithTensorM sep params shape commitments points values proof ch
  else .pure false

/-- Sequential `OracleComp` implementing `Fri.verifyFromTensorMultiArity`. -/
def verifyFromTensorMultiArityM (sep : DomainSep) (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)) :
    OracleComp ByteAns Bool :=
  let arities := scheduleOfShape params shape
  if shapeOkMultiArity (F := Goldilocks) arities params shape commitments points values proof then
    (transcriptTailTensorMultiM sep
      ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape arities
      proof).bind fun ch =>
      verifyWithTensorMultiM sep params shape arities commitments points values proof ch
  else .pure false

/-- Sequential `OracleComp` implementing `Stark.mainChallenges`. -/
def mainChallengesM (sep : DomainSep) (s : ChallengerState) (proof : PProof) :
    OracleComp ByteAns (Challenges ChallengerState GoldilocksExt3) :=
  (sampleExtM sep ((secondMessage (F := Goldilocks) proof).foldl ChallengerState.observe3 s)).bind
    fun alpha =>
      (sampleExtM sep (alpha.2.observe3 (.digest proof.quotientCommit))).bind fun zeta =>
        .pure { alpha := alpha.1, zeta := zeta.1, state := zeta.2 }

/-- Sequential `OracleComp` implementing `Stark.lookupChallenges`. -/
def lookupChallengesM (sep : DomainSep) (s : ChallengerState) :
    OracleComp ByteAns (GoldilocksExt3 × GoldilocksExt3 × ChallengerState) :=
  (sampleExtM sep s).bind fun beta =>
    (sampleExtM sep (beta.2.observe3 (.ext beta.1))).bind fun gamma =>
      .pure (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1))

/-- Sequential `OracleComp` implementing `Stark.checkAfterChallengesPinned`. -/
def checkAfterChallengesPinnedM (sep : DomainSep) (multiArity : Bool)
    (sys : System Goldilocks Digest) (proof : PProof) (s : ChallengerState)
    (beta gamma acc z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    OracleComp ByteAns Bool :=
  (mainChallengesM sep s proof).bind fun ch =>
    let claims := openingClaimsPinned sys proof ch.zeta z0 pins
    if zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0 &&
        tensorCapOk sys.fri (claimShape claims) && widthsUniform claims &&
        constraintsOk sys proof beta gamma acc ch.alpha ch.zeta then
      if multiArity then
        verifyFromTensorMultiArityM sep ch.state sys.fri (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof.openingProof
      else
        verifyFromTensorM sep ch.state sys.fri (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof.openingProof
    else .pure false

/-- Sequential `OracleComp` implementing `Stark.shardOkPinnedWith`. -/
def shardOkPinnedWithM (qlog : Circuit Goldilocks → ℕ) (sep : DomainSep) (multiArity : Bool)
    (sys : System Goldilocks Digest) (s : ChallengerState) (beta gamma z0 : GoldilocksExt3)
    (shard : ℕ) (header : ShardHeader Goldilocks Digest) (pins : Array (Array GoldilocksExt3))
    (proof : PProof) : OracleComp ByteAns Bool :=
  let acc := claimsAccumulator beta gamma header.claims
  if shapeOkWith qlog sys proof && header.active == proof.active &&
      header.stage1Commit == proof.stage1Commit && header.logDegrees == proof.logDegrees &&
      acc.1 then
    checkAfterChallengesPinnedM sep multiArity sys proof (s.observe3 (observeNat shard))
      beta gamma acc.2 z0 pins
  else .pure false

/-- Sequential `OracleComp` implementing `Stark.verifyBatchPinnedWith`. -/
def verifyBatchPinnedWithM (qlog : Circuit Goldilocks → ℕ) (sep : DomainSep) (multiArity : Bool)
    (init : ChallengerState) (sys : System Goldilocks Digest) (pb : PinnedBatch) :
    OracleComp ByteAns Bool :=
  let batch := pb.batch
  let headers := batch.preamble.headers
  if headers.size != 0 && headers.size == batch.proofs.size &&
      pinsOk sys batch.preamble pb.pinned then
    (sampleExtM sep
      ((batchFirstMessage sys batch.preamble).foldl ChallengerState.observe3 init)).bind fun z0 =>
      (lookupChallengesM sep
        ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).bind fun lc =>
        let messages := messagesAccumulator lc.1 lc.2.1
          (batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
        if messages.1 &&
            batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0 then
          MerkleRO.allM (((headers.toList.zip batch.proofs.toList).zipIdx).map fun (hp, shard) =>
            shardOkPinnedWithM qlog sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 shard hp.1
              (pb.pinned.getD shard #[]) hp.2)
        else .pure false
  else .pure false

/-- **Concrete sequential `OracleComp` implementing `Profile.pinnedBatchCheckOfWith qlog`.** -/
def pinnedBatchCheckWithM (qlog : Circuit Goldilocks → ℕ) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) (pb : PinnedBatch) : OracleComp ByteAns Bool :=
  if P.pinnedPreambleChecks sys pb.batch then
    verifyBatchPinnedWithM qlog .v6Batch P.multiArity (v6BatchInit key) sys pb
  else .pure false

/-- **Concrete sequential `OracleComp` implementing `Profile.pinnedBatchCheckOf`.** -/
abbrev pinnedBatchCheckM (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (pb : PinnedBatch) : OracleComp ByteAns Bool :=
  pinnedBatchCheckWithM Stark.quotientLog P key sys pb

/-- **Concrete sequential `OracleComp` implementing `Profile.pinnedBatchCheckWeakOf`.** -/
abbrev pinnedBatchCheckWeakM (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (pb : PinnedBatch) : OracleComp ByteAns Bool :=
  pinnedBatchCheckWithM (fun _ => 0) P key sys pb

/-- **Concrete sequential `OracleComp` implementing `fixedCheckOfWith qlog P k₀ sys T`**: computes
`merkleRootComp` on `fixedMatsF starkModel sys T`, compares the root with `a.1`, and runs
`pinnedBatchCheckWithM` on `a.2`. -/
noncomputable def fixedCheckWithM (qlog : Circuit Goldilocks → ℕ) (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (a : Digest × PinnedBatch) : OracleComp ByteAns Bool :=
  (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)).bind fun r =>
    if r = a.1 then
      pinnedBatchCheckWithM qlog P (keyWith k₀ a.1) (sys.withFixedCommit a.1) a.2
    else .pure false

/-- **Concrete sequential `OracleComp` implementing `fixedCheckOf P k₀ sys T`.** -/
noncomputable abbrev fixedCheckM (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (a : Digest × PinnedBatch) : OracleComp ByteAns Bool :=
  fixedCheckWithM Stark.quotientLog P k₀ sys T a

/-- **Concrete sequential `OracleComp` implementing `fixedCheckWeakOf P k₀ sys T`.** -/
noncomputable abbrev fixedCheckWeakM (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (a : Digest × PinnedBatch) : OracleComp ByteAns Bool :=
  fixedCheckWithM (fun _ => 0) P k₀ sys T a

/-! ## 5. Correctness, Query Bounds, and Faithfulness -/

private theorem fcomp_prunedVerifyM (sep : DomainSep) {T : Type} (enc : Array T → Array Goldilocks)
    (root : Digest) (dims : Array Dimensions) (indices : Array ℕ)
    (rows : Array (Array (Array T))) (proof : PrunedPaths Digest) :
    FComp (prunedVerifyM sep enc root dims indices rows proof)
      (fun G => (prunedMmcs (hasherFrom sep enc G)).verifyMultiBatch root dims indices rows proof)
      (2 * (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)))
      (fun _ _ => True) := by
  refine ⟨fun G => ?_, ?_, fun _ _ _ => trivial⟩
  · unfold prunedVerifyM
    dsimp only [prunedMmcs]
    rw [run_bind, run_mapQueries, run_restorePathsM, hasherOf_merkleAnswer]
    rcases restorePaths (hasherFrom sep enc G) dims indices rows proof with _ | paths
    · rfl
    · dsimp only
      rw [run_mapQueries, run_verifyOpeningsM, hasherOf_merkleAnswer]
  · unfold prunedVerifyM
    have h₁ : (mapQueries (merkleQuery sep enc) (merkleAnswer sep enc)
        (restorePathsM (Msg := PUnit) (Chal := fun _ => PUnit) dims indices rows proof)).QueryBound
        (indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) :=
      queryBound_mapQueries _ _ _ _ (queryBound_restorePathsM dims indices rows proof)
    refine (h₁.bind (m := indices.size * (3 * Merkle.maxLogHeight dims.toList + 1)) fun o => ?_).mono
      (by omega)
    rcases o with _ | paths
    · trivial
    · exact queryBound_mapQueries _ _ _ _ (queryBound_verifyOpeningsM root dims indices rows paths)

private theorem run_inputChecksM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest)))
    (indices : Array ℕ) (G : DomainSep.KeyedInput → Digest) :
    (inputChecksM sep params shape commitments inputOpenings indices).run G =
      inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments inputOpenings
        indices := by
  rw [inputChecks_eq, baseHasherOf_eq]
  unfold inputChecksWith inputChecksM
  rw [run_allM, List.all_map]
  congr 1
  funext b
  dsimp only [Function.comp_apply]
  rcases commitments[b]? with _ | root
  · rfl
  rcases inputOpenings[b]? with _ | opening
  · rfl
  exact (fcomp_prunedVerifyM sep id root _ _ opening.openedValues opening.openingProof).run_eq G

private theorem queryBound_inputChecksM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest)
    (inputOpenings : Array (BatchOpening Goldilocks (PrunedPaths Digest)))
    (indices : Array ℕ) :
    (inputChecksM sep params shape commitments inputOpenings indices).QueryBound
      (shape.length * (2 * (params.numQueries * (3 * logMaxHeight params.logBlowup shape + 1)))) := by
  unfold inputChecksM
  have h := queryBound_allM
    (n := 2 * (params.numQueries * (3 * logMaxHeight params.logBlowup shape + 1)))
    ((List.range shape.length).map fun b =>
      match commitments[b]?, inputOpenings[b]? with
      | some root, some opening =>
        prunedVerifyM sep id root (batchDims params.logBlowup (shape.getD b []))
          (Array.ofFn (n := params.numQueries) fun t =>
            indices.getD t.val 0 >>> (logMaxHeight params.logBlowup shape -
              Merkle.maxLogHeight (batchDims params.logBlowup (shape.getD b [])).toList))
          opening.openedValues opening.openingProof
      | _, _ => .pure false)
    fun c hc => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
      rcases commitments[b]? with _ | root
      · trivial
      rcases inputOpenings[b]? with _ | opening
      · trivial
      refine (fcomp_prunedVerifyM sep id root _ _ opening.openedValues
        opening.openingProof).queryBound.mono ?_
      rw [Array.size_ofFn]
      have := Exec.maxLogHeight_batchDims_le (lb := params.logBlowup) (shape := shape) b
      gcongr
  rwa [List.length_map, List.length_range] at h

private theorem run_commitChecksM (sep : DomainSep) (numQueries n rounds : ℕ)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) (G : DomainSep.KeyedInput → Digest) :
    (commitChecksM sep numQueries n rounds commits openings indices rows).run G =
      commitChecks (prunedMmcs (ext3HasherOf sep G)) numQueries n rounds commits openings indices
        rows := by
  rw [commitChecks_eq, ext3HasherOf_eq]
  unfold commitChecksWith commitChecksM
  rw [run_allM, List.all_map]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  rcases commits[i]? with _ | root
  · rfl
  rcases openings[i]? with _ | opening
  · rfl
  exact (fcomp_prunedVerifyM sep flatten3 root _ _ _ opening.openingProof).run_eq G

private theorem queryBound_commitChecksM (sep : DomainSep) (numQueries n rounds : ℕ)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (GoldilocksExt3 × GoldilocksExt3))) :
    (commitChecksM sep numQueries n rounds commits openings indices rows).QueryBound
      (rounds * (2 * (numQueries * (3 * n + 1)))) := by
  unfold commitChecksM
  have h := queryBound_allM (n := 2 * (numQueries * (3 * n + 1)))
    ((List.range rounds).map fun i =>
      match commits[i]?, openings[i]? with
      | some root, some opening =>
        prunedVerifyM sep flatten3 root #[⟨2, n - i - 1⟩]
          (Array.ofFn (n := numQueries) fun t => indices.getD t.val 0 >>> (i + 1))
          (Array.ofFn (n := numQueries) fun t =>
            #[#[((rows.getD t.val []).getD i (0, 0)).1, ((rows.getD t.val []).getD i (0, 0)).2]])
          opening.openingProof
      | _, _ => .pure false)
    fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rcases commits[i]? with _ | root
      · trivial
      rcases openings[i]? with _ | opening
      · trivial
      refine (fcomp_prunedVerifyM sep flatten3 root _ _ _ opening.openingProof).queryBound.mono ?_
      rw [Array.size_ofFn, maxLogHeight_toList_singleton]
      gcongr
      dsimp only
      omega
  rwa [List.length_map, List.length_range] at h

private theorem run_commitChecksMultiM (sep : DomainSep) (numQueries n : ℕ) (arities : List ℕ)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) (G : DomainSep.KeyedInput → Digest) :
    (commitChecksMultiM sep numQueries n arities commits openings indices rows).run G =
      commitChecksMulti (prunedMmcs (ext3HasherOf sep G)) numQueries n arities commits openings
        indices rows := by
  rw [commitChecksMulti_eq, ext3HasherOf_eq]
  unfold commitChecksMultiWith commitChecksMultiM
  rw [run_allM, List.all_map]
  congr 1
  funext i
  dsimp only [Function.comp_apply]
  rcases commits[i]? with _ | root
  · rfl
  rcases openings[i]? with _ | opening
  · rfl
  exact (fcomp_prunedVerifyM sep flatten3 root _ _ _ opening.openingProof).run_eq G

private theorem queryBound_commitChecksMultiM (sep : DomainSep) (numQueries n : ℕ)
    (arities : List ℕ) (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))) (indices : Array ℕ)
    (rows : Array (List (Array GoldilocksExt3))) :
    (commitChecksMultiM sep numQueries n arities commits openings indices rows).QueryBound
      (arities.length * (2 * (numQueries * (3 * n + 1)))) := by
  unfold commitChecksMultiM
  have h := queryBound_allM (n := 2 * (numQueries * (3 * n + 1)))
    ((List.range arities.length).map fun i =>
      match commits[i]?, openings[i]? with
      | some root, some opening =>
        prunedVerifyM sep flatten3 root
          #[⟨2 ^ arities.getD i 1, n - cumLogArity arities (i + 1)⟩]
          (Array.ofFn (n := numQueries) fun t =>
            indices.getD t.val 0 >>> cumLogArity arities (i + 1))
          (Array.ofFn (n := numQueries) fun t => #[(rows.getD t.val []).getD i #[]])
          opening.openingProof
      | _, _ => .pure false)
    fun c hc => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
      rcases commits[i]? with _ | root
      · trivial
      rcases openings[i]? with _ | opening
      · trivial
      refine (fcomp_prunedVerifyM sep flatten3 root _ _ _ opening.openingProof).queryBound.mono ?_
      rw [Array.size_ofFn, maxLogHeight_toList_singleton]
      gcongr
      dsimp only
      omega
  rwa [List.length_map, List.length_range] at h

private theorem fcomp_verifyWithTensorM (sep : DomainSep) (params : FriParams) (shape : ClaimShape)
    (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) :
    FComp (verifyWithTensorM sep params shape commitments points values proof ch)
      (fun G => verifyWithTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape commitments points values proof ch)
      (merkleQueries shape.length (numRounds params shape) params.numQueries
        (logMaxHeight params.logBlowup shape))
      (fun l v => ∀ G, Agrees l G → verifyWithTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape commitments points values proof ch = v) := by
  refine FComp.ofRun (fun G => ?_) ?_
  · unfold verifyWithTensorM verifyWithTensor
    dsimp only
    have hbool : ∀ (a b c d : Bool),
        (if a && c then (if b then d else false) else false) = (a && b && c && d) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hr := hbool
      (ch.powOk && ch.indices.size == params.numQueries &&
        (List.range params.numQueries).all
          (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)))
      (inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments proof.inputOpenings
        ch.indices)
      ((Array.ofFn (n := params.numQueries) fun t =>
        checkQueryTensor (F := Goldilocks) params shape
          (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
            levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j.val).getD
              j []) points values proof ch t.val (ch.indices.getD t.val 0)).all (·.ok))
      (commitChecks (prunedMmcs (ext3HasherOf sep G)) params.numQueries
        (logMaxHeight params.logBlowup shape) (numRounds params shape) proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices
        ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensor (F := Goldilocks) params shape
            (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
              levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape) j.val).getD
                j []) points values proof ch t.val (ch.indices.getD t.val 0)).map (·.rows)))
    refine Eq.trans ?_ hr
    have hinner :
        ((inputChecksM sep params shape commitments proof.inputOpenings ch.indices).bind fun b1 =>
          if b1 then
            commitChecksM sep params.numQueries (logMaxHeight params.logBlowup shape)
              (numRounds params shape) proof.commitPhaseCommits proof.commitPhaseOpenings
              ch.indices
              ((Array.ofFn (n := params.numQueries) fun t =>
                checkQueryTensor (F := Goldilocks) params shape
                  (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
                    levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
                      j.val).getD j []) points values proof ch t.val
                  (ch.indices.getD t.val 0)).map (·.rows))
          else .pure false).run G =
        if inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments
            proof.inputOpenings ch.indices = true then
          commitChecks (prunedMmcs (ext3HasherOf sep G)) params.numQueries
            (logMaxHeight params.logBlowup shape) (numRounds params shape) proof.commitPhaseCommits
            proof.commitPhaseOpenings ch.indices
            ((Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensor (F := Goldilocks) params shape
                (fun j => (Array.ofFn (n := numRounds params shape + 1) fun j =>
                  levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
                    j.val).getD j []) points values proof ch t.val
                (ch.indices.getD t.val 0)).map (·.rows))
        else false := by
      rw [run_bind, run_inputChecksM]
      cases inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments
        proof.inputOpenings ch.indices
      · rfl
      · exact run_commitChecksM sep params.numQueries _ _ _ _ _ _ G
    split
    · exact hinner
    · rfl
  · unfold verifyWithTensorM
    dsimp only
    split
    · refine ((queryBound_inputChecksM sep params shape commitments proof.inputOpenings
        ch.indices).bind fun b => ?_).mono (by unfold merkleQueries; rw [Nat.add_mul])
      cases b
      · exact queryBound_pure false _
      · exact queryBound_commitChecksM sep params.numQueries _ _ _ _ _ _
    · trivial

private theorem fcomp_verifyWithTensorMultiM (sep : DomainSep) (params : FriParams)
    (shape : ClaimShape) (arities : List ℕ) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (ch : TensorChallenges GoldilocksExt3) :
    FComp (verifyWithTensorMultiM sep params shape arities commitments points values proof ch)
      (fun G => verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape arities commitments points values proof ch)
      (merkleQueries shape.length arities.length params.numQueries
        (logMaxHeight params.logBlowup shape))
      (fun l v => ∀ G, Agrees l G → verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) params shape arities commitments points values proof ch =
          v) := by
  refine FComp.ofRun (fun G => ?_) ?_
  · unfold verifyWithTensorMultiM verifyWithTensorMulti
    dsimp only
    have hbool : ∀ (a b c d : Bool),
        (if a && c then (if b then d else false) else false) = (a && b && c && d) := by
      intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> rfl
    have hr := hbool
      (ch.powOk && ch.indices.size == params.numQueries &&
        (List.range params.numQueries).all
          (fun t => decide (ch.indices.getD t 0 < 2 ^ logMaxHeight params.logBlowup shape)))
      (inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments proof.inputOpenings
        ch.indices)
      ((Array.ofFn (n := params.numQueries) fun t =>
        checkQueryTensorMulti (F := Goldilocks) params shape arities
          (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
            levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
              (cumLogArity arities r.val)).getD r [])
          points values proof ch t.val (ch.indices.getD t.val 0)).all (·.ok))
      (commitChecksMulti (prunedMmcs (ext3HasherOf sep G)) params.numQueries
        (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
        proof.commitPhaseOpenings ch.indices
        ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensorMulti (F := Goldilocks) params shape arities
            (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
              levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
                (cumLogArity arities r.val)).getD r [])
            points values proof ch t.val (ch.indices.getD t.val 0)).map (·.rows)))
    refine Eq.trans ?_ hr
    have hinner :
        ((inputChecksM sep params shape commitments proof.inputOpenings ch.indices).bind fun b1 =>
          if b1 then
            commitChecksMultiM sep params.numQueries (logMaxHeight params.logBlowup shape) arities
              proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
              ((Array.ofFn (n := params.numQueries) fun t =>
                checkQueryTensorMulti (F := Goldilocks) params shape arities
                  (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
                    levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
                      (cumLogArity arities r.val)).getD r [])
                  points values proof ch t.val (ch.indices.getD t.val 0)).map (·.rows))
          else .pure false).run G =
        if inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments
            proof.inputOpenings ch.indices = true then
          commitChecksMulti (prunedMmcs (ext3HasherOf sep G)) params.numQueries
            (logMaxHeight params.logBlowup shape) arities proof.commitPhaseCommits
            proof.commitPhaseOpenings ch.indices
            ((Array.ofFn (n := params.numQueries) fun t =>
              checkQueryTensorMulti (F := Goldilocks) params shape arities
                (fun r => (Array.ofFn (n := arities.length + 1) fun r =>
                  levelOpenings params.logBlowup shape (logMaxHeight params.logBlowup shape)
                    (cumLogArity arities r.val)).getD r [])
                points values proof ch t.val (ch.indices.getD t.val 0)).map (·.rows))
        else false := by
      rw [run_bind, run_inputChecksM]
      cases inputChecks (prunedMmcs (baseHasherOf sep G)) params shape commitments
        proof.inputOpenings ch.indices
      · rfl
      · exact run_commitChecksMultiM sep params.numQueries _ _ _ _ _ _ G
    split
    · exact hinner
    · rfl
  · unfold verifyWithTensorMultiM
    dsimp only
    split
    · refine ((queryBound_inputChecksM sep params shape commitments proof.inputOpenings
        ch.indices).bind fun b => ?_).mono (by unfold merkleQueries; rw [Nat.add_mul])
      cases b
      · exact queryBound_pure false _
      · exact queryBound_commitChecksMultiM sep params.numQueries _ _ _ _ _ _
    · trivial

private theorem fcomp_verifyFromTensorM (sep : DomainSep) (s : ChallengerState) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    FComp (verifyFromTensorM sep s params shape commitments points values proof)
      (fun G => verifyFromTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyFromTensor (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict s) params shape commitments
        points values proof = v) := by
  unfold verifyFromTensorM
  refine FComp.iteTrueFalse (fun hs => ?_)
    (fun hs _ => (congrArg (· && _) hs).trans (Bool.false_and _))
    (fun hs _ _ _ => (congrArg (· && _) hs).trans (Bool.false_and _))
  have hn := logMaxHeight_le_of_shapeOk hs
  refine ((((fcomp_transcriptTailTensorM sep
    ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape proof).bind
      fun ch => fcomp_verifyWithTensorM sep params shape commitments points values proof ch).congr
    fun _ => ((congrArg (· && _) hs).trans (Bool.true_and _)).symm).imp
      fun l v ⟨ch, hch, hv⟩ G hG => ?_).mono
    (bound_le_friByteQueries hk ((Nat.sub_le _ _).trans hn) hlen hn)
  have e := FailClosed.ChalAgree.verifyWithTensor (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) hch params shape commitments points values proof
  refine ((congrArg (· && _) hs).trans (Bool.true_and _)).trans ?_
  change verifyWithTensor _ _ _ _ _ _ _ _ (transcriptTailTensor (strictLog sep l)
    ((strictLog sep l).observeAll (toStrict s) _) _ _ _) = v
  rw [strictLog_observeAll_toStrict]
  exact e.symm.trans (hv G hG)

private theorem fcomp_verifyFromTensorMultiArityM (sep : DomainSep) (s : ChallengerState)
    (params : FriParams) (shape : ClaimShape) (commitments : Array Digest)
    (points values : Array GoldilocksExt3)
    (proof : FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest))
    (hk : tensorNumChallenges (maxWidth shape) +
      tensorNumChallenges (maxOpeningsPerHeight params.logBlowup shape) ≤ 32)
    (hlen : shape.length ≤ 4) :
    FComp (verifyFromTensorMultiArityM sep s params shape commitments points values proof)
      (fun G => verifyFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) s params shape commitments points
        values proof)
      (friByteQueries params.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) (toStrict s) params shape commitments
        points values proof = v) := by
  unfold verifyFromTensorMultiArityM
  dsimp only
  refine FComp.iteTrueFalse (fun hs => ?_)
    (fun hs _ => (congrArg (· && _) hs).trans (Bool.false_and _))
    (fun hs _ _ _ => (congrArg (· && _) hs).trans (Bool.false_and _))
  obtain ⟨hn, hr⟩ := logMaxHeight_le_of_shapeOkMultiArity hs
  refine ((((fcomp_transcriptTailTensorMultiM sep
    ((values.toList.map Observation.ext).foldl ChallengerState.observe3 s) params shape
    (scheduleOfShape params shape) proof).bind fun ch =>
      fcomp_verifyWithTensorMultiM sep params shape (scheduleOfShape params shape) commitments
        points values proof ch).congr
    fun _ => ((congrArg (· && _) hs).trans (Bool.true_and _)).symm).imp
      fun l v ⟨ch, hch, hv⟩ G hG => ?_).mono
    (bound_le_friByteQueries hk (hr.trans hn) hlen hn)
  have e := FailClosed.ChalAgree.verifyWithTensorMulti (prunedMmcs (baseHasherOf sep G))
    (prunedMmcs (ext3HasherOf sep G)) hch params shape (scheduleOfShape params shape)
    commitments points values proof
  refine ((congrArg (· && _) hs).trans (Bool.true_and _)).trans ?_
  change verifyWithTensorMulti _ _ _ _ _ _ _ _ _ (transcriptTailTensorMulti (strictLog sep l)
    ((strictLog sep l).observeAll (toStrict s) _) _ _ _ _) = v
  rw [strictLog_observeAll_toStrict]
  exact e.symm.trans (hv G hG)

private theorem fcomp_mainChallengesM (sep : DomainSep) (s : ChallengerState) (proof : PProof) :
    FComp (mainChallengesM sep s proof)
      (fun G => mainChallenges (challengerOf sep G) s proof) (2 * extSampleQueries)
      (fun l v => mainChallenges (strictLog sep l) (toStrict s) proof =
        { alpha := v.alpha, zeta := v.zeta, state := toStrict v.state }) := by
  unfold mainChallengesM
  refine ((((fcomp_sampleExtM sep
    ((secondMessage (F := Goldilocks) proof).foldl ChallengerState.observe3 s)).bind fun alpha =>
      (fcomp_sampleExtM sep (alpha.2.observe3 (.digest proof.quotientCommit))).bind (m := 0)
        fun zeta => FComp.pure ({ alpha := alpha.1, zeta := zeta.1, state := zeta.2 } :
          Challenges ChallengerState GoldilocksExt3)).congr fun _ => rfl).imp
    fun l v ⟨alpha, ha, zeta, hz, hv⟩ => ?_).mono (by omega)
  cases hv
  simp only [mainChallenges, strictLog_observeAll_toStrict, ha, strictLog_observe_toStrict, hz]

private theorem fcomp_lookupChallengesM (sep : DomainSep) (s : ChallengerState) :
    FComp (lookupChallengesM sep s)
      (fun G => lookupChallenges (challengerOf sep G) s) (2 * extSampleQueries)
      (fun l v => lookupChallenges (strictLog sep l) (toStrict s) =
        (v.1, v.2.1, toStrict v.2.2)) := by
  unfold lookupChallengesM
  refine ((((fcomp_sampleExtM sep s).bind fun beta =>
    (fcomp_sampleExtM sep (beta.2.observe3 (.ext beta.1))).bind (m := 0) fun gamma =>
      FComp.pure (beta.1, gamma.1, gamma.2.observe3 (.ext gamma.1))).congr fun _ => rfl).imp
    fun l v ⟨beta, hb, gamma, hg, hv⟩ => ?_).mono (by omega)
  cases hv
  simp only [lookupChallenges, hb, strictLog_observe_toStrict, hg]

private theorem fcomp_checkAfterChallengesPinnedM (sep : DomainSep) (multiArity : Bool)
    (sys : System Goldilocks Digest) (proof : PProof) (s : ChallengerState)
    (beta gamma acc z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    FComp (checkAfterChallengesPinnedM sep multiArity sys proof s beta gamma acc z0 pins)
      (fun G => checkAfterChallengesPinned multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys proof s beta gamma acc z0 pins)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → checkAfterChallengesPinned multiArity
        (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys
        proof (toStrict s) beta gamma acc z0 pins = v) := by
  let claimsOf : Challenges ChallengerState GoldilocksExt3 →
      Array (CommitmentOpening GoldilocksExt3 Digest) := fun ch =>
    openingClaimsPinned sys proof ch.zeta z0 pins
  let afterOf : (σ : Type) → Challenger σ Goldilocks GoldilocksExt3 Digest →
      (DomainSep.KeyedInput → Digest) → Challenges ChallengerState GoldilocksExt3 → σ → Bool :=
    fun _ chal G ch st =>
      let claims := claimsOf ch
      zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0 &&
        tensorCapOk sys.fri (claimShape claims) &&
        (if multiArity then
          verifyClaimsFromTensorMultiArity (prunedMmcs (baseHasherOf sep G))
            (prunedMmcs (ext3HasherOf sep G)) chal st sys.fri claims proof.openingProof
        else
          verifyClaimsFromTensor (prunedMmcs (baseHasherOf sep G))
            (prunedMmcs (ext3HasherOf sep G)) chal st sys.fri claims proof.openingProof) &&
        constraintsOk sys proof beta gamma acc ch.alpha ch.zeta
  have hbody : ∀ ch : Challenges ChallengerState GoldilocksExt3,
      let claims := claimsOf ch
      FComp
        (if zetaOk proof ch.zeta && pinningPointOk sys.fri.logBlowup proof z0 &&
            tensorCapOk sys.fri (claimShape claims) && widthsUniform claims &&
            constraintsOk sys proof beta gamma acc ch.alpha ch.zeta then
          if multiArity then
            verifyFromTensorMultiArityM sep ch.state sys.fri (claimShape claims)
              (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
              proof.openingProof
          else
            verifyFromTensorM sep ch.state sys.fri (claimShape claims)
              (claims.map (·.commitment)) (claimPoints claims) (claimValues claims)
              proof.openingProof
        else .pure false)
        (fun G => afterOf _ (challengerOf sep G) G ch ch.state)
        (friByteQueries sys.fri.numQueries)
        (fun l v => ∀ G, Agrees l G → afterOf _ (strictLog sep l) G ch (toStrict ch.state) = v) := by
    intro ch claims
    have hfalse : ∀ (a b c d e x : Bool),
        ((((a && b) && c) && d) && e) = false → (((a && b && c) && (d && x)) && e) = false := by
      intro a b c d e x h
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases x <;> first | rfl | cases h
    have htrue : ∀ (a b c d e x : Bool),
        ((((a && b) && c) && d) && e) = true → (((a && b && c) && (d && x)) && e) = x := by
      intro a b c d e x h
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases x <;> first | rfl | cases h
    refine FComp.iteTrueFalse (fun hz => ?_)
      (fun hf G => by
        dsimp only [afterOf]
        cases multiArity <;>
          dsimp only [Bool.false_eq_true, ↓reduceIte, verifyClaimsFromTensor,
            verifyClaimsFromTensorMultiArity] <;>
          exact hfalse _ _ _ _ _ _ hf)
      (fun hf _ G _ => by
        dsimp only [afterOf]
        cases multiArity <;>
          dsimp only [Bool.false_eq_true, ↓reduceIte, verifyClaimsFromTensor,
            verifyClaimsFromTensorMultiArity] <;>
          exact hfalse _ _ _ _ _ _ hf)
    have hcap : tensorCapOk sys.fri (claimShape claims) = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hz).1).1).2
    have hk := tensor_le_of_tensorCapOk hcap
    have hlen := length_claimShape_openingClaimsPinned sys proof ch.zeta z0 pins
    cases multiArity
    · dsimp only [Bool.false_eq_true, ↓reduceIte, afterOf]
      have hf := fcomp_verifyFromTensorM sep ch.state sys.fri (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof.openingProof
        hk hlen
      exact ⟨fun G => (hf.run_eq G).trans (by
          dsimp only [verifyClaimsFromTensor]; exact (htrue _ _ _ _ _ _ hz).symm),
        hf.queryBound,
        fun l v ho G hG => (by
          dsimp only [verifyClaimsFromTensor]; exact (htrue _ _ _ _ _ _ hz).trans (hf.faithful l v ho G hG))⟩
    · dsimp only [↓reduceIte, afterOf]
      have hf := fcomp_verifyFromTensorMultiArityM sep ch.state sys.fri (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof.openingProof
        hk hlen
      exact ⟨fun G => (hf.run_eq G).trans (by
          dsimp only [verifyClaimsFromTensorMultiArity]; exact (htrue _ _ _ _ _ _ hz).symm),
        hf.queryBound,
        fun l v ho G hG => (by
          dsimp only [verifyClaimsFromTensorMultiArity]
          exact (htrue _ _ _ _ _ _ hz).trans (hf.faithful l v ho G hG))⟩
  have hall := (fcomp_mainChallengesM sep s proof).bind hbody
  refine ⟨fun G => (hall.run_eq G).trans rfl, hall.queryBound, fun l v ho G hG => ?_⟩
  obtain ⟨ch, hch, hv⟩ := hall.faithful l v ho
  unfold checkAfterChallengesPinned
  erw [hch]
  exact hv G hG

private theorem bool_and_assoc_left (a b c : Bool) : (a && (b && c)) = ((a && b) && c) :=
  (Bool.and_assoc a b c).symm

private theorem fcomp_shardOkPinnedWithM (qlog : Circuit Goldilocks → ℕ) (sep : DomainSep)
    (multiArity : Bool) (sys : System Goldilocks Digest) (s : ChallengerState)
    (beta gamma z0 : GoldilocksExt3) (shard : ℕ) (header : ShardHeader Goldilocks Digest)
    (pins : Array (Array GoldilocksExt3)) (proof : PProof) :
    FComp (shardOkPinnedWithM qlog sep multiArity sys s beta gamma z0 shard header pins proof)
      (fun G => shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) sys s beta gamma z0 shard header
        pins proof)
      (byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → shardOkPinnedWith qlog multiArity
        (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l) sys
        (toStrict s) beta gamma z0 shard header pins proof = v) := by
  unfold shardOkPinnedWithM
  dsimp only
  refine FComp.iteTrueFalse (fun hg => ?_)
    (fun hf _ => (bool_and_assoc_left _ _ _).trans ((congrArg (· && _) hf).trans (Bool.false_and _)))
    (fun hf _ _ _ =>
      (bool_and_assoc_left _ _ _).trans ((congrArg (· && _) hf).trans (Bool.false_and _)))
  refine ((fcomp_checkAfterChallengesPinnedM sep multiArity sys proof
    (s.observe3 (observeNat shard)) beta gamma (claimsAccumulator beta gamma header.claims).2 z0
    pins).congr fun _ =>
      ((bool_and_assoc_left _ _ _).trans ((congrArg (· && _) hg).trans (Bool.true_and _))).symm).imp
    fun l v hv G hG => ?_
  refine ((bool_and_assoc_left _ _ _).trans ((congrArg (· && _) hg).trans (Bool.true_and _))).trans
    ?_
  rw [strictLog_observe_toStrict]
  exact hv G hG

private theorem fcomp_verifyBatchPinnedWithM (qlog : Circuit Goldilocks → ℕ) (sep : DomainSep)
    (multiArity : Bool) (init : ChallengerState) (sys : System Goldilocks Digest)
    (pb : PinnedBatch) :
    FComp (verifyBatchPinnedWithM qlog sep multiArity init sys pb)
      (fun G => verifyBatchPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
        (prunedMmcs (ext3HasherOf sep G)) (challengerOf sep G) init sys pb)
      (3 * extSampleQueries +
        pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
      (fun l v => ∀ G, Agrees l G → verifyBatchPinnedWith qlog multiArity
        (prunedMmcs (baseHasherOf sep G)) (prunedMmcs (ext3HasherOf sep G)) (strictLog sep l)
        (toStrict init) sys pb = v) := by
  unfold verifyBatchPinnedWithM
  dsimp only
  refine FComp.iteTrueFalse (fun hhead => ?_)
    (fun hf _ => (congrArg (· && _) hf).trans (Bool.false_and _))
    (fun hf _ _ _ => (congrArg (· && _) hf).trans (Bool.false_and _))
  let bodyOf : (σ : Type) → Challenger σ Goldilocks GoldilocksExt3 Digest →
      (DomainSep.KeyedInput → Digest) → GoldilocksExt3 → GoldilocksExt3 → GoldilocksExt3 → σ →
      Bool := fun _ chal G z0v beta gamma st =>
    let messages := messagesAccumulator beta gamma
      (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
    messages.1 &&
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun x =>
        shardOkPinnedWith qlog multiArity (prunedMmcs (baseHasherOf sep G))
          (prunedMmcs (ext3HasherOf sep G)) chal sys st beta gamma z0v x.2 x.1.1
          (pb.pinned.getD x.2 #[]) x.1.2) &&
      (pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0)
  have hshards : ∀ (z0 : GoldilocksExt3 × ChallengerState)
      (lc : GoldilocksExt3 × GoldilocksExt3 × ChallengerState),
      let messages := messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      FComp
        (if messages.1 &&
            pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0 then
          MerkleRO.allM (((pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx).map
            fun (hp, shard) =>
              shardOkPinnedWithM qlog sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 shard hp.1
                (pb.pinned.getD shard #[]) hp.2)
        else .pure false)
        (fun G => bodyOf _ (challengerOf sep G) G z0.1 lc.1 lc.2.1 lc.2.2)
        (pb.batch.preamble.headers.size * byteShardQueries sys.fri.numQueries)
        (fun l v => ∀ G, Agrees l G →
          bodyOf _ (strictLog sep l) G z0.1 lc.1 lc.2.1 (toStrict lc.2.2) = v) := by
    intro z0 lc messages
    refine FComp.iteTrueFalse (fun hmsg => ?_)
      (fun hf G => by
        dsimp only [bodyOf]
        cases h1 : messages.1 <;>
          cases h2 : (pb.batch.proofs.foldl (fun total proof => total + residual proof)
            messages.2 == 0) <;>
          simp_all only [Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, messages])
      (fun hf _ G _ => by
        dsimp only [bodyOf]
        cases h1 : messages.1 <;>
          cases h2 : (pb.batch.proofs.foldl (fun total proof => total + residual proof)
            messages.2 == 0) <;>
          simp_all only [Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, messages])
    obtain ⟨hm1, hm2⟩ := Bool.and_eq_true_iff.mp hmsg
    have hall := FComp.allM (m := byteShardQueries sys.fri.numQueries)
      (f := fun x : (ShardHeader Goldilocks Digest × PProof) × ℕ =>
        shardOkPinnedWithM qlog sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 x.2 x.1.1
          (pb.pinned.getD x.2 #[]) x.1.2)
      ((pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx)
      fun x _ => fcomp_shardOkPinnedWithM qlog sep multiArity sys lc.2.2 lc.1 lc.2.1 z0.1 x.2
        x.1.1 (pb.pinned.getD x.2 #[]) x.1.2
    have hmid : ∀ x : Bool, (messages.1 && x &&
        (pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 == 0)) = x := by
      intro x; rw [hm1, hm2, Bool.true_and, Bool.and_true]
    refine ((hall.congr fun _ => (hmid _).symm).imp fun l v hv G hG =>
      (hmid _).trans (hv G hG)).mono ?_
    · rw [List.length_zipIdx, List.length_zip, Array.length_toList, Array.length_toList]
      exact Nat.mul_le_mul_right _ (min_le_left _ _)
  have hinner := fun z0 : GoldilocksExt3 × ChallengerState =>
    (fcomp_lookupChallengesM sep
      ((pinnedMessage pb.pinned).foldl ChallengerState.observe3 z0.2)).bind (hshards z0)
  have houter := (fcomp_sampleExtM sep
    ((batchFirstMessage sys pb.batch.preamble).foldl ChallengerState.observe3 init)).bind hinner
  refine ((houter.congr fun _ =>
    ((congrArg (· && _) hhead).trans (Bool.true_and _)).symm).imp ?_).mono (by omega)
  rintro l v ⟨z0, hz0, lc, hlc, hv⟩ G hG
  refine ((congrArg (· && _) hhead).trans (Bool.true_and _)).trans ?_
  dsimp only [bodyOf] at hv
  change bodyOf _ (strictLog sep l) G
    ((strictLog sep l).sampleExt
      ((strictLog sep l).observeAll (toStrict init) (batchFirstMessage sys pb.batch.preamble))).1
    (lookupChallenges (strictLog sep l)
      ((strictLog sep l).observeAll
        ((strictLog sep l).sampleExt
          ((strictLog sep l).observeAll (toStrict init) (batchFirstMessage sys pb.batch.preamble))).2
        (pinnedMessage pb.pinned))).1
    (lookupChallenges (strictLog sep l)
      ((strictLog sep l).observeAll
        ((strictLog sep l).sampleExt
          ((strictLog sep l).observeAll (toStrict init) (batchFirstMessage sys pb.batch.preamble))).2
        (pinnedMessage pb.pinned))).2.1
    (lookupChallenges (strictLog sep l)
      ((strictLog sep l).observeAll
        ((strictLog sep l).sampleExt
          ((strictLog sep l).observeAll (toStrict init) (batchFirstMessage sys pb.batch.preamble))).2
        (pinnedMessage pb.pinned))).2.2 = v
  rw [strictLog_observeAll_toStrict, hz0, strictLog_observeAll_toStrict, hlc]
  exact hv G hG

/-- `pinnedBatchCheckWithM qlog` computes `Profile.pinnedBatchCheckOfWith qlog` with at most
`pinnedBatchQueries sys.fri.numQueries P.bounds.shards` queries. -/
theorem computesByteVerifier_pinnedBatchCheckWithM (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (key : Key) (sys : System Goldilocks Digest) :
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOfWith qlog key sys G pb)
      (pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (pinnedBatchCheckWithM qlog P key sys) := by
  refine ⟨fun pb G => ?_, fun pb => ?_⟩
  · unfold pinnedBatchCheckWithM Profile.pinnedBatchCheckOfWith verifyBatchPinnedOfWith
    cases h : P.pinnedPreambleChecks sys pb.batch
    · simp
    · simp [(fcomp_verifyBatchPinnedWithM qlog .v6Batch P.multiArity (v6BatchInit key) sys
        pb).run_eq G]
  · unfold pinnedBatchCheckWithM
    cases h : P.pinnedPreambleChecks sys pb.batch
    · trivial
    · simp only [↓reduceIte]
      have hpre := h
      simp only [Profile.pinnedPreambleChecks, Profile.preambleChecks, Bool.and_eq_true] at hpre
      have hS : pb.batch.preamble.headers.size ≤ P.bounds.shards :=
        (Admissible.batchCoveredOk_sound hpre.1.1).shards
      refine (fcomp_verifyBatchPinnedWithM qlog .v6Batch P.multiArity (v6BatchInit key) sys
        pb).queryBound.mono ?_
      unfold pinnedBatchQueries
      gcongr

/-- `pinnedBatchCheckM` computes `Profile.pinnedBatchCheckOf` within `pinnedBatchQueries`. -/
theorem computesByteVerifier_pinnedBatchCheckM (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) :
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf key sys G pb)
      (pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (pinnedBatchCheckM P key sys) :=
  computesByteVerifier_pinnedBatchCheckWithM Stark.quotientLog P key sys

/-- `pinnedBatchCheckWeakM` computes `Profile.pinnedBatchCheckWeakOf` within `pinnedBatchQueries`. -/
theorem computesByteVerifier_pinnedBatchCheckWeakM (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) :
    ComputesByteVerifier (fun G pb => P.pinnedBatchCheckWeakOf key sys G pb)
      (pinnedBatchQueries sys.fri.numQueries P.bounds.shards)
      (pinnedBatchCheckWeakM P key sys) :=
  computesByteVerifier_pinnedBatchCheckWithM (fun _ => 0) P key sys

/-- Any zero-fresh-query accepting run of `pinnedBatchCheckWithM qlog` satisfies
`StrictAcceptsWith qlog`. -/
theorem pinnedBatchCheckWithM_faithful {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {key : Key} {sys : System Goldilocks Digest} {pb : PinnedBatch} {l : Log ByteAns}
    (h : Outcome (pinnedBatchCheckWithM qlog P key sys pb) l true l) :
    StrictAcceptsWith qlog P key sys l pb := by
  unfold pinnedBatchCheckWithM at h
  cases hpre : P.pinnedPreambleChecks sys pb.batch
  · rw [hpre] at h; cases h.1
  · simp only [hpre, ↓reduceIte] at h
    have hf := (fcomp_verifyBatchPinnedWithM qlog .v6Batch P.multiArity (v6BatchInit key) sys
      pb).faithful l true h
    intro G hG
    rw [toStrict_of_not_exhausted (v6BatchInit_exhausted key)] at hf
    simp [hpre, hf G hG]

/-- Any zero-fresh-query accepting run of `pinnedBatchCheckWeakM` satisfies
`StrictAcceptsWith (fun _ => 0)`. -/
theorem pinnedBatchCheckWeakM_faithful {P : Profile} {key : Key} {sys : System Goldilocks Digest}
    {pb : PinnedBatch} {l : Log ByteAns}
    (h : Outcome (pinnedBatchCheckWeakM P key sys pb) l true l) :
    StrictAcceptsWith (fun _ => 0) P key sys l pb :=
  pinnedBatchCheckWithM_faithful h

/-- `fixedCheckWithM qlog P k₀ sys T` computes `fixedCheckOfWith qlog P k₀ sys T` within
`nodeQueries P sys T = fixedRootQueries starkModel sys T + pinnedBatchQueries ...`. -/
theorem computesByteVerifier_fixedCheckWithM (qlog : Circuit Goldilocks → ℕ)
    (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    ComputesByteVerifier (fixedCheckOfWith qlog P k₀ sys T) (nodeQueries P sys T)
      (fixedCheckWithM qlog P k₀ sys T) := by
  refine ⟨fun a G => ?_, fun a => ?_⟩
  · unfold fixedCheckWithM fixedCheckOfWith
    rw [run_bind, run_merkleRootComp, funHasher_byteIface]
    by_cases hr : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr), (computesByteVerifier_pinnedBatchCheckWithM qlog P (keyWith k₀ a.1)
        (sys.withFixedCommit a.1)).run_eq, hr, beq_self_eq_true, Bool.true_and]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr), run_pure, beq_eq_false_iff_ne.mpr hr, Bool.false_and]
  · unfold fixedCheckWithM nodeQueries
    refine (queryBound_keygenRootComp .v6Batch sys T).bind fun r => ?_
    split
    · exact (computesByteVerifier_pinnedBatchCheckWithM qlog P (keyWith k₀ a.1)
        (sys.withFixedCommit a.1)).queryBound a.2
    · trivial

/-- `fixedCheckWeakM P k₀ sys T` computes `fixedCheckWeakOf P k₀ sys T` within
`nodeQueries P sys T`. -/
theorem computesByteVerifier_fixedCheckWeakM (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) (nodeQueries P sys T)
      (fixedCheckWeakM P k₀ sys T) :=
  computesByteVerifier_fixedCheckWithM (fun _ => 0) P k₀ sys T

/-- Any zero-fresh-query accepting run of `fixedCheckWithM qlog` satisfies
`FixedAcceptsWith qlog`. -/
theorem fixedCheckWithM_faithful {qlog : Circuit Goldilocks → ℕ}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {a : Digest × PinnedBatch} {l : Log ByteAns}
    (h : Outcome (fixedCheckWithM qlog P k₀ sys T a) l true l) :
    FixedAcceptsWith qlog P k₀ sys T l a := by
  obtain ⟨r, h₁, h₂⟩ := outcome_bind_self h
  by_cases hr : r = a.1
  · simp only [hr, ↓reduceIte] at h₂
    refine ⟨fun G hG => hr ▸ (outcome_byteMerkleRoot h₁).1 G hG,
      pinnedBatchCheckWithM_faithful h₂⟩
  · simp only [hr, ↓reduceIte] at h₂
    cases h₂.1

/-- Any zero-fresh-query accepting run of `fixedCheckWeakM` satisfies
`FixedAcceptsWith (fun _ => 0)`, matching `prob_logInvalidAccepted_field_leWith`. -/
theorem fixedCheckWeakM_faithful {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {a : Digest × PinnedBatch} {l : Log ByteAns}
    (h : Outcome (fixedCheckWeakM P k₀ sys T a) l true l) :
    FixedAcceptsWith (fun _ => 0) P k₀ sys T l a :=
  fixedCheckWithM_faithful h

/-! ## 6. Deterministic Query Sets, Log-Completeness, and Negative Controls -/

/-- The exact list of oracle queries made by `pinnedBatchCheckWithM qlog` against `G`. -/
def pinnedBatchCheckQueries (qlog : Circuit Goldilocks → ℕ) (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) :
    List DomainSep.KeyedInput :=
  runQueries G (pinnedBatchCheckWithM qlog P key sys pb)

/-- The exact list of oracle queries made by `pinnedBatchCheckWeakM` against `G`. -/
abbrev pinnedBatchCheckWeakQueries (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) : List DomainSep.KeyedInput :=
  pinnedBatchCheckQueries (fun _ => 0) P key sys G pb

/-- The exact `(query, answer)` log trace of `pinnedBatchCheckWeakM` against `G`. -/
def pinnedBatchCheckWeakCalls (P : Profile) (key : Key) (sys : System Goldilocks Digest)
    (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) : Log ByteAns :=
  runTrace G (pinnedBatchCheckWeakM P key sys pb)

/-- The exact list of oracle queries made by `fixedCheckWeakM` against `G`. -/
noncomputable def fixedCheckWeakQueries (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) : List DomainSep.KeyedInput :=
  runQueries G (fixedCheckWeakM P k₀ sys T a)

/-- The exact `(query, answer)` log trace of `fixedCheckWeakM` against `G`. -/
noncomputable def fixedCheckWeakCalls (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) : Log ByteAns :=
  runTrace G (fixedCheckWeakM P k₀ sys T a)

/-- `pinnedBatchCheckWeakQueries` has length at most `pinnedBatchQueries`. -/
theorem length_pinnedBatchCheckWeakQueries_le (P : Profile) (key : Key)
    (sys : System Goldilocks Digest) (G : DomainSep.KeyedInput → Digest) (pb : PinnedBatch) :
    (pinnedBatchCheckWeakQueries P key sys G pb).length ≤
      pinnedBatchQueries sys.fri.numQueries P.bounds.shards :=
  length_runQueries_le ((computesByteVerifier_pinnedBatchCheckWeakM P key sys).queryBound pb) G

/-- `fixedCheckWeakQueries` has length at most `nodeQueries P sys T`. -/
theorem length_fixedCheckWeakQueries_le (P : Profile) (k₀ : Key)
    (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (G : DomainSep.KeyedInput → Digest) (a : Digest × PinnedBatch) :
    (fixedCheckWeakQueries P k₀ sys T G a).length ≤ nodeQueries P sys T :=
  length_runQueries_le ((computesByteVerifier_fixedCheckWeakM P k₀ sys T).queryBound a) G

/-- When `a.1` matches the Merkle root of `T` under `G`, `fixedCheckWeakQueries` splits cleanly
into the fixed-trace root queries followed by `pinnedBatchCheckWeakQueries`. -/
theorem fixedCheckWeakQueries_eq_of_root_eq {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {G : DomainSep.KeyedInput → Digest} {a : Digest × PinnedBatch}
    (hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = a.1) :
    fixedCheckWeakQueries P k₀ sys T G a =
      runQueries G (keygenRoot sys T) ++
        pinnedBatchCheckWeakQueries P (keyWith k₀ a.1) (sys.withFixedCommit a.1) G a.2 := by
  unfold fixedCheckWeakQueries fixedCheckWeakM fixedCheckWithM pinnedBatchCheckWeakQueries
    pinnedBatchCheckQueries keygenRoot
  rw [runQueries_bind, run_merkleRootComp, funHasher_byteIface, ite_eq_left_of_eq_true _ _ (eq_true hroot)]

/-- `pinnedBatchCheckWeakM` accepts from `l` without fresh queries whenever `T_child` is logged in
`l`, covers every query in `pinnedBatchCheckWeakQueries`, `G` agrees with `l`, and
`P.pinnedBatchCheckWeakOf key sys G pb = true`. -/
theorem pinnedBatchCheckWeakM_complete_of_logged {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest}
    {T_child l : Log ByteAns} {pb : PinnedBatch}
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P key sys G pb, ∃ y, T_child.dlookup x = some y)
    (hacc : P.pinnedBatchCheckWeakOf key sys G pb = true) :
    Outcome (pinnedBatchCheckWeakM P key sys pb) l true l := by
  have hrun := (computesByteVerifier_pinnedBatchCheckWeakM P key sys).run_eq pb G
  have hout := outcome_of_callsLogged_agrees
    (c := pinnedBatchCheckWeakM P key sys pb) hlogged hcov hG
  rwa [hrun, hacc] at hout

/-- `pinnedBatchCheckWeakM` accepts from `l` without fresh queries whenever `T_child` records the
exact trace `pinnedBatchCheckWeakCalls` and is logged in `l`. -/
theorem pinnedBatchCheckWeakM_complete_of_callsLogged {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest}
    {T_child l : Log ByteAns} {pb : PinnedBatch}
    (hlogged : CallsLogged T_child l)
    (htrace : CallsLogged (pinnedBatchCheckWeakCalls P key sys G pb) T_child)
    (hacc : P.pinnedBatchCheckWeakOf key sys G pb = true) :
    Outcome (pinnedBatchCheckWeakM P key sys pb) l true l := by
  have hrun := (computesByteVerifier_pinnedBatchCheckWeakM P key sys).run_eq pb G
  have hout := outcome_of_runTrace_logged
    (c := pinnedBatchCheckWeakM P key sys pb) (G := G) (callsLogged_trans htrace hlogged)
  rwa [hrun, hacc] at hout

/-- `fixedCheckWeakM` accepts `a` from `l` without fresh queries given a setup prefix `l₀ <+: l`
witnessing `Outcome (merkleRootComp ...) l₀ d l₀` with `a.1 = d`, a logged call table `T_child`
covering `pinnedBatchCheckWeakQueries`, `G` agreeing with `l`, and
`P.pinnedBatchCheckWeakOf (keyWith k₀ d) (sys.withFixedCommit d) G a.2 = true`. -/
theorem fixedCheckWeakM_complete_of_batchCheck_logged {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns} {d : Digest}
    {a : Digest × PinnedBatch}
    (hsetup : Outcome (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)) l₀ d l₀)
    (hpre : l₀ <+: l) (hd : a.1 = d)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P (keyWith k₀ d) (sys.withFixedCommit d) G a.2,
      ∃ y, T_child.dlookup x = some y)
    (hacc : P.pinnedBatchCheckWeakOf (keyWith k₀ d) (sys.withFixedCommit d) G a.2 = true) :
    Outcome (fixedCheckWeakM P k₀ sys T a) l true l := by
  rcases a with ⟨d', pb⟩
  simp only at hd
  subst hd
  unfold fixedCheckWeakM fixedCheckWithM
  refine outcome_bind.mpr ⟨d', l, hsetup.replay hpre, ?_⟩
  simp only [↓reduceIte]
  exact pinnedBatchCheckWeakM_complete_of_logged hG hlogged hcov hacc

/-- **Post-setup log-completeness of `fixedCheckWeakM`.** Given a setup prefix `l₀ <+: l` where
`merkleRootComp` resolves `T` to `d` with `a = (d, pinnedBatchOf proofBytes)`, a logged child call
table `T_child` covering every oracle query of `pinnedBatchCheckWeakM` on `a.2`, and acceptance by
`P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes proofBytes` for
an oracle `G` consistent with `l`, `fixedCheckWeakM P k₀ sys T a` accepts from `l` without making
any fresh query. -/
theorem fixedCheckWeakM_complete_of_logged {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e))
    (hsys : ∀ e, (keyWith k₀ e).toPinnedSystem = some (sys.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns} {d : Digest}
    {claimsBytes messagesBytes proofBytes : ByteArray} {a : Digest × PinnedBatch}
    (hsetup : Outcome (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)) l₀ d l₀)
    (hpre : l₀ <+: l) (hd : a.1 = d) (hpb : a.2 = pinnedBatchOf proofBytes)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P (keyWith k₀ d) (sys.withFixedCommit d) G a.2,
      ∃ y, T_child.dlookup x = some y)
    (hacc : P.verifyBytesPinnedWeakOf G (encodeKey (keyWith k₀ d)) claimsBytes messagesBytes
      proofBytes = true) :
    Outcome (fixedCheckWeakM P k₀ sys T a) l true l := by
  have hroot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = d :=
    (outcome_byteMerkleRoot (hsetup.replay hpre)).1 G hG
  have hfixed := (fixedCheckOf_of_verifyBytesPinnedOfWith (qlog := fun _ => 0) P k₀ sys T hdec
    hsys hroot hacc).1
  simp only [fixedCheckOfWith, Bool.and_eq_true] at hfixed
  refine fixedCheckWeakM_complete_of_batchCheck_logged hsetup hpre hd hG hlogged hcov ?_
  rw [hpb]
  exact hfixed.2

/-- **Negative control (root mismatch).** If `l₀ <+: l` fixes the Merkle root of `T` to `d` and
`a.1 ≠ d`, then `fixedCheckWeakM` never accepts `a` from `l` without fresh queries. -/
theorem fixedCheckWeakM_not_outcome_of_root_mismatch {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {d : Digest} {a : Digest × PinnedBatch}
    (hsetup : Outcome (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)) l₀ d l₀)
    (hpre : l₀ <+: l) (hne : a.1 ≠ d) :
    ¬ Outcome (fixedCheckWeakM P k₀ sys T a) l true l := by
  intro h
  obtain ⟨r, hr, hcont⟩ := outcome_bind_self h
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (hsetup.replay hpre) hr
  simp only [Ne.symm hne, ↓reduceIte] at hcont
  cases hcont.1

/-- **Negative control (unlogged batch query).** If any query made by `pinnedBatchCheckWeakM`
against an oracle `G` agreeing with `l` is absent from `l`, then `pinnedBatchCheckWeakM` cannot
finish from `l` back to `l`. -/
theorem pinnedBatchCheckWeakM_not_outcome_of_unlogged_query {P : Profile} {key : Key}
    {sys : System Goldilocks Digest} {G : DomainSep.KeyedInput → Digest}
    {l : Log ByteAns} {pb : PinnedBatch} {x : DomainSep.KeyedInput} {b : Bool}
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hx : x ∈ pinnedBatchCheckWeakQueries P key sys G pb) (hmiss : l.dlookup x = none) :
    ¬ Outcome (pinnedBatchCheckWeakM P key sys pb) l b l :=
  not_outcome_of_unlogged_query hG hx hmiss

/-- **Negative control (unlogged batch query in `fixedCheckWeakM`).** Even when `l₀ <+: l` logs
the exact setup root `d = a.1`, any missing query of `pinnedBatchCheckWeakM` prevents
`fixedCheckWeakM` from accepting `a` from `l` without fresh queries. -/
theorem fixedCheckWeakM_not_outcome_of_unlogged_query {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {G : DomainSep.KeyedInput → Digest} {l₀ l : Log ByteAns} {d : Digest}
    {a : Digest × PinnedBatch} {x : DomainSep.KeyedInput}
    (hsetup : Outcome (merkleRootComp (byteIface .v6Batch) (fixedMatsF starkModel sys T)) l₀ d l₀)
    (hpre : l₀ <+: l) (hd : a.1 = d)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hx : x ∈ pinnedBatchCheckWeakQueries P (keyWith k₀ d) (sys.withFixedCommit d) G a.2)
    (hmiss : l.dlookup x = none) :
    ¬ Outcome (fixedCheckWeakM P k₀ sys T a) l true l := by
  intro h
  rcases a with ⟨d', pb⟩
  simp only at hd
  subst hd
  obtain ⟨r, hr, hcont⟩ := outcome_bind_self h
  obtain ⟨rfl, -⟩ := outcome_eq_of_stays (hsetup.replay hpre) hr
  simp only [↓reduceIte] at hcont
  exact pinnedBatchCheckWeakM_not_outcome_of_unlogged_query hG hx hmiss hcont

/-! ## 7. Concrete Two-Key Weak Verifier and Simultaneous Knowledge Soundness -/

/-- Recover the self-contained root outcomes of both `keygenRoot` calls from an outcome of
`twoKeySetup`. -/
theorem outcome_twoKeySetup_roots {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {k : Digest × Digest} {l₀ : Log ByteAns}
    (h : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) :
    Outcome (keygenRoot sysA TA) l₀ k.1 l₀ ∧ Outcome (keygenRoot sysV TV) l₀ k.2 l₀ := by
  obtain ⟨dA, lA, hA, hrest⟩ := outcome_bind.mp h
  obtain ⟨dV, lV, hV, hpure⟩ := outcome_bind.mp hrest
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hpure
  exact ⟨hA.replay hV.prefix, hV.replay (List.prefix_refl _)⟩

/-- `keyWith k₀` is injective in its preprocessed commitment digest. -/
theorem keyWith_injective (k₀ : Key) {d₁ d₂ : Digest} (h : keyWith k₀ d₁ = keyWith k₀ d₂) :
    d₁ = d₂ := by
  have hc := congrArg Key.preprocessedCommit h
  simpa [keyWith] using hc

/-- Under round-trip decoding of `keyWith k₀`, `familyDigest k₀ (encodeKey (keyWith k₀ d)) = d`. -/
theorem familyDigest_encodeKey_keyWith {k₀ : Key}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e)) (d : Digest) :
    familyDigest k₀ (encodeKey (keyWith k₀ d)) = d := by
  have hspec := familyDigest_spec (k₀ := k₀) (vk := encodeKey (keyWith k₀ d)) ⟨d, rfl⟩
  have hd := (hdec d).symm.trans ((congrArg decodeKey hspec).trans (hdec _))
  exact (keyWith_injective k₀ (Option.some.inj hd)).symm

/-- Concrete sequential single-key weak node verifier backed by `fixedCheckWeakM`. -/
noncomputable def fixedNodeVerifierWeakM (P : Profile) (k₀ : Key)
    (msgsOf : ByteArray → ByteArray) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks) :
    RomVerifier ByteAns ByteNode :=
  fixedNodeVerifierWeak P k₀ msgsOf (computesByteVerifier_fixedCheckWeakM P k₀ sys T)

/-- Concrete sequential two-family weak node verifiers backed by `fixedCheckWeakM`. -/
noncomputable def twoKeyVerifiersWeakM (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) : Bool → RomVerifier ByteAns ByteNode :=
  twoKeyVerifiersWeak PA PV kA kV msgsOf
    (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
    (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)

/-- **Concrete sequential two-key weak `RomVerifier`** built from `fixedCheckWeakM` on `kA` and
`kV` (no existential `verifyM` witness). -/
noncomputable def twoKeyVerifierWeakM (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) : RomVerifier ByteAns ByteNode :=
  twoKeyVerifierWeak PA PV kA kV msgsOf
    (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
    (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)

/-- **Concrete sequential two-key weak `RecSystem`** built from `fixedCheckWeakM`. -/
noncomputable def twoKeyRecSystemWeakM (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  twoKeyRecSystemWeak PA PV kA kV msgsOf
    (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
    (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
    children calls

/-- **Concrete sequential entry-gated two-key weak `RecSystem`** built from `fixedCheckWeakM` and
`aggrEntryGate kA kV idxA`. -/
noncomputable def twoKeyEntryRecSystemWeakM (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (twoKeyRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV children calls).gate
    (aggrEntryGate kA kV idxA)

/-- Query bound of `twoKeyVerifierWeakM`. -/
theorem twoKeyVerifierWeakM_queries (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) :
    (twoKeyVerifierWeakM PA PV kA kV msgsOf sysA sysV TA TV).queries =
      max (nodeQueries PA sysA TA) (nodeQueries PV sysV TV) := by
  change Finset.univ.sup (fun b : Bool =>
    (twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV b).queries) = _
  have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]
  rfl

/-- Query bound of `twoKeyEntryRecSystemWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_queries (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    (twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.queries = max (nodeQueries PA sysA TA) (nodeQueries PV sysV TV) :=
  twoKeyVerifierWeakM_queries PA PV kA kV msgsOf sysA sysV TA TV

/-- **Single-key simultaneous tight knowledge soundness for the concrete `fixedCheckWeakM`**,
instantiating `prob_logInvalidAccepted_field_leWith` and
`logInvalidAccepted_field_of_plain_field_baseWith` directly. -/
theorem fixedCheckWeakM_sim_tight {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest)
    {A : Type} (E : OracleComp ByteAns A) {Q W : ℕ} (hQ : E.QueryBound Q)
    (hW : E.QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) :
    prob (fun _ l => LogInvalidAcceptedWith (fun _ => 0) P k₀ (fixedCheckWeakM P k₀ sys T)
        (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l)
      E [] ≤ keyTightErr P sys T Q W := by
  refine (prob_mono (fun _ _ hl =>
    logInvalidAccepted_field_of_plain_field_baseWith (qlog := fun _ => 0)
      hw hck hks hT hbl hadm hplainC hl) E []).trans ?_
  exact prob_logInvalidAccepted_field_leWith (qlog := fun _ => 0)
    hw hck hks hT hma hbl hqn hqpow hcpow hadm hpinOk hmainOk s₀
    (computesByteVerifier_fixedCheckWeakM P k₀ sys T)
    (fun _ _ => fixedCheckWeakM_faithful)
    (fun _ => le_rfl) E hQ
    (hW.add (hQ.queryCost (wt := fun _ => 9) (k := 9) fun _ => le_rfl))

/-- **Simultaneous load-bounded knowledge soundness of the concrete `twoKeyVerifierWeakM`** (no
existential verifier witness). -/
theorem twoKeyWeakM_simKnowledgeSoundLoad {PA PV : Profile} {kA kV : Key}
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
    SimKnowledgeSoundLoad (twoKeyVerifierWeakM PA PV kA kV msgsOf sysA sysV TA TV)
      (twoKeyGood PA PV kA kV sysA sysV TA TV) (twoKeyLoad PA PV)
      fun Qc Wc => ∑ i : Bool,
        keyTightErr (bif i then PA else PV) (bif i then sysA else sysV) (bif i then TA else TV)
          Qc (Wc i) := by
  intro A E Qc Wc hE hL
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAcceptedWith (fun _ => 0) PA kA (fixedCheckWeakM PA kA sysA TA)
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l d pb) l
    else LogInvalidAcceptedWith (fun _ => 0) PV kV (fixedCheckWeakM PV kV sysV TV)
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l d pb) l
  refine (prob_mono (E' := fun _ l => ∃ i : Bool, bad i l) (fun _ l ⟨n, hst, hbad⟩ => ?_) E []).trans
    (prob_exists_key_le (fun i _ l => bad i l) E [] fun i => ?_)
  · cases i
    · exact fixedCheckWeakM_sim_tight hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
        hpinOkV hmainOkV hplainCV s₀ E hE (hL false)
    · exact fixedCheckWeakM_sim_tight hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA
        hpinOkA hmainOkA hplainCA s₀ E hE (hL true)
  · obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV) (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV)).verifyM n) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak
        (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
        (decodeKey_keyWith (Key.wireOk_spec hwV) hckV) (keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak
        (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
        (decodeKey_keyWith (Key.wireOk_spec hwA) hckA) (keyWith_toPinnedSystem hksA) hst hg

/-- Post-setup log-completeness lifted to `fixedNodeVerifierWeakM`. -/
theorem fixedNodeVerifierWeakM_complete_of_logged {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e))
    (hsys : ∀ e, (keyWith k₀ e).toPinnedSystem = some (sys.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns} {d : Digest} {n : ByteNode}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hvk : n.1 = encodeKey (keyWith k₀ d))
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries P (keyWith k₀ d) (sys.withFixedCommit d) G
        (pinnedBatchOf n.2.2), ∃ y, T_child.dlookup x = some y)
    (hacc : P.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true) :
    Outcome ((fixedNodeVerifierWeakM P k₀ msgsOf sys T).verifyM n) l true l := by
  have hfd : familyDigest k₀ n.1 = d := by rw [hvk, familyDigest_encodeKey_keyWith hdec d]
  have hfc := fixedCheckWeakM_complete_of_logged (P := P) (k₀ := k₀) (sys := sys) (T := T)
    hdec hsys hsetup hpre (a := familyAttempt k₀ n) hfd rfl hG hlogged hcov (hvk ▸ hacc)
  have hgate : familyGateWeak P k₀ msgsOf n = true :=
    familyGateWeak_eq_true_iff.mpr ⟨⟨d, hvk⟩, ⟨G, hacc⟩, hpol⟩
  exact outcome_bind.mpr ⟨true, l, hfc, by simp [hgate]⟩

/-- Post-setup log-completeness for an aggregation-family node under `twoKeyVerifierWeakM`. -/
theorem twoKeyVerifierWeakM_complete_of_aggr_logged {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns}
    {k : Digest × Digest} {n : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : n.1 = encodeKey (keyWith kA k.1))
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries PA (keyWith kA k.1) (sysA.withFixedCommit k.1) G
        (pinnedBatchOf n.2.2), ∃ y, T_child.dlookup x = some y)
    (hacc : PA.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true) :
    Outcome ((twoKeyVerifierWeakM PA PV kA kV msgsOf sysA sysV TA TV).verifyM n) l true l := by
  have hidx : familyIdx kA kV n = some true := by
    have hex : ∃ d, n.1 = encodeKey (keyWith kA d) := ⟨k.1, hvk⟩
    unfold familyIdx
    simp only [hex, ↓reduceIte]
  have hdisp := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV) (Y := ByteAns) hidx
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV)).verifyM n) l true l
  rw [hdisp]
  exact fixedNodeVerifierWeakM_complete_of_logged hdecA hsysA
    (outcome_twoKeySetup_roots hsetup).1 hpre hvk hG hlogged hcov hacc hpol

/-- Post-setup log-completeness for an IxVM-family node under `twoKeyVerifierWeakM`. -/
theorem twoKeyVerifierWeakM_complete_of_vm_logged {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns}
    {k : Digest × Digest} {n : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV n) (hvk : n.1 = encodeKey (keyWith kV k.2))
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries PV (keyWith kV k.2) (sysV.withFixedCommit k.2) G
        (pinnedBatchOf n.2.2), ∃ y, T_child.dlookup x = some y)
    (hacc : PV.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) :
    Outcome ((twoKeyVerifierWeakM PA PV kA kV msgsOf sysA sysV TA TV).verifyM n) l true l := by
  have hdisp := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV) (Y := ByteAns) hvm
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (twoKeyVerifiersWeakM PA PV kA kV msgsOf sysA sysV TA TV)).verifyM n) l true l
  rw [hdisp]
  exact fixedNodeVerifierWeakM_complete_of_logged hdecV hsysV
    (outcome_twoKeySetup_roots hsetup).2 hpre hvk hG hlogged hcov hacc hpol

/-- Post-setup log-completeness for an aggregation-family node under `twoKeyEntryRecSystemWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_complete_of_aggr_logged {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns}
    {k : Digest × Digest} {n : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : n.1 = encodeKey (keyWith kA k.1))
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries PA (keyWith kA k.1) (sysA.withFixedCommit k.1) G
        (pinnedBatchOf n.2.2), ∃ y, T_child.dlookup x = some y)
    (hacc : PA.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true)
    (hentry : entryClaimOk idxA n = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM n) l true l := by
  have hg : aggrEntryGate kA kV idxA n = true := aggrEntryGate_eq_true_iff.mpr fun _ => hentry
  exact outcome_bind.mpr
    ⟨true, l,
      twoKeyVerifierWeakM_complete_of_aggr_logged hdecA hsysA hsetup hpre hvk hG hlogged hcov
        hacc hpol,
      by simp [hg]⟩

/-- Post-setup log-completeness for an IxVM-family node under `twoKeyEntryRecSystemWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_complete_of_vm_logged {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {G : DomainSep.KeyedInput → Digest} {l₀ l T_child : Log ByteAns}
    {k : Digest × Digest} {n : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV n) (hvk : n.1 = encodeKey (keyWith kV k.2))
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged T_child l)
    (hcov : ∀ x ∈ pinnedBatchCheckWeakQueries PV (keyWith kV k.2) (sysV.withFixedCommit k.2) G
        (pinnedBatchOf n.2.2), ∃ y, T_child.dlookup x = some y)
    (hacc : PV.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM n) l true l := by
  have hg : aggrEntryGate kA kV idxA n = true := aggrEntryGate_eq_true_iff.mpr fun ha => by
    unfold IsAggrNode at ha
    unfold IsVmNode at hvm
    rw [ha] at hvm
    cases hvm
  exact outcome_bind.mpr
    ⟨true, l,
      twoKeyVerifierWeakM_complete_of_vm_logged hdecV hsysV hsetup hpre hvm hvk hG hlogged hcov
        hacc hpol,
      by simp [hg]⟩

end Ix.Cert.Aggr.FixedCheckM
